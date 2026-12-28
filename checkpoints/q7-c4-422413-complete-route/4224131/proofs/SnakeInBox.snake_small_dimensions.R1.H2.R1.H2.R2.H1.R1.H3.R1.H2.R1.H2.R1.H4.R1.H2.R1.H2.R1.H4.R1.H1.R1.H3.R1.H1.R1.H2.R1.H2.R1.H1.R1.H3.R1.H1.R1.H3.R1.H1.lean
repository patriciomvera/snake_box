import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 14228750536) (lf 1135043461982617780) (lf 17314168838)) (node (lf 120409073901723) (lf 14698586323) (lf 3424567) (lf 120409073901723)) (node (lf 10994736874783114616842) (lf 68725987057755) (lf 3473779) (lf 10994736874783114616842)) (node (lf 11437260579666835849238) (lf 1621357445551800360) (lf 128655075131446) (lf 11437260579666835849238))) (node (node (lf 1728667) (lf 15638143177) (lf 1711436585663037500) (lf 1728667)) (node (lf 87971601760398) (lf 1761367) (lf 3408207) (lf 87971601760398)) (node (lf 15906349229) (lf 121510733455517) (lf 3506557) (lf 15906349229)) (node (lf 101717107974297) (lf 129207851638955) (lf 1966192) (lf 101717107974297))) (node (node (lf 100615985504407) (lf 761933) (lf 1974497) (lf 100615985504407)) (node (lf 56628540153895) (lf 66526963769429) (lf 3244381) (lf 56628540153895)) (node (lf 1466419) (lf 1585320401457348696) (lf 123155503644696) (lf 1466419)) (node (lf 11584834533905444192282) (lf 130307900154029) (lf 123159932829786) (lf 11584834533905444192282))) (node (node (lf 1269787) (lf 794703) (lf 3440927) (lf 1269787)) (node (lf 7046897705) (lf 51133398278171) (lf 3178857) (lf 7046897705)) (node (lf 1482805) (lf 57731273482311) (lf 117658348077086) (lf 1482805)) (node (lf 139100906021045) (lf 134156727894194) (lf 138554572243056) (lf 139100906021045)))) (node (node (node (lf 5033385995) (lf 56630687883271) (lf 1693419988130267192) (lf 5033385995)) (node (lf 1302559) (lf 16309248211) (lf 3506491) (lf 1302559)) (node (lf 129205167055019) (lf 68725718605853) (lf 3252619) (lf 129205167055019)) (node (lf 101717107859607) (lf 132506789159081) (lf 1523770) (lf 101717107859607))) (node (node (lf 954862087519273109) (lf 58829979607051) (lf 16980549853) (lf 954862087519273109)) (node (lf 123705863954585) (lf 12617996332616565440534) (lf 3359063) (lf 123705863954585)) (node (lf 166030416928806) (lf 9298167940976408625308) (lf 3408255) (lf 166030416928806)) (node (lf 136901614297241) (lf 129207784521898) (lf 119860592590926) (lf 136901614297241))) (node (node (lf 14429708439) (lf 15906480331) (lf 3260675) (lf 14429708439)) (node (lf 56628540137479) (lf 136903762043093) (lf 3440993) (lf 56628540137479)) (node (lf 63225878470707) (lf 15101272225) (lf 138548666662936) (lf 63225878470707)) (node (lf 103366643826858) (lf 1974385) (lf 138553095848026) (lf 103366643826858))) (node (node (lf 50031738724379) (lf 925773) (lf 3309861) (lf 50031738724379)) (node (lf 12416589993) (lf 12765570287955624935450) (lf 3391851) (lf 12416589993)) (node (lf 16443154611) (lf 1612345848116068390) (lf 128653464518686) (lf 16443154611)) (node (lf 1135011022429913244) (lf 68727597867123) (lf 1135011022429913244) (lf 1135011022429913244)))) (node (node (node (lf 13825720463) (lf 127007486189767) (lf 16712114361) (lf 13825720463)) (node (lf 10551960982613777399830) (lf 7852499029) (lf 3178821) (lf 10551960982613777399830)) (node (lf 1417261) (lf 68725987057693) (lf 3449251) (lf 1417261)) (node (lf 101167352037526) (lf 59930565173323) (lf 136351925076026) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 129207314784459) (lf 139104664395965) (lf 47832447000599)) (node (lf 160532187676712) (lf 972895731106496662) (lf 3490135) (lf 160532187676712)) (node (lf 96218744414351) (lf 6510338079) (lf 3539327) (lf 96218744414351)) (node (lf 1116994424628641944) (lf 68726792478765) (lf 131955220676686) (lf 1116994424628641944))) (node (node (lf 101715631349911) (lf 1504253957890457670) (lf 3416479) (lf 101715631349911)) (node (lf 127005875314855) (lf 123709622509721) (lf 3162467) (lf 127005875314855)) (node (lf 133602945179827) (lf 194620672491619) (lf 113260167282716) (lf 133602945179827)) (node (lf 102816283967642) (lf 1990771) (lf 138553498501216) (lf 102816283967642))) (node (node (lf 10671595675) (lf 63228026200147) (lf 3326251) (lf 10671595675)) (node (lf 32438747504683) (lf 120960977617098) (lf 3309933) (lf 32438747504683)) (node (lf 12685058197) (lf 127558852821190) (lf 138549069316126) (lf 12685058197)) (node (lf 4228341791) (lf 68727597867061) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1269911) (lf 126457663258823) (lf 1121530463204868280) (lf 1269911)) (node (lf 88521357615247) (lf 16443449557) (lf 3162439) (lf 88521357615247)) (node (lf 12684992683) (lf 123709890977997) (lf 3375485) (lf 12684992683)) (node (lf 66524279136297) (lf 1630362445917274154) (lf 1785946) (lf 66524279136297))) (node (node (lf 47832446984199) (lf 128657491853515) (lf 2072817) (lf 47832446984199)) (node (lf 12081004712) (lf 53332287348821) (lf 3440987) (lf 12081004712)) (node (lf 96218677297294) (lf 6376054863) (lf 1245208) (lf 96218677297294)) (node (lf 32439015923739) (lf 132507057873101) (lf 126458199326806) (lf 32439015923739))) (node (node (lf 119309428072601) (lf 13893157006) (lf 3547567) (lf 119309428072601)) (node (lf 126456052383911) (lf 123709622395033) (lf 3408231) (lf 126456052383911)) (node (lf 12550856883) (lf 15705358563) (lf 100066161770526) (lf 12550856883)) (node (lf 68723570860061) (lf 1666395641519816754) (lf 131957099724906) (lf 68723570860061))) (node (node (lf 14698127515) (lf 1522279352254496851) (lf 3522863) (lf 14698127515)) (node (lf 58827831894059) (lf 120410617757850) (lf 3482023) (lf 58827831894059)) (node (lf 31339772698647) (lf 1908841) (lf 117659958689846) (lf 31339772698647)) (node (lf 21743960140) (lf 139104664576213) (lf 21743960140) (lf 21743960140))))) (node (node (node (node (lf 2617434119) (lf 1630279) (lf 2039929) (lf 2617434119)) (node (lf 14698373275) (lf 133605361377491) (lf 3522871) (lf 14698373275)) (node (lf 102816082665643) (lf 53332555816989) (lf 3506547) (lf 102816082665643)) (node (lf 11437260579116744491030) (lf 132506789404873) (lf 131953610063926) (lf 11437260579116744491030))) (node (node (lf 1728691) (lf 1663051) (lf 1711436585662906428) (lf 1728691)) (node (lf 87421510402190) (lf 12617996333166656897094) (lf 3457359) (lf 87421510402190)) (node (lf 1433647) (lf 139103053766861) (lf 3539325) (lf 1433647)) (node (lf 136901614297269) (lf 129758144512202) (lf 1982578) (lf 136901614297269))) (node (node (lf 118208171548823) (lf 893005) (lf 138555110064352) (lf 118208171548823)) (node (lf 30239724199943) (lf 66526426865689) (lf 3318163) (lf 30239724199943)) (node (lf 32439284441139) (lf 15101305049) (lf 126454038577176) (lf 32439284441139)) (node (lf 103916399648939) (lf 132507057627309) (lf 128657491050586) (lf 103916399648939))) (node (node (lf 17044376608779) (lf 925775) (lf 3490079) (lf 17044376608779)) (node (lf 11879653543) (lf 50033349713947) (lf 3309929) (lf 11879653543)) (node (lf 7852236853) (lf 57731273482279) (lf 119857371365406) (lf 7852236853)) (node (lf 103916399599773) (lf 134156727763122) (lf 138554706460786) (lf 103916399599773)))) (node (node (node (lf 5033517067) (lf 1468229558850871302) (lf 1693419988130136120) (lf 5033517067)) (node (lf 34636696870935) (lf 5973385299) (lf 3522875) (lf 34636696870935)) (node (lf 102266259734699) (lf 68725987057749) (lf 3375481) (lf 102266259734699)) (node (lf 828762948696850582) (lf 1117020816129196200) (lf 113262180548666) (lf 828762948696850582))) (node (node (lf 1237015) (lf 12175328513094859710474) (lf 16980549821) (lf 1237015)) (node (lf 123705863938201) (lf 119311441748167) (lf 3408215) (lf 123705863938201)) (node (lf 1360121175480811558) (lf 6510338139) (lf 3441023) (lf 1360121175480811558)) (node (lf 136901614182553) (lf 1941613) (lf 123159127523406) (lf 136901614182553))) (node (node (lf 14429905047) (lf 15906611405) (lf 3293443) (lf 14429905047)) (node (lf 10847144907794660253702) (lf 119311441764505) (lf 3490145) (lf 10847144907794660253702)) (node (lf 1378133375436881971) (lf 123709823844512) (lf 86871887822876) (lf 1378133375436881971)) (node (lf 103366643826842) (lf 202317723697256) (lf 126458870415456) (lf 103366643826842))) (node (node (lf 32437673615371) (lf 925793) (lf 3326245) (lf 32437673615371)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 3441003) (lf 15637815465)) (node (lf 12685090997) (lf 1612345298024710182) (lf 131951999451166) (lf 12685090997)) (node (lf 1135011022027194524) (lf 66528306159701) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 13825851535) (lf 127008023060679) (lf 136905641107641) (lf 13825851535)) (node (lf 1288081174635470874) (lf 14564368595) (lf 3227973) (lf 1288081174635470874)) (node (lf 4094009387) (lf 105180088500219139439820828) (lf 3506553) (lf 4094009387)) (node (lf 100617260679318) (lf 59930564976683) (lf 138550948364346) (lf 100617260679318))) (node (node (lf 30238650327047) (lf 129207314800843) (lf 778303) (lf 30238650327047)) (node (lf 1417385) (lf 118761685827734) (lf 3539287) (lf 1417385)) (node (lf 96768768688294) (lf 6376087639) (lf 86871619387416) (lf 96768768688294)) (node (lf 1116994424494424216) (lf 68727060930637) (lf 136353267253326) (lf 1116994424494424216))) (node (node (lf 101715631349909) (lf 113813078204559) (lf 3449251) (lf 101715631349909)) (node (lf 127005875364007) (lf 136903762043081) (lf 3309923) (lf 127005875364007)) (node (lf 12550840499) (lf 194621209362531) (lf 119857237147676) (lf 12550840499)) (node (lf 1548349) (lf 64329148424243) (lf 131956831289446) (lf 1548349))) (node (node (lf 102815008792731) (lf 63228026216531) (lf 3359023) (lf 102815008792731)) (node (lf 58827026571307) (lf 990912328639266970) (lf 3285391) (lf 58827026571307)) (node (lf 16443220149) (lf 127558852821158) (lf 1425454) (lf 16443220149)) (node (lf 4228309039) (lf 13724918087124272185396) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1466519) (lf 126458200129735) (lf 2072701) (lf 1466519)) (node (lf 88521357582479) (lf 14564368533) (lf 3342663) (lf 88521357582479)) (node (lf 15906218155) (lf 139103322218715) (lf 3391869) (lf 15906218155)) (node (lf 66524279136281) (lf 1630361895557480490) (lf 1835104) (lf 66524279136281))) (node (node (lf 10671562903) (lf 1679437) (lf 2072801) (lf 10671562903)) (node (lf 1368103) (lf 66526963769431) (lf 3473755) (lf 1368103)) (node (lf 132503030849709) (lf 6376054815) (lf 113259898847256) (lf 132503030849709)) (node (lf 11584834534455804051498) (lf 132507057873069) (lf 128657222615126) (lf 11584834534455804051498))) (node (node (lf 828750302635278484) (lf 6510207053) (lf 3383707) (lf 828750302635278484)) (node (lf 126456052433063) (lf 9150593986187843240136) (lf 3424615) (lf 126456052433063)) (node (lf 133603213631667) (lf 16242229475) (lf 102265185058846) (lf 133603213631667)) (node (lf 68723570810909) (lf 1666395641519685682) (lf 136355146301546) (lf 68723570810909))) (node (node (lf 120409073885339) (lf 133605092925651) (lf 3277107) (lf 120409073885339)) (node (lf 58827026554891) (lf 1810525) (lf 3359091) (lf 58827026554891)) (node (lf 30239992635415) (lf 66528037642343) (lf 119858981978166) (lf 30239992635415)) (node (lf 1679561) (lf 139104664576181) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 4764917767) (lf 56630687948871) (lf 66528306077785) (lf 4764917767)) (node (lf 103914654638229) (lf 14698602707) (lf 3359035) (lf 103914654638229)) (node (lf 129204361732267) (lf 68725718605909) (lf 3539315) (lf 129204361732267)) (node (lf 101717107957927) (lf 132506789404841) (lf 136351656640566) (lf 101717107957927))) (node (node (lf 945853788618670228) (lf 58829979623499) (lf 1711436585126035516) (lf 945853788618670228)) (node (lf 88521357631641) (lf 12617996333166656897046) (lf 3490127) (lf 88521357631641)) (node (lf 1360121175480811558) (lf 121510733389981) (lf 3359103) (lf 1360121175480811558)) (node (lf 101717107875993) (lf 129758144512170) (lf 2031736) (lf 101717107875993))) (node (node (lf 118209782161559) (lf 7315628109) (lf 3162371) (lf 118209782161559)) (node (lf 56628540203047) (lf 66526963769369) (lf 3375457) (lf 56628540203047)) (node (lf 63225610018867) (lf 123709890961569) (lf 128653061865496) (lf 63225610018867)) (node (lf 102816351084699) (lf 1135037413930401964) (lf 131956025983066) (lf 102816351084699))) (node (node (lf 32437673631771) (lf 7584096333) (lf 3522847) (lf 32437673631771)) (node (lf 12416524455) (lf 12765570287955625001034) (lf 3342697) (lf 12416524455)) (node (lf 12416622771) (lf 1612345848116297798) (lf 123155906297886) (lf 12416622771)) (node (lf 139100906021037) (lf 133605831098546) (lf 138555109113976) (lf 139100906021037)))) (node (node (node (lf 113811198828687) (lf 1468229559387742214) (lf 1693419987324829752) (lf 113811198828687)) (node (lf 1288063580369010710) (lf 6241820755) (lf 3350935) (lf 1288063580369010710)) (node (lf 128654538801323) (lf 53332555767837) (lf 3408249) (lf 128654538801323)) (node (lf 101167352135846) (lf 1117024664621220008) (lf 123157785346106) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 120410416455883) (lf 16980484285) (lf 30238650343447)) (node (lf 123156108132508) (lf 118761685926086) (lf 3424599) (lf 123156108132508)) (node (lf 97318524510375) (lf 6510338135) (lf 3473791) (lf 97318524510375)) (node (lf 1116994424628740264) (lf 68727060930667) (lf 126457662455886) (lf 1116994424628740264))) (node (node (lf 118209782210711) (lf 1695823) (lf 3326211) (lf 118209782210711)) (node (lf 100617059377319) (lf 123709622509769) (lf 3514795) (lf 100617059377319)) (node (lf 102816619602099) (lf 1859683) (lf 100066027552796) (lf 102816619602099)) (node (lf 103366643761306) (lf 16175177905) (lf 128657893703776) (lf 103366643761306))) (node (node (lf 50029859659787) (lf 1728595) (lf 3326247) (lf 50029859659787)) (node (lf 15637881001) (lf 121510733439179) (lf 3457387) (lf 15637881001)) (node (lf 12416622741) (lf 128108608413863) (lf 133051511095326) (lf 12416622741)) (node (lf 4228341815) (lf 66528306159669) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1466517) (lf 127008023109831) (lf 16711884985) (lf 1466517)) (node (lf 1288081174635470870) (lf 16443416787) (lf 3293509) (lf 1288081174635470870)) (node (lf 7315365933) (lf 105181121517887267174711324) (lf 3539321) (lf 7315365933)) (node (lf 1515577) (lf 1630362445917470794) (lf 1687630) (lf 1515577))) (node (node (lf 47830836371463) (lf 119860593524939) (lf 25636356158) (lf 47830836371463)) (node (lf 1482921) (lf 118211594469526) (lf 3359067) (lf 1482921)) (node (lf 96768768688270) (lf 6376087631) (lf 100065759117336) (lf 96768768688270)) (node (lf 1531963) (lf 68727060930605) (lf 138552290541646) (lf 1531963))) (node (node (lf 119307817394325) (lf 13893189830) (lf 3482023) (lf 119307817394325)) (node (lf 100067236446375) (lf 119311441666201) (lf 3342691) (lf 100067236446375)) (node (lf 133603213615283) (lf 194621209395299) (lf 123155772080156) (lf 133603213615283)) (node (lf 68723570860085) (lf 63228563054643) (lf 136354877866086) (lf 68723570860085))) (node (node (lf 120407194837147) (lf 1522266157846528083) (lf 3408175) (lf 120407194837147)) (node (lf 58827831877675) (lf 120960977617050) (lf 3375473) (lf 58827831877675)) (node (lf 1499191) (lf 127558852591782) (lf 1490998) (lf 1499191)) (node (lf 4228309023) (lf 139104933028083) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 1728663) (lf 14564270279) (lf 68727329235005) (lf 1728663)) (node (lf 87971601793174) (lf 16443482325) (lf 3162443) (lf 87971601793174)) (node (lf 12685025453) (lf 123709890977949) (lf 3416479) (lf 12685025453)) (node (lf 66524279119897) (lf 130307900334251) (lf 1884262) (lf 66524279119897))) (node (node (lf 12282175639) (lf 630859) (lf 2040049) (lf 12282175639)) (node (lf 30239724216359) (lf 53332287348761) (lf 3490139) (lf 30239724216359)) (node (lf 132503030849705) (lf 6375989279) (lf 117657945423896) (lf 132503030849705)) (node (lf 11584834534455804051482) (lf 139104127639757) (lf 136353804124246) (lf 11584834534455804051482))) (node (node (lf 972878684850667668) (lf 7583948877) (lf 3359007) (lf 972878684850667668)) (node (lf 3825541159) (lf 9150593986187708924056) (lf 3457383) (lf 3825541159)) (node (lf 16308953267) (lf 16242262243) (lf 1294366) (lf 16308953267)) (node (lf 68723570745373) (lf 1666395090623021106) (lf 138554169589866) (lf 68723570745373))) (node (node (lf 12550660251) (lf 14430150867) (lf 3326259) (lf 12550660251)) (node (lf 58827831861259) (lf 53332555817045) (lf 3391859) (lf 58827831861259)) (node (lf 11437260579666835947558) (lf 62129454243881) (lf 123157516910646) (lf 11437260579666835947558)) (node (lf 1745097) (lf 134706483601589) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 2885902347) (lf 47834057990151) (lf 1693419988130267224) (lf 2885902347)) (node (lf 121508719763613) (lf 16309215443) (lf 3391803) (lf 121508719763613)) (node (lf 129205167038635) (lf 68725718605901) (lf 3309941) (lf 129205167038635)) (node (lf 101717107957911) (lf 136904835915945) (lf 138550679928886) (lf 101717107957911))) (node (node (lf 117108525703317) (lf 58829979639883) (lf 16980549869) (lf 117108525703317)) (node (lf 123705863954589) (lf 12617996333166656798742) (lf 3162451) (lf 123705863954589)) (node (lf 166030416928810) (lf 139103053766813) (lf 3383707) (lf 166030416928810)) (node (lf 136901614297257) (lf 129758144315562) (lf 2064508) (lf 136901614297257))) (node (node (lf 12282224791) (lf 14832738507) (lf 3187075) (lf 12282224791)) (node (lf 56628003266567) (lf 123709622509781) (lf 3408225) (lf 56628003266567)) (node (lf 63225878454323) (lf 15101304993) (lf 136349643374616) (lf 63225878454323)) (node (lf 846779546229620890) (lf 1135039063399170220) (lf 136354072559706) (lf 846779546229620890))) (node (node (lf 50029859676187) (lf 794701) (lf 3178789) (lf 50029859676187)) (node (lf 15637749927) (lf 12765570287955625000986) (lf 3359083) (lf 15637749927)) (node (lf 12685058227) (lf 1612345848116297766) (lf 126454441230366) (lf 12685058227)) (node (lf 139100906021021) (lf 2007157) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11678236815) (lf 118211393167559) (lf 16712114393) (lf 11678236815)) (node (lf 1288081172555055126) (lf 7852466261) (lf 3547567) (lf 1288081172555055126)) (node (lf 128655344107691) (lf 68725987057741) (lf 3424633) (lf 128655344107691)) (node (lf 101167352135830) (lf 1925227) (lf 131953878499386) (lf 101167352135830))) (node (node (lf 47830836387863) (lf 129206509478091) (lf 16980353213) (lf 47830836387863)) (node (lf 123156108116120) (lf 118761685926038) (lf 3473751) (lf 123156108116120)) (node (lf 97318524477583) (lf 6510338127) (lf 3506559) (lf 97318524477583)) (node (lf 1116994424628740248) (lf 68726792478797) (lf 128656685744206) (lf 1116994424628740248))) (node (node (lf 1253401) (lf 5302214727) (lf 3350935) (lf 1253401)) (node (lf 127005338443943) (lf 136904298930391) (lf 3539297) (lf 127005338443943)) (node (lf 12282405043) (lf 63229100089443) (lf 1277980) (lf 12282405043)) (node (lf 846779546229620890) (lf 132506990739632) (lf 136354475212896) (lf 846779546229620890))) (node (node (lf 50031738740763) (lf 63227757764691) (lf 3162411) (lf 50031738740763)) (node (lf 1400875) (lf 120410684874907) (lf 3506539) (lf 1400875)) (node (lf 16443187381) (lf 127008828350631) (lf 136350046027806) (lf 16443187381)) (node (lf 4228341807) (lf 68727329415221) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1728661) (lf 117661570236615) (lf 136904835801273) (lf 1728661)) (node (lf 10551960982613777399830) (lf 14832836821) (lf 3342661) (lf 10551960982613777399830)) (node (lf 11879686315) (lf 123709890978005) (lf 3187075) (lf 11879686315)) (node (lf 66524279136309) (lf 1630362445917470762) (lf 1753174) (lf 66524279136309))) (node (node (lf 47832447049751) (lf 128656686547147) (lf 2072825) (lf 47832447049751)) (node (lf 1482925) (lf 1777753) (lf 3391835) (lf 1482925)) (node (lf 96768768655502) (lf 6376087583) (lf 102264782405656) (lf 96768768655502)) (node (lf 33539064487963) (lf 13429734148749316948012) (lf 123159664394326) (lf 33539064487963))) (node (node (lf 119309428007061) (lf 13893189774) (lf 3514795) (lf 119309428007061)) (node (lf 126455515512999) (lf 136903762043033) (lf 3359079) (lf 126455515512999)) (node (lf 16308936883) (lf 133606435250403) (lf 138548935098396) (lf 16308936883)) (node (lf 68723570860077) (lf 1666395641519816786) (lf 138553901154406) (lf 68723570860077))) (node (node (lf 12550643867) (lf 1522279351986061395) (lf 3457327) (lf 12550643867)) (node (lf 32438747488267) (lf 120960977551514) (lf 3441009) (lf 32438747488267)) (node (lf 31339772796951) (lf 127008761233574) (lf 113261912113206) (lf 31339772796951)) (node (lf 4228243487) (lf 136905641320629) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1466523) (lf 15638012103) (lf 1711436585663037532) (lf 1466523)) (node (lf 87971601793166) (lf 16443416725) (lf 3342667) (lf 87971601793166)) (node (lf 15906250925) (lf 139103053766869) (lf 3441021) (lf 15906250925)) (node (lf 66524279021593) (lf 130307900137643) (lf 1917034) (lf 66524279021593))) (node (node (lf 14429659287) (lf 6241755211) (lf 2040033) (lf 14429659287)) (node (lf 56628003282983) (lf 66526426882073) (lf 3539291) (lf 56628003282983)) (node (lf 131953275011240) (lf 1843297) (lf 119856968712216) (lf 131953275011240)) (node (lf 11584834534455803985946) (lf 139104127639725) (lf 138552827412566) (lf 11584834534455803985946))) (node (node (lf 972878685320454292) (lf 7584096335) (lf 3408159) (lf 972878685320454292)) (node (lf 7046766631) (lf 1794139) (lf 3506535) (lf 7046766631)) (node (lf 16308986035) (lf 1892455) (lf 113260301500446) (lf 16308986035)) (node (lf 103916399665309) (lf 134156727894226) (lf 136355548954736) (lf 103916399665309))) (node (node (lf 14698143899) (lf 133605361361107) (lf 3359031) (lf 14698143899)) (node (lf 10994520702001000833034) (lf 53332555817037) (lf 3424627) (lf 10994520702001000833034)) (node (lf 11437260579666835947542) (lf 66527500754985) (lf 126456051843126) (lf 11437260579666835947542)) (node (lf 1745101) (lf 1135041812513849524) (lf 1745101) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135a2f3c2830559 0x149c22e44d78a4e 0x17a601f82ae88bb 0x95a2f5c2c50a85) (w 0x17ac2e545ed801e 0x144428745eb8baa 0x143c28884f68bdf 0x17c61ab837089ef)) (q (w 0x8022f9c2870569 0x144426442d585aa 0x101a2fbc50f0beb 0x117426245f986f6) (w 0x17f629784348bf7 0x2542ffc46308ae 0x116c29284348c03 0x142a302c50b0c07))) (q (q (w 0x149c29246078a4e 0x142a292c435098a 0x17e41b2860989ae 0x149c242460b86f6) (w 0x137622a84dc890b 0x18142fc460d86d6 0x11fe303847e8bf3 0x952303c23305e1)) (q (w 0x39c1c6460f842a 0xf941b781928c23 0x115c289461382ba 0x119622c84648a27) (w 0x49230ac1090271 0x1f40e54617818a 0x163a30dc15f0c33 0x102a30ec58d04d6)))) (q (q (q (w 0x9ac2d046058c0a 0x166c310c4390c3f 0x4aa312c43b0c47 0x7bc2b9462783de) (w 0x18ae0fa855c8c53 0x114021862d8aea 0xb142cb8539055e 0x8e2317c2b70576)) (q (w 0x1fc17a46318512 0x18d603780928c67 0x3441ba80ed0319 0x18e602680a28c6f) (w 0xdb610f836d0715 0x108231dc16f0801 0xf2a1f8c3f103aa 0xeb41bd840d09ee))) (q (q (w 0x7d4016809489ef 0x2ae055859a8c7b 0x16642cd831b0b4d 0x130428484928c7f) (w 0xdca189c31303f2 0x79c2c4464181a6 0x147426346438b4e 0x79c0e546458a36)) (q (w 0x1926006809e8c8f 0x132a325c45b0a31 0x13e4251464d899a 0x129626684a48c9f) (w 0x12d2240c4530901 0x194626284b58a4e 0x121a329c4570911 0x195e22f86558a3a))))) (q (q (q (q (w 0x1462329c6530979 0x113c24b4659896a 0x10d232dc46b03f2 0xb2c16a452b8a56) (w 0x115622a847685ab 0x165a32ec03b0139 0x165a32fc59b065a 0x102a330c55d0676)) (q (w 0x144425645138a26 0xa9c332c4610cc7 0x12a629384a88ccf 0x120423046698a16) (w 0x19ae0f8855c88c3 0x10d423b84f90a59 0x116423c44778252 0x12c2336c12908f3))) (q (q (w 0x34c0c945138a26 0xc8e19182008cdf 0x15f42bc82bb0b09 0x19ce25484c48ce3) (w 0x118a33ac51d0a35 0x12440fc445788ae 0x2c4227846a8cef 0x73400f81c8889f)) (q (w 0x197233cc10308d7 0x19f62c4867b80fa 0x166233fc285055d 0x7cc2b94681850a) (w 0x16542ba800d0d07 0x1a1e08483a68d0b 0x63a344c00d0145 0x12404e468b803e)))) (q (q (q (w 0x1a3e1ab83a48d1b 0x12da348c07f0139 0x12ae25586938a3a 0xd5c1f2469585ce) (w 0x1a66230808c8d2f 0x23234dc21504b1 0xe141ba408d88ca 0x199c04a469d819e)) (q (w 0x1a7e06983748ccf 0x1682350c0d30271 0x10fc22085a506f6 0x166413985a28d47) (w 0x15740fb85728d4b 0x1aa61bd83688d4f 0x165c03f83330b31 0x15b41a785688d57))) (q (q (w 0xf0e1e183ce8d5b 0x63a297c4cd0a5d 0x1ac601e86af82b2 0x15542e883090b81) (w 0x46409083a68aab 0x139e29384e68ba3 0x6be0d880b5035d 0x13ea0d8c51109fd)) (q (w 0x29404e44ff8a4e 0x6b2359c0430a4f 0x146235ac0b3016e 0x13ea35bc39509ce) (w 0x142c20644fb8c96 0x108c229851e8c97 0x5ac0e544538a1e 0x19d4286450f82ca)))))) (q (q (q (q (q (w 0x147e28b84448a1b 0x1ae6058800108ce 0x102a35dc0f301f6 0xfa42b746bd858a) (w 0x1b0628e84fc8d7f 0x13f627e851d09b1 0x235fc6bf0ae1 0xf6a222c447088a)) (q (w 0x45c087444787d2 0x1b1628e84748d87 0xbd2363c087015d 0x116424546c98102) (w 0x122e0cd86bc88b3 0x146235ec0c506d5 0x9ac2d84485890a 0x1b361bd840c8d97))) (q (q (w 0xc8a367c1cb0215 0xc8e178831f863e 0xbe2368c07f05f1 0x272369c083050a) (w 0x83c12a46d5803a 0x1b6604182f48daf 0x4d2276c4f909d9 0x4d236dc119023a)) (q (w 0x147427446dd81c6 0x1b861a7839a8dbf 0x13a2371c4590375 0x10cc1cd81270d8a) (w 0x1b96057809c8d8b 0x1244253c517094d 0x127628b849c8dcf 0x15ca374c23305f1)))) (q (q (q (w 0x1bb633086eb801a 0xbda377c3ad0849 0x1bce17886f18042 0xd6c0f586cf0751) (w 0xa2405980b50046 0x3435580d705f2 0xc6c100821104ae 0x1bcc18e83170632)) (q (w 0x165411986610cbe 0x165c19985990672 0xce42ca823304aa 0x1b3e2cb83330b32) (w 0xbdc17c83470da9 0x198432f86f580fe 0x1bde2cb83330b32 0x1a8c1a683710b39))) (q (q (w 0x13a41e5839506f2 0x11d422d845109ea 0x1bb4129812908e6 0x165c19c85950866) (w 0x11042d083ad0446 0x114632f843b0b4e 0x28c1a3801d0c65 0x2ec228807f013e)) (q (w 0x1b3c2cf86610cbe 0x165c19985990dee 0x11ce0cd85a488b7 0xa223ac2590b29) (w 0x13a6012816d0536 0xabc10782c70401 0x8b414286cf856a 0x1be62ae83370b32))))) (q (q (q (q (w 0xabc10cc21d0431 0x34c37ec2b50df7 0x1fc0518013050a 0xcd42ae8599009a) (w 0x1bfe22d8595067a 0x28c14282530569 0x16542ae804b00fe 0xcac19783310b32)) (q (w 0x1c0e10782b28e03 0x8415a4705859a 0x1c1e050809d04a6 0xacc01082530c71) (w 0x1be43838349055e 0x1c042cd86ff0096 0x98c2d046f988b6 0x2741a386f28dff))) (q (q (w 0xa0c17c470180fe 0x166c02687008e13 0x166419e855d065e 0x1c0622d86f9066a) (w 0x136a385c345055d 0x1a0417c44db8a22 0x116c37c82df00fe 0x1c361a4809c8a23)) (q (w 0x116c026870f855e 0x14442cc832b0b36 0x35c072818e8a23 0x1654006801f0e23) (w 0x8542888257009a 0x1c042ca86f9056a 0x84288c45b009a 0x39430780d68e27)))) (q (q (q (w 0x28c0068023031e 0x116c02685110e26 0x144638085950df2 0xbc2389c3190401) (w 0xc641784715862e 0x12c38cc6cf0e2f 0xcdc2cd8599050a 0x1654288855d0662)) (q (w 0x144622d86f90e02 0x80237cc1d90a9d 0x1b442ae4701852e 0xcac198871b8b32) (w 0x3412b471d8b36 0x1c5438b82008e3f 0x157410783370b32 0x144406d871f04aa))) (q (q (w 0x1c5622d860f0e3a 0x165419e83350e35 0x1c142ca47158e2a 0x1b5e36b85948e37) (w 0x166438f83370ab9 0x1654307828501b6 0x1c7638a851108b6 0x1bcc03f83470d19)) (q (w 0xcd42cc833d0aba 0x169a38ec45b0e3a 0x1c8e1f487218876 0x166c340c32b0d01) (w 0x1c5622d87150e3a 0xcac38ec6cf0b35 0x1fc0878599045e 0x124051802100fa))))))) (q (q (q (q (q (q (w 0x1c9638a845b026a 0xbd4393c019055d 0x80416383170e53 0x166c2cc8285045a) (w 0x1c942ae8331066e 0x36c06c80b301c6 0x144422d8215041e 0x1c2c17a47258e2a)) (q (w 0x1cae03f80a28e17 0x15742cc872d8092 0x1c942ca833d066a 0x874157472588b6) (w 0xa1412986fa8e5f 0x80412386328df7 0x1bec10982af058e 0x166c2cc8049050a))) (q (q (w 0xcf419783350aba 0x116c39282530b2a 0x8b410046fb8e2a 0xcf42cd8595058e) (w 0xab4024855d0662 0x1c5422d8285056a 0xd741b847258df6 0xa1c13e8201045e)) (q (w 0x12406a82b501ce 0xcdc2ca855d001a 0x14443928599066a 0x1cc622d87150df6) (w 0x166c2ae80490e09 0xb7c1958337046a 0x1cce0fd871508b6 0xb342ae83310b35)))) (q (q (q (w 0x1cd615a82ad0092 0x1cc43998599050a 0x116a398c6fb08b6 0x1572399c6fb0e6a) (w 0x166411a8337001a 0x116c0fd8733050a 0x144439880db0e2a 0x1c9639285988e2b)) (q (w 0xcd43924733866e 0x1ccc2ae800d0b2a 0x144439880db0e2a 0x166419a847481b7) (w 0x1bec22d80490e56 0x6417a445b81b6 0x157419e84748a23 0x36e06d86fb08b6))) (q (q (w 0x80222dc2b50b2d 0x15d2163c2c7059a 0x11d60ca819b0322 0x2841a48021055d) (w 0xcdc2cb859b0aba 0x1bee2cc83330656 0x157433083310e39 0x1bec177822d00fe)) (q (w 0xd2417782ae8df7 0x166c2cc85970142 0xcbc19a83390aba 0xbbe37d8595067a) (w 0x157237dc3770b39 0xbbc19e87158146 0x166c19887148e3b 0x8b417782850d9e))))) (q (q (q (q (w 0x198238ec71d0b2a 0x1c76177871d0146 0x1c742cc83370e29 0x13dc37d42ef85de) (w 0x18c415f847506ba 0xd1c05486330a72 0x8cc116809d0b3e 0x1984199859900fe)) (q (w 0xbbc12980db0b2e 0x11042d0843f0b4a 0x157227bc43b0b4e 0x8b42cc83370e0e) (w 0x13dc1598349058e 0xad227bc2ef04a6 0x13dc32f859b0d02 0x6ca177c2ef04a6))) (q (q (w 0xa1438744f78166 0x166c19e855d00fe 0x165c19a8599065e 0xbbe17785950672) (w 0x1574330833d0e35 0x19840108718865f 0x18c62cc82ef00fe 0x165437dc4410dfd)) (q (w 0x1c4a318c6310e0f 0x10fc2d2470f862e 0x27238cc3e90e2b 0xc64100832f068e) (w 0xbdc3188599062e 0xcbe17785990c62 0x18c6062866d0a29 0x64c1f485750812)))) (q (q (q (w 0xa1c01184750b46 0xd2405482af0a72 0x169435180db0866 0x19b621d85a7087e) (w 0x11d42ba86310819 0xb4400f85390326 0x19b41a5809d056e 0x10cc21f86a30b4a)) (q (w 0x157438f857301b6 0x1654307859d066e 0xcbc1998597066a 0x8404e447585de) (w 0x11d41a18347055e 0xccc2cb83370aba 0x72c2c4432f865e 0x11d615f840a8687))) (q (q (w 0x157403f868105f1 0xcac2cc82ef0662 0xbbe197865f0b36 0xcc4197c0490ab9) (w 0x1b5a318c2ef0b36 0x93410782ad05da 0xc6416383170402 0xd3c2cf46318c62)) (q (w 0xd1c04f466d8b3a 0x165419e832e8d03 0xbba318c2ef0c62 0xbbc00e86310a22) (w 0xbbc19b832e8a23 0x1982197c5110b32 0x1092288c32f0d56 0x13b41cc46318d6e)))))) (q (q (q (q (q (w 0x1b140ed86ba8733 0x16741bb834d0c62 0x2f406180c5075a 0x11442d082530dda) (w 0xc742a784410d02 0x144417a82fb0c7e 0x88c196865f01b6 0x11c2ba82330b3e)) (q (w 0xccc2cc83390b2a 0xcbc33082ef0b2e 0x1bda06dc2ef003a 0xdca06dc0db065e) (w 0x39406b42ef81aa 0xce63888192865f 0x7e4000851f0921 0x12460b9840088a3))) (q (q (w 0x56c0c944318862 0x147e0ad81d08a23 0x85a318c65b0161 0xa0c157465b843a) (w 0xbd414e83de8cbf 0x2a433d466184fe 0x1aae11982548cf7 0xbd235bc72f0569)) (q (w 0xf9235dc2f9048e 0xdbc1ad46c582b6 0x1bb628e845e8daf 0xd0237bc3e90c09) (w 0x1a4c29445258a4a 0x1c7621a82e50e37 0xaba392c32b0602 0x118404a472f859e)))) (q (q (q (w 0x2040e5446182fe 0xe6c0dc83dc8e63 0xe561d683948373 0x1cce03781f10121) (w 0xba225bc6ed096d 0xad2376c22700ce 0x1b7409c4735842a 0x1cde21d81ea8dbb)) (q (w 0x1ce617386510681 0x12f41eb84cd0a05 0x1cf61de83a28e77 0x56c1f0473f845e) (w 0x12b42fa83408e83 0xa943328094895b 0x133423180968beb 0x118e24b81f8812f))) (q (q (w 0x125e21a852f0961 0xd02297c5ff0e65 0x17fe28d851d098e 0x10d23a1c301083e) (w 0xc4429247458a52 0x1d2618085248e8f 0x10d428d851d0a51 0x1082294c41f0a37)) (q (w 0x12c157474b8a32 0x1d3e00d82ae8e9b 0x9523a8c52d0869 0x133425847538436) (w 0x70422c85308963 0x128c1284755886a 0x13e629684a389f2 0x14c4241c48f0905))))) (q (q (q (q (w 0x66c247c43502fe 0x1484212452d8062 0x6f2265c4cb099a 0x13e421a452183b2) (w 0x1d5e01b809089f3 0x6423acc37b06c9 0x3441b9475b81d2 0x1d0e19587428ebb)) (q (w 0xdda249c49303f1 0x1d12308c3710c22 0x6fc243c4870a3a 0x1d7e0b981ca8a3b) (w 0xac23b0c1a90321 0x8c438b47638406 0x125624a81f88e2f 0xf7c1f281690801))) (q (q (w 0x7e637381f882d3 0x5fa25ec4cd0979 0x11c04e44cd806e 0x1d4e1d087528dcf) (w 0x6f23b2c2350745 0x8cc3684487890e 0x10d438d82e68ecf 0xbbe1c682ee8e37)) (q (w 0x85415647698166 0x10c614e84308ed7 0x1cca198c3310c79 0x7d43ab463d866e) (w 0x1d5e33e862c8e67 0x1d22230c1f508c1 0xcac39c47498656 0x112e22580008e73)))) (q (q (q (w 0x2226c44d0001 0x119c05840018892 0x2c623480b08893 0x134221ac5310869) (w 0x145c24c44678a2e 0x11be28b846e88d3 0x2249c5090925 0x130c225400189e6)) (q (w 0x125626184948897 0x11c2236c48d08d9 0x123423e4471891a 0x1136246844c88fb) (w 0x1cca1b6c0e706d9 0x840e5448d8676 0x128634984a08933 0x18c2261c0690a41))) (q (q (w 0x7419c44d186fe 0x72c08c810c89e7 0x145e010850983a2 0xf92290c0670919) (w 0x118214ac3e1052a 0x128c25d4461806e 0x14c632c82e88947 0x7641848069084a)) (q (w 0x1db610384508e67 0x17f23b7c34d07c9 0x9b41f14097812e 0x574023818e8ee3) (w 0x18413682f48ee7 0x85402485f28eeb 0x128625082e48eef 0xb9a26cc67509b1)))))))) (q (q (q (q (q (q (q (w 0x12ac15246598cb2 0xafc01784ab85ce 0x1964211477984e6 0x107a32cc1d900d2) (w 0x19d417283d70722 0x130c1e982e68723 0x1994047477b8846 0x1df608d83c6811f)) (q (w 0xc4152477f8752 0x114e229840a8f03 0x17d615f802f0be9 0x4541db849509e1) (w 0xede1848658822b 0x1dea278c26d055d 0xb9a32cc30900d2 0x13ca3bdc0670612))) (q (q (w 0x1cec17244f38046 0x1e0e10182b48e77 0x1c7213bc1f904ed 0x3841c0471d844e) (w 0x1e1602182ae81c3 0xab23c3c3ad083d 0x1e2615982ad803a 0x1e2e109838306e1)) (q (w 0xd5c0b4478d86ae 0x1e461ab83a28f1f 0xfe61fc827b07bd 0xf823c9c0450565) (w 0x9e4151479587f6 0x101c070840a84f3 0x124c260831481c3 0x124e2698350862b)))) (q (q (q (w 0x13061dc82310745 0x1e1a3cbc5ff0845 0x5402e478787d2 0xddc10f83728f33) (w 0x1e6e01b8094843f 0xa8a3cec3110681 0x8c28b479f840a 0x1e2610987888a2f)) (q (w 0xf6a3d0c02b09e1 0xbda3d1c14104da 0x56c0c647a58446 0x1ea60f280b88f4f) (w 0x1eae19283210401 0xe8c1d4824b0ef9 0x1df61dc83a28497 0xb4e16982c90401))) (q (q (w 0x1cf23d6c07905e9 0x11bc07f473d8462 0x6c41eb40ff8892 0x5640c9446f8a56) (w 0xd0432882e88f5f 0x125c139879e8ca3 0x1e7e14483e4892f 0xf823d8c15b0395)) (q (w 0x9523d9c3df0046 0x76432c47b5845e 0x92e12586f28cb3 0x181a3dbc21506e1) (w 0x8b430747b98526 0x1ef611686f28f77 0x8aa3dfc11b0215 0x1e0224ec677093a))))) (q (q (q (q (w 0x8cc1254781857a 0xa8c002820a8497 0x74159420b854a 0x1ee23b5c76b042a) (w 0x84412a47b9852e 0x1f0e119860e8f83 0x181a3bec22f0ef9 0x108a378c2330de2)) (q (w 0xfa421146458c8a 0x17de2fb83408f8b 0x3061bf80c106cd 0xfce24a850707e5) (w 0xdd2123c2470e01 0xa3c1f9450786f2 0xa1c3a643f382c6 0x10941f9841e8e9b))) (q (q (w 0xa2404182f887e7 0x1f2614382ae8f8f 0xb6e0fd81ff05b5 0x52a3e5c15f03a1) (w 0xbec378447b88f6 0x1f3e14487ac8f9b 0x1f461b882210c21 0xa8a3e9c2730549)) (q (w 0x57c0e547d584e6 0x118a3ecc0770faf 0x1e5a0a5c14b08fa 0xfa4229447d8622) (w 0x1f6e03482e688a7 0x109c20080b7078d 0x10f41358582884f 0x1f7e08481d08fbb)))) (q (q (q (w 0x15fa3f0c3570751 0x1ac22646cd8d9a 0x112e036844a8fc7 0x1f960e6816703a1) (w 0xf7a3f3c3030e71 0x732149c2990526 0xd5c14947e98212 0x1fb6056805a8fd7)) (q (w 0x1fbe03f803b0145 0x1b7636e80d90271 0x1a563ea82730d29 0x1c4a36bc3d10dad) (w 0x1b0c09c4713852e 0xfa432246c3826e 0x199e01786668c8b 0x27a3f8c0cf06e5))) (q (q (w 0x9623f9c073014e 0x92411a47f5801a 0x1fe61d487f7874a 0x1826206860906d1) (w 0x1dfa3fdc0e701b1 0x1e7a3bfc79106ae 0xfdc1f047fd82be 0x33c09947ff82aa)) (q (w 0x19c19b80929003 0x201621c856a9007 0xf5a403c31f05e9 0xa5227ec36b09fa) (w 0xbd2149c2930e9e 0x11e40954809852e 0x202640482009017 0x72a406c16703d5)))))) (q (q (q (q (q (w 0x2046051880f8036 0x1082409c059015d 0x12434848158762 0x205e14286fc8d23) (w 0x202240cc28307c9 0xad415786bb043a 0x202635d88089037 0x28a40ec0d30321)) (q (w 0x39c06a481f808e 0xe8a1b8c37106ee 0xdda3dfc3a90f7e 0x13b41cd4821842a) (w 0x209610982009047 0xf72413c21506e1 0x2fc35c482984da 0x136421140bf818e))) (q (q (w 0xf8c1a683e706d6 0xeac1d344d987ca 0x1b041ed482b8446 0x20be0a4817c905b) (w 0x2022418c121078d 0x202615a82af0426 0x2022109c2130565 0xa5c1574833850a)) (q (w 0x74051429784fa 0x6c0c6483580fe 0x108241cc191106f 0x8c0c7450d8a1a) (w 0x72a41ec01d1077 0x3142e5483f82b2 0x210e00e83e29083 0x7b40a181d50375)))) (q (q (q (w 0x7561d684208287 0xea2422c07d0145 0x1652124c3a50492 0x15d2423c59b04be) (w 0x21042be46838d06 0x212601b82a49083 0x212e2c1825f0af9 0x15da426c0730139)) (q (w 0xeec1d2484b9096 0x157c12f8564909f 0x211c2d048518ad6 0x1684135859a908f) (w 0x15ac12f855e90a7 0xe9441881cc90ab 0x1b8c21a48318492 0x215e04081d08dc7))) (q (q (w 0x163a42cc07f0cb9 0x19e405c458f84c6 0x1436286840890b7 0x165242ec1030171) (w 0x69442d485f84c6 0x19ac2c486a70342 0x794235485b8c5a 0x19ac2c4885d10c3)) (q (w 0x6840d280b90d4e 0x80c22d48638c5a 0x135c3bd836b04e6 0x143222dc433096a) (w 0xd02286c3ad06f6 0x166c18484c50c5e 0x84220859908b6 0xd3c28685a10106))))) (q (q (q (q (w 0x16742d2843307d2 0xf8414a863a88b7 0x116c3bdc5a30c5f 0x169c0ca838f06b2) (w 0x14c4211445b83a2 0x16641f1830907ce 0x88c1ad80830042 0x116c2cf8687074a)) (q (w 0x6240c281d100c2 0x169c21980bb01a6 0x78c090854f0266 0x218c42d81d3023a) (w 0x15742c4885d0172 0x18b40d081a9034a 0x15ca22dc66b0d4e 0x16240f785318266))) (q (q (w 0x1f12343c0410a22 0x50418883d909f6 0x153c22081930b36 0x15cc0f7858903c6) (w 0xd3c28685a10266 0x167434385a307d2 0x46402085a503a6 0x74227dc0b9023a)) (q (w 0x1a1e08c850d80fa 0x7a405280710139 0x7a605c841b0d0e 0x2a4343c2610b35) (w 0x13ec0c281e890b7 0x116c0ca81a50082 0x29433e41e982d6 0x15d435a81ed03d6)))) (q (q (q (w 0x5ac20d845b03d2 0x13ee06c813283d3 0x1a0c05c8119023a 0x5ac0f481a90356) (w 0x4ec37f86848357 0x2e442e81330272 0x15d40f685890d06 0x1ad633d868683d3)) (q (w 0x1a0c22d81370d0a 0x3a42ba81ed0b12 0x219601d884490c7 0x1862433c2270b31) (w 0x162443181e902ca 0x6ac22d857503da 0x1866220859a83d3 0x16843c285970576))) (q (q (w 0x1024205837b056e 0xd3c1ec84ff0a16 0x57401185a307d2 0x167422d81950282) (w 0x64c0f481a90b4a 0x7a60f4845b0082 0x9cc27fc3e9076d 0x9842ca48638b46)) (q (w 0x272435c59b10d3 0x614317485b90b6 0xfa42d184030836 0x6b40b2862e90db) (w 0x106c1f485a310da 0x7a4072838f06b2 0x39406c486d8806 0x9cc27e486f83d2))))))) (q (q (q (q (q (q (w 0xe542d044fd840a 0x14042cd84ed0882 0x10cc39d83d70602 0xad410c87848e77) (w 0x13f42cb873b04da 0x93405d859d069e 0x104201877b044e 0x7a4437818508b6)) (q (w 0x106c1c7835910da 0x13f62fb840a8433 0x1e1418485970576 0x2a402c854f0b36) (w 0x116c0ca8433014a 0x17de00680d680b3 0x76c318473b8142 0x1024211837f04ce))) (q (q (w 0x12d416085ef0a32 0x18417387390972 0x9b418485f70146 0x2a402c854f0b36) (w 0x8642ca873b014a 0x116c02081950866 0x3940d080b90222 0x167443681e910de)) (q (w 0x44615d859680b3 0x940ec828508fa 0x14c2c4854f0b36 0x21640e380a50152) (w 0x1fbc06b813100fe 0x1040c280590b32 0x116c219886d10de 0x14e0f480e50356)))) (q (q (q (w 0x169402cc1a901b1 0x14e0f480e500a6 0x35e0b2816b0685 0x6ae2ba81ad03da) (w 0x16240e881190395 0x34c05c857303de 0x3940d581a1030a 0x5940c281ac8357)) (q (w 0x7b43ab41db81ca 0x7bc2c441e98aea 0x866069857300fa 0x7b41a1c07d0b11) (w 0xbe210cc2190aea 0x984342437f8046 0x1442cd80a30973 0x14c10c81e90152))) (q (q (w 0x6a40d541e988b6 0x14c22d821903d2 0x7bc0ac858880a7 0x1a1400685730326) (w 0x18a42c441ab8b2a 0x28c03e86c303d3 0x166c130838f0356 0x14c22d80a900a2)) (q (w 0x1cee10f821680a3 0x14c0d586b50b11 0x7c37341ab88b6 0x6ac0f685750326) (w 0xec22d805300a2 0xec050405388b6 0x14622d805100a6 0x41c3d781850a19))))) (q (q (q (q (w 0x6840d285890172 0x116c2b9868303de 0x2162029c0510b3e 0x166c2cc81858152) (w 0x116a0d5c3110612 0x116c006859510b6 0xd5c1bb41ef80a6 0x167410285968a1b)) (q (w 0x1d5e1ab83728d6b 0x7be22d81ef0145 0x2e40f681a10ae9 0x414074877b8b12) (w 0x216609c81370212 0x153c2cc81ab05d1 0x137c038807f097a 0xdec1a6822306ce))) (q (q (w 0x47c2d083a5074e 0x10cc0d080b90276 0x2ec03080510b3e 0x7bc10c859d01ca) (w 0x6ae029812d08b6 0x7b40b581c90b11 0x4b40d58575035a 0x76c2d280e500a6)) (q (w 0x424082877a825b 0x86402c812c8357 0x6ac09a845b03de 0x1442cf885901ca) (w 0x1364431405180a6 0xd7c37e8597040a 0x76418485950866 0x7b42ba81930176)))) (q (q (q (w 0x16410c859c80b3 0x15d40d485a50326 0x19f42a7859903da 0x7c038802100fe) (w 0x7bc028800d0132 0x116c01d845b00a6 0x14e0b581c880a3 0x16642f84390b41)) (q (w 0x26607480e50265 0x14602886250b4d 0x217a096c20306ed 0x183425d41ab801a) (w 0x4e408286c283b7 0x744083851683df 0x136613085b488b7 0x4141dfc3bf0749))) (q (q (w 0x40c36d81cc89bf 0x14e0b280528cfb 0x155a365c2610d95 0x16322abc3010606) (w 0x2a4050477b80fa 0x162c220858e90b3 0x1c41a488128b1f 0x13401082af0142)) (q (w 0x1bf406980129027 0x216c39a85f690b7 0x64c40985f781ca 0x204e0268021003e) (w 0x1712390c3090e41 0x14fa2e2c5a904be 0x1632431c5c7058a 0x342c582610b1e)))))) (q (q (q (q (q (w 0x21aa2c5c8130c72 0x16364098639001a 0x169a2c7c04d0e19 0x1c54219843b09fe) (w 0x9b414285a30b32 0x153c2c782af0e9a 0x2742c5858d014e 0x13fe0f4804d1026)) (q (w 0x16242c5c1ed0ae9 0x163e038868c8b1b 0x1bf231cc4ff0b19 0x1f43464715850e) (w 0x13a627482ae8d1b 0x8de17c86bb046d 0x5641578415035d 0x18e4024805109d2))) (q (q (w 0xb9410184a289d3 0x72c39b80ae8947 0x8c08180510a1e 0x18e403e863909d2) (w 0x204e02480a289d3 0x1ebc25cc4b90b35 0x1cc409809b0262 0x1a3431c84e9014e)) (q (w 0x216c3d7486d8c72 0x6bc16784b890b7 0x28c00682af10b6 0x144024863900fa) (w 0x12e601181d0835f 0x18e4436807d035e 0x9f613e8200835f 0x1f43d785f70145)))) (q (q (q (w 0x143c05c45f7809a 0x1a0c0ac845b10b7 0x13403e87af01ca 0x18e40d786830bee) (w 0x116e00980a2835f 0x128621984a104a1 0x17222fbc2610b65 0x154e2ab85530622)) (q (w 0x15da255c4330955 0x12b43e94557840a 0x15de1a7857e895b 0xea231cc1090ff1) (w 0xf9c3b847f98212 0x27e03e809e8ee3 0x166a36ac6d5046d 0x1a14436c2610df6))) (q (q (w 0x154c2aa486f813e 0x21be437862c8aab 0x21c609e813b0171 0xf2a427c105109d) (w 0x89c17443cb86f6 0x1ee03d82f490e7 0x17c243ac3010ac5 0xdca43bc221043a)) (q (w 0x4141774879870e 0x3ac09b42ef8166 0x42c43dc0cf06e6 0x80243ec2ef0172) (w 0x1d4243fc3b90706 0x14d2306c34f0c1a 0x1502440c585057e 0x173a441c2bb057e))))) (q (q (q (q (w 0x220e4418547057a 0x16f42db82c50a79 0x20ec15745bd9106 0x173415e85449077) (w 0x20ee026883a8a8b 0x20ea441c35907c9 0x166c15e8597035e 0x20ea442c2b70a72)) (q (w 0x169415f859709fe 0x1574442843f0a72 0x162c0f881b5056e 0x1043cc818e89ff) (w 0x13fc02882b70aea 0x7b60f8855d03da 0x13fe07580e7026d 0x8e60fd823904ad))) (q (q (w 0x89c1a781db05d5 0xbd42aa41db8866 0x11c424f479985f6 0xb36166871288e3) (w 0x212224fc6850c59 0xccc3e946858676 0x1bb619a86ec8e27 0x1e6a31ac3370c69)) (q (w 0xccc3bc479b8676 0x125e19a84968ef3 0x17d236ac07f0da9 0xcec33345f58676) (w 0x1f4e19e84f88ccf 0x18d23c0c32d0f01 0xccc3ea41f183e2 0x1e6e0fa879a8c6b)))) (q (q (q (w 0x1a5238ec3350e39 0x10041f043338666 0xfa42894695852a 0x9cc3f345138c6a) (w 0x1f9e17d82f48fab 0x154241dc23304ad 0x46c087455184c2 0x3438f8135073e)) (q (w 0x1cce11387329093 0x21a2424c84910d1 0x21a21b6c36d0fea 0xf3c1b68137001a) (w 0x110421e859b1092 0xdb60da81e90cd6 0x1bf2424c0210145 0x22160d7818f0046))) (q (q (w 0x221e2da82050bad 0x11f20b3c167031d 0x1c4373447d8866 0x11c0ae81929113) (w 0x6d40d581e89117 0xf8c0238848911b 0x212420887729093 0x19ac2d0888d02ba)) (q (w 0xe5a424c58b06da 0x19aa446c5a7075a 0x7a41b685a10356 0x41405c41ab836a) (w 0x63c2cf81a3111f 0x166400f827303b6 0x19ac051806100fe 0x167410280cd0176))))))))) (q (q (q (q (q (q (q (q (w 0x6d40f4858b01a6 0x21242d1866b008e 0x162c0d58137026a 0x22120edc1b503d2) (w 0x9340ed8597009a 0x6ac09b80d30cd6 0x76e0da81e90b16 0x1fd410dc2390435)) (q (w 0x68c05c81050473 0x7c038818f09d2 0x19ac05080a300fe 0x7a42c580cd01a6) (w 0x76c2ca8047036a 0x6ac09b81350cd6 0x6ae0da81e90b16 0x16520edc1af0d15))) (q (q (w 0xda410182050fea 0xdec206850b09ae 0x2ec10c81950b3a 0x16940f68193031e) (w 0x16840ed8597003e 0x6d40f481ab06da 0x162c023858b0cd6 0x11c2c541ab8cd6)) (q (w 0x1a2442f41db8cd6 0x6d40f481ab03b6 0x6ae1b685a10cd6 0x76e1b9821f0719) (w 0xe9210cc0470325 0xc0c328436d8216 0x2dc21f81b289d3 0x63c0c980e5027e)))) (q (q (q (w 0x11c3448859003e 0x98c2ca859b001a 0xf2431481ab0b16 0x1f12328c66b04d6) (w 0x9241e3484983b2 0x1cec1bb4891874a 0x224e21f859a8e77 0x11c34480470d15)) (q (w 0x225611382ea8d17 0x86641c81650431 0x4f409d80b90b16 0x6ac31486510b42) (w 0x2266113839a912f 0x18a42c580d3112d 0x226e0538686912f 0x13a240fc81f0b15))) (q (q (w 0x6bc0c744338866 0x153c2198618835f 0x88c03f80710b32 0x16840f685950e3e) (w 0x207c03086290ca2 0x227621c85a689d3 0x16840f683330612 0x5bc1f141ed8ca2)) (q (w 0x8140f685a30ee6 0x1c42cb85990a9e 0x22140a7807f0042 0x2e444b859d0b16) (w 0x19442d0813d0276 0x207c03081ab0c52 0x162c02384e9049a 0x7b4097821883db))))) (q (q (q (q (w 0x4f409d80b90b16 0x6ac31486510b42 0x414099412f8cd6 0x7b600c81ca8357) (w 0x63a0cfc19f0c61 0x56c3174219808a 0x19c18487788667 0x162e0a680b889d3)) (q (w 0x15e2314c3e90b09 0xdec20446519102 0x20c1bf81ca8cd7 0x1de614183de86ff) (w 0x6320e3c077038d 0x264353481f82b2 0xad410e87009103 0x9742314701855e))) (q (q (w 0x221615f871284bb 0xf6244bc01903a1 0x47c1d2489f8d82 0x88c17c48a19122) (w 0x2296025818e9147 0x1f9a0c6c0d30319 0x146c3e247e784da 0xb9c3b884228a37)) (q (w 0x191632283408ee3 0x5fa2afc2050abd 0x26405c48a78292 0x7840e548a980a6) (w 0x1d7e3af87409157 0x14f601b802d0a79 0x20ba456c02b055d 0xbc2bc482f825e)))) (q (q (q (w 0x10d229ec53d0a6a 0x206a2bcc0c51016 0x4bc243480b8506 0x206e0aa8794890f) (w 0x1d021dfc107077d 0x18ea199c3330822 0xf3445048af8532 0x210c0c743cd874a)) (q (w 0x6c42148b182ba 0x22ce0ad83e29087 0x13da3a7c0230e9d 0x11940f844f7816e) (w 0x12561858494916b 0xe94448812108d5 0x7436248b78212 0xc3c18584629173))) (q (q (w 0x34c41b881c9177 0x12561878494917b 0x72a45fc3850fe1 0x32a460c07702a6) (w 0x13fc0ed40038006 0x65c22740cb86e6 0x1c432e44ff8332 0x1ebc00c87de8cbb)) (q (w 0x20da461c0d302b2 0xa2436c483781a6 0x231e2768396918b 0x742464c0530365) (w 0x1ac22248cb82b2 0x21e60678878919b 0xee61dc822f074d 0xba2467c00d1075)))))) (q (q (q (q (q (w 0x1dc21c9c4250726 0x11123b8c6750d26 0x12dc37644458066 0x234611987be8ddb) (w 0x5f2469c12f024d 0x234a0ccc199017a 0x233422448d381f2 0x4ac0eb80c3017a)) (q (w 0x11e43aa81bb0286 0x30e097843508b2 0x1b8a095c35506cd 0x189a1aac12f01f2) (w 0x119c1a8436781f2 0x31423b46278892 0x4bc078812488ef 0x1b8e29e8560824b))) (q (q (w 0x235608b811f074d 0x1d7246bc34f07b9 0x1b7c1cd475d81da 0x1e7a46cc34f0e8a) (w 0x33441c479f82ba 0x169c3a4859891b7 0x17de15d85f691bb 0x237e2f283010b8d)) (q (w 0x23860ef81e30171 0x7aa2fbc5f70681 0x238e0e581d10232 0xe9a472c3010845) (w 0x15721d3c1070782 0xc4426c43c18c02 0x15462fb84d98aa2 0x14e22ecc25f0bb1)))) (q (q (q (w 0xc4299447388e6 0xa922fbc2a10a7a 0x149404b84b105c2 0x19943cd48e78bfa) (w 0x23ae37f859491d3 0x200a43ac8750ae1 0x34441c46ed8dda 0x108c12181149007)) (q (w 0x119c0954115883e 0x90e1d583ca8257 0x2e21e5c149090d 0xeb42d8442383be) (w 0xc042e144678b5e 0xc0c2a745b18bba 0x1b411482ea8b87 0x23b608b80b88453))) (q (q (w 0x156a171c2e307b9 0x7c42b8455b8f36 0xbc47345938b26 0xb142c848e7857a) (w 0xaf42a145378a6e 0x119e23385b48b23 0xaca2c9c5930b91 0x1842477c2150fa2)) (q (w 0x184610a87d10f12 0xdec325c6030c95 0x15162a285ba86f7 0x23020d7c04d035d) (w 0x29432e45bb83be 0x17de0ba85f68f13 0x6fa0dec12f0379 0x4bc0e041bf825e))))) (q (q (q (q (w 0x6ee09781ba8383 0x8a2261c12f0985 0x4bc3014229866e 0x7b600d81ec866f) (w 0x59a0a6c14d0ebd 0xcec230416782d6 0x11860f984768677 0x180223bc12f0ea9)) (q (w 0x4bc28e433d867a 0xcae19584ac8a3b 0x13e2256c12f0cb1 0xcb42a844f9866a) (w 0x15461ab83de865b 0x66232cc12f114d 0x7d4266419983e6 0xcd619a8872899b))) (q (q (w 0xe4219ec1f70679 0x234a1c8c6930d82 0x157c2b3475588aa 0x1d7e1ea839a8abf) (w 0x22423e8c26d00f5 0x19c04748738242 0x6000847a811f 0xbc223dc159035d)) (q (w 0x1940de42f18506 0xadc278489183b2 0x2126184884889e3 0x17d2047c08f1109) (w 0x56445245f584da 0x2306083846a914f 0x19fa452c15d1149 0x53434a48f18096)))) (q (q (q (w 0x56c3888510829b 0x56402583388a23 0x1ac419787ae91e7 0x1e8c19c432f807a) (w 0x165c1f48045055e 0xaec15b85a70b46 0xc042ff88e48f47 0x239601181928bff)) (q (w 0xcaa388c7110f5d 0x22ac42e432b8606 0x10ac42148f583a2 0x14410c48f783da) (w 0xaec16285970a72 0x14e4022867e91f3 0xadc15d82c50b2e 0x23f6157859691f7))) (q (q (w 0x218a47fc2b70576 0x11429985370c7a 0x42446545338056 0x170e2e185988a6f) (w 0x165231ec32705e9 0x218e2cf8599112a 0x3340b680570365 0x22943a68193004a)) (q (w 0x15e025815d050e 0x1f520b6c2b71159 0x165c2a782bb00ce 0x1e8c29c47d58b46) (w 0xe4426347a3858a 0x23e413983e90682 0x168c2cb859f0b4e 0x1c460ac87108723))))))) (q (q (q (q (q (q (w 0x1d2244ac6a7008e 0x52a3d1c5a70f46 0x9cc23783dd07da 0x16fc2f185d7069e) (w 0x1d2417e82ff0b62 0x52e29581b10a4a 0x4522d8c27311ad 0x6c43d145bf8602)) (q (w 0x225430f84390a56 0x56418083908f47 0xe4630f84390b4e 0x225602884f710b5) (w 0x12c3d788a7019a 0x52a1c8c7a30722 0x14dc1c884390222 0x187c3d18175036a))) (q (q (w 0x168c37b85a68297 0x168c306859e915b 0xacc10188cb8b3a 0x1ebc05d88ad056e) (w 0x10e445381950096 0x1e8c29b83910296 0x11c353414b8c3e 0x10e40a643918a22)) (q (w 0x56c0e8810906b2 0x15244738570829b 0x11c1f382bb0bfe 0x10e44218597065e) (w 0x53428888f30722 0x52c0ad81cb03a6 0x169a0a5c5990c3e 0x134299414d8e92)))) (q (q (q (w 0x1d2422b8592809b 0x13cc47f432f8bfa 0xb142cb804d809a 0xaec0a643918576) (w 0x14ce0f4814c89e7 0x165c2fe84570099 0xb140f4843909e6 0x187c0a584390a66)) (q (w 0x13ce0978588809b 0xac4438689065d 0x12c42f187130c6a 0xaec27985fd0e92) (w 0x187c02684390b2e 0x13cc0a645338296 0xf3a0a6c14b0c42 0x232a2c9c13b0776))) (q (q (w 0x14642df45e3825e 0xda420285a70c06 0x4bc29584db0582 0xf242f1838f0b3a) (w 0x12c15b82b30406 0x2ec2c484390c3e 0x12c0a688ff11ca 0x52e30f814b0a66)) (q (w 0x15c2cb82bb0299 0x4ca026c04d0296 0x166202bc13d019a 0x145c03d404d809a) (w 0x11f43cb854f05f6 0x208a0a5c83f03a6 0xf5c02b850101de 0xbdc13680b90446))))) (q (q (q (q (w 0xbec03d81e303be 0x74c23e87970a9e 0x167c1a7814b107e 0xbec3e840578b46) (w 0x1d1c292846f0a9e 0x167c1a780570297 0x15e2d1859d0c3e 0xbdc11980131069)) (q (w 0x1e5c2a782fb00f6 0x1a9c41f81d308fa 0x9b41b082a2829b 0x142c258807b080e) (w 0x17f40a5854f05f6 0x5343a385250c06 0x168c1f485970a6e 0x1ec29b88f280f7))) (q (q (w 0xfa42ce804d00ae 0x1342d388fb0b46 0x165a02bc61f0872 0x11bc1b082a3050a) (w 0x101c17d82f504da 0xcdc28583e90a4a 0x16742fe84b10b12 0x23ec2d38589025e)) (q (w 0x10e402680570b46 0x87402e40578c3e 0x52e35a859480f7 0x13402b828905e9) (w 0xa2421888b2829b 0x14921b0c15b0396 0x53417d804d11f6 0x1341b084f288fb)))) (q (q (q (w 0x13602b814d08fa 0x1a9c02bc5530a49 0x23cc088807d00ee 0xe4446e4111809a) (w 0x4440f485fd08ae 0x15743ea85988223 0x9c411284d0829b 0xba40b0840703ba)) (q (w 0x153c1f487c50e72 0x16642d3859f0172 0x131425a859d0b46 0x13242f784c70cea) (w 0x5320eec5530682 0x7720a6c07d00ee 0x334292805109ee 0x1dc45381930aa6))) (q (q (w 0x1840a6801f0032 0x532088c111009a 0x44415b804d0e4e 0xcba088c04d0042) (w 0x13cc02b807109e6 0x15e2cc804d0222 0x44600c802111fd 0x153a02bc04d00ae)) (q (w 0x14940eec5a70622 0x23ec04184f300f2 0x4d202bc04d00ae 0xf341d482b504a6) (w 0x42431c80190042 0xd6c02b814d11e6 0x5360268083009a 0x1554038809310e9)))))) (q (q (q (q (q (w 0xcfc2fe852508ae 0x1340a684f300c2 0x1362088c04d0222 0x1e429282fb0c0e) (w 0x44447d84f30042 0x15e0268057029a 0x44600f80190671 0x15e30f843900ad)) (q (w 0x53600f802107c9 0x7a61ac8057009a 0x164a088c1110099 0x3340fe80b90716) (w 0x64c1f1816f0c76 0x7c00c8021031e 0x187c02681110872 0x1694026c05703d2))) (q (q (w 0x4461a382f480af 0x7a60ae828707c9 0x896382827d0d9d 0x17ca13ec04b102d) (w 0xa1436c432f8096 0xe463ae880286c3 0xb1a1e6c26d088d 0x8bc163447d845a)) (q (w 0x1b8a163c60f0ed6 0x1f7c2b944c78bee 0x136602487c88993 0xbd2279c2890c65) (w 0x1bd2280c681003a 0x20942f345338466 0x11ce23985748b27 0x16542d383ad0e65)))) (q (q (q (w 0x16842a785990b3e 0x36c30045bf81b6 0x36c03782e68bc7 0x178612f85e08bcf) (w 0x211a2bcc0db0af1 0x36c29245ef887e 0x17ce11383948a4b 0xd022fbc7590acd)) (q (w 0x55442e434181b6 0x64a0aac1cd0396 0x57c28446018096 0x18d613687628c43) (w 0xabc159826d0945 0x89c2ec42b381b6 0x132251c0db04a2 0x3142c1404d81b6))) (q (q (w 0x1bb42cf45d38ba6 0x1e1429c45d98a9e 0x1b3e06d871a8ceb 0x121642484850985) (w 0x24227ec0db09f9 0x36c04a409181b6 0xa8e06d82a2812b 0xba2049c0db0125)) (q (w 0x36c17342e981b6 0xb9606d82e485cf 0xaa2153c0db054d 0x36c15242a981b6) (w 0xbae06d82ea854b 0x1bda128c0db04a1 0x36c24746e381b6 0x14b606d852c891f))))) (q (q (q (q (w 0xeda301c0db0c05 0x36c30243b781b6 0x10d606d84348c0b 0x1d12295c0db0a55) (w 0x36c2fe46ed81b6 0x1bd606d87508bfb 0x9e223bc0db08ed 0x36c04b427981b6)) (q (w 0x12b606d84ac812f 0x82a19bc0db066d 0x36c3ed420b81b6 0x183606d860c8def) (w 0x17e2237c0db08dd 0x36c29445f981b6 0x146e06d851a8a53 0xe4a243c0db090d))) (q (q (w 0x36c1aa439381b6 0x1c1606d877086ab 0x2362061c0db0185 0x36c230471b81b6) (w 0xf0606d83c088c3 0xf2a28ec0db0a39 0x36c1bd43cb81b6 0x1c9e06d879c86f7)) (q (w 0x1d1a325c0db0c95 0x36c322473381b6 0x1ce606d88628c8b 0x1e5a2ffc0db0bfd) (w 0x36c047474581b6 0x14be06d852e811f 0x17f202bc0db00ad 0x23425f40db897a)))) (q (q (q (w 0x12fe25882a6811b 0x131e29e84c70ab1 0x94229ec0a70a9d 0x12be25785598c9e) (w 0xfde3d983f70171 0x1d1e25984650129 0xaa225dc5590975 0x194c37b4751840a)) (q (w 0x1bde3fd81328ca7 0x24a377c2fb0ddd 0x5640e3476380ca 0x1dc607488da838f) (w 0xa923c2c2850e69 0x119419847478e8e 0x11da198c40b0a2a 0xbc04a479781f2))) (q (q (w 0x87610e86aa8f3b 0x1e8e135843d0b41 0x4bc2c4807d0d11 0x22c25d87388f93) (w 0x12bc154408b849a 0x12ba045c08b095f 0x2132257c205044e 0x1624390854f014e)) (q (w 0xb7c045855d025e 0xe3c11386870056 0x89c25084af040a 0x224c2d2408b840a) (w 0x1662250c2bf057a 0x840e844af8e26 0x68c42e8159055e 0x3340978589114e)))))))) (q (q (q (q (q (q (q (w 0xaba25dc62d0d4e 0x12ec0d9816b0932 0x1440ac80cd056e 0x162431686a7114e) (w 0x4bc06b4499825e 0x35c42e81d081af 0x1a9c4538159019a 0x35e09785890c5a)) (q (w 0x167c1a7878306d5 0x88c26283a709ae 0x168c18184330682 0xb4c16788b30b36) (w 0x2ec27b84bb0826 0x18424c80d30b3a 0x1dc2a780830b32 0x4bc2c488a700a2))) (q (q (w 0x1a9c31680d70042 0x80c351860885a7 0x34c2ce80bb056a 0x35c01081950932) (w 0xb4c05c81a30b4a 0x18b435388a7019a 0x166a06bc12f0b12 0x68c2d280d7009a)) (q (w 0x162445382d30172 0x1a9c06680d3025e 0x56444b40d78c5a 0x162440f862c85a7) (w 0x18b435380cd025e 0x20c00e82368607 0x10ce0f087a8874f 0x126609785890392)))) (q (q (q (w 0xd6225dc43d0b49 0x7400c86c50a6e 0x162226bc7a701a6 0x1862304c12f114e) (w 0x962351c403009a 0x1a8c25d47218262 0x18b435388bd0d47 0x1bbe0e986ee8f07)) (q (w 0x23d4c83f0db2 0x8a415483dd0412 0x14643d4859904e6 0x139c33181b1097a) (w 0xeb41cb84eb09de 0x16741a787830b42 0x3bc42e8161117a 0x168c2ae81f50c5a))) (q (q (w 0x23d42d3859f0b2e 0x1a9c181812f0b12 0x6c00c801d05a6 0x162435384d70056) (w 0x63168609025e 0x1624000810905a5 0x1abc31686a7025e 0x6316812f0b12)) (q (w 0x153c2d384e90b31 0x143c2dd843b0106 0x14e42ae812f0b12 0x18b40d185a500a2) (w 0x1342d1859b0002 0x68c0b785a50e82 0x1624084885d06b2 0x34c0668001025e))))) (q (q (q (q (w 0x23220b0c62d0d4e 0x14409785890806 0x78c0e341f58002 0x12ac15e8892838f) (w 0x14429c8597005e 0x826184855d0002 0x9cc2d184111165 0x20c01085990412)) (q (w 0x71c2a781d100c2 0x7d42d281a30172 0x165c0b084990b4e 0x16240c980cd01ae) (w 0x431686a7025e 0x586334847481af 0x9cc04586390b3d 0x1654097858905be))) (q (q (w 0x71e1f485a68117 0x4bc2c4815901ad 0x47405c40d78c5a 0x14c0e488810266) (w 0x1a9c09785890212 0x18b406b81870312 0xb4c2c440538002 0x7d631680d7025e)) (q (w 0x1624000850f10b9 0x35c00c86a7025e 0x22141f481608413 0x142c25482a682c3) (w 0xf9c31b84750406 0x168c317884306b2 0xac0ca841b02c2 0x14429c82bf00a6)))) (q (q (q (w 0x165c10481a70b4a 0x7d40c381890c02 0x14e000862d01ae 0x23dc2a7808f0b45) (w 0x157402985a70c86 0x16940f6802b0a72 0x1442cb8209034e 0x40c381890c02)) (q (w 0x4bc2c481f50c5a 0x114c2d1405381ae 0x10c421788430b4e 0x14c2cc86d905f6) (w 0x169415f81ed03a6 0x65400e8209034e 0x18042cb80510a72 0x406b81870312))) (q (q (w 0x4bc2c481f50c5a 0x8e408486dc8003 0x4bc2c4859d0116 0x166434182a10002) (w 0x166c184853c80a3 0x21c1a380ae80a7 0x6c03e86d90396 0x11c437803b003a)) (q (w 0x22e000812f0b12 0x153c2cd82bd0655 0x21e405c85bb087e 0x1a0c2d1835d00a2) (w 0x23e2cc812f0b12 0x10fc2cd82bd0bfd 0xf8c1f383f50b4e 0x40c3ef8599011e)))))) (q (q (q (q (q (w 0x1a0c000807d03a2 0x2262047c12f0b12 0x80c3fa85950ede 0x142c25484e7054e) (w 0x41f183e70816 0x16942cf85990d06 0x169c43d88f481af 0x168c1ae816100a2)) (q (w 0x169423982bf01ae 0x14e40e880ef011e 0x1f434187df0b32 0x74c09785890002) (w 0x14e180805280a3 0x26c04580510395 0x6c00e803b10de 0x4bc2c4807d008e))) (q (q (w 0x1652028c02b0002 0x69c0c7408b90da 0x26e0698376811f 0x35e00080510f91) (w 0x586000812f0685 0x56441f816711c5 0x10ec0b0809d014e 0x4028812f0b12)) (q (w 0x21b42ca80d70d06 0x63c0688894830f 0x1f402b81590f5e 0x35c34181870b36) (w 0x1624201886d0b2a 0x1460288001025e 0x169406bc7a30b35 0x1442d2843f00a2)))) (q (q (q (w 0x14423d859680a3 0x61e09785890002 0x6261d283bb1061 0x1442cb80490001) (w 0x61c37d849e83eb 0x7d400081610146 0xc0e130849e8413 0x409788450b11)) (q (w 0x8242cd83030036 0x82610486868607 0x28a0c3c1870605 0x6bc24f816103ea) (w 0x40288597030e 0x9cc36740018412 0x58647482a880a3 0x199a0c3c4b705d5))) (q (q (w 0xc42ba41af8406 0x199404841f58a72 0x82625282508123 0x61e037818703e1) (w 0x14aa0f8c657037d 0xa92181c3d90362 0x402195c2bf005e 0x2c11f822b08e2)) (q (w 0x6f42f382eb0226 0x140c22c84bd0382 0x2e03783dd0a0a 0x1c12080c6990305) (w 0x12c415441c18612 0x17f422b80928457 0xd0e41686ec847f 0xc1c182822908a1))))) (q (q (q (q (w 0x1bb438e82070d26 0x81e13982270fa6 0xd02114c3990de9 0x13b437a43058602) (w 0xeb4301874a860f 0xbae1ea82ea8733 0x1ce2114c2270451 0x19411f43d58d4a)) (q (w 0x114e3ac859c87eb 0xeda238c6cd0b09 0x12fc2fe43b787d2 0x11ee1f4852888eb) (w 0x1b12133c2670ced 0x1e9c069801d06b2 0xac2f144998212 0x12a600086ec893f))) (q (q (w 0x1bd2183c3070735 0x52423b439b8eaa 0x12de09e88008957 0x10d225fc4610ae5) (w 0x145c11b44d7916a 0x38c30a44e78106 0x732274c109026a 0x582039c1e700e6)) (q (w 0xd3c1814161806e 0x14943f382a48607 0x165a275c52b0cc6 0x17f2257c5a3095e) (w 0x10f442344ef8002 0x12a2282c43f0a07 0x15b42b386ad113e 0x14f608483a48a53)))) (q (q (q (w 0x178a2b6c12f0ec5 0x23c1fb45e7805e 0xa5400e883d0c76 0x23e0ad87410d8a) (w 0x25a304c0e510b5 0xa9a315c0890c56 0x64050462d8062 0x742050c00d0c92)) (q (w 0x7542b4462f8262 0x180c2f185190ae2 0x18de331852a83ab 0x1d342cb82bb0b49) (w 0x1692321c43d056e 0x22cc0ca83e709fa 0x1dc010818f0aa6 0x13f60ad80190106))) (q (q (w 0x56c337803d0a71 0x14241ab808e8aa7 0x1ec408c815b0aa6 0x854197408f8a3e) (w 0x10e427e808e865f 0x10f402b8643087a 0x18240c9408f8b36 0x4640ad88431162)) (q (w 0x16622a9c7b10a3e 0xf9c21888c50bfe 0x13f43d8855303a6 0x10e419785bd0b4e) (w 0x166c047804f087a 0x22cc0108552811f 0x166c047805689fb 0x23e2208595087a))))))) (q (q (q (q (q (q (w 0x154e169811903d9 0x46628f81190c11 0x56c1f0842b0665 0x1826337800e8bff) (w 0x169c04981c108bd 0x1f42ae854f0b32 0x10ac0f180610106 0x5bc05c81d30232)) (q (w 0x64c0c780e509fa 0x182412c41c182b6 0x19e430d851106de 0x13f40b780b90382) (w 0x56c0c9818f01ca 0x17fc0a687b08383 0x7060ad818f0382 0x126408683a10bd9))) (q (q (w 0x22e42a982d3008e 0xd5c3a944998382 0x4240ea4511821a 0x10040fe85110b42) (w 0x5cc21584990822 0xb4c023855307ce 0x74c45c804b09fa 0x16540e0802b03da)) (q (w 0x1ec2047c08f0002 0x56c0c781930232 0x168c2d885988233 0x56e2cf859d0b2e) (w 0x167c2ce83030b45 0x75615d83408383 0x185a0f6c1f70129 0x4bc29741f783e6)))) (q (q (q (w 0x8e6006823885a7 0xf020e0c0010381 0x42ec43038002 0x126609783f48823) (w 0x15e2026c4030099 0x4240c441f383e6 0x13f609083c48313 0x2e2288c0750a4d)) (q (w 0xdc3a8452783c2 0x154e21d859a8a5f 0x20522bcc07f1015 0x1940f845d983ae) (w 0x170c20841f18ada 0x10462cc859b0b2a 0x15b629f802d0af5 0x1f622f6c19b0c09))) (q (q (w 0x3ac40045ff83ce 0xb40f646098fe2 0xa1c0af83e48c2f 0x190e071875a8c37) (w 0x15742cc84d70b11 0xc042da46578002 0x199601f80248b6b 0xa8a2d4c5b50b51)) (q (w 0x8f424e45b5840a 0x157401682d2847b 0x1c405742d38a72 0xdaa24ec0a10d12) (w 0x3141a6852b09b6 0x12742b987bf06d7 0xb4c02482b50406 0x67a169c5890002))))) (q (q (q (q (w 0x166a0cec2c3033a 0x444324419f80ae 0xaf4275411180fe 0x14e42cb81110b36) (w 0x1a243f7872d0056 0x446006800100fe 0x446088800d1069 0x159a15ec3011139)) (q (w 0x150a161c57f006e 0x16d4152857f0062 0x150e1418728893b 0xa8c34285570585) (w 0xb0e151855f054a 0xc4a2abc8bb0681 0xcbc4414245848a 0x1212189c15d050e))) (q (q (w 0x1944238432f8292 0xcd606d833488e3 0xb9a242c5590de9 0x36c1ea408d811a) (w 0x16841bd859c81b7 0x15bc2af85f687ab 0xd5c0a645598ad6 0x9ec16582ae8abf)) (q (w 0x9ee13d82928597 0x1b72149c5770b01 0x3e40fb4577801a 0x1ee410e820083ef) (w 0x169c1f483308aff 0x169430f82c50872 0xcc629c84730aea 0x153a2c0c00111b9)))) (q (q (q (w 0x160430383250e66 0xaac2d385950002 0xb54117843904aa 0x1c6a12ac595056e) (w 0x18e42ca859f044e 0x40f985730d12 0x15d2155c2df0b3a 0x82225fc59d097e)) (q (w 0x1cd22dac5fd0406 0x12e625f845b0972 0x7443a783490d0d 0x27425c86890b2a) (w 0xaac2da83768693 0x16542cf835d044e 0x434481310212 0x183a155c0ef07a2))) (q (q (w 0x116c413835d0742 0xaac2b981f30b3a 0xf442ba834901de 0xa243b341f38146) (w 0x1ad424242ab8b2a 0x21b415543498002 0x8fe000823e8557 0x57c3ef44858aba)) (q (w 0x1ba41a485948973 0x1e41a4c2f90446 0x12fe1af82a10512 0xd221fac3f50b11) (w 0xd261af82a10512 0x153c1a4808307e9 0xaac2ae8001097e 0x60c24184348693)))))) (q (q (q (q (q (w 0x1cec0a080370176 0x1e7c37483e50aea 0x16741ab82890abe 0x157400082a10692) (w 0x157c40542a18556 0x165c1ab88190036 0x127c40543498542 0x165c155855d0002)) (q (w 0x7643a242ab8542 0xc7c17d859b0b4e 0x15fc10e86070e2e 0x197c37e83e7056e) (w 0x7c00c858907c6 0xaac03c854f0106 0xd2415085970506 0x12425c800e80f3))) (q (q (w 0x1624037862a843b 0x12c2ae8575043a 0x1e42cc802b0092 0x166c15e8340843b) (w 0x178a150c2b70882 0x104c45242ab8002 0xa1c0ae83e305ba 0x16942fc85a0857b)) (q (w 0xf9c15e872f0882 0x57401283e3053e 0x14e4155802d0aea 0xabc15b859d0002) (w 0x87437e82b5041e 0x1374354429f850e 0xf5431586f502f2 0x15c12a85750b42)))) (q (q (q (w 0xb5c16885a50b36 0x1664000806f053e 0x80c15782b70b3a 0x87437e824d056a) (w 0x95603c8589050e 0x1bd42ba84dd0d79 0xa7e2ce800100ae 0xb2416982bd0ae9)) (q (w 0x16642cd829f05ae 0xd3438682870b3a 0x157400685730f7e 0x80c157807904aa) (w 0x1bf415a8253041e 0x15ca12ac287043a 0x12e430d857506d6 0x80c1268255011e))) (q (q (w 0xa1c10e82b50dfa 0x168210ec59d0002 0x117413584c50542 0x1574000859b0126) (w 0x110430585a084ab 0x80c12a872f0b4a 0xd341f3800d056e 0xf8c38a82af056a)) (q (w 0x8400c814d00c2 0x1e42cc821d003e 0x15d210ec00f0b3a 0xb641a5425588c2) (w 0x1fac43b8200853f 0xaec3b085a48543 0x16641398186857b 0x64c076858a830f))))) (q (q (q (q (w 0x8bc3df41918322 0xb4e25882a48593 0x1b14010801d0231 0x7400c86e885b3) (w 0x229420a874c85bb 0x1f7c40687e88693 0xbd4214816886d7 0x534144866107be)) (q (w 0xdcc07681da82d3 0xa1c30982b487ab 0xfd643983a487bf 0x1a6a207c40f0aa1) (w 0x16442e54413801a 0x10a6069873a882b 0x8da230c0a71111 0xaec39344bf8046))) (q (q (w 0x162e0cd81808aff 0x63a2c8c2bf0c59 0x38c1ba45b58352 0x3439d40e381d6) (w 0xb740c385a286eb 0x47c11180110d1e 0x24208fc55d11aa 0x42cc84af00de)) (q (w 0x24437480108123 0x5bc2d283e3057e 0x14e408f80b90346 0x12c01e855d0b2e) (w 0x26400c8047003a 0x162406986a10266 0x19bc015818d1186 0x1cec1d082f8823f)))) (q (q (q (w 0x7406986010dd2 0x47e337811f0032 0x2420c3c4a10b2d 0x162408f81870d2e) (w 0x34c300802b1186 0x14e4023855d003a 0x1a7a08fc66f007a 0x20e40d980ed035e)) (q (w 0x47c0698001029e 0x61e2018597009e 0x16541ce83cf0dfd 0x1d7432180ed0132) (w 0x59400f81b30d12 0x61c2ae801b1072 0x13c08f80d30806 0x15740178090809f))) (q (q (w 0x98c2ca800d0dd2 0x7bc09988710b42 0x20e40d380b9020a 0x34c0a7801f0046) (w 0x230c2cb811f0b12 0x165c250804f0b4a 0x1664139800a809f 0x165400686e90aba)) (q (w 0xf54350834d04c6 0x21c447681a90b42 0x53c00f80231072 0x5042c4838f01a6) (w 0x230c3b885a3023e 0x13c29c85970ae6 0x694447400b8ae6 0x2c45e813302ca)))))))))) (q (q (q (w 0x47c069804f0a72 0x57408f400b8ae6 0x47c0a780b8809f 0x8c39a885e8123) (w 0x24409d85a10036 0xb8a048c771023e 0x1bb423b84f90d82 0x1a7c40482030b32)) (q (w 0x1d740768595069a 0x239405c8735003e 0x6c0b280ef020a 0x2c04888bd0266) (w 0x47c0a0804f0b46 0x34c00088c30b12 0x144c2cc400b8ae6 0x10e415e85a705f2))) (q (q (w 0x110412985970b36 0x65404d82031042 0x22f406983d50b4a 0x192c15b874e809f) (w 0x16940d9804f0e76 0xde42d180d30002 0x654005835d0c82 0x7c2b988bd02ca)) (w 0x4f8046 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(1,10847144907794660253719),(5,129208119910446),(38,126456119107681),(39,5030636814506846786504484373782574),(40,4243165518152533000218),(41,725166959570427995),(43,136354878382177),(44,2072782),(57,1139513521471742109),(60,16309379291),(61,7416487435122425118868),(69,206),(70,27808651527887142542065686),(71,133603213631566),(73,157234323775514),(74,157234323775510),(75,34086941048854),(76,101716571013289),(77,1040455772025577647),(79,102815075917966),(80,113811198836895),(85,88521223381088),(88,222104838832168),(95,3800263492206267260938),(96,13208413748962376736809),(97,37781108826483329887191071),(101,74962256293718159898493070),(107,2040032),(109,73148646144809535443288090),(112,113652309244507547402813528),(113,127006882013353),(127,17531343052985563827470346),(128,18740379571075734428663830),(136,120410416210079),(138,114852565071887335525417044),(140,1094477526070411414),(146,1360119526213394470),(149,117581244339748101895807014),(150,127008760971335),(151,516155),(161,11585118260682304167978),(165,126458200178759),(166,16309305499),(170,8965964399368870363290),(173,111834567592453645356679218),(176,391858252256043039),(179,103916131229846),(180,136355751149787),(182,118211593576471),(194,123709756268697),(196,76170997623352613364146330),(200,8597025012095827361942),(204,11437526291494759424041),(206,4464512927989814886425),(207,136354878718135),(213,1058442681200779430),(216,3449203),(220,7505387856700126030729720984199195),(221,1414163272303001642),(222,1414163272303001626),(223,1414163272302936090),(224,1089999768120098866),(227,138546586230899),(234,1585333595798208599),(237,9150666051479267508390),(238,138548934877277),(244,133605831139511),(246,157233317142550),(248,270248416054075421),(249,532370740890111501964032237659),(250,100065759387671),(251,11142315362309506523183),(252,22750593100),(259,309519770386672096487546535967),(260,235850546364486),(261,103375185313602399407587406),(265,1040450275608436886),(268,968375087236792473),(269,70730646931632093518160014),(270,8966176092193541046415),(271,127008761258150),(274,1013428127551553686),(276,3984978655114472964138),(277,1932092074401251350),(283,1053962723422486682),(284,70730646931632093517963423),(286,477427745224744970),(287,253978),(289,1657454963121332327),(290,4021822604766240997404),(291,121510599155912),(292,129207784546474),(293,9298240006267967594703),(296,183623744045126),(298,12214657071),(302,224307956056143),(307,26039033940),(315,513457642158055500),(316,846853145309220565352855535686),(317,133605831139541),(318,1035948325248549047),(329,8634112154473641828406),(330,133605831123122),(331,121510465020054),(335,1013430875927609497),(336,1094503917571219660),(337,1540279456911474758),(338,1540279456911474710),(339,1540279456911376406),(340,1540278906820018198),(341,253974),(342,118761685827735),(345,65289927034732198289334346),(353,846820507706706249576388157522),(355,1058472921126330575),(356,8670987641972487307438),(357,1094492921246458006),(358,1013431426891849943),(361,1932092624492707862),(362,119311441690777),(364,133605830910135),(365,1117015867454570701),(366,129207314800791),(369,111829881506892948152139803),(370,1558296054712647754),(371,1558296054712647706),(372,1558296054712582170),(373,104576326593708772664172570),(375,5030631863957386563715866889134251),(376,1094495670428688586),(385,1294358),(386,1585335794821455960),(387,481939041164967978),(393,1094503366741582007),(394,4575211414528975274012),(399,139103053766856),(401,1139531116342493384),(405,12618117929806504124441),(406,106394770402106484743479383),(407,37783396492986988307603485),(408,9150404799262721056799),(409,9298253512116429856951),(410,3948017612972643303450),(411,3383355),(412,1035928531555958934),(413,391843957598208031),(414,43433863667734),(416,193520556802136),(417,522480784197009458),(420,136905506873527),(426,481918149437308975),(432,120960977658043),(435,1360145915297783846),(437,76170997447705630625464474),(438,8707921672960638042284),(440,1040455772025569454),(442,69823804974932690222702735),(445,4464621029226359275576),(447,120410080772283),(456,127008761110697),(457,7708172341677700124820318760296474),(458,13356005721448725102666),(460,4612208498113751007292),(461,58828033318959),(467,1053962723153895575),(475,37783396492986989851140125),(476,1085496716705767594),(479,1139539913509134509),(480,10603708438),(481,1085495067303870637),(485,517946946456313882),(486,13651540942794041221170),(490,9150666051479267647654),(495,1094501717473943702),(504,14020088512500382261301),(505,940872213216484013512659247180),(506,9298240006267967348906),(507,1121529913046040744),(508,1139544311555875029),(519,9187573052624927924434),(520,8634085152673194278943),(521,1040449725315539103),(522,8486511163792654278743),(529,851283145454321821),(531,9150688574425945243852),(532,8523413693231168676015),(536,136355885326525),(537,139100906021032),(538,3539006),(546,1751930493697449994),(547,13651153631026661179442),(548,213308745809960),(549,1824007878944710662),(550,27447607302),(551,224853617901608),(552,46184588722182),(553,13208904651218371756102),(554,3481903),(555,3514655),(556,3547451),(557,927837191421509782),(558,3383583),(560,123707340349597),(561,27381104716),(562,3547423),(563,9298240005716868702286),(564,3187015),(565,12617998506),(566,3350823),(567,522480785270915134),(568,7626800098753644282063944331755574),(569,136351656902713),(570,396364600662540310),(571,32438948806682),(572,3547439),(573,4612231017211466842174),(574,8302021240799134081227),(575,3088695),(576,3449143),(577,3547447),(578,1294362),(579,32989308665882),(581,13872496542762679066649),(582,1288077325875011610),(583,279253966913945622),(584,1135043461982617789),(585,222108463186019),(586,222659494027357),(587,34760417753075723381891134),(588,3959676957),(590,846820506821127387566534443087),(591,10133946399),(592,5973401625),(593,100954161428872561898938438),(594,3514703),(595,3187027),(596,416),(597,517946396431958042),(598,940939013525403965817992208413),(600,3514711),(602,3383643),(603,1085494515534741673),(604,1094503914618085530),(605,1974392),(606,3514715),(607,1053962723153830042),(608,1085496717980950733),(609,11585118278274758623261),(611,963870386419859479),(612,1058448728715903022),(613,1589839395187032124),(614,11437373169657520209951),(616,36573880323514957748928556),(619,50031940296735),(620,133605160050847),(621,3449191),(622,3481959),(623,1139539913509036205),(627,1053962723153895598),(628,1058448728514699406),(629,66194370657973198062600214),(630,3481963),(631,428),(632,118207567044691),(633,133605428519071),(635,136351858401432),(637,8486322025807343861928),(638,1135037413930401981),(639,1842038771873669164),(640,8302021208909202776206),(641,16711942350),(642,2040014),(643,127006881923177),(644,1053945129088696474),(646,1094503917571063974),(647,102816753819802),(648,986375740105891990),(651,128657021952174),(653,4612231017210392854588),(654,32989308600346),(655,1094477526070542490),(656,10551947485560401289245),(658,53332488683582),(659,1139514622124327080),(660,73148646198826344638726174),(661,3440702),(662,4464503913093844582425),(663,103366957998188231465033759),(664,96768433111086),(665,1058469622188728479),(667,1058448729051619482),(670,1062978719843836079),(673,1094495670428696791),(674,8634085150470546735193),(680,1099011915513651410),(681,2072672),(682,1135030266030686301),(683,1837662170403053656),(684,7261716728910819167369514036420638),(685,10552375366559811977271),(687,133606435250331),(694,8043600154838469697559),(699,8486434619096563007647),(700,1094495120403980438),(703,12987070844371909402653),(704,138553095626840),(709,93696215411453014768295958),(710,12483739711),(711,118208238706845),(712,12618117929805699014681),(713,73450766923757856256327884),(724,9298140911124588765262),(728,111829881547431942942285874),(730,1121496924475826326),(733,12550840477),(734,1117015867252736089),(735,76171182126839191989092411),(737,119857237205085),(738,1080983771161567322),(744,129206173802669),(745,8855473083357954695207),(748,14020088509751536082989),(752,1135039055814991951),(753,4161003542),(755,47832916811801),(756,118761685926041),(757,9150621011629736509529),(758,4464634531777159290905),(759,16712073422),(760,1094503917638443206),(761,109412398870107956041179215),(762,7785070982493259423769),(764,4464634545523806371902),(765,2892063),(766,3506238),(767,139104529899677),(768,118209782366374),(769,3383358),(770,544999332492329016),(772,1040455770481967273),(774,4243233078742872473638),(775,127008023109834),(776,9150666051479267893455),(778,1058448728514674830),(779,1288059733152096281),(780,1974368),(781,133605831139515),(782,131956429242426),(783,1966177),(784,1094503364862263450),(785,2072800),(786,253),(787,3911169165217732329512),(788,9150404784419448447030),(791,6899884020519520125071),(792,378344153630998568),(793,120960977617055),(794,972895727079022663),(795,2809918),(796,8670987648019868377263),(797,1135043461982617785),(798,1139531116342124698),(799,121504357154906),(800,1044962122311065775),(801,100617193595030),(802,37783396492990289057349692),(803,1139513522008596634),(805,544992735422562360),(806,3514721),(807,3481935),(808,9150548930945954291766),(809,11621863147636018077725),(810,3416379),(811,14631256222),(812,11437499272096421175318),(813,119311374598343),(814,87971601817753),(815,1094495120471548054),(816,1094498968963555482),(817,3449175),(818,7933045805483725889684),(821,13872496542763753201720),(822,128658296430691),(823,1040432131183337622),(824,9150593984536427307062),(825,2892119),(826,972895731106177048),(827,26038927436),(828,103366643802285),(829,123707608785049),(830,842269349196808334),(831,120411020517526),(832,1013431422864801934),(835,1835087),(836,932341340804694166),(837,932346290217803935),(838,118210050654367),(839,1094504467595583658),(840,120410952958111),(841,3416411),(842,9298276039463032750258),(843,1094503917571162290),(846,1085494517078286505),(848,1040432130981970062),(849,16175120567),(853,129207314800838),(856,102816686727321),(857,968361341596418201),(859,118211594494102),(860,234211372563513350),(861,120410617782426),(863,9298275992726473170974),(865,1053944579131490446),(867,1008927825250754712),(868,990912328639144095),(869,16107815009),(871,414381199000584218),(872,120410617757855),(873,120410953302203),(874,1053962723153674399),(875,124807925784691),(876,120960977617083),(877,103915594293390),(878,1035927981598785678),(879,3416427),(880,13355960682153647882282),(881,4612231017210124419128),(882,8264857503134874009750),(883,100616052662426),(884,1058466323049865370),(885,113810124955694),(886,3407934),(887,14020520895449146466411),(888,129207382008015),(889,14765744330),(890,3473470),(891,8597218666330316988586),(892,85770296074299),(895,1966159),(896,995413729243398294),(897,972895730905194646),(899,1843406),(900,1094495120404332698),(901,68010157995616555272192150),(902,1013429223841546390),(903,123709890977992),(904,1035930730914758806),(905,12618090910408166268950),(906,1094501167718318230),(908,123703447691379),(909,4243233078743140909098),(910,3948017612972844769342),(911,113813010899103),(912,932353986262294695),(913,123703179255923),(914,4612122917624525439038),(917,120407194779790),(919,1121520016703504534),(920,986391685037965471),(922,1040449725517127830),(923,1013413832088191132),(925,1040455773099507878),(926,1139539913509396685),(927,1139539913509298381),(929,4612208495364301086808),(931,3247018815224600059926),(932,563003285842886718),(939,1094503917638443174),(943,109412029908191688335450154),(946,8707921672962785788108),(948,614090803558139179633424580781),(949,127008090284239),(950,3210111814629971255306),(953,133603012305055),(954,120960976576539),(955,1094501717474140319),(956,1099011914909573335),(957,1008893738108059706),(958,1085496717980852429),(959,76171292834334579537576138),(960,12618009843415447429145),(962,1040451924875927702),(963,114852565094406983399596124),(964,10671595673),(965,1085494518957662409),(966,8966203116541158547657),(967,76171477315286115515269330),(968,1094504467595583690),(969,972895730301067417),(970,1139544311555596466),(971,481917599077490714),(972,9298167934925336166493),(973,157236001693727),(974,1288077326344773657),(975,133605831172279),(976,118761684885527),(977,2039905),(978,120960977158219),(981,121510733349021),(982,120960977617053),(983,102816619479190),(985,16376553698),(986,129206509478086),(987,1044962122311327951),(989,1040451924875927757),(990,120960977592525),(992,127007486197961),(993,1058472920723677391),(994,14020088512500852293692),(995,133605361270971),(997,133603213525146),(998,129207314800733),(999,133605428519069),(1003,133603280773274),(1006,136901412266038),(1007,1058448728716075162),(1008,1094503917571096746),(1009,1842004685268148230),(1010,102816485294234),(1012,1058449279075868826),(1014,67706635011892872198930580),(1015,120407194804366),(1017,1013412731167154318),(1018,113812742463647),(1019,8670987648019868508330),(1020,1058470170803527855),(1022,133605831172283),(1023,1121529913046163637),(1026,139098825031710),(1027,1139531116342476954),(1028,8523382168583801094294),(1029,1094495120403939478),(1030,1135011021960085660),(1031,103366643630231),(1032,846779544954421390),(1033,118208171557006),(1036,1094498968963571890),(1037,1139544311555645621),(1038,1040432681274695830),(1040,1040455773166624934),(1043,8523413693780991590574),(1044,1666447868322136114),(1045,129204025663563),(1047,11437499272096421175334),(1049,1040451924875493526),(1050,120410684514446),(1051,1040432681274695831),(1052,12349530278),(1053,129207314800782),(1054,14161477815),(1055,103366643867802),(1056,8486511180284925698087),(1057,16376553623),(1059,16107962574),(1061,1080987069697146934),(1063,1085496717980590253),(1064,1080987069696950302),(1065,1966304),(1066,1080977170870575134),(1067,986391134678106271),(1068,1013397337601654926),(1071,1687665),(1072,139100771688618),(1074,102815008759950),(1075,119853948723275),(1076,1687649),(1077,1835214),(1080,132503232192687),(1084,1121523315976298665),(1086,337599989592382756699835463724360445288590),(1087,8892398125847945208020),(1090,103367622207080622914215958),(1093,133602945056927),(1094,13356577678601401155626),(1096,11585118260681968443421),(1101,88521357631567),(1102,1974396),(1104,9298240006267967250602),(1105,120410617364555),(1108,842274846889312426),(1109,1139513522210095258),(1111,1135043461982658745),(1113,1099011913835569335),(1115,9298240006267967332527),(1117,224308761469021),(1118,127005942538415),(1119,1085494518957334697),(1120,129205234262189),(1122,133605428519099),(1123,1914089222441812010),(1126,1751932692720738310),(1127,1058466322848276639),(1128,8670987648569691291822),(1129,166033436925999),(1130,129206173704365),(1133,101167352111273),(1135,9298276025712023183453),(1136,103916399558813),(1137,9298001285247925452954),(1141,1966286),(1143,74962256293718162583183510),(1144,120411020517559),(1145,1035946124346056878),(1150,118761349890134),(1151,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec12888f110cd 0x2c2cf80d30b2a 0x2462b9809b0406 0x20842ae879d0b2d) (w 0x11943278091001a 0x105c29c84350dea 0x34c000804f0352 0x22f4005835d0c82)) (q (w 0xd741c8801b0ae6 0x2c06986c30016 0x203c0c8404f8ae6 0x13c08181c3038a) (w 0x2c1ae864101a6 0x11c1e0404f8ae6 0x19bc048c02b0002 0x165a027c573009e))) (q (q (w 0x34410855d0bce 0x6a429c82630b2a 0x59443885a107aa 0x4cc048881d0cde) (w 0x41ae804f0d42 0x13e005857301a6 0x13c0ae849f0cdd 0x42b9800d0aba)) (q (w 0x13c44580108123 0x246048857301a6 0x4fc32180e9106d 0x24409b86a1022e) (w 0x165a04dc57301a6 0x1804459855d0bea 0x169429c86c3008e 0x10f40b781a10cde)))) (q (q (q (w 0x22f409e80b902a2 0x1a8409b81170136 0x15cc06980010122 0x13ba005c04f0016) (w 0x1a42a7409188ae 0x3a611181b88137 0x3bc17b86ef0399 0xeb41ca83970446)) (q (w 0x45e0ec851a820b 0x17ca08fc3e90731 0x764243413f869e 0xf2c1708342829f) (w 0x5461f481490a36 0x19da0c3c50d0b45 0x30a0c6c2fd05fe 0x20642d140c381f2))) (q (q (w 0x65615085428323 0x9cc29f82bf0b8d 0x174a0d0c2a70552 0xb429c41a584d6) (w 0x6e63cd8596835f 0x12420f7c3e50b45 0x1f2c2d1426b8532 0xaf638a85a28533)) (q (w 0xa543eb842b0921 0xb860af814d07c2 0x168217cc0370bc5 0x47e2d3859f023e) (w 0x17e1c680ed00bd 0x3b613983e908dd 0x15421c8c4530b41 0x6aa1ccc78f07fa))))) (q (q (q (q (w 0x1a3c2d141ab8276 0xa0e14185a2873b 0x168a0abc1570b45 0xf842d143a187f6) (w 0xf561f185a28783 0xffa1abc3570b45 0x57c2d143e187a2 0xd761e8835c82bf)) (q (w 0x168a13fc27f0b45 0xa1c2d142898512 0x5760ae85a2850f 0xd6a1f1c7090b45) (w 0x19842d1435b87a2 0xfee3c785a287cb 0x168a1fcc3f90b45 0x17c42d143fd8f1a))) (q (q (w 0x105e3b985a287ff 0x168a14ac2950b45 0x1ecc2d144538f22 0x127e3e385a2890f) (w 0x168a257c7cf0b45 0x1ffc2d144f98efe 0x144e3fe85a28a1b 0x168a2a1c7d70b45)) (q (w 0x1de42d145d38d2a 0x179e3ca85a28bc7 0x168a2f8c65f0b45 0x206c2d145f39016) (w 0xcce19985a28beb 0x168a2fbc8430b45 0x23142d146018fc2 0x15462a885a28c0f)))) (q (q (q (w 0x168a0f4c1e90b45 0x5342d1460b8f3e 0xbc617885a2829b 0x168a0aac1550b45) (w 0x13642d145938b26 0x184e31085a289b3 0x168a279c4f30b45 0xfdc2d1451f8a3e)) (q (w 0x18863ab85a287ef 0x56a047c08f0b45 0xf440e0415b87a2 0x46608c85a28383) (w 0x36a294c3d10a51 0x17fc2d140db87a2 0xc4e18985a28bff 0x168a30dc61b0b45))) (q (q (w 0x157c2d145798af2 0xf7e1ef85a28abf 0x168a150c2a10b45 0x1e42d1462b8eee) (w 0x12e625c85a280f3 0x168a13dc27b0b45 0xd242d142cb8596 0xb6616c85a28693)) (q (w 0x168a0b4c1690b45 0x222c2d1440f881e 0x87610e85a28c5b 0x168a027c3d1009d) (w 0x6542d143d18d2e 0xb8617085a2832b 0xcd21ccc3990b45 0xca219ac0010612)))))) (q (q (q (q (q (w 0x1aec3858297085e 0x211a14bc361010e 0x1b5c386813310e2 0xa5c31c82b5055e) (w 0x8c235868d0d12 0x12403e87e503a2 0x15405742978b3e 0x5c40428737055e)) (q (w 0x4242cf45a3804a 0x40c2d14297852e 0xa640af8543050e 0x1f4024868d052e) (w 0x2140b88028852f 0xabc01280550536 0xa60f98598804b 0xa1a02ac0250395))) (q (q (w 0x1240ba82850052 0x5d4014408580fa 0x57c02a402980fa 0xe3c04282370052) (w 0x1243468689052e 0xa1c012402980fa 0x124346815f0a86 0x56431787ae804b)) (q (w 0xa402480a30aea 0xe4c0df402980fa 0x156034830903b2 0x1542a7889b0b1d) (w 0x17f425e86030a32 0xa42c486ed0caa 0xbcc1a2859a80d3 0x80c128822304c2)))) (q (q (q (w 0x1a4414282b5055e 0x1294034859900fe 0x12420985950bfa 0xa42d3858d0b3e) (w 0x21603f883280d3 0x104c2ca870d0d0d 0x194c26141bf855e 0x7cc44d854e83e7)) (q (w 0x6fc13682870292 0x16242d3809d00a6 0x14e20985950052 0x193439783050b35) (w 0xcbc15b84890b4a 0x153c0a482af0986 0x14c038855f0042 0x16242d380850b32))) (q (q (w 0x14e03480490052 0x231a034c4ad0a9d 0x16bc042c6f5069e 0x165a0dfc0010b5a) (w 0x4bc1cd41f38c1e 0x15d40a481c0825f 0xa5e188811684c3 0x108214dc0a908e5)) (q (w 0x9161f487c5048a 0x24a179c6370e25 0x7c1ea434580da 0x5ae0b581ac803f) (w 0x22da0d6c31d0f49 0x40c27d439386ae 0x26c2cc439b8166 0x5fc001817c8137))))) (q (q (q (q (w 0x53400d85f28007 0x138c070417d8322 0x6463ee857c82ff 0x1b8a244c2730415) (w 0xbcc2e485c70336 0x5dc1a144ad8062 0x9cc17983e90dc6 0x14d429f85490a8e)) (q (w 0x130e30a835c82ef 0x173a27dc2730f01 0xdd4065453591be 0x85c454807a8197) (w 0x5421980e30dca 0x4cc039800d0036 0x42430a87df0fd2 0x10e403e80cb06ba))) (q (q (w 0x1ce2b984370876 0x1f403dc7e50171 0x4c4293881086eb 0x1cc067807d06ea) (w 0x4c440840738ae6 0x1b1a219c07d08d6 0x28431987310d02 0x1f4051801d10ca)) (q (w 0x8ac2fe4527801a 0x6c293859904e6 0x3403e80a30056 0x165c3fa82030002) (w 0x8ae1398342801b 0x149e084835d0e75 0x110c0fe83e10831 0x38c053865b042e)))) (q (q (q (w 0x2e4438809d01d6 0x1f7c3f2836b0036 0x1cec1ae807d1152 0x149c0398133001a) (w 0xc2428d40e3801a 0x3ae2d385990a9e 0x38c067813106e9 0x166441a86c881c7)) (q (w 0x153c28d82fb0612 0x74c0ef85a70b4a 0x22fc42941338002 0x1fcc05c84e906ba) (w 0x1692099c13303d6 0x10cc30a411f823e 0xf86096847486eb 0x42cb88650b7a))) (q (q (w 0x68220cc37506ba 0x123c0a08731025a 0x198c23983e10ca2 0x27a096c5970a56) (w 0x420c812d0152 0x36a04fc37506ba 0x36e05180610102 0x165c06d802b013d)) (q (w 0x4cc21983750002 0x1ce03980e3001a 0x27e039800d0a09 0x27c06984c30851) (w 0x362b9800d01c6 0xd0a04fc6f90b4d 0x9cc1e58051083a 0xeb404240518292))))))) (q (q (q (q (q (q (w 0x27e04f858881b7 0x15ea071c1a51081 0x12b42be85870e92 0x162a096c00102ee) (w 0x10c41ea41338062 0x80414e819482ef 0xd5c1fe84c10bc6 0x6961ab88d0832b)) (q (w 0x2e214ec2cf0ed5 0x4242fa83bf0c12 0xf42167c3570726 0xdd6344801d0036) (w 0xc4c02583df04f9 0xc4e33981d484fb 0xe9209bc13d026d 0x121c11a84270e42))) (q (q (w 0xe340fd81fd09f2 0x39c220843f0876 0xd5c1b8818707fe 0x2dc21d85d281cf) (w 0xd5c16c810b02ba 0x10fc0c380e701a6 0xe360ae8294830f 0x92443f8427090d)) (q (w 0xe3421f8187073a 0x39e1ab83ff01ce 0x180410082110469 0x61e07383570492) (w 0xf1c45081350ed1 0x57411a82530882 0x39c1248601073a 0xd5c0c3829503fa)))) (q (q (q (w 0x80209ac43b087e 0x85a0c3c211045e 0x8d621f83fb050e 0xd5c0c3876503f6) (w 0x61e229843b01ce 0x10fc0ae815710f9 0x1d94220825302be 0x61c0fe81ff052a)) (q (w 0x4d4073835708a6 0x7f622084f8830f 0x61c1cf843b03fe 0x8d4073438d826a) (w 0x7f2073c38d0876 0x61c1cf843b03f6 0x10fc20041fd826a 0xb2416c80d5016a))) (q (q (w 0x121c100843b0262 0x7f4073825706ae 0xe3409a8187073e 0x2d41c3840081ab) (w 0x8d41fb81da846b 0x1df406a848706e6 0xe340fe820101ce 0x4d421d81870236)) (q (w 0x33c09b40d586ae 0x46e211815481cf 0x4d61b2863507b9 0x1ea09bc2ed0e01) (w 0x1ee08484e90cfa 0x1eda0c3c23307c5 0x1e120edc76b0442 0x1c422d404b8096))))) (q (q (q (q (w 0x1cf415041fd808e 0x84a110c3570be2 0xaba109c2010542 0x33c05c4235850e) (w 0xabe21c82ef06da 0xb260fd843905dd 0xb2405c8385108d 0x7bc0ab82af0c42)) (q (w 0x10dc143861b03d2 0x9241de8453045e 0x88410980d503f6 0xfea0f4c35707f2) (w 0x84e1ab828704f6 0x84c11a8287081d 0x1ed416a41e983d2 0xe641d085508427))) (q (q (w 0x8d600082f88443 0x1912124c4150b71 0x6320ecc31103b2 0x149422b8345088a) (w 0xf1213dc0010bfa 0x2cc09e83cf0872 0xb260f188c0855f 0x49e00081270ae5)) (q (w 0x4306817b0551 0x49e09181268553 0x430142ed81de 0x34e069862c85df) (w 0x22ba17cc04903d1 0x5741ea83490c4a 0xd2614384d9082e 0xdb600080c50265)))) (q (q (q (w 0x4a21b9c0010c09 0x404a41298002 0x24e0008092812b 0x60a0c0c0010301) (w 0x429241838002 0xe360008724870f 0x1d221c9c0010dc5 0x424743998002)) (q (w 0xe7e000852c873b 0x14aa1d0c0010869 0x437a43bd8002 0xf16000871c877f) (w 0x125a04bc001012d 0x423743c78002 0xf8600085f887bf 0x1c6a1f1c0010a35))) (q (q (w 0x41bd43f78002 0xfe6000864a86f7 0x11ea1fec0010d9d 0x410344018002) (w 0xc1e0008306840f 0x13aa114c0010451 0x41a1440f8002 0x105600085ec8687)) (q (w 0x135a046c0010119 0x40a844178002 0x3b600080ec82a3 0xa5a075c00101d5) (w 0x406d42978002 0x45e000811681b7 0x212080c0010201 0x408f40858002)))))) (q (q (q (q (q (w 0xe0008002823f 0x1d1a028c00100a1 0x409944198002 0xd1600083448267) (w 0x8aa179c00105e5 0x1dc28f40018002 0x8ae232809480ef 0x150a20ec02b0555)) (q (w 0x137c0c4442380fa 0x109e03e807a8313 0x1ca029c17500a5 0x12642a740738052) (w 0xe2c1e144298b12 0x36605980d88717 0xbd21e1c4790251 0x11e409344318506))) (q (q (w 0x23541c544338742 0x183c085843d0166 0x42e11781fb0772 0xe7427783d305a5) (w 0xc60cd8031082a 0xb4e1df84550251 0x1b0a114c3ad0451 0x24a06cc10f01b2)) (q (w 0x824277410f80c2 0xd8c1ec4209840a 0x133c232809286c7 0xe7601682aa8717) (w 0x16221dcc4a30b89 0x10021e9c59900de 0xb0433b44158602 0x115c1a2844504f6)))) (q (q (q (w 0x9c100427b89de 0x5bc0b283d4804f 0x5be197854e82cb 0x5b61c9816d0cb1) (w 0xf62197c02b0301 0x7a1a2c1990c4e 0xadc3b5401f850e 0x2860508572886b)) (q (w 0xff604b87a107f9 0x752229c25b04f5 0x24183445b85f6 0x5240c14007800e) (w 0x40e08185728013 0xcc62cd83310ab9 0x15ca115c22b0965 0x78c0aa407b80f6))) (q (q (w 0x17ec1a0411b8236 0xb3e167857288df 0x632003c0070125 0xe1c258848908d2) (w 0xbec1c3447589de 0xc2c0fc827888f7 0xef41c386630482 0x9063fc857283f3)) (q (w 0x15f213cc3990a91 0x11fc4174487846a 0x221bcc379081a 0x4ec1cd4009806e) (w 0xe6e24385648277 0x16ca206c4cb03a9 0x147223fc25f03aa 0x7a42cb448781de))))) (q (q (q (q (w 0x165a0f4c02b006e 0xe0c1ff4435886a 0x57414a82010422 0xd9a1c1c3570efa) (w 0xde21b3c3770176 0x20843db82b70176 0x111422443798ed6 0xaec3b5859687ff)) (q (w 0x22432b4489856e 0x105e20b8598891f 0x188410f802700bd 0x5fa013c2a106ae) (w 0x18411f405f892a 0x1eac04f864482ff 0x45210fc6f105f6 0xe1c2d382c107d2))) (q (q (w 0x146417b82fb064e 0x8fc214833700c2 0xa862d28589071e 0x123a24bc2350b2d) (w 0xa861e4859b0542 0x8341f5826f07bd 0x135424d846306a2 0x129412880050fc6)) (q (w 0x8fc19e825b09de 0xfc33f420d8b2a 0xcc424b82d5007f 0x8c4106804f0aea) (w 0xd7c04482a10446 0x16942c4838f091e 0xc2c3b6420d8b36 0x96c1c381f900d6)))) (q (q (q (w 0xaec118c595047e 0x10e40ca85a70b2e 0x162424782df041a 0x166c365859b0b4a) (w 0x169c15d821e832b 0x1f0c3e084390b2e 0x11ec378420d8466 0x16943e185970576)) (q (w 0x65624781950b36 0x87e1ab860b091d 0x9be1ab855f07c9 0x8cc37887c10e1d) (w 0xd4439183de8543 0x94400287e309aa 0xbd417b826d0446 0x13bc030831d094a))) (q (q (w 0xd7c19e823f0852 0x16240ca848f071e 0x1f12002c5950b4a 0xc7418d863f013e) (w 0x94619f82df05f6 0x224413687ad0a9d 0x94421d85a7088e 0xe8428c81b108b2)) (q (w 0x123c0ca8337077a 0x16242ba81490b4a 0x87c002c005009e 0x15d40f48302843f) (w 0xa840448005043e 0x177a002c48f032a 0x13a0cac1d508fe 0x7a61d0847911a6)))))))) (q (q (q (q (q (q (q (w 0xc7c2a782970b4d 0x7542cb878b0f56 0x155a10fc58905f6 0xc6e12d84630582) (w 0x102441780df0005 0x30c18d846d09fe 0x22740a483e90bb2 0xef424081e90aea)) (q (w 0xbbc262850b0a32 0x16242d2859f0b2a 0x166c365835f000a 0x88c3af87968007) (w 0x3e4403832300c2 0x1eb40ee40c384da 0x844151826d0186 0xe1c10f83670406))) (q (q (w 0x11e426284b10dbe 0xbbc27784a90576 0x13c02585970742 0x30e2cf858906ba) (w 0xde423987bb05a9 0x11940dc80df8ed6 0x141ae848f0742 0x15d42d285890006)) (q (w 0x15d406f85a48373 0xc06181b881bf 0x166c00285a5091e 0x184218400390a6) (w 0xac1c3809705f6 0x1dac14182b70e6a 0xd418684508187 0xcf41c3825b00c6)))) (q (q (q (w 0x11bc0f64063847e 0x1adc2c9802b056e 0xbec3d58321064a 0xf020dcc283095e) (w 0xec41f38397069a 0x103a0f4c0f50bb2 0xaec10fc09700c2 0x153a151c0370507)) (q (w 0x10e40dc809f03e2 0x3e42cd848f0006 0x2c002859f0b12 0x138414880e08373) (w 0xd428588cd062a 0x96c11f8231070e 0xaec03182ab05de 0xd7c1e481b90b2e))) (q (q (w 0x1624001848f05be 0x2c2ca859b0b4a 0x1bca031c59b0d96 0xc1c326822308b6) (w 0x165c305834d09de 0x2c07c80630096 0x16942c4848f0006 0x12e2cd80050b3e)) (q (w 0x18e15580330899 0xc06182a30b2d 0x12c2ba859b0b4a 0x1104001c48f10d6) (w 0xc6416685928097 0x4bc00540c3862e 0x6e600285890b3e 0x17c20d7c1af0555))))) (q (q (q (q (w 0x13fc12e41f185a2 0xac15b88fc8463 0x8c432c8393099a 0x111c0eb828d04da) (w 0x10ec2d3811f0f0e 0x16942c480030292 0x14642ba85950b3e 0xef40d8848105de)) (q (w 0x12c2d081b9000a 0x6be0d785748097 0xac01b81f10b2d 0x15d402581af0556) (w 0x12e0dc8003091e 0x1dac061847d05e1 0xd7406f84968187 0x142c4848f0096))) (q (q (w 0x125a06fc1b90aea 0x12c2ba80df0186 0xe0dc8003091e 0x452025c26d01d1) (w 0x146418083990582 0xec41cb40c385de 0xbdc1e940df81ea 0x1aac20b40e980c2)) (q (w 0x136c2d283910406 0x11da07ac595077a 0x3bc2cc83d305d6 0xe8c1d282230466) (w 0x45627784bd0b12 0x97c2ca80f50486 0x16842c4835b0b36 0xbbc27a859d0b4a)))) (q (q (q (w 0x169c21d8003113a 0x18f402580e881eb 0xf4c032854f064e 0xef40d8858900c2) (w 0x167c04984a90dbe 0x13bc22b80f50cda 0xf8a025c0030b4e 0x9b40db82f505f6)) (q (w 0x6c41f483df07b2 0xbd2074c061077a 0x108417d81b7079a 0x3d603083e90802) (w 0xc6c03180570ae9 0x3d41d581150b2a 0x16241ad806b01d2 0x1464262804b0b4a))) (q (q (w 0xc1de81b105de 0xda4101879280c7 0x2c427f80dd0aea 0x165c24a88bb0a72) (w 0x101c15b82bb058a 0xc2c0eb84d10812 0x100421083f1061e 0x146428583e90b12)) (q (w 0x1ae1de84db05de 0x30c2cc80630125 0x115c2d2804b07d2 0x18641e4838f09de) (w 0x13fc026857480c7 0x99416083b508c6 0xbbc285866b00d6 0xc2ce85a107c2)))))) (q (q (q (q (q (w 0x1ae2d2804b07d2 0x67429c80ab0695 0x153c07a83b3076a 0x16241e9806504a2) (w 0xef40d882ef0a32 0x1ac049859b056e 0x18c2d083e10cd6 0x169402583e90b3a)) (q (w 0x13bc22b82ef0a16 0xa3412240638006 0x1bc03281b707c6 0xf7c130804d0126) (w 0xfa403181c10cda 0x169402582ef0a32 0xc27784570b12 0x13614f82008097))) (q (q (w 0xff2031c7cd03a9 0x1ae1808399056e 0xc12037c41d0be5 0x1a4c26282e709e2) (w 0x24c180845f08ba 0x3a60b280b88163 0x3d616a87030401 0x45612b822f0449)) (q (w 0x596247804b00f1 0xdc0cec60b0ae9 0x5f42cb82bb043e 0xd64025848f0b4a) (w 0x153a0d7c1650006 0x18403282f5063a 0x8240d6854e836f 0x165c049806100ca)))) (q (q (q (w 0x16742c4859502fa 0x1320d6c4ef08ae 0xbdc29c822d0156 0x9b413f831d0656) (w 0x18403281b70a9e 0x12340ce404d8b36 0x6b40be8597009a 0x115c25881af0b36)) (q (w 0x123c0b2835909de 0xc02585890b4a 0xba441584248097 0x211c21e804a809b) (w 0x5960d388da80cb 0x15020cec3050b89 0xadc16b856d04f2 0x6b6136820a834f))) (q (q (w 0x6be05d850707f1 0x4d40b1837d0d71 0x6c426d81bd07b2 0xac1d08459077a) (w 0x6de13283f2826b 0x69c0608535070d 0x58c09a8449056e 0x44c07e83d9088a)) (q (w 0xf2c0a484ab069e 0xcc1de81b109b6 0x125a016c097005a 0x1be11f806100de) (w 0x83c16a82ad01e9 0x75421a40978402 0x3d6277864d070e 0x30a07ec12b04cd))))) (q (q (q (q (w 0xbec279411387d2 0x4d615d81d88257 0x14d415d819d0bc1 0x5b20b1c1950b52) (w 0x165c1a884d509fe 0x41ec81d704da 0xd7c1f48151088e 0x6c41d084830292)) (q (w 0x16a40ea4001877a 0xe2410041518b66 0x134c1a9830682db 0x7e424a824f040a) (w 0x13bc32682bb03aa 0x6761cc81f8832b 0x69e119871f11a1 0x6e615b876b0bd5))) (q (q (w 0x17c20dec71f0ae5 0x1bc42aa41d98092 0x13bc326834105f6 0x152427d85c883e3) (w 0x9b4451830683f3 0x8261de81b107ba 0x82e3c0849d0a75 0x10220dcc1b90b79)) (q (w 0x5241f4882f06c6 0xc615f8030841f 0x15ca066c0cd0ae5 0x48c00941098212) (w 0x3e091800e8027 0x43209ec13d0ae5 0x4e42b9410d8246 0x4c609885728273)))) (q (q (q (w 0x15ca067c0cf0ae5 0x48c28b421f8db6 0x8b634e8572844b 0xce2118c6dd0ae5) (w 0x1fd42b942438246 0x93e0918370848b 0x15ca128c123104d 0x18e42b940998132)) (q (w 0x996427857284bb 0x15ca133c6890ae5 0x8e42b942798d16 0x9fe33c85728473) (w 0x23ca146c8bf0ae5 0x48c46842918246 0xa8e0918710853f 0x15ca156c5370ae5))) (q (q (w 0x21e42b9415582aa 0xb560918508859b 0x15ca173c1230c25 0x1fa42b942eb8dee) (w 0x6260c4857285e3 0x15ca17bc53d0ae5 0x48c273430789be 0xc3625b85728617)) (q (w 0x15ca088c1110ae5 0x109c2b9430f90e2 0xc5e2bb8572862b 0x15ca18cc4b90ae5) (w 0xdac2b9431f916e 0x6ae0d585728643 0x15ca065c0cb0ae5 0x4ec2b943238826))))))) (q (q (q (q (q (q (w 0x14e02985728277 0x15ca014c0290ae5 0xdd42b9407380e6 0x39e0738572864b) (w 0x7f208dc11b0ae5 0xabc2b941fd8246 0x34e0698572855f 0x15ca085c1230215)) (q (w 0x233c2b940d981b2 0x48e09181a4864f 0x6ea0b2c1650ae5 0x65c1a280f103ae) (w 0xe4c24184590362 0x65e0a483a1077a 0x75c0f4814106a9 0x6be10181ae834b))) (q (q (w 0x25a0ddc04b0ab9 0x12411780978596 0xb142cb8539037a 0x16642c081130576) (w 0x6f62d3838f0222 0x16040f88075030d 0xac04b8539058a 0x166c10781810216)) (q (w 0xe8424182ef0a16 0x16242d383bd0362 0xa7c2cc4181818a 0x61e1c7835b0226) (w 0x11cc021810b012d 0x1602085c1750302 0x42c2cb82bb00c6 0xbbc26281bd030e)))) (q (q (q (w 0x167442983c90376 0x42e31185a70b36 0x1664239803b0a21 0xa5c089820f0a9e) (w 0x167442983c9071e 0x120c177850b0b36 0x169c1de81b10742 0x6ec0ba85890c46)) (q (w 0x12602482bc8077 0x165c0a582bb0339 0x6ec01d80490303 0x42c31185a70b36) (w 0x12621d803b8b4a 0xafc085c4d90b2d 0xadc053865d0a72 0xc24243804c830f))) (q (q (w 0xbbc28c85990136 0x1362a784ef097a 0x14e415f81d90b2d 0x61c04f804d030a) (w 0x142c1bd820f056e 0x6c41d0848305de 0x6762d38589077a 0x61432e809f0099)) (q (w 0x169c0ce84730536 0x6ec01d85890b3a 0x110402485a102ea 0x156a01dc5a50076) (w 0x1a2024c3a108ca 0x69c0508599014e 0x214a026c5a70b12 0x61601d8069887e))))) (q (q (q (q (w 0x6762cc83d300d5 0x6120d3c06d0479 0x157201dc03b087a 0x4442ae4185846a) (w 0x75e193855c837b 0x11d20ecc3230ab9 0x16942cd85990576 0xec0f8c35f03d3)) (q (w 0x140eb8597049a 0xec00281d90076 0x7663c4853883af 0x75c423420f8a9e) (w 0xec002855c83af 0x8bc21d8052845f 0x217a11ac1d70076 0xe7c29c80a90142))) (q (q (w 0x16842d281490b2e 0x8d40eb822f0b12 0x1c603886b283af 0x120c32c878903e9) (w 0xfa415d840b0a2a 0x10e402985a70b2e 0x1e24239423582ea 0x8d62d28175046a)) (q (w 0x14c2d381350b2d 0x166c11a854f0872 0x16240eb803b0b4a 0x4d60eb8441045e) (w 0x75e031823303e5 0x211c12f806303d1 0x18e2d0859b0b4a 0x7ce2e180f50d95)))) (q (q (q (w 0x9b418e807505e9 0x169c00084470b32 0x5242ae838f0876 0xef40d885a510a6) (w 0x601d80050b12 0x53c17d87750b31 0x169c0b78117088e 0x6c4000854f0876)) (q (w 0x16240a485a5077a 0xfa40cb400190a6 0xadc33a40758b4e 0x111c0cb848b04da) (w 0xe3c21c85a707d2 0x142c0a4803b06be 0xef40d88589066e 0xaec21c8074822f))) (q (q (w 0xd7c1c781170b2e 0x16942c48001026a 0x166c01d80050aba 0x1d4220800080eb) (w 0x1417c855c8003 0x179a03ac03b0002 0x33c05c82210046 0xd5c21c83070196)) (q (w 0xec002855d00ea 0x6b42a840758002 0x63425883e708d2 0x1664277838706e6) (w 0xd5c1af824d053e 0x166c21c88470576 0x157403a82f90b2e 0x32e01d8001000a)))))) (q (q (q (q (q (w 0x118c05d812509fd 0xbfc23c80a5004e 0xe840f9838705fa 0x10e414f873f0b32) (w 0xbe42cb82bb06ae 0x4002855d00ea 0x211c0ba84730076 0x162421c859b0196)) (q (w 0x1802013c43b0b4a 0x7405181310fee 0x2e419282210e76 0xa3417c855f02d2) (w 0x35203ac35704ca 0xd5c03a844302d2 0x296015840e80eb 0x166c15d80790b01))) (q (q (w 0xfea065c2f90b2e 0x157208bc26f0512 0xec00080050196 0x352002c5a5004e) (w 0xec0138005022e 0x1fc13340018002 0x26c3c081d8800b 0x169c2cc805104e6)) (q (w 0x35c00040278b36 0x14c01385968077 0x421f803a804f 0xee16b803e8003) (w 0xec29c839d0379 0x1242cb403f8376 0x10dc0dd4049807e 0xfbc06e844880a3)))) (q (q (q (w 0x123400484cd119a 0x167c336826101be 0x11940ba85a7037a 0x12a436f83a10906) (w 0xaac2b340098292 0x2401c81830192 0x165c024814900a2 0x41d08483007e)) (q (w 0x2403288508013 0x167c016815a8013 0x16742cd85a107a6 0x41de81b102ea) (w 0x14430e80090292 0x36418b40098aba 0x211c00081750dd6 0xb621d80098012))) (q (q (w 0xb42d3871904c1 0x1624004800102ea 0x166409f859e8013 0x16742d385a10b2a) (w 0x16740fb859e805b 0x41d084790b12 0x165a004c0090073 0x9340de861103d2)) (q (w 0xc21d884706be 0x10dc000800906ba 0x214c14e885e8007 0x1574025879b0b2e) (w 0xe8423280090b42 0x9c0de86ca807f 0xc00480890b36 0x162401f84ef0962))))) (q (q (q (q (w 0xe7c0ec809e804f 0xc00085a5023e 0x240298597087e 0x16240a4803f0006) (w 0x4bc2cf4003804e 0xc013c5890013 0x10ec42940038002 0x1260be819c807f)) (q (w 0x1e2405086d50b7d 0x214c2c480010152 0x1540c3854e80a3 0xafc2cb817d0b32) (w 0x14429c847306f6 0x162400183590b3a 0x169c2cf85a110a6 0x1464025855d0b4a))) (q (q (w 0x12f41d0845905de 0xe000817509de 0x1542cc81bd0da9 0x167c05487890a9e) (w 0x6bc2c840518aba 0x11cc09982bf00cb 0x165c028c0510a72 0x12c425e800300a6)) (q (w 0x13bc28c848308b2 0x16942ae82ef0742 0x214c2c481750096 0x10fc01f85a70002) (w 0x29c050400390a6 0x1624000800880ff 0x84410040038006 0x22621c80028013)))) (q (q (q (w 0x26e2d281c70381 0x404485890292 0xe8423280068193 0xc21e80c8800f) (w 0x32e22080028193 0x157402481850b2d 0x3241ac859b0b4e 0x12606580010112)) (q (w 0x16641628055041d 0x60202ac5a70b02 0xd6402a811102fa 0x116417785190192) (w 0x162427784bd0742 0x169c000859f0092 0xc2cd84bb0112 0x21a201cc0390196))) (q (q (w 0x14642cd80550222 0x12f41d0845905de 0x165c02885a509de 0x169c2ae85a500a6) (w 0x146402580390b12 0x12c41d084590906 0xbbc2cf84ef097a 0x1260ba80010112)) (q (w 0xc6c2ca848901c1 0x6642ec844f09ca 0xc1e4814907d2 0x142c262803906be) (w 0x50c24182ef0a32 0x16241d0845901f2 0x1602028c0890b4e 0x22424480f50256))))))))) (q (q (q (q (q (q (q (q (w 0x2f419740398072 0x165c22784ff0af2 0x146416f8195034a 0x50c25486df0906) (w 0xc6c1d0845901f2 0xf12029c2ef098a 0xc0416082bb04ee 0x96c02985990b02)) (q (w 0x162402880390b2a 0x169430c80890b4e 0xc2cf804b0aba 0x4ca000c0490002) (w 0xe84241819b00ca 0x201cc4ef0962 0x62ba8003087a 0x167c2d3866d0729))) (q (q (w 0x12024c5a10007 0x1a40dd4005808e 0x214c21d804c8097 0x12f428c835b0096) (w 0xe8427782ef08b2 0x13dc07280e8809b 0x10fc13c862d0042 0x11c1338859009a)) (q (w 0x214c000804b0dd6 0xfc04f811e8043 0x214c025807f00d2 0x86c12c403f8042) (w 0x141a48238809b 0x84000803f0096 0x8400580008043 0x11040cf80008043)))) (q (q (q (w 0x2c010843d0042 0x9c41ed40218002 0x11341f6814708c6 0x9a407b80f1017e) (w 0x166409480c7024e 0x16242d0859d0b4a 0xe8423c835b053e 0xfe01083bd0362)) (q (w 0x6ec023815d0485 0xfe01f80010042 0xfc013c0270041 0x110a01fc0010d46) (w 0xe642cc404b8c4a 0x122421c85a7041a 0x16942cd804b007e 0x1441c1803e80a3))) (q (q (w 0x12e013804b0002 0x9cc1db84610a9d 0x16240dd85990b4e 0x10ec16382a10b2e) (w 0x6000803f0096 0x84000812301a9 0x1694013804b007e 0x20ea010c43d0003)) (q (w 0xadc2c0400f801e 0x214a013c76b0f0a 0x6000843f0042 0x4435402191d6) (w 0x166444285388003 0x842208000807f 0x166c2bf85a68003 0x12e2a780218b4a))))) (q (q (q (q (w 0x127a028c1b50001 0x9041ad80010466 0x176a029c0010466 0x88c17d83f703aa) (w 0x41bf80230db2 0x175406d85e480ab 0x12fc0e840658bbe 0x36c2b8407f8002)) (q (w 0x27e1a785d68113 0x205fc1530001 0x77c00040c783c2 0x32e08380008193) (w 0x206cc1090001 0x20c00040db82be 0x20604080008107 0x206ec1c50001))) (q (q (w 0x724000407d80fa 0x3860e6800081bf 0x2072c1cf0001 0x79c00040e98396) (w 0x3d60e8800081e3 0x207bc1030001 0x70c00040f982b2 0x41e0f280008207)) (q (w 0x2084c1e30001 0x19ec00041178d62 0x49611280008247 0x2093c7f30001) (w 0xa64000412b8db2 0x4ce2358000825f 0x209ac50d0001 0x1443bd413f8f5e)))) (q (q (q (w 0x51e43280008287 0x20a4c25d0001 0x143c000414f8d1a 0x14602880fe82a7) (w 0x207fc37f0001 0x9fc00041599156 0x57e199800082b7 0x20b7c5bb0001)) (q (w 0x181c00041758a26 0x60e47080008303 0x20c3c2910001 0x20fc000418d8546) (w 0x6661568000832f 0x20aac1550001 0xb54000419b91c6 0x6961738000833b))) (q (q (w 0x20d6c51f0001 0x132400041af85e2 0x6260c48000836b 0x20ddc3a70001) (w 0xc2c00041bd85ee 0x70e1b080008383 0x2047c08f0001 0x46400041c59022)) (q (w 0x71e43080008233 0x20e4c61b0001 0xc6400041cb862a 0x73e18f8000839b) (w 0x20e8c3210001 0x41400041d985b2 0x77e1708000820b 0x20f0c7e50001)))))) (q (q (q (q (q (w 0x17fc00041e390ae 0x4ee09d800083cb 0x20f3c5430001 0xa40004025804a) (w 0x1ce03980008053 0x2006c00d0001 0x46c00041e9859e 0x1de03b80008237)) (q (w 0x20f9c6d30001 0xb24000407b80f6 0x806211800083ef 0x212a000c6470001) (w 0xaba0c2c597030a 0x70c35d87ab0712 0xa040b6420d850a 0xbec09587bd055e))) (q (q (w 0x8342cb85a503aa 0x36409d80c90172 0x16920b6c2ef098a 0x19941c38539058a) (w 0x165a106c2850f32 0x66c0b8820d0096 0x10e417784c502da 0x16ca0b6c85301d2)) (q (w 0xaec2b785d50a5e 0x8362cb82c30ce2 0xa4c2c3862907ad 0x12c4142820c841f) (w 0x5b411b826d09de 0x12120b6c0d90b36 0x5b60b6820d80c2 0x131415d80550ba9)))) (q (q (q (w 0x4ac17d82ef070e 0x165c1cd85970046 0x3fc09586bb026e 0x374077801b0046) (w 0x36c06c816d0206 0x4403d405582da 0xaba06ec0530106 0xc3c05c86bb05d6)) (q (w 0x4ec0f080f50046 0x37442980550106 0x10f40cf405581ae 0x15602a885301bb) (w 0x15d2081c1d301bd 0x6fa095c2ab006e 0x94c03d413788ce 0xba413680610562))) (q (q (w 0x254015822305ca 0x14642cb8465096a 0x107c15b82bb0a46 0x169c1f483010e86) (w 0xe941d483ab0b32 0x3642d2843906b6 0x2c600c80b08277 0x36409780610b4e)) (q (w 0x131418285a682db 0x165c15d879b08ba 0x4ec2cc843902da 0x5b602a88530b4a) (w 0x36409780610161 0x165c1c581d48163 0x5b42c383010162 0x4ec09780610b32))))) (q (q (q (q (w 0x169402a88530872 0x214c21e855d01b2 0xd6c0a440b18b36 0x96c13d80948277) (w 0x16942ca83a108ca 0x2c42ae85750b32 0x214c21e859b00aa 0xec41d78630812b)) (q (w 0x21406081450582 0x19b404d85a70b02 0xefc26e859d0b3e 0x1c1d88050810b) (w 0x2140608145082a 0x167c336809b0b4e 0x16641df84dd0b3a 0x254311855d0b4a))) (q (q (w 0x165a003c57500aa 0x16942c082bb0392 0x15404a862306b2 0x166c429843d000e) (w 0x20e2003c7a3033e 0x3dc09880b90346 0x1c2cd405182ca 0x2e4083815a800f)) (q (w 0x27404381d080ab 0x8c00d842d0c66 0x6240da81bd035e 0x44400340858102) (w 0x2c621c8847012b 0xcb415d87890415 0x6c426285a5041e 0xef4177826d0cc6)))) (q (q (q (w 0x165c0588095046e 0xd6c01480850102 0x72a042c59b000e 0x8e404ac13b0dd6) (w 0x2c60038029010a 0x1772060c439108d 0x7e2083c5db0226 0xf141c685550f12)) (q (w 0x9cc1078107044e 0x5440b183c90b32 0x131433185970182 0x2541de81b105de) (w 0x9cc15440c18052 0x17342d582050b62 0x3042be85cb0b82 0x2c41de86630362))) (q (q (w 0xa404280950b2e 0x1f40e64085800e 0x77a058c085000e 0x2160588359010a) (w 0x1c00286a3108d 0x16f41794005810a 0x50c133802b0082 0x23c02b85c10b6e)) (q (w 0xf7a058c029049a 0x9cc1e38365080a 0xefc0ec834f09ba 0x8142e083590b9a) (w 0x662060c5b70b96 0x173c2d580c10286 0xa400280b100ae 0x922002c085000e))))))) (q (q (q (q (q (q (w 0x103c27685450dc2 0x1fbc0f78597077e 0xa4118801b01de 0x88c015805306b2) (w 0x99c00e86eb04ae 0x1200ec0070102 0x166c00e80538a06 0x1bac03d804c803b)) (q (w 0x74029804d8052 0x10dc002401d800e 0x1c03e801c80a7 0x144023872a803b) (w 0x14407c81e280a3 0x74023826680a3 0x10f40164057800e 0x76402b83bf09da))) (q (q (w 0x14028819906b2 0x1f4029801d000e 0xa1411b4005800e 0x111c04f400781b2) (w 0x74c07481410412 0x6c42cf8065023e 0x4ac2ae401d877a 0x14e24883c080a3)) (q (w 0x10ec02bc441039d 0x10ec002406586b6 0x159c0448568810b 0x27e0e9811e8113) (w 0x26a058c06501d2 0x19404280b10282 0x1960028441000a 0x2c608f81d301c1)))) (q (q (q (w 0x165a060c15702b1 0x1940e4805180a2 0x165a083c0d906b2 0x41c09741118256) (w 0x2242b5406580ca 0x15740bf80648113 0x41e00c82bc80cb 0xfd2029c05301bd)) (q (w 0x20c0d784410876 0x4ee06c800506b6 0x196002843f00c9 0x204375850104cd) (w 0x9b4220801c8287 0x50c03f823701de 0x14040813b0876 0xfc2d2401d80ca))) (q (q (w 0x80c0fa81a0807f 0x165c05082450152 0xb401484ef0962 0x110421d83bf09da) (w 0x194002801d012a 0x7341ac8168803b 0x7600e80650102 0x74032807d0099)) (q (w 0x1362388582803b 0x14e42d2814b0b21 0x142c0918473009a 0x165c27782ef0962) (w 0x7403280050052 0x1421f80050882 0x153c19a85a6803b 0x1362cf85950b32))))) (q (q (q (q (w 0x2e406680990315 0x36406f80c70032 0x66406f812100ae 0x23c1ad81bd01f2) (w 0x36400e8005049a 0x15e0cc801c8033 0x8fc2ac40658106 0x41c2cb83bf09ba)) (q (w 0x5241a6835b087e 0x18400c800500ca 0x66002844100ae 0x15e0e9843b023d) (w 0x23c00c8005032e 0x1421f801d049a 0x65a032c0050882 0x5d4042801d013e))) (q (q (w 0x4da041c01906b2 0x3bc04281d904c6 0x168400c806506b2 0x13b40164095803a) (w 0x25404281ad077e 0x7400c80650106 0x142208005087e 0x214044810f005b)) (q (w 0x64277845701de 0xb400c8359029a 0x47a032c0050882 0x19400c80850206) (w 0x22635f85288107 0x504044817f0059 0xb600c80850106 0xb40ae829500a5)))) (q (q (q (w 0x641ac801d010a 0x10fc002844100ca 0x4c409f4005800a 0x1400e80470146) (w 0x1f400e80f901ea 0x18440284005800a 0x761ae80050033 0x14842cc402d836a)) (q (w 0xa240bb40518aea 0x115c02840538302 0xa1c2cb855d09de 0x10bc2a783d50302) (w 0x3a422180010856 0x196446859e80a3 0x3bc0da83bf09da 0x10ec2d081df069a))) (q (q (w 0xb6016805180a2 0x40c280070821 0x47c0da802d0aba 0x607481b503a6) (w 0x600081b500ad 0x16542d382290b31 0x407440078b3e 0xb614482368003)) (q (w 0x607a800100a1 0x1406c835d0031 0x16541dc85528033 0x2e406783770406) (w 0x1401180bf046e 0x13bc252835d01ee 0x8dc003405181b2 0x6402880230b42)))))) (q (q (q (q (q (w 0x36c06c800101de 0x16c19840198002 0x15404c843b015a 0x540f081af01e2) (w 0x14600080190036 0x40402ac0670b31 0x2ec2ba855d006e 0x60c08e854f0a62)) (q (w 0x2ac02d40578172 0x15d42ae833b08e6 0x15c059809903a2 0x1cd42cb8443067e) (w 0x8c0d781410dd2 0x4400d801503c2 0x4002807b00a2 0x5600e80018032))) (q (q (w 0x760e381e10171 0x600080190162 0x406780110271 0x4bc00c8005002a) (w 0x91c0e140018032 0x563b581db03e6 0x153c2cd84c50afd 0x15743cd845d0b4e)) (q (w 0x1912028c5a50033 0x169c2cd81dd0576 0x2e40b7805080af 0x3dc06c835d051a) (w 0x15f4188864480a3 0x16142c3854d0ce2 0x2e40b7805100cf 0x3dc06c835d051a)))) (q (q (q (w 0x962028c59703a6 0x14410a88210262 0x3a422080d906ba 0x1414680b902b2) (w 0x3dc00080d906ba 0x1414680b9017e 0x3641ae80f70002 0x1fb42de841880a3)) (q (w 0x74c2ae8067006e 0x2e40b880c902d6 0x3dc06c835d051a 0x6ec14284410b2e) (w 0x1411b843904da 0x14606c80510002 0x3dc0ac828d0171 0x20e07585a480f7))) (q (q (w 0x3a40e980510192 0xd7403d828d0172 0x3dc002800101b2 0x153c02a804c80a3) (w 0x81c2ca404d8aba 0x1562ae859f0b32 0xd7414680bf0171 0x14407b80050002)) (q (w 0x15c2cb405181b2 0x994220836f056a 0x74c05c81f70356 0x6bc0f080230036) (w 0xc3400e85a5036a 0x1ee02880050002 0x165c220801900cd 0x74c05c80150212))))) (q (q (q (q (w 0x1fc07081e10b4a 0x561ae830d003a 0x74c05c81090105 0xc3400e80e103c2) (w 0x1542d34015802a 0x1400a80008033 0xf5200ac07b00a2 0x76143876b04d6)) (q (w 0x6e42cd83130549 0x17dc136805b098e 0x5c42aa80ad07aa 0x2e40b5811b02e6) (w 0x1032028c59701ee 0x161c2bd857d0602 0x12441ea826d02c2 0xabc1e781ff0756))) (q (q (w 0xe1409e822d0406 0x364220835f00a2 0x10e400e859703a6 0x36c2ae85a500a6) (w 0x4002801503ce 0x5406c802d003b 0x5cc14383d4805b 0x2e400880e680a3)) (q (w 0x3dc000800500a2 0xf3a008c01501d2 0x85c0fd805189fa 0x2e41c2813d045a) (w 0xb4008804d0192 0x4002843901d2 0x36c00e80f701b2 0x83400a812f002a)))) (q (q (q (w 0x382000c0050016 0x1a4000400b8212 0x13b403285a08023 0x10f40084015877e) (w 0x1bac00340018002 0x16840298443024e 0x3bc06d81e703ca 0x1407b807301b2)) (q (w 0x99c42340078002 0x66c39b842b0bee 0x1cc06d81e7000e 0x1e000800501ee) (w 0x46375821f01c1 0xa400681c70885 0xd1c31980ea803b 0x74c011801b013a))) (q (q (w 0x71c2d28133036a 0x74014800d0016 0x2c40028001000e 0x1c014800d038e) (w 0x1c09780050002 0x2e1a68014800f 0x7840b980ef0782 0x7a4060815702aa)) (q (w 0x1c05a80b700e6 0x2003c001000a 0x1f4003401d80fa 0x442f780078002) (w 0xa400680f7003a 0x52011c0050002 0x2e4166834d01de 0x8c0f48007086e)))))))) (q (q (q (q (q (q (q (w 0x4d200ac0f7000a 0x10dc07780150016 0x1401181e9000e 0x403e8023025e) (w 0x11040e98056800f 0x71c2cb813303ee 0x2e014800d01ee 0x3840e9810901d5)) (q (w 0x44005807f038e 0xa400680f70b4a 0x4002801d087a 0x144100400b800e) (w 0x8b4375821703f6 0x2e40738385027a 0x10f403a802901ee 0x4002800b0872))) (q (q (w 0x1f4097400d800e 0x360058001001a 0x1104277864d0041 0x2d40aa80c90a9e) (w 0x10f400680290b2e 0x1c000800b0872 0x13c003c00100fa 0x400380d3000a)) (q (w 0x11541764001800a 0x9542ce4005877e 0x9d2005c001000f 0x138427184a70896) (w 0x10241a1828b0702 0x2f40bc817b0726 0xcc1f482ef0a16 0x3ec05e83fe801b)))) (q (q (q (w 0x10cc09482ab01e6 0x4ca008c3bf08aa 0x944000401587ea 0x861698000803b) (w 0xfb41ed84f10815 0x142c00884370b4a 0xdc2cb802b05de 0x415583bd0362)) (q (w 0xaac010817b02f2 0x462ba855d0b3e 0xb1c21b82130661 0x2c3b582150022) (w 0x15d42ae849700b2 0xdc00683c28023 0x169c11f83030742 0xf241af80010b4a))) (q (q (w 0x2c00888eb087a 0xadc159400d8aba 0xf740bd81288023 0x7439a834d04da) (w 0x6c401580370b2e 0xe841de82ab08f2 0x69c172401d8002 0x8618082b9011a)) (q (w 0x36005801d0019 0x157200ec2730041 0x2e2006c575001a 0x3d40a980d10196) (w 0x2022010c18f0326 0x840a0844704da 0xaec02f81d48047 0x1842cc80230b2e))))) (q (q (q (q (w 0x193428581b10056 0xef419e823f0226 0x169c1f484ef05de 0xe3c1af859b0b4a) (w 0x8e00084390792 0x160411383010021 0xac0e085a70b32 0x62008c59f067a)) (q (w 0x166c00885970382 0x23ac21c85050046 0x23ac2208001001a 0x1a8c00640118b2a) (w 0x462ae801111d6 0xbc29c81a9022d 0xac01380198b2e 0x10fc2cd84370556))) (q (q (w 0x165c015801c8047 0x16642c08187031a 0x166c011835b0496 0x10f41c7824d0002) (w 0x169c27784bd087e 0x760068011086e 0x6414e80270b35 0x166200cc2ab0056)) (q (w 0x90c082814105c6 0xaac049802b00c2 0xbbc28c84ef08ae 0x12a436f83bd0362) (w 0x64024866d0047 0x12a436f80010b42 0x7421e859f0b4e 0x6621b800d0022)))) (q (q (q (w 0x1cd41a681411051 0x200ec8ef0042 0x1934031400f801e 0x112c249402189de) (w 0x16942d3859901da 0xd400780210876 0x24c030801d0b2e 0xaac22b81b10056)) (q (w 0xd7c00c84ef077a 0x76008800d071e 0x18400080f90339 0x8627784570126) (w 0x18fa00ec00d003a 0x8cc12586f30836 0x61c000402785be 0x14e401e82428053))) (q (q (w 0x165c2cc82730656 0x13bc25880010b4a 0x9c014802d81f2 0xa013c35b0c3e) (w 0x166c21d85a70046 0x1b7c2cf85a10cda 0x9c000861f0952 0x340088019003a)) (q (w 0x44c0eb85988007 0xf242d285a70b36 0x10e4277864d071e 0x6400680210882) (w 0xb2001c0110006 0x640018029001e 0x34010800d0022 0x4c40940038aba)))))) (q (q (q (q (q (w 0x3e0098146801b 0x16f42cb81f5081d 0xc00780d7001a 0x10e409640118002) (w 0x342de85970022 0xc00780d710a6 0x2ba006c59b0002 0x437381fd001e)) (q (w 0x392006c00d0006 0x54c02e400f82ce 0xca40f5843d05b6 0x174404380af0872) (w 0xa141408017013a 0xb7411986f101fe 0x44c2d340118dd2 0x10f42cd85a50b32))) (q (q (w 0x34008838f0792 0x46311800310a6 0x5e0008251000d 0x66008835d001a) (w 0x44000801b0339 0x26c12780008037 0x5043688253087a 0x214c000819d024a)) (q (w 0x28c311801106ba 0x46001800d0036 0x35c003824d03e1 0x400c85970022) (w 0x1407a4007801a 0x1f4003800101f2 0x38c09440078006 0x20d2006c3a108f2)))) (q (q (q (w 0x4c34040118026 0x1c00080110c66 0x10ec00340118006 0x1c21f80828033) (w 0x4c0e281d30032 0x4600880030002 0x6e29c80310b49 0xc09380130001)) (q (w 0x2032008c011000e 0x4cc1d280150776 0x400c800501ea 0x1600382c706b6) (w 0xa009c1f5007d 0x4a00ac0070a66 0x5427784b1087e 0x440028597000e))) (q (q (w 0x53c00d8596800b 0x14053843f0aea 0x1cda002c003000e 0x118402380cb02ce) (w 0x1407c819701ea 0x1a002c0070006 0x1c1c0034011887e 0x141ae80168027)) (q (w 0x6c2ba40138026 0x4e00985970022 0x13dc0d9810d001d 0x4fc0c7824301a2) (w 0x4c00880f9008e 0x160018001000a 0x140018123000d 0x722001c00300fa))))) (q (q (q (q (w 0x8ac153400586ae 0xd5c2ae824f0406 0x1e2cb80030002 0x3e001835703bd) (w 0x24c01580610231 0x46001800103da 0xd5c1e8815f1079 0x1da009c00302ba)) (q (w 0x24430b401581de 0x429c85750aba 0x20417d8430802f 0x660018581070e) (w 0x5a00dc081081d 0xc045824d011e 0x93c14a8008802f 0x934047800101b6))) (q (q (w 0x6c2c040098006 0x14e4250859b03ea 0x10fc21b824d011e 0x22c00b862b0b2e) (w 0xc315401b8006 0x165c2508038803b 0x6c29c85a5003a 0x93404780170aea)) (q (w 0x1e200dc0030116 0x23c006401d8006 0x6c0008003049a 0x3621e843f0116) (w 0xc2c08301036d 0xeb42cc82ef0a32 0x92010c5a70b3e 0x120c1b6859700fa)))) (q (q (q (w 0x23c2ba85a50742 0x16740008003049a 0x6c00680170a72 0x2040d2400d8116) (w 0x3200bc0030002 0xaec003401b8076 0x160018004800f 0xcf42d580070b65)) (q (w 0x40028597006e 0x22002c57501ae 0xc1ab80050efa 0x162ae800b10a6) (w 0x214c21c801301b9 0x1e3838005800a 0xaac10e802b0229 0x354003812b0b2e))) (q (q (w 0x1e0028003003a 0xc00682870bd1 0x1e003855c8013 0xc005c6ff011d) (w 0x1600380050882 0x1e0c8801b092d 0x10dc2cd80210b41 0x10f400280070806)) (q (w 0x114c18140078aba 0xc03740138b2a 0x166c14185a48037 0x6e00d85748043) (w 0x166c2d280130b31 0x8e00d80070027 0xadc012c5810b35 0x188c00d80230ed6))))))) (q (q (q (w 0x169415d80248037 0x6c24b40238b36 0xdc010401b8aea 0xc0be85970aea) (w 0x1c00d800506b2 0x1b422286768037 0xac04b806b0476 0x4c15582c10b2e)) (q (w 0x169c2cc80250046 0x34001859b0b4a 0x15d400d8623000e 0xc13e40078aba) (w 0xb2c31d801e8027 0x3402282190232 0x4200dc00302ba 0x16d2008c0070122))) (q (q (w 0xc0ae800d007a 0x65400a854a803f 0x131421c85a70afe 0x4c2b082ef10aa) (w 0xc047824d05be 0x2012009c56f0ad2 0x56001808f04be 0xe6415d801b0ac1)) (q (w 0x542d385630ade 0x442b2801f0026 0x22002c005000e 0x14088800d05a2) (w 0x1104001800b0aba 0x5800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,115),(2,158),(6,152),(7,16644923623),(11,15705268383),(12,1135025314268455000),(14,1925339),(17,1135043460573380695),(18,138553499271256),(37,12987642871352097210455),(56,118208171581593),(62,1302683),(64,14698143899),(82,8080367541647036842071),(97,37783396497502135961526363),(126,886399526425369468378282623014),(133,118757927043158),(140,100615649935474),(145,15100797081),(375,413),(460,68725987041368),(478,420),(482,481935743771099215),(621,3449191),(648,986375740105891990),(682,1135030266030686301),(700,986406526565662834),(785,2072800),(949,127008090284239),(1065,1966304),(1151,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x3400180430af1 0x9b41e28594800f 0x166415b88ff0ed6 0x1c400380190aaa) (w 0x166c21c800d0086 0x10f4007859f0b4a 0x2942884007800a 0x8c02582bb0102)) (q (w 0xbbc26280070b2e 0x10e4006859b0b4a 0x1e4298005087a 0x101414784db01f9) (w 0x31406183bd0732 0x742d285a70b32 0x42ba859b0b3a 0x10f41c786230792))) (q (q (w 0x600388530006 0x9401182b70215 0x10f400080170c46 0x48c001800510a6) (w 0x462000c00d000a 0x14000804100fa 0xd0006 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h32 h55 h59 h61 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3017 u114 114),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z660,(R u73 Z2097 73),Z3575,Z660⟩,⟨(R Z1046 u17 17),Z2332,Z3839,(R Z1046 u17 17)⟩,⟨(R Z1366 u59 59),(R (R Z2670 u36 36) u50 50),Z4045,(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1839 98),(R (R Z3199 u61 61) u64 64),(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),Z2170,Z3682,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2362,Z3878,(R u82 Z1120 82)⟩,⟨Z1423,Z2745,(R (R Z4075 u32 32) u96 96),Z1423⟩⟩,⟨⟨Z544,(R u40 (R u34 Z1916 34) 40),(R u128 (R u127 Z3298 127) 128),Z544⟩,⟨Z926,Z2235,Z3745,Z926⟩,⟨Z1235,(R (R Z2458 u16 16) u64 64),Z3931,Z1235⟩,⟨(R Z1473 u61 61),Z2789,Z4124,(R Z1473 u61 61)⟩⟩,⟨⟨Z618,(R u40 (R u8 Z2020 8) 40),Z3463,Z618⟩,⟨(R u18 Z985 18),Z2283,Z3793,(R u18 Z985 18)⟩,⟨Z1288,Z2597,Z3970,Z1288⟩,⟨Z1533,(R (R Z2960 u123 123) u125 125),Z4164,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1766,(R (R Z3093 u59 59) u64 64),(R u1 Z212 1)⟩,⟨Z724,(R u73 Z2109 73),Z3595,Z724⟩,⟨Z1064,Z2339,Z3854,Z1064⟩,⟨Z1375,Z2692,(R (R Z4050 u32 32) u96 96),Z1375⟩⟩,⟨⟨(R Z511 u66 66),Z1872,(R u128 Z3215 128),(R Z511 u66 66)⟩,⟨Z810,(R Z2196 u59 59),Z3716,Z810⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2381,Z3882,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨Z1430,(R (R Z2752 u119 119) u125 125),Z4104,Z1430⟩⟩,⟨⟨(R u73 Z551 73),(R u98 Z1937 98),Z3323,(R u73 Z551 73)⟩,⟨Z937,Z2252,Z3760,Z937⟩,⟨Z1248,(R u128 Z2480 128),Z3939,Z1248⟩,⟨(R (R Z1495 u95 95) u125 125),Z2859,Z4132,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z628,(R u40 (R u8 Z2027 8) 40),Z3495,Z628⟩,⟨(R u82 Z1007 82),(R Z2300 u61 61),Z3803,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),Z3976,(R u82 Z1323 82)⟩,⟨(R Z1549 u96 96),Z2966,(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z1778,(R u128 Z3110 128),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R Z747 u16 16),(R u34 Z2134 34),Z3632,(R Z747 u16 16)⟩,⟨Z1076,Z2345,Z3861,Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),Z2706,Z4063,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,Z1886,Z3222,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2220 u123 123),Z3722,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,(R u63 Z2392 63),Z3886,Z1167⟩,⟨(R Z1445 u96 96),Z2762,Z4110,(R Z1445 u96 96)⟩⟩,⟨⟨Z597,(R (R Z1984 u7 7) u55 55),Z3331,Z597⟩,⟨Z952,Z2256,Z3765,Z952⟩,⟨Z1265,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3949,Z1265⟩,⟨(R (R Z1499 u95 95) u125 125),Z2912,Z4140,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z645 73),Z2070,Z3525,(R u73 Z645 73)⟩,⟨Z1025,(R (R Z2323 u111 111) u125 125),Z3816,Z1025⟩,⟨(R u82 Z1331 82),(R (R Z2641 u119 119) u123 123),Z3980,(R u82 Z1331 82)⟩,⟨(R u63 Z1569 63),Z2978,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1795 u67 67) u97 97),(R Z3121 u123 123),(R u73 (R u65 Z443 65) 73)⟩,⟨Z752,(R u98 Z2157 98),Z3642,Z752⟩,⟨(R u82 Z1107 82),Z2357,Z3873,(R u82 Z1107 82)⟩,⟨Z1403,(R (R Z2724 u55 55) u61 61),(R (R Z4069 u32 32) u96 96),Z1403⟩⟩,⟨⟨Z532,(R (R Z1903 u69 69) u97 97),(R u128 (R u127 Z3292 127) 128),Z532⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2224,Z3737,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2399 63),(R (R Z3925 u32 32) u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1464,Z2782,Z4118,Z1464⟩⟩,⟨⟨Z610,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3339,Z610⟩,⟨(R (R Z967 u67 67) u81 81),Z2267,Z3786,(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1273 73),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3964,(R u73 Z1273 73)⟩,⟨Z1510,(R (R Z2934 u59 59) u61 61),Z4158,Z1510⟩⟩,⟨⟨(R u73 Z651 73),(R (R Z2089 u9 9) u33 33),Z3543,(R u73 Z651 73)⟩,⟨Z1038,(R (R Z2328 u111 111) u125 125),Z3830,Z1038⟩,⟨Z1349,Z2647,Z4039,Z1349⟩,⟨(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2997,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1746,Z3071,(R u1 Z102 1)⟩,⟨(R u73 Z663 73),Z2102,Z3579,(R u73 Z663 73)⟩,⟨Z1051,Z2333,Z3840,Z1051⟩,⟨(R Z1367 u59 59),Z2679,Z4046,(R Z1367 u59 59)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1852,(R (R Z3200 u61 61) u64 64),(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2191 u59 59),Z3684,(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,Z2363,Z3879,Z1129⟩,⟨Z1424,(R (R Z2747 u119 119) u125 125),(R (R Z4076 u32 32) u96 96),Z1424⟩⟩,⟨⟨Z545,(R u40 (R u34 Z1917 34) 40),(R u128 (R Z3316 u96 96) 128),Z545⟩,⟨Z934,Z2239,Z3756,Z934⟩,⟨Z1236,(R u128 Z2473 128),Z3934,Z1236⟩,⟨Z1478,Z2795,Z4128,Z1478⟩⟩,⟨⟨Z620,(R u40 (R u8 Z2021 8) 40),Z3465,Z620⟩,⟨(R u82 Z997 82),Z2294,Z3799,(R u82 Z997 82)⟩,⟨(R u18 Z1306 18),Z2598,Z3971,(R u18 Z1306 18)⟩,⟨Z1534,(R (R Z2961 u123 123) u125 125),Z4166,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1769 u33 33) u36 36),(R (R Z3094 u59 59) u64 64),(R u1 Z213 1)⟩,⟨Z736,(R u34 Z2119 34),Z3596,Z736⟩,⟨(R (R Z1070 u69 69) u81 81),Z2341,Z3858,(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1388 u95 95),(R Z2697 u114 114),Z4053,(R Z1388 u95 95)⟩⟩,⟨⟨Z512,(R Z1875 u33 33),(R u128 Z3216 128),Z512⟩,⟨Z816,Z2198,Z3718,Z816⟩,⟨(R (R Z1155 u7 7) u55 55),(R u63 Z2385 63),Z3883,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1440,Z2753,Z4105,Z1440⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z1948 98),Z3325,(R u73 Z554 73)⟩,⟨(R Z940 u17 17),Z2253,Z3762,(R Z940 u17 17)⟩,⟨(R (R Z1256 u9 9) u17 17),(R (R Z2483 u104 104) u111 111),Z3940,(R (R Z1256 u9 9) u17 17)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4135,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z632,(R u40 (R u8 Z2031 8) 40),Z3496,Z632⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),Z3805,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),(R (R Z2620 u55 55) u59 59),Z3977,(R u82 Z1325 82)⟩,⟨(R Z1552 u96 96),Z2968,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z1780,Z3113,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R (R Z748 u7 7) u16 16),(R u98 Z2145 98),Z3635,(R (R Z748 u7 7) u16 16)⟩,⟨(R u18 Z1081 18),Z2351,Z3863,(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2710,Z4064,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z529,Z1892,(R u63 Z3246 63),Z529⟩,⟨(R u82 Z906 82),(R (R Z2221 u111 111) u123 123),Z3724,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2394 63),Z3919,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1446 u96 96),Z2767,Z4112,(R Z1446 u96 96)⟩⟩,⟨⟨Z603,Z1997,Z3333,Z603⟩,⟨Z961,Z2257,Z3773,Z961⟩,⟨(R u73 Z1267 73),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3951,(R u73 Z1267 73)⟩,⟨Z1500,Z2922,Z4154,Z1500⟩⟩,⟨⟨Z647,Z2076,Z3536,Z647⟩,⟨Z1027,(R Z2324 u111 111),Z3823,Z1027⟩,⟨(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),(R (R Z4019 u32 32) u96 96),(R u82 Z1332 82)⟩,⟨(R u63 Z1571 63),(R Z2989 u50 50),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1796 u67 67) u97 97),Z3177,(R u73 (R u65 Z446 65) 73)⟩,⟨Z755,(R u98 Z2158 98),Z3651,Z755⟩,⟨(R u82 Z1109 82),Z2358,Z3874,(R u82 Z1109 82)⟩,⟨Z1404,(R (R Z2726 u55 55) u61 61),(R (R Z4070 u32 32) u96 96),Z1404⟩⟩,⟨⟨(R u73 Z539 73),Z1905,(R u128 (R u127 Z3293 127) 128),(R u73 Z539 73)⟩,⟨Z917,Z2229,Z3738,Z917⟩,⟨Z1212,(R u63 Z2401 63),Z3928,Z1212⟩,⟨(R Z1469 u61 61),Z2783,Z4119,(R Z1469 u61 61)⟩⟩,⟨⟨(R Z612 u68 68),(R u40 Z2013 40),Z3341,(R Z612 u68 68)⟩,⟨(R (R Z969 u67 67) u81 81),Z2270,Z3787,(R (R Z969 u67 67) u81 81)⟩,⟨Z1274,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3965,Z1274⟩,⟨Z1519,(R (R Z2935 u59 59) u61 61),Z4160,Z1519⟩⟩,⟨⟨Z654,Z2093,Z3559,Z654⟩,⟨Z1039,Z2329,Z3833,Z1039⟩,⟨Z1355,Z2652,Z4040,Z1355⟩,⟨(R u98 Z1735 98),Z2998,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1763,Z3085,(R u1 Z103 1)⟩,⟨Z709,(R u73 Z2103 73),Z3589,Z709⟩,⟨Z1053,Z2335,Z3841,Z1053⟩,⟨Z1369,Z2680,Z4048,Z1369⟩⟩,⟨⟨(R u73 Z455 73),Z1860,(R (R Z3201 u61 61) u64 64),(R u73 Z455 73)⟩,⟨Z804,(R Z2193 u59 59),Z3686,Z804⟩,⟨(R (R Z1151 u24 24) u55 55),Z2364,Z3880,(R (R Z1151 u24 24) u55 55)⟩,⟨Z1428,(R (R Z2748 u119 119) u125 125),(R (R Z4077 u32 32) u96 96),Z1428⟩⟩,⟨⟨Z548,(R u34 Z1922 34),Z3317,Z548⟩,⟨Z935,Z2242,Z3758,Z935⟩,⟨Z1239,Z2474,Z3935,Z1239⟩,⟨Z1490,(R Z2804 u114 114),Z4129,Z1490⟩⟩,⟨⟨Z621,(R u40 Z2025 40),Z3467,Z621⟩,⟨(R u82 Z998 82),(R Z2297 u61 61),Z3800,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3972,(R u82 Z1316 82)⟩,⟨Z1535,(R (R Z2964 u123 123) u125 125),Z4167,Z1535⟩⟩⟩,⟨⟨⟨Z346,(R (R Z1770 u33 33) u36 36),(R (R Z3096 u59 59) u64 64),Z346⟩,⟨(R (R Z745 u7 7) u16 16),(R u34 Z2122 34),Z3613,(R (R Z745 u7 7) u16 16)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2342,Z3859,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2699 u114 114),Z4056,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z1880,(R u128 Z3218 128),Z518⟩,⟨(R (R Z827 u72 72) u96 96),(R (R Z2217 u111 111) u123 123),Z3719,(R (R Z827 u72 72) u96 96)⟩,⟨Z1156,(R u63 Z2388 63),Z3884,Z1156⟩,⟨(R Z1442 u96 96),Z2755,Z4108,(R Z1442 u96 96)⟩⟩,⟨⟨Z557,Z1958,Z3327,Z557⟩,⟨Z948,Z2254,Z3763,Z948⟩,⟨Z1262,Z2488,Z3944,Z1262⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z2900 128),Z4136,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z633,Z2064,Z3506,Z633⟩,⟨(R u82 Z1011 82),Z2307,Z3806,(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),Z2630,Z3978,(R u82 Z1328 82)⟩,⟨(R u63 Z1566 63),Z2969,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z1789,(R u128 Z3116 128),(R u73 (R u65 Z440 65) 73)⟩,⟨(R (R Z749 u7 7) u16 16),(R u98 Z2151 98),Z3639,(R (R Z749 u7 7) u16 16)⟩,⟨(R u18 Z1094 18),Z2354,Z3864,(R u18 Z1094 18)⟩,⟨Z1394,(R (R Z2721 u55 55) u61 61),(R (R Z4067 u32 32) u96 96),Z1394⟩⟩,⟨⟨Z530,(R (R Z1900 u69 69) u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z530⟩,⟨(R u82 Z907 82),(R (R Z2222 u111 111) u123 123),Z3733,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2396 63),Z3923,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1447,Z2768,Z4113,Z1447⟩⟩,⟨⟨Z604,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3335,Z604⟩,⟨(R (R Z964 u67 67) u81 81),Z2258,Z3774,(R (R Z964 u67 67) u81 81)⟩,⟨Z1268,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3952,Z1268⟩,⟨Z1507,Z2932,Z4156,Z1507⟩⟩,⟨⟨Z648,(R (R Z2086 u9 9) u33 33),Z3538,Z648⟩,⟨Z1032,(R (R Z2325 u111 111) u125 125),Z3826,Z1032⟩,⟨Z1341,(R (R Z2645 u119 119) u123 123),(R (R Z4035 u32 32) u96 96),Z1341⟩,⟨(R u63 Z1572 63),Z2992,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1827 98),Z3196,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2160 98),Z3661,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2359,Z3875,(R u82 Z1113 82)⟩,⟨Z1410,Z2733,(R (R Z4073 u32 32) u96 96),Z1410⟩⟩,⟨⟨(R u73 Z541 73),(R u40 (R u34 Z1906 34) 40),(R u128 (R u127 Z3295 127) 128),(R u73 Z541 73)⟩,⟨Z922,Z2230,Z3739,Z922⟩,⟨Z1215,(R u63 Z2402 63),Z3929,Z1215⟩,⟨(R Z1470 u61 61),Z2787,Z4122,(R Z1470 u61 61)⟩⟩,⟨⟨(R Z615 u68 68),(R u40 Z2014 40),Z3460,(R Z615 u68 68)⟩,⟨(R u18 Z972 18),Z2275,Z3789,(R u18 Z972 18)⟩,⟨(R u73 Z1277 73),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3966 u32 32) u96 96),(R u73 Z1277 73)⟩,⟨Z1520,(R (R Z2938 u59 59) u61 61),Z4161,Z1520⟩⟩,⟨⟨(R u73 Z656 73),(R u73 Z2094 73),Z3561,(R u73 Z656 73)⟩,⟨Z1043,Z2330,Z3835,Z1043⟩,⟨(R Z1363 u59 59),Z2654,Z4041,(R Z1363 u59 59)⟩,⟨(R u98 Z1736 98),Z3001,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z1764,(R (R Z3092 u59 59) u64 64),(R u1 Z211 1)⟩,⟨Z713,(R u73 Z2106 73),Z3591,Z713⟩,⟨Z1058,Z2337,Z3848,Z1058⟩,⟨Z1370,Z2682,Z4049,Z1370⟩⟩,⟨⟨Z498,Z1866,(R u128 Z3214 128),Z498⟩,⟨Z807,(R Z2195 u59 59),Z3697,Z807⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2365,Z3881,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1429,(R (R Z2750 u119 119) u125 125),(R (R Z4078 u32 32) u96 96),Z1429⟩⟩,⟨⟨(R u73 Z550 73),(R u98 Z1936 98),Z3318,(R u73 Z550 73)⟩,⟨Z936,Z2250,Z3759,Z936⟩,⟨Z1242,(R u128 Z2477 128),Z3938,Z1242⟩,⟨(R Z1494 u95 95),(R Z2805 u114 114),Z4131,(R Z1494 u95 95)⟩⟩,⟨⟨Z622,(R u40 (R u8 Z2026 8) 40),Z3488,Z622⟩,⟨(R u82 Z1000 82),(R Z2299 u61 61),Z3801,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),Z3975,(R u82 Z1319 82)⟩,⟨Z1536,Z2965,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z1777,(R u128 Z3109 128),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R (R Z746 u7 7) u16 16),(R u34 Z2131 34),Z3620,(R (R Z746 u7 7) u16 16)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2343,Z3860,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2700,Z4061,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z519,Z1881,(R u128 Z3219 128),Z519⟩,⟨(R (R Z829 u72 72) u96 96),(R (R Z2219 u111 111) u123 123),Z3721,(R (R Z829 u72 72) u96 96)⟩,⟨Z1161,(R u63 Z2390 63),Z3885,Z1161⟩,⟨(R Z1443 u96 96),Z2761,Z4109,(R Z1443 u96 96)⟩⟩,⟨⟨Z565,(R u40 Z1959 40),Z3328,Z565⟩,⟨Z950,Z2255,Z3764,Z950⟩,⟨(R u73 Z1264 73),Z2499,(R (R Z3946 u32 32) u96 96),(R u73 Z1264 73)⟩,⟨(R Z1498 u125 125),(R (R Z2908 u104 104) u119 119),Z4139,(R Z1498 u125 125)⟩⟩,⟨⟨Z634,Z2067,Z3517,Z634⟩,⟨Z1023,Z2320,Z3808,Z1023⟩,⟨(R u82 Z1329 82),Z2636,Z3979,(R u82 Z1329 82)⟩,⟨(R u63 Z1568 63),Z2972,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1794 u67 67) u97 97),Z3117,(R u73 (R u65 Z441 65) 73)⟩,⟨(R Z750 u7 7),(R u98 Z2154 98),Z3641,(R Z750 u7 7)⟩,⟨(R u82 Z1103 82),Z2356,Z3866,(R u82 Z1103 82)⟩,⟨Z1398,(R (R Z2722 u55 55) u61 61),(R (R Z4068 u32 32) u96 96),Z1398⟩⟩,⟨⟨Z531,(R (R Z1901 u69 69) u97 97),(R u128 (R u127 Z3291 127) 128),Z531⟩,⟨(R u82 Z910 82),Z2223,Z3735,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2398 63),Z3924,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1453,(R Z2776 u50 50),Z4115,Z1453⟩⟩,⟨⟨Z607,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3337,Z607⟩,⟨(R (R Z966 u67 67) u81 81),Z2259,Z3784,(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),Z2525,Z3960,(R u73 Z1271 73)⟩,⟨Z1509,(R (R Z2933 u59 59) u61 61),Z4157,Z1509⟩⟩,⟨⟨(R u73 Z650 73),(R (R Z2088 u9 9) u33 33),Z3540,(R u73 Z650 73)⟩,⟨Z1037,(R (R Z2326 u111 111) u125 125),Z3828,Z1037⟩,⟨Z1344,(R (R Z2646 u119 119) u123 123),Z4038,Z1344⟩,⟨(R u63 Z1573 63),Z2995,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2163 98),Z3670,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2361,Z3876,(R u82 Z1115 82)⟩,⟨Z1414,Z2736,(R (R Z4074 u32 32) u96 96),Z1414⟩⟩,⟨⟨(R u73 Z542 73),(R u34 Z1910 34),(R u128 (R u127 Z3296 127) 128),(R u73 Z542 73)⟩,⟨Z924,Z2233,Z3741,Z924⟩,⟨(R (R Z1234 u72 72) u96 96),Z2435,Z3930,(R (R Z1234 u72 72) u96 96)⟩,⟨(R Z1471 u61 61),Z2788,Z4123,(R Z1471 u61 61)⟩⟩,⟨⟨(R Z617 u68 68),(R u40 Z2019 40),Z3462,(R Z617 u68 68)⟩,⟨(R u18 Z974 18),Z2276,Z3791,(R u18 Z974 18)⟩,⟨(R u73 Z1280 73),Z2594,Z3969,(R u73 Z1280 73)⟩,⟨Z1532,(R (R Z2959 u123 123) u125 125),Z4163,Z1532⟩⟩,⟨⟨(R u73 Z657 73),Z2096,Z3572,(R u73 Z657 73)⟩,⟨(R Z1044 u17 17),Z2331,Z3837,(R Z1044 u17 17)⟩,⟨(R Z1364 u59 59),Z2656,Z4044,(R Z1364 u59 59)⟩,⟨(R u98 Z1739 98),(R Z3016 u114 114),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
