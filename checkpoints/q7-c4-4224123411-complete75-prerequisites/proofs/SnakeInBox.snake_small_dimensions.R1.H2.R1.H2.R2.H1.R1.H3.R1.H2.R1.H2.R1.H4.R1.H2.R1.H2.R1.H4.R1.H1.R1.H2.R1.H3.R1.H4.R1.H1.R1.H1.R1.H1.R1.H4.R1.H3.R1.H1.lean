import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2401079 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11611234445) (lf 63228026216531) (lf 136905574121688)) (node (lf 1812111379) (lf 9002857885867424759956) (lf 8120901657) (lf 3211609)) (node (lf 50029859659795) (lf 4094124077) (lf 827491) (lf 12885426211)) (node (lf 1384611) (lf 14564270279) (lf 7584194637) (lf 15435874371))) (node (node (lf 13355786375) (lf 11879702701) (lf 133605361344659) (lf 3260675)) (node (lf 7748434236364146507923) (lf 1515577) (lf 51133398278171) (lf 3219847)) (node (lf 981886983818403986) (lf 1532087) (lf 127008828350631) (lf 12483674170)) (node (lf 127005875314855) (lf 129207314784459) (lf 62129655578704) (lf 128657491050586))) (node (node (lf 2885902347) (lf 32439284424723) (lf 16443449557) (lf 3260711)) (node (lf 47832447049751) (lf 136901614297269) (lf 6241869901) (lf 10469228572)) (node (lf 8117414155484147122316) (lf 811075) (lf 108807751488355205353373736) (lf 119858981978166)) (node (lf 7046897705) (lf 15906480331) (lf 63228495937586) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 8929061900174174208146) (lf 118761685926086) (lf 3350935)) (node (lf 119309428007063) (lf 32439015923739) (lf 6241787937) (lf 548894)) (node (lf 4362346527) (lf 98531217821732469624815622) (lf 59380809351210) (lf 131953878499386)) (node (lf 129205167038635) (lf 4966629390) (lf 136905641320629) (lf 129205167038635)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 102157552558725185994768402) (lf 136904768684216)) (node (lf 3422773267) (lf 31339772698647) (lf 136903762043081) (lf 3342691)) (node (lf 50031738707987) (lf 4362575901) (lf 1876195) (lf 14630469667)) (node (lf 1482921) (lf 15638077641) (lf 132507057873101) (lf 16643981379))) (node (node (lf 11208417415) (lf 12953460911) (lf 1089990970819895442) (lf 3350935)) (node (lf 954862087250813074) (lf 35737953558553) (lf 50583642390554) (lf 100065759117336)) (node (lf 86322065875085) (lf 35738222010417) (lf 127558852591782) (lf 14631157850)) (node (lf 127005875298439) (lf 119860459298954) (lf 132506990739664) (lf 15435874405))) (node (node (lf 13624254603) (lf 92484965266054652776169490) (lf 1761367) (lf 3244331)) (node (lf 118207768879239) (lf 136901614297241) (lf 6241820701) (lf 105563585773596)) (node (lf 18144022421519) (lf 1745097) (lf 136904835915977) (lf 128655075131446)) (node (lf 15637749927) (lf 14027432077) (lf 134156727894226) (lf 136355146301546))) (node (node (lf 11745222795) (lf 4094107701) (lf 118761685827734) (lf 3260741)) (node (lf 6789122479188201341064) (lf 32438948806682) (lf 6174670880) (lf 1875998)) (node (lf 12953329821) (lf 127008023044231) (lf 130307900334251) (lf 117660629778496)) (node (lf 129205167022219) (lf 663625) (lf 1117027413064843444) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 11879702699) (lf 133605092925651) (lf 7785513052)) (node (lf 12013707411) (lf 30239925518358) (lf 136903761928345) (lf 3342697)) (node (lf 102814874558611) (lf 106115557138589) (lf 1892455) (lf 15704342563)) (node (lf 1876149) (lf 8560262142083443769480) (lf 1080994218402152652) (lf 126458199326806))) (node (node (lf 11342651529) (lf 16174686381) (lf 7852433491) (lf 3178789)) (node (lf 30238650343447) (lf 35737953542169) (lf 120960977617098) (lf 119856968712216)) (node (lf 103914654638221) (lf 35738154893360) (lf 62129454243913) (lf 15704899690)) (node (lf 1384489) (lf 5436448843) (lf 132506722107568) (lf 16107044965))) (node (node (lf 11476885643) (lf 133602945179827) (lf 47834326425623) (lf 3244337)) (node (lf 819738705199775878) (lf 106115288604825) (lf 121510733455517) (lf 133051376877596)) (node (lf 17594266599438) (lf 125358554317000) (lf 132506789159081) (lf 105565599039546)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 2007157) (lf 15637749897))) (node (node (lf 14027202697) (lf 12416622771) (lf 5973401673) (lf 3162443)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 106993846205060452603936802) (lf 16241279006)) (node (lf 352291) (lf 5436416071) (lf 129758144512170) (lf 126456722931776)) (node (lf 3288703019) (lf 7583965257) (lf 66528305946681) (lf 3288703019)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 133604958691475) (lf 3162371)) (node (lf 14161207443) (lf 12416639143) (lf 1117012018962432152) (lf 3309941)) (node (lf 120409073885339) (lf 864795044787617948) (lf 57181517430822) (lf 16241279011)) (node (lf 56628540137479) (lf 7181393995) (lf 1974385) (lf 136353804124246))) (node (node (lf 1138699) (lf 16174817457) (lf 14564368595) (lf 3309861)) (node (lf 47830836371475) (lf 94298575369917379513745432) (lf 990912328639266970) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 66528037642313) (lf 102266795671606)) (node (lf 7046766631) (lf 7315529805) (lf 64329148424243) (lf 16643981413))) (node (node (lf 10537246859) (lf 133602945163411) (lf 47834259308566) (lf 3211577)) (node (lf 3246879176145877778440) (lf 7084382990303170461848) (lf 121510666272924) (lf 1425438)) (node (lf 35736342749213) (lf 56629748359175) (lf 1925227) (lf 12483076154)) (node (lf 58827831861259) (lf 5033746447) (lf 8121131093) (lf 58827831861259))) (node (node (lf 936845490254889100) (lf 12685090997) (lf 8120901717) (lf 3162451)) (node (lf 32437673631771) (lf 35738222026781) (lf 1053968771944571042) (lf 12214255651)) (node (lf 1400995) (lf 7047094345) (lf 1941613) (lf 136352327729216)) (node (lf 7315267629) (lf 1728595) (lf 66528238829624) (lf 7315267629))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 50033618214931) (lf 136905574121656)) (node (lf 1812127763) (lf 1499191) (lf 103972048106303450790821912) (lf 3318163)) (node (lf 32437673615371) (lf 4094124061) (lf 860261) (lf 12886237248)) (node (lf 1417379) (lf 15638012103) (lf 7584194605) (lf 15704342595))) (node (node (lf 10134610055) (lf 132503030849709) (lf 1089990970954121427) (lf 3285391)) (node (lf 86321931657363) (lf 35737953558581) (lf 51133398212635) (lf 10200793112)) (node (lf 981886983818403978) (lf 1532079) (lf 127558852821190) (lf 12886327360)) (node (lf 127004935774343) (lf 120410282221707) (lf 62129655578672) (lf 131956025983066))) (node (node (lf 5033385995) (lf 63225878470707) (lf 16443482325) (lf 3309863)) (node (lf 47832446984199) (lf 136902151184567) (lf 761947) (lf 11678220316)) (node (lf 8117414157133615890572) (lf 630857) (lf 136905372803303) (lf 12214640694)) (node (lf 11879653543) (lf 13758980237) (lf 134706483716307) (lf 136354877866086))) (node (node (lf 1171471) (lf 1482805) (lf 972895731106496662) (lf 3178821)) (node (lf 101715094446217) (lf 32989308665898) (lf 5973352481) (lf 14362001438)) (node (lf 4362346525) (lf 127008023060679) (lf 59380809154602) (lf 133053390143546)) (node (lf 129204227498123) (lf 1712209) (lf 134706483601589) (lf 129204227498123)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 102158438002440724053245970) (lf 7852630109)) (node (lf 5570256915) (lf 30790016974886) (lf 119311441666201) (lf 3178857)) (node (lf 50031738707979) (lf 95507501207548606221221916) (lf 1908965) (lf 14631067738)) (node (lf 1876137) (lf 15638143177) (lf 132507057873069) (lf 119861129461846))) (node (node (lf 13355901063) (lf 16174686383) (lf 1744981) (lf 3244315)) (node (lf 1237015) (lf 66524816023607) (lf 50033282596890) (lf 102264782405656)) (node (lf 103914386186389) (lf 35738222010401) (lf 127008761233574) (lf 1425509)) (node (lf 6715398561535624495238) (lf 128656552321162) (lf 132506990739632) (lf 15436914790))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 48934106587207) (lf 3309867)) (node (lf 118209782161559) (lf 106115288703129) (lf 761933) (lf 119857237147676)) (node (lf 17044242358287) (lf 1876169) (lf 136904835915945) (lf 131953610063926)) (node (lf 12416589993) (lf 15906611405) (lf 134156727894194) (lf 133057014022256))) (node (node (lf 11745222791) (lf 7852204085) (lf 118211594469526) (lf 3293509)) (node (lf 7969714099905612644488) (lf 12550824107) (lf 5906235424) (lf 15435874334)) (node (lf 12953329817) (lf 117661167575174) (lf 130307900137643) (lf 119859653066816)) (node (lf 6862972516324592599178) (lf 7583965257) (lf 2039929) (lf 6862972516324592599178)))) (node (node (node (lf 1006706695) (lf 11745452199) (lf 118211795902611) (lf 7785513020)) (node (lf 14161191059) (lf 12416639155) (lf 1117012018962530504) (lf 3244397)) (node (lf 120407060603027) (lf 106115557073053) (lf 57731273482311) (lf 15704809578)) (node (lf 1026919682631073954) (lf 1663051) (lf 1080994218402152620) (lf 128657222615126))) (node (node (lf 13490135177) (lf 12953460905) (lf 6241853525) (lf 3195173)) (node (lf 47830836387863) (lf 66524816023605) (lf 990912328639266970) (lf 10201374744)) (node (lf 103914386137229) (lf 35738154893344) (lf 62129454243881) (lf 16107552880)) (node (lf 3288670247) (lf 6241755211) (lf 1085497268139327664) (lf 16108003440))) (node (node (lf 13624369291) (lf 133603213615283) (lf 48384350765126) (lf 3162419)) (node (lf 963870385950048390) (lf 136902151184553) (lf 121510733389981) (lf 136349911810076)) (node (lf 17044175241230) (lf 1630279) (lf 8855486620552901755048) (lf 12482797626)) (node (lf 8560118009301034123400) (lf 5436432455) (lf 8121131123) (lf 8560118009301034123400))) (node (node (lf 792721504878035080) (lf 12685058227) (lf 8120901719) (lf 3195211)) (node (lf 7969822190145161560200) (lf 1548349) (lf 106994141352965631956762658) (lf 16643981342)) (node (lf 417827) (lf 5973286983) (lf 1062978719843958954) (lf 128655746220096)) (node (lf 4094009387) (lf 16174948557) (lf 66527500640313) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 62126769446953) (lf 133605361377491) (lf 3187075)) (node (lf 12013756563) (lf 101717107859607) (lf 1117012018828214424) (lf 3342709)) (node (lf 120409073868947) (lf 1581243) (lf 56631426072614) (lf 16643981347)) (node (lf 10846928731713944436742) (lf 6107521035) (lf 62129722695729) (lf 14630559834))) (node (node (lf 1812062219) (lf 1466419) (lf 14832804051) (lf 3326245)) (node (lf 47832446984211) (lf 94300641405253634983526424) (lf 120410617757850) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 581699) (lf 66528037642281) (lf 105565330604086)) (node (lf 3825606697) (lf 7315628109) (lf 63779392733266) (lf 16644874360))) (node (node (lf 11611119757) (lf 133603213598867) (lf 119311441748167) (lf 3277113)) (node (lf 84122774184073) (lf 1531963) (lf 121510263619740) (lf 12214255646)) (node (lf 2214846493) (lf 6912925767) (lf 59930565173323) (lf 15369453626)) (node (lf 10994520700901422022666) (lf 5369315398) (lf 8121131061) (lf 10994520700901422022666))) (node (node (lf 936845490254889096) (lf 12416622741) (lf 5973385241) (lf 3277139)) (node (lf 50029859676187) (lf 4362575931) (lf 1089997568963535010) (lf 12215148598)) (node (lf 1466531) (lf 7047159881) (lf 7584194667) (lf 14362001475)) (node (lf 7315365933) (lf 50033618231379) (lf 66527433523256) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 63227757748243) (lf 136905573990584)) (node (lf 3422740499) (lf 31339772796967) (lf 136903762043093) (lf 3162467)) (node (lf 50029859659787) (lf 4362575925) (lf 893029) (lf 14362001443)) (node (lf 1482915) (lf 13490512009) (lf 7315497005) (lf 16107044931))) (node (node (lf 11208351879) (lf 11879702697) (lf 981902380739747986) (lf 3293443)) (node (lf 99516339658901) (lf 66524279136309) (lf 50583642456138) (lf 10200834072)) (node (lf 981886983751221386) (lf 1499311) (lf 127558852821158) (lf 1425475)) (node (lf 127005875364007) (lf 129206375243915) (lf 62129655382064) (lf 133055537627226))) (node (node (lf 10403029131) (lf 63225610002451) (lf 16443416725) (lf 3326247)) (node (lf 100615582834835) (lf 101717107875993) (lf 6241869853) (lf 100066027552796)) (node (lf 18144022454295) (lf 11953940565911115726914) (lf 132506789404873) (lf 15369420854)) (node (lf 12416524455) (lf 14832771277) (lf 134706483716275) (lf 131957099724906))) (node (node (lf 2080497675) (lf 3825639475) (lf 118761685926038) (lf 3195205)) (node (lf 119307280490633) (lf 32989308665882) (lf 6174736464) (lf 14630469662)) (node (lf 4362346521) (lf 118210990497927) (lf 58830449360938) (lf 136351925076026)) (node (lf 129205167055019) (lf 663629) (lf 136905641074869) (lf 129205167055019)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 102158438020455122562727954) (lf 7852630077)) (node (lf 5570453523) (lf 30790016974870) (lf 136903762043033) (lf 3211625)) (node (lf 85232590831888008332066826) (lf 106115557187741) (lf 1941733) (lf 1876003)) (node (lf 1482925) (lf 14564270217) (lf 130307900154029) (lf 14362124374))) (node (node (lf 13356032135) (lf 12953460909) (lf 5973385299) (lf 3277083)) (node (lf 17044108140563) (lf 66524279136297) (lf 121510733439179) (lf 105563317338136)) (node (lf 103914386186381) (lf 35738221944865) (lf 1908841) (lf 1876142)) (node (lf 8486285992611741450374) (lf 128657491845258) (lf 1085497268139327664) (lf 15704342629))) (node (node (lf 11476787339) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3326251)) (node (lf 118209782145171) (lf 136902151184565) (lf 6241755165) (lf 128653330300956)) (node (lf 17594266632214) (lf 1745101) (lf 136905372803273) (lf 133053121708086)) (node (lf 15637815465) (lf 14832738445) (lf 134156727763122) (lf 136355548954736))) (node (node (lf 14026907785) (lf 4094074901) (lf 1777753) (lf 3342661)) (node (lf 7969822190145161576596) (lf 12550824091) (lf 1859683) (lf 15704342558)) (node (lf 105563922071704) (lf 126457260597382) (lf 129207851638955) (lf 12885729344)) (node (lf 8633913990596238000266) (lf 925777) (lf 66528306077785) (lf 8633913990596238000266)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 133605361361107) (lf 7785381948)) (node (lf 10403111059) (lf 101717107957927) (lf 977398781112287384) (lf 3309933)) (node (lf 102814874558603) (lf 864795044787683500) (lf 57181517660230) (lf 16107044899)) (node (lf 1368103) (lf 6107537483) (lf 1067481769849749676) (lf 131955757547606))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 7852466261) (lf 3227941)) (node (lf 47832447000599) (lf 66524816023593) (lf 120960977617050) (lf 15369175064)) (node (lf 121508719730837) (lf 35738154827808) (lf 66527500755017) (lf 16241770610)) (node (lf 3825541159) (lf 7315497035) (lf 1990771) (lf 16241279077))) (node (node (lf 13624500363) (lf 133602810945683) (lf 48384350765078) (lf 3277107)) (node (lf 1253401) (lf 136902151184537) (lf 121510666338508) (lf 286750)) (node (lf 1318945) (lf 5839069255) (lf 9150634525732254580904) (lf 117660227125306)) (node (lf 1400875) (lf 5436432399) (lf 7852679253) (lf 1400875))) (node (node (lf 936836692953890952) (lf 12148170901) (lf 5973401625) (lf 3244363)) (node (lf 1269787) (lf 35738222026805) (lf 106994141370980030466244642) (lf 1425443)) (node (lf 811043) (lf 7047028807) (lf 129758144315562) (lf 131954281152576)) (node (lf 7315234859) (lf 16174948553) (lf 66528238960728) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 1369129474381414440) (lf 120410953375891) (lf 3195139)) (node (lf 14161240211) (lf 100617327796375) (lf 1794139) (lf 3252619)) (node (lf 120409073868939) (lf 1581239) (lf 128108608643271) (lf 16644333688)) (node (lf 10847144904496058220550) (lf 7181262859) (lf 62129722499121) (lf 15369715802))) (node (node (lf 2885804043) (lf 32439284441139) (lf 16443416787) (lf 3162407)) (node (lf 30238650327047) (lf 94300641436780481642561560) (lf 1810525) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 614467) (lf 108807456308923179341512744) (lf 12214362166)) (node (lf 3288670217) (lf 14027432139) (lf 63779392733234) (lf 128658296356966))) (node (node (lf 13758603405) (lf 6863008549520194945170) (lf 119311441649815) (lf 3309881)) (node (lf 119307280507029) (lf 33539064487963) (lf 6241853521) (lf 12482723870)) (node (lf 35736342749209) (lf 5839052807) (lf 58830516477995) (lf 126456320278586)) (node (lf 10994736873683535806474) (lf 5369315342) (lf 112434528969722038816768052) (lf 10994736873683535806474))) (node (node (lf 936845490254872712) (lf 16443187381) (lf 8120901705) (lf 3293523)) (node (lf 50031738724379) (lf 4094124085) (lf 1089999767986790562) (lf 12482723875)) (node (lf 1859747) (lf 3837319128084159971336) (lf 7315742797) (lf 14630469699)) (node (lf 11879686315) (lf 63227757764691) (lf 136905641238745) (lf 11879686315))))) (node (node (node (node (lf 1335431) (lf 11879686285) (lf 63228026183699) (lf 1121530463204868280)) (node (lf 5570224147) (lf 31339772796951) (lf 119311441764505) (lf 3309923)) (node (lf 50031738740763) (lf 4362575917) (lf 958565) (lf 14362632278)) (node (lf 1417385) (lf 14564335817) (lf 110016382146554406048989228) (lf 16241279043))) (node (node (lf 13355835527) (lf 132503030849705) (lf 1089988771796639890) (lf 3326211)) (node (lf 117108525703317) (lf 35737953558569) (lf 50583642456090) (lf 11678187544)) (node (lf 1286173) (lf 105565600006318) (lf 1044962122311188646) (lf 14362722390)) (node (lf 127005338427527) (lf 129207314768011) (lf 62129386946608) (lf 136354072559706))) (node (node (lf 11476770955) (lf 63225878437907) (lf 9003002018649834406036) (lf 3162411)) (node (lf 118207768879251) (lf 136901614297257) (lf 761941) (lf 102265050841116)) (node (lf 18144022454287) (lf 1679561) (lf 132506789404841) (lf 126456051843126)) (node (lf 11342766217) (lf 15906513101) (lf 134706483585203) (lf 133056611369066))) (node (node (lf 2080497671) (lf 4094074931) (lf 972895731106496662) (lf 3227973)) (node (lf 119309428007049) (lf 32989308600346) (lf 6174736416) (lf 827422)) (node (lf 10805813401) (lf 127007083520135) (lf 130307900334283) (lf 12885450816)) (node (lf 129204361715851) (lf 7583965261) (lf 1103514964915290292) (lf 129204361715851)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 120410953392339) (lf 7852499005)) (node (lf 10403094675) (lf 30790016876566) (lf 136903762026649) (lf 3309929)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 2007269) (lf 15435874339)) (node (lf 1876141) (lf 15638012041) (lf 132507057627309) (lf 15369683030))) (node (node (lf 10268778631) (lf 132504104607917) (lf 6241820755) (lf 3293467)) (node (lf 17044108140551) (lf 66524279136281) (lf 121510733439131) (lf 117657945423896)) (node (lf 121508719730843) (lf 35737953509409) (lf 66528037642343) (lf 15436464230)) (node (lf 8486322021408760414342) (lf 1679437) (lf 132506990543024) (lf 15705350250))) (node (node (lf 13624270987) (lf 100617462112403) (lf 48934106488855) (lf 3211569)) (node (lf 118209782145159) (lf 136901614280857) (lf 761885) (lf 131951865233436)) (node (lf 17594266632206) (lf 1876173) (lf 136905372803241) (lf 136351656640566)) (node (lf 15637881001) (lf 15906480269) (lf 133605831098546) (lf 136355683172466))) (node (node (lf 14027071629) (lf 7852236853) (lf 5973401685) (lf 3211591)) (node (lf 7969822186296669536392) (lf 12550758555) (lf 63229100089443) (lf 16107044894)) (node (lf 319523) (lf 1646665) (lf 129758144512202) (lf 15369502784)) (node (lf 1417261) (lf 7583965261) (lf 66528306077753) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 120410819158163) (lf 7248511036)) (node (lf 12013723795) (lf 101717107957911) (lf 1117012018962530456) (lf 3285391)) (node (lf 120407060603019) (lf 864795044787683484) (lf 57181517660198) (lf 16107462768)) (node (lf 56628540153895) (lf 7181279307) (lf 1080994217999302828) (lf 133055269191766))) (node (node (lf 900812294652502150) (lf 16174686377) (lf 7852499029) (lf 3260709)) (node (lf 30238650327059) (lf 66524816023577) (lf 120960977551514) (lf 126454038577176)) (node (lf 121508719730829) (lf 35737886392352) (lf 66527500754985) (lf 16644423800)) (node (lf 2751782921) (lf 6241787981) (lf 64329148555315) (lf 16242221170))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 48384350666774) (lf 3326259)) (node (lf 3246879176145877778452) (lf 136901614182553) (lf 121510666338460) (lf 1335326)) (node (lf 18144022470681) (lf 6912811079) (lf 9150666052578913616040) (lf 119859250413626)) (node (lf 58827831877675) (lf 5436399631) (lf 7852679221) (lf 58827831877675))) (node (node (lf 936845489046913160) (lf 16443154611) (lf 66526426882073) (lf 3342667)) (node (lf 17044376608787) (lf 35738222026797) (lf 133606435250403) (lf 1425571)) (node (lf 1368227) (lf 5973352521) (lf 129207784521898) (lf 133053792796736)) (node (lf 4094042157) (lf 131955422757064) (lf 66528238960696) (lf 4094042157)))) (node (node (node (lf 11208302727) (lf 1369155862660481064) (lf 133605092909203) (lf 3227907)) (node (lf 14161436819) (lf 828762948696850582) (lf 51133398278219) (lf 3187075)) (node (lf 837755303000948874) (lf 1581231) (lf 128108608413863) (lf 12215238710)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 62129454063665) (lf 126458467762266))) (node (node (lf 5033287691) (lf 63225878454323) (lf 14832836821) (lf 3211559)) (node (lf 47830836371463) (lf 101717107974297) (lf 6241869909) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 680003) (lf 108807751456828358694338600) (lf 117659958689846)) (node (lf 7046832169) (lf 14832738507) (lf 63779392602162) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 8929061901273753084066) (lf 118211661586583) (lf 3244349)) (node (lf 119307280507017) (lf 33539064422427) (lf 6241853473) (lf 12885426206)) (node (lf 2214846489) (lf 6912794631) (lf 59380809351242) (lf 128655343566906)) (node (lf 129204361732267) (lf 5369282574) (lf 136905641320661) (lf 129204361732267))) (node (node (lf 1204243) (lf 16443220149) (lf 5973286937) (lf 3342675)) (node (lf 32437673615379) (lf 33539064438813) (lf 1876069) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 7315742765) (lf 1876035)) (node (lf 12684992683) (lf 63228026200147) (lf 136905641238713) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd423e8c3ed07b5 0x41c0a647d3870e 0x1f5e27b85228fab 0x13aa3ecc48b06a1) (w 0x14bc2fa47db82c2 0x1f7e0e485568fbb 0x1b3a3f0c3bd0fa5 0xd4c22947e385f2)) (q (w 0x1f9e06484688fcb 0x13aa3f4c107029d 0x1d543b287eb88e6 0x1fbe2f985a68fdb) (w 0x1fc60bd825b001d 0x92c318869f0ca5 0xaac145424b82fe 0x1fce17d83308ca7))) (q (q (w 0x184a3fac27d0bd1 0x9723fbc5db05fa 0xbec19947f984e2 0x18223fec1610ff7) (w 0xc7c36c47ff891a 0x200e383800e9003 0x20160898117001d 0x3a403c6ff0eae)) (q (w 0x44408a870b8e16 0x3a088c8070232 0x1bfc00741158e06 0xd14314866c8dff) (w 0x121c3ec47038c76 0x201e20d84608fb3 0x48609180090241 0x34a091c23b05c9)))) (q (q (q (w 0x1bec0074809812a 0x1cfc15587988df7 0x11cc3a7480b8ed2 0xb54079480d8e7e) (w 0x19643508632901f 0x188c32a481182fe 0x64a311c637049a 0xd1232ac78f0e0e)) (q (w 0x18a431d47078cc6 0x26425a462982fe 0x142428785ca8c77 0x20560f285749027) (w 0x3a40bc09b001d 0x13dc2b8481980a2 0x1e542a187909037 0x207e18486c2903b))) (q (q (w 0xaea410c52f0a31 0x3a411c7b91022 0x13bc37648258dee 0x142428785c8904f) (w 0x121c20984649053 0x6b60bb81ac9057 0x16bc2d583890aa9 0x142c2878602905b)) (q (w 0xe1c1c585b0905f 0x14c2ba84fc9063 0x1c9c23987369067 0x7fc1068574906b) (w 0x14341e38596906f 0x11c02680729073 0x20f620783509077 0x165241fc1cf0721))))) (q (q (q (q (w 0x1a7c30c48418a1a 0x5fc00086311087 0x211e2e986f2908b 0x186630d86190001) (w 0x1afa30dc5d10c25 0x1c8a424c2a90556 0x1a8a425c71f0556 0x142427d484d855e)) (q (w 0x14c2bb44fb82fa 0x13c2bb484f80a2 0xaac36f4851809a 0x1f64063846290a7) (w 0x215612182e488c7 0x16a242bc43d084d 0x1a7c33c48598af2 0x19c242dc6630cf3))) (q (q (w 0x15ec30b46718d3e 0x217e157877890bb 0x1692430c41b0975 0xb423548638af6) (w 0x10fc1a848658052 0x16bc0e6855490cf 0x10ec1a845558b52 0x182413e85e690d3)) (q (w 0x13bc3b9486b8c02 0x1744300486d8ee2 0x18140e7855290df 0x210c33148718c02) (w 0x2112331c3450002 0x3a421c23d0482 0x143c43541818302 0x1c0c0bf48738c02)))) (q (q (q (w 0x13e628484f88e07 0x136243ac38106d5 0x119226bc4d7069a 0x1f643f344d98836) (w 0x21e622185c890ef 0x181243dc415096a 0x119243ec601039e 0x5fa43fc46b0702)) (q (w 0xefc25a46238c46 0x174c2fc48818976 0x221626184a49107 0x198a443c401094d) (w 0xeaa444c3950736 0x222e25a84b100a6 0x111a2cac3cb0b29 0x17d2446c45f08ba))) (q (q (w 0x148c2e4852d0ba2 0x22462bd855e911f 0x198a449c5430b61 0x114c05c889587f6) (w 0x100c44a489788ae 0x1454299819a912b 0x8242ca48998a36 0x17e22cac5b10b52)) (q (w 0x53244dc4e70656 0x103c1d4489d81f2 0x130c254489f86a2 0x174c44d86149143) (w 0xfc42d0489b88e6 0x162c2ab48a38a62 0x22962f185df0326 0x17242e782770bd1)))))) (q (q (q (q (q (w 0x22a611d828c914f 0x64a455c2390e45 0x2d435348ad8b16 0x22c61f685a0915f) (w 0x1b62459c0c10299 0x57c36c48b58182 0x15e02c8056916f 0x13aa45cc5470a49)) (q (w 0x130c27348bb87d2 0x22fe25e84e6917b 0x1a9a460c15b0d85 0x133c27348c382be) (w 0x231e1b68466918b 0x232636c87d50e41 0x1744465c4c30c21 0x19b63368344919b))) (q (q (w 0x19141ed866107ca 0x14dc29a819b1112 0x114c28a851b0806 0x1c9446685c909da) (w 0xd6c215872b0dea 0x464460814c919f 0x30422b48c181ea 0x22e2469c6d911a3)) (q (w 0x22e60c985970346 0x2294291802d0a49 0x17242f188b9030e 0x154a452c34d09ee) (w 0x57c46448d5830e 0x14bc28a48c98db2 0x21c246cc73311af 0x1812456c87d115a)))) (q (q (q (w 0x2c414648db8ff2 0x237e0b2833291bb 0x57c45e48e185f6 0x59445e48e38db2) (w 0x34412b88c891cb 0x121c2e686a7012e 0x11ac23080ab0882 0x1a9c24788709193)) (q (w 0x21c2473c72d11c6 0x22bc22b48e988da 0x14b4300846d091e 0x1cbc1ad871f0a2a) (w 0x235430348af8bbe 0x11d435382c90b2e 0xd3439688e708da 0xa4c2a7860291ab))) (q (q (w 0x94446a858b0326 0x177c39686f7115e 0x177c2e485cd09da 0x235629788b0915f) (w 0x234e1ad88d30e3d 0x2fc473c06702a5 0x15e436c8107119e 0x234c14182570e42)) (q (w 0x23362bc88cd0b9a 0x2332467c1e90fe1 0x23ae39b8727106a 0x23b639182fb0c25) (w 0x23be12e800903d5 0x23aa478c3e307b5 0xdb44648727115e 0x1182457c72f0e52))))) (q (q (q (q (w 0xc0c17248c986da 0x26c007811d0e42 0x201436180f50476 0x12c422185cd0dee) (w 0x1cda402c8af0976 0x159c2e485df119a 0x177c41a87290e5e 0x22be39385670b92)) (q (w 0x22bc1d388170969 0x173c22084431192 0x20142b386f70b92 0x2d4157828c900b) (w 0x233645b84e6915f 0x121c471c8e30d4d 0x1192475c0cf08ca 0x1b62479c4610056))) (q (q (w 0x23ac38f82af11ba 0x121439b84870d4e 0x23cc22085cd0476 0x139a46ec8f308da) (w 0x58439148eb82ca 0x130c18e86d909ce 0x237439388d30e52 0x234e39788050e52)) (q (w 0x1bdc46d82531159 0x181246dc5df0e5a 0x1a9c2e688db0592 0x1441a84750bbe) (w 0x11b440288dd0e4e 0x237615085f691b7 0x234e39488db11a5 0x1400182ed023d)))) (q (q (q (w 0x12c426884430b9a 0x236e46988050976 0x1c8412e831d11d9 0x17442f186f705da) (w 0x159c2e485cf10f6 0x142bc88d311b6 0xbc40f542ed900a 0x17442bc88ca900b)) (q (w 0x1ca417684f70b92 0x12c4029881691a7 0x173c22188d310f6 0xbb427b88a50b92) (w 0x2322176c72d0dee 0x1744308481791e6 0x1392464c5c9114b 0x1cda469c72d11d2))) (q (q (w 0xfb446988d591aa 0x130c2e2872f0e66 0xb1e16386088b8b 0x23242e288a50b99) (w 0xd4426185890af2 0x20122e2c72d05da 0x12c4394480580a2 0xd441e583c10b8a)) (q (w 0x23ba2e2c72d05da 0x149401681a1119e 0x64c2f4854b0a46 0x17242e7857704ee) (w 0xf042c685c509ee 0x1cb437b82ed06a2 0xfb445288d285db 0x129a2e2c7330af2))))))) (q (q (q (q (q (q (w 0x1c8436c88c9820e 0x58436c48d38642 0x23a626185c491b7 0x1cdc29785791161) (w 0x23a6397873311d2 0x1a9c391847511c9 0x181445682cf059a 0x22b6393872d0dee)) (q (w 0x20d4472c35b08a5 0x10e421e8727115a 0x23a42c483510822 0x1cbc17683f90e5a) (w 0x1b0c26785c4915b 0x15dc02881eb0232 0xf2c25b86f70b86 0xd442c483c10b1a))) (q (q (w 0x22b4394872d082a 0x114c236887105da 0x106c393872f06b6 0x10541a8858907f2) (w 0x1cb417688ad0e52 0xd442c4873311aa 0x1cb44568729082a 0x171639782ed0af2)) (q (w 0xa5630382950ff1 0x152c29281c50c11 0xd442c68192915b 0x15da46ac43d0bc2) (w 0x68429248e983d6 0x9442e548ed8a96 0x206425b48ef8bc2 0x68c46587290842)))) (q (q (q (w 0xf041e585250aee 0x10f446a83510a96 0x15e439686f70ba2 0x20662e284f705da) (w 0xda422d88cf0529 0x168429685230a4a 0x10941e0857707da 0x15e439686f706a2)) (q (w 0x13dc40c85cb013e 0x129214ac2ed0b8a 0x80c2bb88cb8726 0x130c14a834d0b2e) (w 0xbb41fc872d093a 0xa5639985c509ee 0x16342bb8805096d 0x10541a883c10796))) (q (q (w 0xa542e5872909ee 0xbb42e284f71032 0xd1214ac6f70e5a 0xfb427246678cce) (w 0x6aa40cc4c3100b 0x148c292825106d2 0x97246ac5570326 0x62437b88d305d6)) (q (w 0x107c45285cb11aa 0x15dc2618819106a 0x1bdc1a883c10b1a 0xbb41fc85790e5a) (w 0xa5439985c509ee 0x1494016836a8b1b 0x1682469c523114b 0x10441f688d30a5a))))) (q (q (q (q (w 0x13dc17685790b1a 0x14aa2c6c7330b8a 0x114a3efc5230fbe 0x1ca420d8727106a) (w 0xd4c17683f90b1a 0x171427b82950fbe 0x150c30042958e5a 0x23561d488e88b1b)) (q (w 0xc1b581ab0a55 0x64c128825311aa 0x172c27b88d30a8e 0xd4420a8411087a) (w 0x1bdc14a858b0b12 0x171427b82ed0e5a 0xbb646186d8852b 0x171637b800f018e))) (q (q (w 0x1cca461c3930ae9 0x235640b846d1032 0xfb4474c46d09c9 0x12c425e881711eb) (w 0xd4446a87290742 0xba246ac7330e5a 0x119a47bc721020e 0x2ec22c48f986a6)) (q (w 0x146c0cc88951112 0x19ac341868709ea 0x11c4237839b068a 0xfb41ad84e50fa2) (w 0x156439586f50e4a 0x1ccc3968351075e 0x130c393871f0e5e 0x13a40ad86d891f7)))) (q (q (q (w 0x12f426986c307da 0x23ec39483a10962 0x16d4399872d06a2 0x5c28d48fb91aa) (w 0x1a1c32184f51132 0x11bc1a2866b0d06 0x1c9427283df08e2 0xfb41ad872b0dea)) (q (w 0x15642da84c31133 0xa0c3978733075e 0x12f444c48fd8e4e 0x23f439483a10962) (w 0xd441d785590b6a 0x1ccc46a87270e5a 0x226647d82830e5e 0x225c44481050951))) (q (q (w 0x115c20183fb017e 0x174430a489788a6 0x23ee276851491ab 0xd1247ec1070951) (w 0x13b42e448ff8cd6 0x123446686a69203 0x2336261881708da 0x13941f488970db1)) (q (w 0x130c39586f50e4a 0x146c0dc8540912f 0x1a3c27a89038a2a 0xd1433586830d0e) (w 0xd6c44b847108de 0x1bd439288cd0e4e 0xebc2ac85b50e56 0x226439785eb0b32)))))) (q (q (q (q (q (w 0x1a9a335c72d06a2 0x11b42408465018e 0x23361f184e4912f 0x205c23689058aaa) (w 0x241e44c82950e5a 0x130c48388351209 0x1cb43358899052a 0x7ac0fe85ae8cd7)) (q (w 0x12c41778051078a 0xe842ba86f71102 0x216e42d8344920f 0x226433589070e51) (w 0x19ae14a872d06a2 0x22aa44cc485102d 0x123c302490782c2 0x242e08e84ba9213))) (q (q (w 0x115c486c0b30db1 0x243e236848f0d4e 0x2446300852d0a29 0x2264393835b121e) (w 0xba4390490f8e5e 0x12ec0ea80f505e2 0x243a178c23b0aea 0x19ac2ef85c909da)) (q (w 0x244e060828c921f 0x20d440c89050e65 0x243c14a872d102e 0x241633584c30882) (w 0x155246cc8d90e5d 0x1f44399891591e2 0xe4c40b872706b6 0x1cb448287290962)))) (q (q (q (w 0x1104397890f052a 0x23da482c66b0886 0x23de11d81d505d6 0xf8c1f685550e65) (w 0x1f6435388b709d6 0x11b4487834d0e5a 0x1b6248bc2950cd6 0x130c27248f791ee)) (q (w 0x1cb446c855507c6 0x1cbc1ad846d0e6e 0xe4c48a88d89233 0x246439484b1122b) (w 0x10fc48b872706b6 0x1cdc33582950e5a 0x1724276872f121e 0x23dc461466b920a))) (q (q (w 0x23642aa83e307b6 0x1cbc39b872d06b6 0x24660538446922f 0x17344878295122d) (w 0x1c9c48285c909da 0xbc248bc66b102e 0x1cdc396835b122a 0x1ca440b87270e5e)) (q (w 0x243c14a866b122e 0x24142e484ed0b9a 0x15bc02a83a885e3 0x30438f466b8ae2) (w 0x13b41c9856e920b 0x245626184e8921f 0x245e10b852d0b55 0x1f4248dc35b07b5))))) (q (q (q (q (w 0x14b42fa491d86b6 0x1cdc4698835123f 0x26c00788f31243 0x173c2e886f710f6) (w 0xea42e485df0882 0x15bc40d834d00aa 0x1bde178829509ee 0xe8439488f70b9d)) (q (w 0x15bc39686f706a2 0xa54178881b09ee 0x1bde2a185a885e3 0x13e247bc2c30c09) (w 0x5ec13044f982fa 0x6ae0bb81aa84c3 0x13f22f3c50f0bcd 0x5e40f544fd82fa))) (q (q (w 0x7b60bc81ec83d7 0x97a0d7c177035d 0x5ec12e425f82f6 0x1fd628787f484bb) (w 0x154a2f4c50f0bd1 0x142c2ab45538a16 0x165e28685968aaf 0x164a2c8c50d0b21)) (q (w 0x5ec3fc45938a1a 0x7760b881dc8ff3 0xd8229ec5030a79 0xcf41cf43618676) (w 0x14fe281853e873f 0x17722a0c5030a81 0x5cc12645dd8a0e 0x9260b98248849b)))) (q (q (q (w 0x161a0cdc16f0335 0xcfc20645878a0a 0x102619f8408881b 0x76a205c33f0815) (w 0x5bc0ce41db82e2 0x13ce0ba84f2833b 0x13d2278c17509e1 0x31c41544f582ea)) (q (w 0x92e0b9824a9057 0x20ca411c71b1045 0xcf4444483382fa 0x225619f88949113) (w 0x245cc0071171 0x189c00046258c4a 0x187630e80008c4f 0x230fc61f0001))) (q (q (w 0x18c40bf40018c42 0x18c6319817e8c43 0x5fa319c63502fd 0x18e40bf46358c6e) (w 0x18de332834482ff 0x1a121a2c6690689 0x1a7c31e46398d3e 0x191e34f86468c7b)) (q (w 0x1872332c6a10ce5 0x1a84318461d8d42 0x18de35086368c63 0x18ca30fc69d0c3d) (w 0x1a7433346338d3a 0x190634b86408ccf 0x18d2000c6970001 0x1a5c1a246358d2e)))))))) (q (q (q (q (q (q (q (w 0x18be341862e868b 0x1892334c6830cf9 0x1a0c47f46258d06 0x191633086448ce7) (w 0x195a326c6610c99 0x198431346578cc2 0x5de0bb800e8c4f 0x3a0c2c185001d)) (q (w 0x5e4007417d82fa 0x5ee0bd800e82f3 0x3a0c1c183001d 0x1c5c00746618dae) (w 0x1a0e38e800e8cfb 0x64a007c713001d 0x2c0c94007800e 0x3600681928017))) (q (q (w 0x13c20c9c34109e5 0xd0427a44f18682 0x64e280819289e7 0x13ca278c50109e1) (w 0x142427e44f38a02 0x13f6028883289eb 0xf82342c50d1171 0x1a5e25584590296)) (q (w 0x109234ec1a904b9 0x1a7e04f817b06d2 0x1fe2350c3991235 0x1c0bd46d7852e) (w 0xbe419947138016 0x3f607e86c28e2f 0x1c0a38ec3cb0b5d 0x14dc381437786ee)))) (q (q (q (w 0xec44a48338a6a 0x21e621d88789173 0x23fe2e5843d0b9d 0x16a42d882091081) (w 0x1cc444887329237 0x2fc05c86269247 0xc1c314492582a2 0xc0c2628616924f)) (q (w 0x24ae2ef858c9253 0x24b61ae83550cc5 0x1092480c3f91201 0xfe43f2492f813e) (w 0x24ce313867e9263 0x2c00680071049 0x24de1fc85cc926b 0x165249cc1d70e05))) (q (q (w 0x85c19a493b8a86 0x24fe2a185b1127b 0x2416400831d1209 0x250625883f908a9) (w 0x250e23583691049 0x12a44a2c4071111 0x15e43084947894e 0x252e1cc84a49293)) (q (w 0x1cb416682d31269 0x16e62dc8614929b 0x1b624a7c5790add 0x80c2cb4951829a) (w 0x1c0a4aac57712a7 0x1fdc29c853b03ee 0x255e2d085a50c26 0x22224acc2af0bf1))))) (q (q (q (q (w 0x16ea4adc35d06aa 0x19cc347495d8ba2 0x161c339869492bf 0x1a3429e496183f6) (w 0x25441249638c62 0x20924b2c46511e6 0x12c425a809500a6 0x103c4b3c46511e6)) (q (w 0x160c2c0870292d3 0x25b62bd85a092d7 0x25be1fc83930961 0x234a4b8c45907b6) (w 0xfe423249738a86 0xa6e14d846492eb 0x24d24bbc02708d5 0x216c20549358e5a))) (q (q (w 0x12941e984e492f3 0x641b0497b88a6 0x25f6033866286c3 0x14f62fa81c10a79) (w 0x241c36c497f8bf2 0x260e200897a9303 0xf7427481470db1 0x15ba4c2c3990952)) (q (w 0x13dc1fc88cb9196 0x1cb42aa898785e2 0x262e11889349313 0xf741ed866f06c1) (w 0x263623e84dd0c6e 0x18424c7c1650d4d 0xa5439a89918ba6 0x6ec2fb49938af2)))) (q (q (q (w 0x13c24cac53b0b4e 0x9a42de85f70a5e 0x1a1c4ca817f04ce 0x18542c185810ce6) (w 0x201423e84790c22 0xa324cbc3ed0ba6 0x5fc0418089054a 0xd7c0d9819b1112)) (q (w 0x169c46c85170b06 0x1a1c29784f30b42 0x18dc339872f0c7e 0x11e41ca8987094e) (w 0xfb4402888508fa 0x1cd417883f91326 0x1bd42618733132e 0x1cdc398872b0e4a))) (q (q (w 0x26662bd86109327 0x1cac26185d3132e 0x266e39b86f50e4a 0x11a423080990851) (w 0xce429688dc933b 0x58448387230b56 0x15e417986d911bb 0x1cdc2e986110c2a)) (q (w 0x18540fd8586933f 0x1a4c2e989a18c22 0x267c27483e50cce 0x11f439987250e56) (w 0x251a4cfc73708f2 0x3ec0a6814f002a 0x5540b386c30db2 0x161a4a3c6f50e56)))))) (q (q (q (q (q (w 0x151429145878d26 0x19c313469386c6 0x1b641a9810507c2 0x12a437a872508c2) (w 0x252c20383f90732 0x267c4c283e50cda 0x11e424086a7128e 0x1cac236883508fa)) (q (w 0x251e39b899b0e4a 0x17d4308852d10b1 0x251c27283e30ba6 0x251e4cd87330e6e) (w 0xcda46dc8db0e45 0xc8442585f7122e 0x212e39182fb0e42 0x148a48bc4c3128d))) (q (q (w 0x1cbc27b894786c6 0x1cc42d0852d0a5e 0x17da4cdc3ed130a 0x66c0bf85db054a) (w 0xd7c28b85a70366 0x1cac39788d90a5e 0x19aa46cc7330dea 0x1a1c27988d909ee)) (q (w 0x160431b86730c7e 0xd1c4cd85790b06 0x1cac4c287311326 0x11e423e849d0e4a) (w 0x1cdc48b8735106a 0x19aa46cc73307da 0x19ec2054993868e 0x12a41a286d90202)))) (q (q (q (w 0xe644a5898507ca 0x1a4a4c2c7250e56 0xb2c49a499b89ee 0x584391833905a2) (w 0x267e0aa86d9120e 0x22844d1c08b0815 0x13cc28a83d3110a 0xd14339867b0d0e)) (q (w 0xbcc4cf84e907ca 0x1cac30886170bda 0x1cbc2c585790e4a 0x261439882951336) (w 0x11cc23c84810d4e 0xd424cfc73508fa 0xbc44c4841107e6 0xe242d549a58e5a))) (q (q (w 0x26a64c089a78b5e 0xc1c0bf49a5934a 0x145c19b8335036a 0x24d4279872304c6) (w 0x1a1c11882390e5e 0x266c10b852d0aa2 0x26242d785a90ce6 0x269427483e307ca)) (q (w 0x1cd437a87250e56 0x11cc23c89850e62 0x20d446c899f08fa 0xa5246cc737122e) (w 0x19a434349859336 0x12924cfc1930816 0xf6a4d1c8a11346 0x1f9a1b0c3dd06c2))))) (q (q (q (q (w 0x264c4c347e786d2 0x20124c3c49d09ee 0x8e42d849a591b2 0xc1c4d6c7231357) (w 0x1454296853702fe 0x1a1c4d184f307a6 0xf941a286730cf6 0x13942ed85d907c6)) (q (w 0x1cbc1b786110c2e 0x1cac2ac8985052a 0x112439a86f50e4a 0x10c430849858af2) (w 0xf944bc89a38af2 0x12a4272808b07d2 0x261439883991296 0x261622487250e56))) (q (q (w 0x261427283e31311 0x245c39a873711b2 0x139a4c4c9a50e66 0x1ccc4c289891352) (w 0x1cdc48b88d9134a 0x26be4c085b29313 0x25e421885f50a5a 0x22c1f183e907ca)) (q (w 0x252c27384a909ca 0x26144c487310732 0x1cdc392872b0892 0x269439988d9122e) (w 0x262627b88a6930b 0x1864254803b07c1 0x115c28d801b1112 0x19cc383868709e6)))) (q (q (q (w 0xfec20184e507ca 0x1cbc4d2c35b12f6 0xd241b789891363 0x1cac3968559052a) (w 0x245c39a86f50e4a 0x2614393897b07f2 0x541f049b391b2 0x22544dac35d08ae)) (q (w 0x139402083e907ca 0x1cc41cc84a90ac6 0x1bd439585791366 0x23644c2872712f6) (w 0x269427b872e9367 0xbc41a3836f0cd6 0x1bd4392872b0ab2 0x25ec1fc8735093a))) (q (q (w 0x15941ad8192934b 0xec02089b787c2 0x1c1c34389b50c32 0x13941f483e50ce6) (w 0x269439883990952 0x25ec20183fb1366 0x1c9439589850e4e 0x236646c89170dea)) (q (w 0x11a248bc4f70add 0x130c46c49858196 0x4c144819a91b3 0xf7c28c85fb036e) (w 0xd141f4853506fa 0x6de392872b0c82 0x1c8a144c90d0d4d 0x19cc0bf8307120a))))))) (q (q (q (q (q (q (w 0x184c0e0853504d2 0x10342e988830bea 0x15e426581b70cf6 0x10bc37a87250e56) (w 0xd6c2298457010e 0xedc1d983da86fb 0x24361fa85a88c83 0x144439683e30aa9)) (q (w 0xfc00a8626934b 0x26924d9c3df07b6 0x114c04389b3121a 0x1c9c1ad883508ae) (w 0x14d433687250dea 0x10342e985f50a5a 0xdf432081b70cf6 0x114c22b842f010e))) (q (q (w 0x1cdc392872b06b6 0x6de41a872711b2 0x246c4c489310fad 0xdf61a383490a8a) (w 0x114c22b80870819 0x1cc42af83d3121b 0x1cd40c9837d052a 0xf8c2bc872f0e5a)) (q (w 0x174c29e888286fb 0x1a34343867906fa 0x131c31b86730e0e 0x1c9439583e907ca) (w 0x20d439388d90e6e 0x1b621bec1b70b32 0x52436c453d8172 0x10344d9867e9263)))) (q (q (q (w 0x26962298457010e 0x157c1ec81530db1 0x223c04584f70e62 0x1cd41fc8451081a) (w 0x15143eb488f86a6 0xe742af49b9852a 0x14f431389b90e62 0x19e40c9888f08aa)) (q (w 0x19cc33687070d0e 0x26941a9835506ba 0x1bd4392872b0e6a 0xce24ddc5790e5e) (w 0xbcc19587231302 0x220c30989bd8542 0x132c26389bb0ba6 0x1cdc1be84eb02aa))) (q (q (w 0x6dc41a872711b2 0x157c398437d8af2 0x24341a983d31372 0x1c1c34386790326) (w 0x1c9439583e90ce6 0x26ee39a85790e5e 0x26fe1f483551349 0x17d4391860f0669)) (q (w 0x16bc29682170472 0x27061f184e10b52 0x1cc41ce853d0c4d 0x24c41ee8393122e) (w 0x25fc305888f08aa 0x24341ae89c109d6 0x1a3434386790326 0x18dc339866d0e0e))))) (q (q (q (q (w 0x1cd439785990e56 0x132c39286f5137e 0x18dc346897e8a7b 0x115c49883de911f) (w 0x223c1f4835509d6 0x1cac29e84cb0ba6 0x1c9c46c87370e4a 0xdf40db8599106a)) (q (w 0x216c48641b7898e 0xbc41b7834486fb 0x114c48683f90cf6 0x14f639a87250e56) (w 0x1cb41a8841505e1 0xf8c4c084ea9263 0x184a4c0c5a90b56 0x160c4e0c5a503ee))) (q (q (w 0x13c42de826502fe 0x17d429c86730d0e 0x9962e98883132a 0x160e2d0860b0be9) (w 0x1cd429e83530fad 0x1c94395855904ca 0xc2a4e1c72f0dea 0x255c197826903ee)) (q (w 0xc2e2e988830c26 0x7c40bf87f703b5 0x64c4918561073a 0x1cc42bd85a50616) (w 0x1bd4392872b1386 0x197c29786870e66 0x14e433386730c92 0x131c2c1852d0a76)))) (q (q (q (w 0x1c9439584cf0996 0x6dc39983ed09d6 0x236439b8727106a 0x16ec0468408836f) (w 0x266c17845838b7a 0x1f644b249578836 0x12c425a83a70742 0xe842b749c38e5a)) (q (w 0x219429449c58b12 0xe9c089882506d2 0x20f2432c4b1096a 0x1cb44c088650b12) (w 0x107408b8824907b 0xda4432c4b1096e 0xe4c41e84f50a46 0xfa4296837507b6))) (q (q (w 0x174c44785f506de 0x1664392872b0b6a 0x324235483d8a22 0x209424d83691303) (w 0xd341d1811312ca 0x222c25884b5068e 0x20f439a841b12ae 0x1ca40db84bd0e6e)) (q (w 0x1b0c26384cb11b2 0x7e419a483d899e 0xacc0bf83070c26 0x1cac1f184e1135a) (w 0xfc1cf49ad8dea 0x13bc4e3c3df07b6 0x19e44d685830a26 0x199c33987070cea)))))) (q (q (q (q (q (w 0x17d429685370a6a 0x1c9439588830ba6 0x1d2289c4c70996 0x59c3ec89ad8786) (w 0x11ac05680210d4e 0x18c03280ab0c4e 0x1384336814f029a 0x1cac39683e307d2)) (q (w 0x131c26586f50e4a 0x272600884cf0d86 0x57c1a989810d4d 0x25944e484eb07b6) (w 0x14c08986d9104a 0x12c425a839301ea 0x133c36184bd0836 0x223c28987329393))) (q (q (w 0x1c9439583e907da 0x272e2e984c70996 0x1cdc41e85130e5d 0x6dc4e487350892) (w 0x1692289c8d90e52 0x199c2bd865f0616 0x1ccc3ee853904ca 0x17d44e584eb0a26)) (q (w 0x131c4e487350ba6 0x1c9439584cf0996 0x236439487370dea 0xbb2132c1b70892) (w 0x2192176c5c50192 0x1cbc4c683930fce 0x11e422487250e56 0x12f423684810d4e)))) (q (q (q (w 0x21dc20e88248617 0xe9c1d0872d1386 0x144c06488648a27 0x1cc44e3835308d2) (w 0x19d426e830b09de 0x11e4392872b0cce 0x11b424086a708fa 0x1b0c2658729097a)) (q (w 0x1c1c33c8583099e 0x1c9439584cb0ba6 0xc2e23c847d0892 0x157a2e2c0ab12a1) (w 0x6da32fc3bb0766 0x1cdc13288d90616 0x1f9e20d89668617 0x11b43f3830b0e69))) (q (q (w 0x1ca425e81b704ca 0x8e419c41b791b2 0x226c15082f30e46 0x55444185d30c2a) (w 0x1ccc393873709ce 0x1a42132c1b7100a 0xdbc4b1430b8c52 0x24840fd82690382)) (q (w 0x184430a85f50bf2 0x1cbc39b86f50e56 0x226e1d08930907b 0x1f5c4dc8545122e) (w 0xd4c2ec853c9243 0x1cdc27b8921107a 0x1cbc39a87270e52 0x9a4314483d8e66))))) (q (q (q (q (w 0x17d40e086910afe 0x17e44bf86110c2a 0x17ec15a87229243 0x16a42d7852d0472) (w 0xf4c2af857f02fe 0x1a1c33c8193121a 0x17644dd86730e0e 0x20f439889210bb6)) (q (w 0x1cdc37a87250e56 0x2014399872711b2 0xf941f483e304ca 0x185241ec1b709ca) (w 0x24860aa85f9137a 0xd6c49085d906f9 0x1cdc392872b107a 0x2014399872711b2))) (q (q (w 0xf941f484e704ca 0x250a132c1b709ca 0x12d41d1809b05da 0x1d241ec88b0962) (w 0x37c44083cd0096 0x118423587d905da 0x1a9c41e85950a3a 0x5543968957116e)) (q (w 0x45c26d43cd8836 0xe9c4e1883d90c2 0x21fc45b82ed0d4e 0x13e417883470692) (w 0x106c2e485cd079a 0x24842e885d30e6a 0x1ccc27283e309ce 0x9940db8737100a)))) (q (q (q (w 0x1182132c8d90e52 0xbc41b187d70716 0x1c841818614879b 0x12ec08b811d0d86) (w 0x225c4798825074e 0x2682490c5d308da 0xe424a1c6730d2a 0x32c0d5803507ea)) (q (w 0x151443b84690a52 0x250c1d7835106c6 0x1cb42ac8921081e 0x11f423687250e56) (w 0x1204353872908f2 0x1b0a01ac5d30b32 0xd4430c84d101ee 0xe425a888100ce))) (q (q (w 0x209436c80f507c2 0x118447985c506a6 0x1c94396889708ca 0x212a07bc46d0dea) (w 0x138c2e985af0472 0x160c2ad836107c6 0x18dc383866f0cf2 0x184430a85790afa)) (q (w 0x1cac28880350e62 0x11e4239847d0e4a 0x144a01ac7350ba6 0x12b444f882506ca) (w 0x1a9c3968921083a 0x15bc1d383a10902 0xd862e986110af2 0x13bc2be885b0b05))))))))) (q (q (q (q (q (q (q (q (w 0x13ec30883610e62 0x1cd42e980350e5e 0x11f439487250e56 0x20f201ac47908e6) (w 0xbc41d383470692 0xf5407b43618836 0x119405584e902a2 0x237207bc46d0db2)) (q (w 0xbcc38380f702aa 0x184430a85790afa 0x11e423e87250e56 0x11b423083630db2) (w 0x17c445485cc81ef 0x21e445343918ba2 0x1cc41c880f709f2 0x32c412871f06c2))) (q (q (w 0x225c23288f30156 0x1cb401a841b0fce 0x1ca441a846d036e 0x99424086a711b2) (w 0x15644cb40358e6e 0x1cdc37a87250e56 0x1cd401a8733036e 0x1cc42e9899881ef)) (q (w 0x6dc39b873501ee 0x218207bc0350e66 0xe4c3618391822e 0xd4c36c87d102b6) (w 0x106c232846105da 0x1ccc1f684e901ee 0x20d423681b7006a 0xd613288d90e52)))) (q (q (q (w 0x165a07bc03103a5 0x15dc14a8203068e 0x14920dbc4f7122e 0x16a2132c52b0706) (w 0x19433145c587c6 0x245c1df866a8cdf 0xda4234473789ee 0x3240638824906b)) (q (w 0x12dc04e8426907b 0x86c15a87f29097 0x225e17d833490b7 0x22a61d480090849) (w 0x114a46cc0bf1111 0x17c430a48dd87f2 0x129408088d89243 0x1cba46cc4a708b2))) (q (q (w 0x86c19849438fae 0x176c2ec896b056a 0x165a4a8c6170c2a 0x255e2bb856f03c2) (w 0xf9e1f385810b41 0x259e1a483631339 0x26361a385451235 0x16fa4cbc0ab12e9)) (q (w 0xe4c25b49b987f2 0x134c2688350937b 0x15dc1e589529387 0x12241a849538ade) (w 0x24fc1f184e89397 0x18cc32481dc927f 0x271c3388706939b 0x11c41ad83b30ce3))))) (q (q (q (q (w 0xece21983ed123a 0x132c4afc95f0a7d 0x13ac0df837b098e 0x273e2d085a509d2) (w 0x13a24e8c60b0abd 0x8e42d749d3899e 0x148c01681aa93ab 0x24ec39949d78a4a)) (q (w 0x276639683e307da 0x276e39182d50d4d 0x107420b887510d5 0x148c292802d104a) (w 0x10f443544178e5a 0x1f824eec5430b1a 0x159c2d489dd0872 0x12d425b83a7082e))) (q (q (w 0x275a20bc5430e5a 0x149445686090532 0x12c41d083508533 0x21d41c0845b090a) (w 0x148c292802d0532 0x262e0e5898a93bf 0x12c42b389e18b56 0x21ac30489dd0bca)) (q (w 0x1cb42a189df0b1a 0x278e1f985a893bb 0x241c27549e58b12 0x279e23685670b56) (w 0x27421c89cb084d 0x17144f349cb8962 0x277c4f289cb0ace 0x1cb42a1841713ba)))) (q (q (q (w 0x91438f4417806a 0x101441285c10352 0x18e430c84f100fe 0x14ac39383550e0e) (w 0x64032842b12d2 0x1f441ee835106a6 0x15bc1c983a1074e 0x15242d083e70af2)) (q (w 0x1cac39682990a5a 0x14442ac86f50e4a 0x91c390429987da 0x101405c85c11182) (w 0x19421587070c32 0xf741a883550032 0xe4c1d087270fa2 0x1cb425884b508c2))) (q (q (w 0xfb437a87250e56 0x57c0b089da8b8b 0x1744305860509d2 0xf9c2e283f90b76) (w 0x14b42a4851d0b42 0x230627683ed006a 0x112c2e284cb1009 0x12c41c987d106a6)) (q (w 0x174421e87270b76 0x21ac300834912d2 0x1cb414c84ed1182 0x250214cc735006a) (w 0x1c9c1a889050742 0x1a9c2468491091e 0x1f6c275872302be 0x1ccc1f6829908da)))))) (q (q (q (q (q (w 0xa6601a872d082e 0x105e20280b908b1 0x1c1c26385d51341 0x105c31286190d2a) (w 0xfa41f2806500ce 0x1c9c1ad83db07c2 0x12d41c983a712ca 0x1bd4392872b0962)) (q (w 0x6b414f45c58ab2 0x215c2a78277000a 0x1814304843d0bce 0x304353871f0592) (w 0x114c22c84750156 0xfe4397872706b6 0x1a562a68350835b 0x17140d6896910d6))) (q (q (w 0x166439787350e5a 0x19ba2e2c4fb138a 0xf841fe83e907ca 0x26d420b845307b6) (w 0x12141a8466f86b6 0x25bc22948578912 0x215c393835b0cde 0x1cb44e285c508da)) (q (w 0x1cd437a87250e56 0x13a22e2c4fb0e5e 0xf7c0a484eb0766 0xfb42ac835b12e2) (w 0x16fc12286189183 0x11ec305871f0e0e 0x209427584e9019e 0x1a9c1fc841d05da)))) (q (q (q (w 0x194289846108d2 0xf741a9835f06ae 0x15bc1c983a70fa2 0x14b42d083e70af2) (w 0x1cac396896910d6 0xfb439a86f50e4a 0x1a9c0af84ea848b 0x1c9c122848d08da)) (q (w 0x171439983ed1182 0x1cac14c872f09f6 0x1ca436c80350e4a 0xa6602881ea848b) (w 0x1392289c549128d 0x234a2e2c4c708de 0xd42460c5230702 0x25f24a0c491091e))) (q (q (w 0x19bc1f0846f00ca 0xf941f4835b082e 0x251e23684e68cdf 0x24fc40f84d110d6) (w 0x16c448382390e46 0x150c25e872d07c6 0x110c435481f806a 0x25be2a1858d12cb)) (q (w 0x1f4e21f83c50fa5 0x1cb440f88e912dd 0xa6240fc035097a 0x15dc25d858b05de) (w 0x6b433783930ade 0x1bd4392872b0e4e 0x6b627d872f0e6a 0xa661a4854d10d5))))) (q (q (q (q (w 0x6b414c8869102d 0xd427d89c50e5a 0x4d407941ad903e 0x270c01982d50672) (w 0x241c36186a70e46 0x5540ad815f02c2 0x12f439681ad09d2 0x241c4184135806a)) (q (w 0x11b421f84e706a2 0x207c27d89c5026a 0x181209ac4bd0e5a 0xb5407980a50bce) (w 0x1c8c26889c30066 0x57c0b086c30d4e 0x11b4274815502b6 0x4d439983ed100a))) (q (q (w 0x91425e80350e5a 0x12c209ac7290db2 0xb5430441ad9096 0x24d41178722848b) (w 0x269c10b81cb066e 0x103c14d42ef8542 0x234c304852513ae 0x150c14c88ad10d6)) (q (w 0x1c8c29682448537 0x57c0b085a10d4e 0x17ac392872b139e 0x6fc4af481f8a22) (w 0x58418e87229097 0x23a608984b490d3 0x21941d18825083a 0x241e2bd881e90cb)))) (q (q (q (w 0x1cb414d873307da 0x21943614971806a 0xda427384cf10cb 0xd427a85430a46) (w 0x215c24686a702be 0xd439685431182 0x1cc427a897108da 0x168429688c092fb)) (q (w 0xd40af86a7091a 0xfb42bd89cf07da 0x14444b8897d0e66 0xd42f587250e56) (w 0x222a4b8c73109ea 0x21ac300834d087a 0x19430c497d8e5a 0x26860a8814d0112))) (q (q (w 0xbb40ad800310c9 0xebc2ea87071342 0xd4405585bb0b82 0x11844b4846907f2) (w 0xd6c1af83570e4e 0x25f4296851506a6 0x1c94395872d0532 0x1cbc27780350dea)) (q (w 0x2196398873512e2 0x76c2eb823f0b79 0x1bd4395864d0c52 0x131c2ea861092d3) (w 0x7c429989690cda 0x228c2b085a10b4a 0xfb42bd839d072e 0x1c9439587331246))))))) (q (q (q (q (q (q (w 0x160a491c73109de 0x240c1ad83d313a2 0x1c1c347867912d3 0xfa41f284c70ce6) (w 0x25f627784eb09ce 0x1c9c1ad890508ad 0x5843538723091a 0x2194236897d02be)) (q (w 0x25c439789230b32 0xd42f587250e56 0x1cc436c87290e6a 0x19bc1ed4865826a) (w 0x1f842d4466f86b6 0x66c3128642920b 0x115c1ce81b90036 0x145428d841711a2))) (q (q (w 0x1c94395835b0cde 0x1cca0cdc4ef0dea 0x1cb44ec829b120e 0xa6e39884f5006a) (w 0x11bc339868f1205 0x19bc0cd839708e2 0x1bd4392872b06b6 0x2ac4d0419b89de)) (q (w 0x1c1c1a9835f08d2 0x14b41d783e90a2a 0x21ac1a884e90baa 0x10ec0ad85bb0b82) (w 0x270c40b86c307f2 0x16640cd87270532 0xa6c39784ef1246 0x1bd4392872b0e5a)))) (q (q (q (w 0x1cc439a80350bd6 0x2764272429b897a 0xe5e23684bd006a 0x66c353848d0e4d) (w 0x1cbc273880502be 0x17ac14d846d072e 0x12f43988735006a 0x1b64394813510ca)) (q (w 0x15342d08732826b 0xe24435419b8a5a 0x191c0ed429b8692 0x40444441db8c42) (w 0x1b6446c84a706ba 0x100437a872b110a 0x130c4c1846f08e2 0x27821cbc735026a))) (q (q (w 0x18242e885e51292 0x1cb42a1858d10d6 0x228448785bc8c8f 0x181408382430ba2) (w 0x1c7c18d82d50e42 0x21a42bc86a70e46 0x13a440f815f02c2 0x1b64323873307da)) (q (w 0xd409a87350986 0x441f488888c8f 0x104c0b08825122a 0x18441a887230baa) (w 0x15e42c481e90636 0x4042b785770e42 0x22142538393020e 0x1cb414c881707f2))))) (q (q (q (q (w 0xd426186f50e56 0x7a627d8735026a 0x22842d08393129d 0x1c8430481070a5a) (w 0x1a9c391831b05aa 0xfb4274815f02c2 0x191c27d81e90e66 0x130c1cb87270db2)) (q (w 0x18120f4c035026a 0x3d40a643978582 0x19be0fe88c28c8f 0x24d439182d7131d) (w 0x263c391481f929a 0x154c0c485e6904b 0x21a61f6896c90cb 0x198a461c7310e66))) (q (q (w 0xd7c1ab80410afa 0x13bc28a85650abe 0x228446185430e5e 0x1cac4a583ff080e) (w 0x1cd401a86f50e4a 0x4d426187310732 0x278439948c38a5a 0x179430885790af6)) (q (w 0x21ac30086090ba2 0x130c39880350e5a 0x7a60f488c3026a 0x26aa1ffc3ff1289) (w 0x22f40b2872307e6 0x150c42b848d0d4e 0x20144c187330e4e 0x11b439a80350e5a)))) (q (q (q (w 0x236609a84c303d2 0x1a9c2d781651155 0xf8c42b848d0b12 0x260c27287330e4e) (w 0x1cb426188bd100a 0x4d40f4846d006a 0x100447248ab8e6a 0x230e45588c29207)) (q (w 0xf8c39182390b65 0x22f42728165120f 0x123435384c31246 0xd423689030e4e) (w 0x157c2bc88c303d2 0x2364397873509de 0x4d445587310732 0x230422d82f0826b))) (q (q (w 0x7a63eb84f70702 0x119e178838308cd 0x1182455c3e30b5d 0xe5a461c2f10706) (w 0x8c42d743978bc2 0xc8439048d987c6 0xb0c391861505f6 0x248e45689d6921f)) (q (w 0x6da461c41b1185 0x173a0dbc5491136 0xbec49f489b8842 0x25161c3898c927f) (w 0x1724399854309f1 0x1cc429685fd10d2 0x253e058814c9293 0x25c61e583c10961)))))) (q (q (q (q (q (w 0x215a4bec16509d5 0x1cca4c1c41b12e2 0x205c4ec854312da 0x1184398852d0706) (w 0x24ec1e28350931b 0x11d44be498f86c6 0xb2416186a70e46 0xd424688e28587)) (q (w 0xf9445c48e388da 0x26d445083e107d2 0x1cc41ad839909ca 0xe2c2a182f10e5e) (w 0x4d401a86f50e56 0x25ec1fc88050e66 0x11b426188e30e4e 0x7a41b789b09173))) (q (q (w 0x1c94395855905e2 0xfe409a85b50dea 0x26da4bec46d12f6 0x19cc020803b0d0e) (w 0x22841f483e5112a 0x1cc41cc84e5136a 0x25ec1fd88b912fa 0x1cac26188e30e4e)) (q (w 0x4d42da86f50e4a 0x241c39948b988da 0x20144a484e511d6 0x260c17886a71392) (w 0x1cb420d8489091a 0x22e4394846d006a 0x239439748e3826a 0x24c41fc83a1122e)))) (q (q (q (w 0x23ae39482f1052a 0x13e41ad88dd0b91 0x21a439985430e5e 0xe2c2fe88eb0e62) (w 0x22e423680350a5a 0x23764718727026a 0xd6c40284c71349 0x124414448eb87da)) (q (w 0x114c22b83f905e2 0x7a4397835b08da 0x238c3938135006a 0x26fc42541e991ba) (w 0x20142e285a50996 0xfb42bd886911d6 0xd344b889048513 0x1c7a425c88b0962))) (q (q (w 0x115430182c9116a 0x22dc1fc85c30d4e 0x139427584bd1096 0x212e394846d0e5a) (w 0x131c1e989a308a5 0x16a42bc89bb0abe 0x13b442583e307ca 0x11b42da872f1182)) (q (w 0x2692425c7310e4e 0x15e44d748b58b8a 0x22de1f184e70c22 0x22dc482c4c706f9) (w 0x174445a83e907ca 0x13e422983f90b92 0x1ccc425851106b6 0x23740f487310512))))) (q (q (q (q (w 0x1cac45c88e30e4e 0x16d42f586f50e4a 0x7a62368035026a 0x139430883e310b1) (w 0x16342e8884b8986 0xd440287330a86 0x261a42cc4c303d2 0x21a42d087310af2)) (q (w 0x14b42a1873307da 0x22de2618135006a 0x25e41f4837307b5 0x15f4450842d0116) (w 0x261c39883991296 0x18042e886110af2 0x4d42da87250e56 0x216426181e9006a))) (q (q (w 0xfe42e44859916e 0x22e639884f91296 0xa5e14b828d0e3d 0x1734233823b0156) (w 0x119e09a82a103d2 0x24d44a682cf1049 0x1c8409f80fc904b 0x15d441b81e10402)) (q (w 0xe4c41280fd81ea 0x119c1fc84a7094a 0x1cc426a857902aa 0xd1c1a4819b09d2) (w 0x1ccc2a983ed10d2 0x216439384c3093a 0x7a443e86050a5a 0xf142d7419b806a)))) (q (q (q (w 0x55441280fd03fa 0x13b428a83d309d2 0xd441c9856f0aea 0xfe420884a7094a) (w 0x22e439682f1052a 0x181443e819b0a9a 0x130c0f48035026a 0x14b442c872f0e4e)) (q (w 0x55419c87228337 0x169c2748217065a 0x232a14ac2f307da 0xbc4196c3f90b86) (w 0x1c861fc881688cf 0x153423387311296 0x18542bc82950e66 0x66c2e885ff0c22))) (q (q (w 0x130c0f48035026a 0x66e29688590e4e 0x15ec39885790659 0x4d426185d10c22) (w 0x234043828c865b 0x207a41bc42d12f2 0x129c252839301fa 0xd1c1b784d5106e)) (q (w 0x243c38f832d05e2 0x1604274873102aa 0x1cac1f688050af6 0x177c24e85b50e4a) (w 0x15e430482a10bc2 0x66c30085d10c22 0x130c01a813503d2 0x119c4d482ee81fb)))))))) (q (q (q (q (q (q (w 0x4d401a85e10986 0x10b41b9897885df 0x16ca196c4e507b6 0xcb441bc3e31316) (w 0x252c2be88a10116 0x1ccc17787310732 0x1784308857901fa 0x66c30086090ba2)) (q (w 0x4d42da87250e56 0x3f626181e9006a 0x11c423783950ce5 0x1a1c1fc8453094a) (w 0x16d42ac84f30b92 0x5c331419b89da 0x100c1f483e50076 0x1a8445083e107f6))) (q (q (w 0xd6c26183991296 0xfee2a68466865b 0x15e41fd82950e65 0x17442ff86110c2a) (w 0x146419687310336 0x22dc397835b0a2a 0x1bd4392872b0a5a 0x66e2618035026a)) (q (w 0xa560f486010069 0x1454182853312d5 0x1a1c16a84f30e46 0x11c423a86730d4e) (w 0xfb440285810b8a 0x1cac30482ef0e66 0xd42da86f50e4a 0xd6c2ac861503d2)))) (q (q (q (w 0x15e409a89870e5e 0x66c14a85d10c22 0x112c47842ef8986 0x18442bc884b0b52) (w 0x252c2bd87330986 0x184417787310732 0x66c26182950ba2 0x230c4c640fd81fa)) (q (w 0x1c1a0cdc41b0fce 0x1b6423d81991342 0x1a9c146828f07ca 0x1cbc38f84e709d2) (w 0x243c176883d06de 0x1cac1b082f1079a 0x2ac3f386f50e4a 0x18042e8841b08ca))) (q (q (w 0x1ca40cd86090542 0xd409a81e901fa 0x173c11d8296852b 0x15ec399898f09f2) (w 0xa8430882950e62 0x180430485d10bbe 0x118423280ab0336 0xd439687e70836)) (q (w 0x4d407e872903d2 0xd6c47d89c48337 0x150c2a6872f1262 0x6dc39742958a5a) (w 0x199c33a89c706b6 0x20141f385c508e2 0x156414a873307da 0x1ca401a87250e56))))) (q (q (q (q (w 0x66c393813501fa 0x138c19942978a5a 0x2ec31489b3060a 0xb24391871f032e) (w 0x7bc33686a705aa 0x11c42378475075e 0x114c22c8351126a 0xa841fc841504e2)) (q (w 0x1cb430285c90b96 0xd437a87250e56 0x4d407e872903d2 0x23641ed42ed86b6) (w 0x184449a85790ab6 0x146417685d10bc2 0x1cbc27c835b0a2a 0x1ccc2a1854f0a9a))) (q (q (w 0x14b414b873110d2 0x66c3938135006a 0xd4c1ad8942852f 0x18442c0867085df) (w 0x171423886010ba2 0x1c9439583ed100a 0x156407e81e9006a 0x66c393829705de)) (q (w 0x19bc41242f1826a 0xf8c0e584e907b6 0x18442bc85a90b56 0x1ccc30086090ba2) (w 0x7a401a82ef05e2 0xa5c0cd8727026a 0x15ec437861085e3 0x1cc414b81e9006a)))) (q (q (q (w 0xb5446d42f185e2 0x139427484750d4e 0x17843088579106e 0x1ccc30086090ba2) (w 0x66c393829705e2 0x66e0f48035026a 0x6dc39783b311d5 0x1cac2cc88690e62)) (q (w 0x1c9c2da86f50e4a 0xd40cd84bd0fce 0x7a409a80fd0e52 0xfcc1e841b78a5a) (w 0x1b0c02f83db0726 0x178449a858f099e 0x146417685df06a2 0xa5427c852d06b6))) (q (q (w 0x1c9c2a785430e5e 0x1ca40cd84bd0fce 0x153409a81e901fa 0x1cb401a81b70e66) (w 0xfa426e837c80bf 0x150c397835b00be 0x1c9439581b70e66 0x1c9c26584c70b6a)) (q (w 0xd40cd84bd0fce 0x7a409a80fd0e52 0x19d4238866680bf 0x156417789c70a7a) (w 0x6de2da87250e56 0x1c8c0fb83050c51 0x18242e882d50c26 0x19b40df86a70c02)))))) (q (q (q (q (w 0xa241bd85a508ea 0x6dc39888690af6 0x1bd4392872b07da 0x132c26385b50bd6) (w 0x66c25e87e70e4e 0x4d407e8729006a 0x14f2144c05f03d2 0x16d417781b709ba)) (q (w 0x25c41de85a8836f 0x275c2e184b11116 0xd6c40f872f030e 0x1bd439288b509d6) (w 0xb0c2f087290b6a 0xa3c05d824c852b 0xc1431481b30516 0x7bc19b833305f6))) (q (q (w 0xb5c16a89350e46 0x137c33686a70cae 0x1c7c14a847108ea 0x1bd4392872b0586) (w 0xa8430085e10b6a 0x6dc14487330c12 0x12f43f3872700be 0x1ca40cd84c70996)) (q (w 0x4d407e803503d2 0xd6c4dd85a8806b 0x13741a2867b121a 0x1ccc01a83e307d2) (w 0x1f9c393805f0512 0x66c25e84c70996 0x1ca42da87250e56 0xd609a81e901fa)))) (q (q (q (w 0x172a02fc05b00e5 0x144a07ec5c9125e 0x16241a8413589ee 0x6de10181ea8337) (w 0x7a610f86310c9d 0x181a144c43d06a1 0xa5e2e882958542 0x1852161c9c3096d)) (q (w 0x86c31442ed8ba6 0x65c28b42ef8432 0x3040a842f18a6e 0x19cc34c85dc865b) (w 0xece1df886686c3 0xf36137843506c1 0x18421fdc5df0b91 0x16c21e6c617079a))) (w 0xd34249444b8396 0x3043ea4467868e 0x99f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(26,174),(43,7453250304037310546059),(47,6494033124652764741768),(123,8560118009301034123417),(126,9003105606939157643476),(136,707150362641645626),(138,864771402066083904),(144,119859250954395),(145,98410317701146),(154,9187573052624927908041),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,194621209362531),(205,8892398125847609508040),(206,1324114368224616454),(213,819750800968704134),(214,8929215044004330766538),(215,1035927981128999046),(219,1067455377946534026),(237,247605539200120032794440384522),(238,1342130966025822218),(244,33853612532238480413360162),(245,837765199746654346),(246,1053944578930204810),(290,1121523865061171353),(292,11289668611578937106450),(293,282280554095039643588122443794),(294,11289920815357093109778),(302,837769598330101906),(303,1089973376620331187),(304,1089973376486105234),(306,127008761258150),(324,1103507267192979656),(330,1121530463204868153),(331,1121523865060548665),(332,9187568552323634102473),(333,9187568545176003158217),(353,8412701696994047139994),(355,1121523865061089449),(374,66528171753532),(375,123616834470152191827386402),(376,544992186337779753),(389,13318999609771288756258),(406,391843406298734606),(418,14794739153262386675778),(432,2434178864865468816033824912195636),(443,16617155289764583561958767352223170594),(446,18943527403751223005433429638244778050),(456,8966104026352293486731),(459,1121529912375042229),(463,12175328519691929477130),(473,1026942225639629000),(486,2434171435411844410366175868420162),(499,7584153677),(509,1121529913046376658),(511,284756435538809090376894529542),(516,12470404365078758055954),(517,12470512451469814947858),(518,12470512453668838203410),(523,517961790601289747),(549,1085495067505270953),(561,68916704763853643288092819),(563,136354006221005),(615,3357699267022003896351),(619,14832844956),(620,1094495120471548054),(632,194620672491619),(633,194621209395299),(634,16242262243),(636,15705358563),(637,16242229475),(638,8929287106547042967691),(649,1121523315976626377),(671,13282196222757367775272),(672,13282196226605859799080),(681,1080992019110232232),(682,74962293209726508034818248),(683,1117024664621220008),(705,102158511920029105136517204),(707,14610325769466728251436),(710,1121530463808970968),(712,131957302051020),(713,131957302050988),(714,8892384613399460028624),(715,131957301805228),(732,517964540253012019),(738,5839167568),(750,13724918087124272185396),(755,134706416484532),(756,136355885252788),(780,14351864145614343323654),(781,16442556476),(782,14499438098204019736582),(783,14647012050793696149510),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(791,3318043),(792,14499591230488700059682),(793,14647165183078376472610),(794,14794739135668052885538),(795,14499591248083033849922),(796,3187043),(797,990912324880752787),(798,3186983),(800,6241755206),(802,3350823),(803,85214298890262),(806,3350827),(809,544971292731129894),(810,963869287847886934),(811,3350835),(815,58830449516621),(816,80273610948638),(817,2028448957264014187361744988487686),(818,3219787),(820,3318099),(821,1062978719844090060),(822,15052993570294320398402),(824,2150183033198864495656684560629826),(825,14942313105852063088706),(828,3187027),(830,1080944184179867760),(833,1116972981198831736),(834,71637378225854510466957447),(841,1085494518957662409),(842,9187564044325960188108),(843,3357699279667662995487),(846,69822329082286605218234503),(847,69823509818040105039192202),(848,481941791085092944),(875,837771247530205330),(891,1121528814205984976),(893,819735405792378934),(895,837749804301860922),(897,2028448957264014187371642338213922),(899,14315123807345938333762),(901,981864992377716826),(905,8412526043962317013138),(907,292766415130460189),(910,1085489020191482032),(912,1035946675981058131),(923,8966180598543021744346),(1000,7583907910),(1001,125359158403281),(1002,409860003831472150),(1003,1094503917638443206),(1004,1026940026482163865),(1005,48383880863775),(1006,544999334170386520),(1007,74962256293719262832951494),(1008,1026940026280878283),(1009,8855139778499468304443),(1010,109407313256530),(1012,409860003831472142),(1013,66526292607008),(1014,9150548933140145455136),(1015,4464621021529240969264),(1016,1094477525801844870),(1017,35738087784496),(1018,136355885252793),(1019,66527701721141),(1020,837771247731761298),(1021,35738087784480),(1022,35738087784479),(1023,1121523864993988761),(1024,1581086),(1025,963850593868234838),(1026,7584055384),(1027,1094495120471548102),(1028,963870386218524806),(1029,9150548936445525671993),(1030,1117010367546597430),(1031,75263602133733207933354120),(1032,11548112178695171801122),(1033,16309330098),(1034,1062978718233223343),(1035,1035946675981140168),(1036,7584047192),(1037,1094504467595583658),(1038,9187528005075795230806),(1040,544997684231585830),(1041,614054529363309102598229131288),(1043,1053905541636317214),(1044,16309330130),(1045,118211795427475),(1046,74962293209726508034556072),(1047,16711983288),(1048,132505715417264),(1049,20106703344301110340738612848971055138),(1050,1040450275608019079),(1052,131957301846188),(1053,792727553399939208),(1055,65289669010057027776749704),(1056,130307833036972),(1057,16616688732438838669006218255830958086),(1058,2028404384168011861222355525255174),(1059,136347294523422),(1060,1116976274834137143),(1062,684613667639451678),(1063,129207784136843),(1064,129207784038539),(1065,864757652734271518),(1066,517946946456313882),(1067,1121521666105204940),(1069,544997681681358889),(1070,62129588371516),(1071,9150449786876590481433),(1072,1094495120404332698),(1073,62129588273200),(1074,74055635756519731484065992),(1075,1026942225639637192),(1076,7584178280),(1077,9187568547375831777492),(1078,8634112159971199967296),(1080,75264635363109006095352008),(1081,1121529363693240532),(1082,119311374540934),(1083,8412683683694915035271),(1084,133605831188693),(1085,1094498968963555482),(1086,136905573990569),(1087,118211594494102),(1088,120410617782426),(1089,66528171720760),(1090,6107578442),(1091,517964540790104090),(1092,247615514018863101733507317766),(1093,1053963273782313164),(1094,73752592532275843088703636),(1095,20106926473090276269509791982956380226),(1096,62129588420682),(1097,1121528813870252208),(1098,2028466291749516060052333485178886),(1099,35738087718944),(1100,9187514494833447813320),(1101,1094498968963268755),(1102,265729972281516054),(1103,68916704768357243251392650),(1104,6107512858),(1105,62129655570505),(1106,8560329705974331408583),(1107,9150679560628882538706),(1108,8043744303020015976651),(1109,132506990280785),(1110,1121523315976634537),(1111,544983387359035417),(1112,7584186472),(1113,391843406298734618),(1117,5906178080),(1118,6107627552),(1119,14831779872),(1120,1044962122311344342),(1122,5905842205),(1123,69521204589670402100478086),(1124,414381199000559647),(1126,14026506328),(1127,8966176068551625236614),(1128,396364600662482975),(1129,1044962122311319752),(1130,16442425404),(1131,544997684231815238),(1135,35738154893337),(1136,35738087784473),(1138,56630755123282),(1139,17044175241223),(1140,990912328638898323),(1142,1121523315976364201),(1143,1121529913046130869),(1145,118761685926023),(1146,14563549276),(1147,1121530462130938039),(1148,972895731106103367),(1150,414381198463688735),(1151,133605831123122),(1152,134156726853715),(1153,517970588104065111),(1154,18943527411179467740962517548528091202),(1156,1121530461929537689),(1157,986403780672577675),(1158,102158438020457321854566470),(1160,9187577545770603921478),(1161,391843957598208031),(1162,6107562016),(1163,1094504467595583690),(1164,73752592536779443454320793),(1165,1085496168627699916),(1166,62129319895114),(1167,128101225758808),(1168,544986138419888185),(1169,75264192600716640590938286),(1170,1012661248707141040763291418634),(1171,123616354697178089397747746),(1172,59379735289885),(1173,9187573055923462799573),(1174,2028456387322249135360833805762570),(1177,12507189738243388162054),(1179,134156727500883),(1180,145657470096019569166547312004427082432546),(1181,75264524655623515829674192),(1182,97311141625888),(1183,75264524642036289949360160),(1184,1121521666105114777),(1186,1085496168560664777),(1187,14563377184),(1189,58830046847058),(1191,247715573772009497),(1192,2454451366717270632810497949794338),(1193,1080993118353596618),(1194,8855504637700056121546),(1195,8855495625551522644155),(1196,544999332492271641),(1197,247615514129584100224161562642),(1198,134697892724818),(1199,2434149150677748508063339809095720),(1200,2271899778577775247328590166507581),(1201,2271889873848535090615370251567138),(1202,75264672265605452280864984),(1203,8929264583050610270409),(1204,269414857353121901619433675255980469988178276110704712),(1205,2292182186367447838471540521107490),(1206,62129588469840),(1207,75264561580636860640370904),(1208,130306826453197),(1209,9187564043226314358984),(1210,118761685434451),(1211,968389378673074311),(1212,2312442308819152052944432278290450),(1215,108807788399861599707005000),(1216,968389381894381703),(1218,972895730301067417),(1220,74962366992199753001500882),(1224,66528171884636),(1225,1062978719844090057),(1226,544999334170198057),(1227,118761684885527),(1228,63779258589276),(1229,8966203116541158547657),(1230,8929206035155875692742),(1231,34458149440711615975153682),(1234,2312417550622939940116489656877090),(1235,132506990485680),(1238,7674768884197953224840),(1241,123615616849935886723506194),(1244,116006262300722),(1246,120960977158219),(1248,522479686430359597),(1249,1026942225773822109),(1250,1085496717980950733),(1251,12175328519692197920838),(1254,262473513392650549699564290058),(1257,5368971293),(1258,132506990543041),(1259,8560329705972183711912),(1265,132506990739661),(1266,132506923630797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401079,get4 s2401079 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401079 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159229ec27304b9 0x1084474455b83b2 0x199e21c84288bff 0x19be291838b0fbd) (w 0x19d62a582d70c11 0x13ac2fd859f066d 0x1a9e20084548d33 0x16a2361c40108a5)) (q (w 0x182237ac3510796 0x193c10e472b85a6 0x11042f3421d8c62 0x176c2ec896a8c63) (w 0x1cb627b87de8c9f 0x1cbe2f4818d0b2d 0x1cc6014809902ed 0x1d3a399c1610db5))) (q (q (w 0x13dc2bb42b7856e 0x14e429d896a8fbf 0x3fc08186268fcf 0xacc1828332903f) (w 0x20de1358614904b 0x1bea41ec3050666 0x1c3a2800d0016 0x216611585b09097)) (q (w 0x21be22084390b91 0x10e421248b589ee 0x12dc04e84b0916f 0x22ae2bc88aa9173) (w 0x125e24b83490931 0x50a24cc7451095 0x2552047c13f011e 0xd42425c91709ee)))) (q (q (q (w 0x22d446088c38716 0x1fc444d48cb89ee 0x17842e548d98df6 0x240444848db84a6) (w 0x238e18186c091bb 0x16f2474c9650c01 0x219443848eb8486 0x2574300486590d6)) (q (w 0x1184398846890d7 0xd4421f84b491e3 0x5ee04b817a91f7 0x173c2e4827704b9) (w 0x241e2bf86129203 0x1194487c38106d9 0x106c2e7492f88d6 0x172413b85ce9263))) (q (q (w 0x9742e749358836 0x23ea4a1c41b126a 0xeac25948fb9102 0x14ac0e481aa9293) (w 0x28c076494d8a46 0x15dc0db856e92ab 0x119443f88fa836f 0x25761b1835090ff)) (q (w 0x1eea4b2c2430b7d 0x11b4300497b905e 0x14b428b497d8ba2 0x261e121828a9307) (w 0x262e1a085011089 0x11ac2328027121d 0x94013852a921f 0x11941b188fa931b))))) (q (q (q (q (w 0xd8c234498f88d6 0x268e2a185249343 0x26a61f1852d0b61 0x26ae11e82fd05c5) (w 0x16f20cdc8310335 0x230c30149af89de 0x230e12e87f90322 0x61c0e585b10b2d)) (q (w 0x1f841c5860305b2 0x15dc286894106a2 0xbac46d831b0ae2 0x172c2e4809f1186) (w 0xf042bb48c390de 0x116c1b549b18ae2 0x26d600181e7129a 0x2634108802100ed))) (q (q (w 0x7ac0bc81a70a56 0x27c175825d031a 0xf3c2c48553136a 0x9740c48347078e) (w 0x26d604f89b105d6 0x84c2d7852b0aa5 0x3f40f5845b0422 0x15bc1d083a5077a)) (q (w 0x6240c68603136a 0x26c4175825d0ff2 0x172404f88c3068e 0xf7a22dc86f0b96) (w 0xfb427548c386b6 0x26de0608454936b 0x1d8437780f90d9d 0x26fe2c585709377)))) (q (q (q (w 0xea4001836b1299 0x272e19180349393 0x172c2e4809f0ff2 0xf7222dc45b0c0a) (w 0xbec17149cf87da 0x2c00386fe93a3 0x1ba400546ff8eb6 0x276e374800693b3)) (q (w 0x27664ed89d90cc1 0x276237fc00d0dfd 0x4524ecc6e9001a 0x1dbc003800b001a) (w 0x27761e3884093b7 0xdaa4efc5ab0b62 0x13dc29549e184ca 0x1dc41ad876893cf))) (q (q (w 0x27ae27b852493d3 0x10924f6c3530a55 0x120435849ef8876 0xe641ed49f18f4e) (w 0x27d620f892e93e7 0x27de25d88810755 0x22524fcc4ef0e8d 0x24da44ac39b072a)) (q (w 0x80c4ec49378ba2 0x27f60ef89be93f7 0x6ec13483b706ed 0x184c30885a103ee) (w 0x45c25b43778b46 0x13a2500c3a713ff 0x8dc4ec4a0387da 0xcc0754a058462)))))) (q (q (q (q (q (w 0x28262a185aa940f 0x12a208fc053023d 0xfd41a84a0b8732 0x283e08c84b4941b) (w 0x10a44ce800506d9 0x181442b88b69423 0x116c2e5809f0526 0x1852509c5670782)) (q (w 0x130c3724a158986 0xe2c1c087d6942f 0x22d437488a69433 0x240db4a1b89ee) (w 0x28760d0819f04ba 0x173c2f088cf13b2 0x149250fc4f70b92 0xbcc0a04a218a96))) (q (q (w 0x28742924a238d82 0x80c46789d90a8e 0x13dc48b85771096 0x3bc42685f6943b) (w 0x13dc2e485d11436 0x14b40e781d10de6 0x27640f5819f0a4a 0x229a0e8c05509ee)) (q (w 0xdac4c783a9069a 0x61c0ef89d70706 0x24404b86db03a2 0x27c12a82590136) (w 0x15427b86e9000a 0x61c19281ea83a3 0xd3434f88a6909b 0x13dc02a86e90752)))) (q (q (q (w 0x238e0a088e28d3f 0x7fc17480f505c6 0x97442689d90402 0x10542e485e3088a) (w 0x1a7c1d0835110f2 0x1b740e8866106ce 0x1540ea84f70dd2 0x10920e8c2eb0476)) (q (w 0x1982100c36b000a 0x802175c369083e 0x198234fc3510742 0xd1c1b3866b0842) (w 0x173c47f82eb0d3e 0x1ba42b5805503a2 0xe9c33041d189ee 0x22a6454884d8842))) (q (q (w 0xd241b18367114e 0x13dc0e889b10dd2 0x25c4c7836a9437 0x155a4c7c0050136) (w 0x1a144698187137e 0x178c4c7866106d2 0x15c41d384150b92 0x26c450d835111fe)) (q (w 0x263e27b86e903a2 0x184430984c51445 0x10442e485d1088a 0xc024805306d6) (w 0x21e44c786e50752 0x26c42bc8a1b06a2 0x13dc37481d10ae2 0x17242f18a1c83a3))))) (q (q (q (q (w 0x13dc1a688ff0822 0x15dc0f386d8898b 0x229a36cc4f703a2 0x1ba41b482eb098a) (w 0x229a262c1d109ee 0x1b7a100c4f70402 0x1a8c18f82af11c2 0x1b740f586db01de)) (q (w 0x94c128827104ea 0x15dc48b82030d0a 0x13dc47f88b5069a 0xdac010802b0402) (w 0x1bcc37486d9098a 0x178c342420183a2 0x1a161a684150b92 0xf1c2ab81cd00ed))) (q (q (w 0x1a141a889c5079e 0x234c1b5898d0042 0x15dc48b82030dd2 0xdae10084f703a2) (w 0xdac43080510989 0x13dc0e885770402 0xdae21088a68403 0x1b6c0d28321036d)) (q (w 0x3bc351847712b2 0x229c3fa87310126 0x19841b580fd0ba2 0xe1413286e30db2) (w 0xd241c0836306ce 0x1ba437981d10402 0x22b44ec40ef89ee 0x245c2bb820301fb)))) (q (q (q (w 0xd1c1c083671152 0x3bc2f085df09ee 0x245c2a589fa83a3 0xd4434f88d31362) (w 0x13dc37482eb03a2 0x74607785e10bbe 0x152c292802d143d 0x13dc48b820313b2)) (q (w 0x964330420181de 0xdae29289d7005a 0x1bdc37783530fa1 0x8041c983bd0782) (w 0x177c37483511362 0x80627b80ef0bc2 0x184430984bd11c5 0x15c42bc820f041a))) (q (q (w 0x13dc0c3836b03be 0x26c04886dd01fa 0x15241b386610fe2 0x7442e782010702) (w 0x3bc27b85d10bc2 0x172c128845a81fb 0x1a7a100c4f703a3 0xc9430281b7116a)) (q (w 0x172c04f825d0526 0x116a149c4f70b92 0xd9c100829304ae 0x172c175809f0cc2) (w 0x13dc37480fd0b92 0x284c2e440fd81de 0x15c42bb83a70dd2 0x13dc07780fd03c6))))))) (q (q (q (q (q (q (w 0xdfc1c280768403 0x82410085df06a2 0x15dc2b889b10092 0x94447689d903c6) (w 0x3bc07e88510dd2 0xc8c491420189ee 0x26c41a883810a92 0x177c2f0825d119e)) (q (w 0x2400184f70dd2 0x116c10080ef01fa 0x80607784f70402 0x20e40e181c700ed) (w 0x11e101804713b2 0x26c41a883631151 0x3f400186e90aee 0x13dc10088ff0b9e))) (q (q (w 0x245c4288046838f 0x27642a5852500aa 0x178407e81c703c6 0x13dc07782010b96) (w 0xd4441888ac808f 0x14940e180470b12 0x78c48b89d90a96 0x23fc2f081c700aa)) (q (w 0x3bc07e82010b96 0xd42023c4f70dd2 0x212a077c5890a8a 0x3f60778557068e) (w 0x9442e588ff0bc2 0x78c48b894d13b2 0x1ba4001805503ce 0x1f5c27b852b0392)))) (q (q (q (w 0x69c33041c7808e 0x17242e581eb013e 0x7aa0f1c5e111b6 0x27c1298661034e) (w 0x3f2100c5c90b96 0x27640f182010bc6 0x72437482030ad6 0x11c3eb84f70a56)) (q (w 0xc840f540fd838e 0xaac2fb4293834a 0x14b40f5831b0dbe 0x1b6c37985d10fae) (w 0x6340f182010526 0x13dc023852b038e 0xbae44286e48527 0xfe414981a7109a))) (q (q (w 0x78c10085e3114e 0x13dc29586e9031a 0x245c1c981c7008e 0x1a7433041e381fa) (w 0xbaa149c09f0403 0x17a42a483510742 0xfe414985cb11fe 0x245c1c981c70dd2)) (q (w 0x78c4ec81e101fa 0x1f5c27b852b0392 0x9644a640fd808e 0x8062958201000a) (w 0x78410080fd0b9d 0x71c0f189d903be 0x1f5c27b852b0392 0xc8c12e40fd808e))))) (q (q (q (q (w 0x1da0d2c18d034a 0x13dc023820110a2 0x25344c68076838f 0x172c0d281c704ae) (w 0xd241c4838f0bd2 0x1f5c29581c90aae 0x83c104818d008e 0x3f42b889b10b2e)) (q (w 0xe4c44241a589ee 0x105437283f90aee 0x15241a885df0b92 0x3f44d880470fae) (w 0x6960d286e909ee 0x198402480530281 0x24a436089c9034e 0x1b7420884150dca))) (q (q (w 0x94c13982750b92 0x21e447f85e304a2 0x15144df80ef13b2 0x14ac0e486e9034a) (w 0x15dc4d880470fae 0x13dc07e85710af2 0x276412a88fe834b 0x72437489bf01de)) (q (w 0x15c402387d70a56 0x71e0d284f701fa 0x7861a485df0e59 0x784453854906a1) (w 0x1f5c374809f0b92 0x13dc07e89b1008e 0x1cba0d2c1c7034a 0x172c47f83510a92)))) (q (q (q (w 0x15c44d881c7034a 0x13dc02387d701fa 0x14c09240478dd2 0xc5c0c6831881fb) (w 0x71e277851a834b 0x9820f0c3890aad 0x78e13b85c7013e 0x8062308383102d)) (q (w 0x94611a822f13b1 0x94e16982cd13b1 0x66a12bc0470de1 0x18244ef86030882) (w 0x9862a789de8337 0x18220abc157129d 0x257a13ac4610706 0xa4e281833b06aa))) (q (q (w 0x1d2a166c0f9029d 0xc7c38f42d387da 0xc5e05280f285d7 0xc5a18cc9b50e95) (w 0xbaa1b3c941059e 0x3438942eb863a 0xe3e28484fc86d7 0x262a14cc34b0531)) (q (w 0x1434077447782ea 0x9d6244827481df 0x25e2262c829114d 0x141c1b044fd867e) (w 0x15ae0b188c486c3 0xa4a130c18704c1 0x6441b3429386b6 0x171e282896a86cf)))))) (q (q (q (q (q (w 0x193a2f1c5030fcd 0x140c419464f8a0a 0x1a763ad86fe8d0b 0x1a7e47f85e90b95) (w 0x12d236cc02312ed 0x13dc45246ff897a 0x14bc3a547138fae 0x1f9e27785168e5f)) (q (w 0x16aa3f8c68909e5 0x11a2419c50b0a1a 0x9942ab483986da 0x1540f5484d8a4a) (w 0x14fa452c5710ade 0x26c42cb430b8616 0x278429548a78ae2 0x233e2b485aa9153))) (q (q (w 0x1eda46dc4010b75 0x5f2470c7bb0ba6 0x1424003800b001a 0x23b6006817691c7) (w 0x76a2f3c43d0bcd 0x174c3a7492383e6 0x253e29785f69253 0x23ca4acc41b0b91)) (q (w 0x46425b495f8836 0x242e1d3890a92d7 0x219a4bbc8d50c09 0x25e6232846b0702) (w 0x185237fc3f90dfd 0x269249bc4a7126e 0x15e430b498b86b6 0x11c376498f8b5e)))) (q (q (q (w 0x18c430440478de2 0x2696121828c8c63 0x26fe028805510c1 0x272625b80f505d1) (w 0x340058007001d 0x1c0bc49e18f5e 0x150c4eb49fb801a 0x30405886ae93af)) (q (w 0x286e05584649427 0x1cfa07dc0fb0d8d 0x284e50986a90166 0x201a50ec41b10fd) (w 0x201a50fc3830716 0x802511c37f070e 0xecc43c88070a3a 0x22044308a1f06a2))) (q (q (w 0x55a1d9c41b096a 0x5ec232415781f2 0xaa40ae8332943f 0xb9402081dc82bb) (w 0xf3c2cb4a2585c6 0x6d4135817e879f 0x3240bc4a278a0e 0x152c3954a29818e)) (q (w 0xb3c16080d08a97 0x2742160c0090006 0x142c300472b8486 0x2412e4a2b8a1e) (w 0x28be1558336945b 0x28c6107820900f1 0x1b8a519c4bd027d 0x131c3394a3582c2))))) (q (q (q (q (w 0x249e1828926946f 0xd8251cc2ef0d35 0xccc26584c704d6 0x28ee2bd885d0c26) (w 0x28f626584c70cd9 0x139c1f7843506c1 0xbbc51e84e90c22 0x15ec4518a3b060a)) (q (w 0x9ac51c85dc87df 0x28ee1d385769473 0x28da45dc47d1175 0x6c0ce4a378996) (w 0xab415286288037 0x936042824c947f 0x184a520c1d51355 0x1682521c5a30bde))) (q (q (w 0x193c4a8866d076e 0x176c2ec837305de 0x86c46b85f70bf6 0x171a46bc52f05f6) (w 0x102a4a8c47908fa 0xa144c1440b885a 0x274410b83330b56 0x15a427b8791112e)) (q (w 0x75417d85cb09da 0x5843c9873f0f2a 0x40c30c49838ed2 0x9041738621148b) (w 0x225c4e882190436 0xbec382878d0ef6 0x260c3b4873f02c2 0x235a4c1c01103aa)))) (q (q (q (w 0x1fc63f982ef0fe2 0xcca46bc5430c05 0x1da40b08a479016 0x20b43f887949493) (w 0x1e343bd87991016 0x6243b487050f1e 0x13aa3ccc79104c6 0x154c2d787f187c6)) (q (w 0x180c302846d0716 0x6243b481610f32 0x1b8c3c9856909ee 0xb0c45b45538b6a) (w 0x1e3c30186050a92 0x2402a80511492 0x154c2ac81ed09f2 0xbec10885cb0b9a))) (q (q (w 0x69437187550ed2 0x7fc18a827904fe 0x90c4e8876880ab 0x1d5402a873f0f2e) (w 0x260c401405583aa 0x1ff415082810126 0x17340f3876904c6 0x26d43ca41a58f26)) (q (w 0x180c302854f08da 0x19543fe82a11016 0x5843c981df034a 0xbec52341a58ed2) (w 0x28820f6c76902c2 0x15a627b8553833e 0x7e408180671089 0xa1c30982e702a2)))))))) (q (q (q (q (q (q (q (w 0x1dec4e888970482 0x58417d87050f1a 0x7543fe87998546 0x7b42f086550362) (w 0x1da439f81a50ba2 0x161a0d2c79303be 0x1cac3cb45878c66 0x7543b4873f034a)) (q (w 0x80c4ef41a58dc6 0x14443ca881d1412 0x200e2bd85608e57 0x10e424a82cf0ca9) (w 0x16341138223128a 0x200c3ca872b11ae 0x1b8c2ac81d503da 0x17342ac84f909da))) (q (q (w 0x1d5402a81a50b96 0xccc153879880ab 0x19520d2c16105f6 0x1cfa395c2270446) (w 0x17440ea8769034a 0x15602a87550dc6 0x1b8c3ccc1610665 0x7544e8481d85f6)) (q (w 0x1cfc02a87970486 0x1b8a02ac7550ed2 0xe843c541ed83da 0x16240b088bd0aea) (w 0x20b63c7846d1282 0x88c2ba83bd0b5d 0x153432a83510b16 0x18242f085df0a9e)))) (q (q (q (w 0xaa4357882d0c0a 0x1b8c3c7881d0542 0x11b40b089b48447 0x13cc1b985148cab) (w 0x16743448a3d0fb6 0x225c309861505de 0x1c143c6877b02c2 0x18242e8852d05f6)) (q (w 0xa8415186550c0a 0x1e441118795103a 0x88e2da87930dc6 0x13dc2bc861b08b5) (w 0x1cfc0f682231036 0x7b63c9876905f6 0x88e2c483a10ae9 0x186e37187fd0ed1))) (q (q (w 0x7c431986491449 0x1e344e88161112e 0xa8c324c2fb0e0a 0x1b8c3b4861b054e) (w 0x7b439f87970486 0x75c1f781e883db 0x1dec0b081a5112e 0x17443c887050f1a)) (q (w 0xaac15382a30b96 0x1da439f84f9103a 0x69637185b50ab2 0x28222e5c54310b1) (w 0x178430985790e56 0x1f6c236858d0ba2 0x1f6a2e5c5cb07c6 0xfb4309852d12fa))))) (q (q (q (q (w 0x172c3ca857b10d2 0x207440585cb85f6 0x7b43718769034a 0x175433d8408834b) (w 0x41c2de85c10c6a 0x274417281d701fe 0x5c0a8463585f6 0x3fc23b80bd0522)) (q (w 0x18d40b081d903ae 0x1c143c689d105ca 0xa8c23bc24305f6 0x6943cb861b054e) (w 0x1da439f805503da 0x53202ac6e30eaa 0x1520d2c2e5050e 0x2f430c4055863e))) (q (q (w 0x1e441f7821e83db 0x192431985cb0ca2 0x202c15582a70546 0x225c4e8879903e2) (w 0x1cfc382878d0ef6 0x8ec2da876905f6 0x5843aa86e300aa 0x192210fc6e30ed2)) (q (w 0x186c15382a308ee 0x1cfc371821f0f2e 0x1d543b480550476 0x87e07c82e480ab) (w 0xc7c02a43ef8606 0x11de05180d280ab 0x5422e5c63d0c41 0x154393461b817a)))) (q (q (q (w 0x146c1ba854080ab 0xfcc37b45418a2e 0xab442246338b12 0x291231ac0b7017a) (w 0x1926310863d81fe 0x145a0f6c0b703d9 0x11f4272465189e6 0x1abe04f825c8cab)) (q (w 0x24da371ca130dc5 0x41c09184c3020e 0x1cae1cc88fc8e0b 0x120a39fc1df0ae9) (w 0x13aa3c7c6370d02 0x163c34a479188da 0x283234ac5af0b62 0x1a5634a879387e6))) (q (q (w 0xe7c1ab83e907b5 0x24f21abc6770cda 0xc94393439f85f6 0xa8419947fd80aa) (w 0x13bc2e0480b85f6 0x15141fa85b0903b 0x1a46348854087eb 0xc5a416c04f0751)) (q (w 0x66c2d542bf857e 0x22de15586c48337 0x43e30f862b021d 0x1d2a30fc3f9136d) (w 0x1162315c4990a9e 0x188249ec33b067e 0x19c087497d8546 0x814504498380ca)))))) (q (q (q (q (q (w 0xadc3544a0d841a 0x217c35642b79092 0x2d435148499092 0x27ea42fc4491426) (w 0x113425349fb8016 0x8c411b836a889b 0x139c226814c9443 0x20a641487b6889b)) (q (w 0x132626684c90cd9 0xcfc3be894b0f05 0x1136083844c899b 0x289628385030be9) (w 0x1b6c522c2ab0665 0x150c3044a478de6 0x1e2c06087409493 0x18541dc89608f17))) (q (q (w 0xb3c47149618c22 0x13a41d884a89497 0xf8c03e4a4d8982 0x294606980ec949f) (w 0xdaa529c9271479 0x41c39c436b84ee 0x34e01180d294ab 0x3f252bc05d0275)) (q (w 0x135207ec3d1011e 0x29c09d4a598886 0xde41b04a5b89a2 0x3f607e813e94bb) (w 0x129a32ac3e90ca9 0x18121ffc4a907fe 0x29861678a5f8bc2 0x298e15584730bf5)))) (q (q (q (w 0x1b4a532c35b0a35 0x3433e48b7916e 0x1702533c00b000e 0x1c0a534c2430802) (w 0x1c0e38a87b10f0a 0x4ea535c4c30f41 0xaf2105c3150416 0xff433148119022)) (q (w 0x29b60ad86c88cc7 0x7340fec1fd13f5 0x97612e85cc839b 0x1dd2537c15b1139) (w 0x1ab2538c6bb02ca 0x1a8a539c16102be 0x1c2a0b2c16102ca 0x1c2e006800b000e))) (q (q (w 0x1c2a533c7b314cd 0x80c48b470b8f3a 0x8e45334a758fbe 0x8b419c4a77845a) (w 0xc443854a7982d2 0xc4c53c4a7b8626 0x29f61e085ae94f3 0x126a53fc3c509a9)) (q (w 0x142c2914a81869a 0x2c00388ec9507 0x2a1629785fa91db 0x2014305c60b0b41) (w 0x2a1e1f6852f0fba 0x61c11a854713bd 0xac22e8874846b 0x117610b83388057))))) (q (q (q (q (w 0x1b2a43ac52f0b4d 0x6b2365c89d0faa 0x2a261a683a112a6 0x11d635d84750f29) (w 0x164c2c883c71461 0x83e10783ce8b23 0x289a1d9c50b0765 0xa0c42f43cf82de)) (q (w 0x289e1198a7690bf 0xc2a14dc34b0535 0x5c40ed430b8a06 0x248e0b8892283b7) (w 0x210a2c3c5050b0d 0x63c34a484382e6 0x66e419819a8d2b 0xa6a53bc4f70b91))) (q (q (w 0x8c434a429b870e 0x2a264e28a888d2b 0x1baa101c20313f5 0x83445349fb86b6) (w 0x1d5623987549517 0x12c21bbc5c706ed 0x11b44ba4a8d8836 0x2a3e43c84c492eb)) (q (w 0x2a463e684730f29 0x229a3aac7550ec9 0xfb44614a9382f2 0x29cc0b286de952b) (w 0x1ec098807682cb 0x29ce2e98a148263 0x1bba54bc82505dd 0x1e0c2e34a9982c2)))) (q (q (q (w 0xc9401a4a9b8e22 0x28c0b380e8953b 0x29b653686de953f 0x4e251dc1e71475) (w 0x5843604aa182ce 0x1baa360ca6d02c6 0x1982536c77102c2 0x226a330c11502c2)) (q (w 0x25d4253489b84b2 0x25d60a680ab09ce 0x20e2551c1610de5 0x20e621483490872) (w 0x2a960b981750b81 0x24ba40ec4011039 0x252c37648399072 0x92e0f8824a954f))) (q (q (w 0x2aa604d809d0b9d 0x205a555c4bd0961 0x44c3304aad887e 0x21e426a4aaf822e) (w 0x22841d886849563 0x17ec2ed85d909ca 0x1dba559c4c30bf2 0x198a55ac6e902c2)) (q (w 0xbec3824663880a 0x96420f85ce956f 0xd341e081ac9573 0x142c28685a89577) (w 0xe0e1c1836c957b 0x12c2337ca830cdd 0x2522541c88b074e 0x1b8a4a4c009012a))))))) (q (q (q (q (q (q (w 0x15ec54d46e390be 0x2a6e012852890bf 0x2afe1a684151115 0x60e0be81831525) (w 0x1d403d820700c1 0x25764ae880680c3 0x982460c5431181 0x275c2a185250386)) (q (w 0x2a604980a88387 0x11a2130c8490e75 0x1b924ebc0270046 0xbec5234a93954e) (w 0x1dca553c6df148f 0x5843b54ac182c2 0x2b043764ac38dca 0x282c16f885c958b))) (q (q (w 0x1bba16fc57b0ac6 0x2b1e17d816110ba 0x2b1456388050ee9 0x1cac3774ac789ce) (w 0x48c49b4ac98f46 0xd1c1a484d48247 0x2b2e2f0858c926f 0x2402566c3f91295)) (q (w 0x1184232851d018e 0x2b460838122959f 0x2af449d8ad3954e 0x2b4a56ac2fb097a) (w 0x2b541e284d51256 0x16ba569c2fb097a 0x13541e283cb073e 0x2a7456984f910f2)))) (q (q (q (w 0x139c490879895a7 0x2b5611580349243 0x13541e283cb0b5e 0x1e9c49f84f910f2) (w 0xbec56986e51242 0x1cac3b9493f897a 0x24fc3b58ad38dbe 0x12f44c7493f897a)) (q (w 0x19542be84fc931f 0x2a4c084855f15af 0x24ac27686f30246 0xf1426a842b10f2) (w 0x1b9c2da84bd131e 0x112411586ed0732 0x32c5668464931f 0x1bb40b2898f064e))) (q (q (w 0xbec49f82db097a 0x12f43958ac0931f 0x28144778326959b 0xf2c2d785550456) (w 0x13e443c84d5078a 0xb6c56686e9131e 0x12f4569893f126e 0x2ac2477c93f1586)) (q (w 0x1cde39b84f70796 0xd8249fca9d154d 0x10d41f283e9107a 0x263e50a88bd09d2) (w 0x16bc2a7858b13b1 0x17ac4c74aa78b62 0x16d425e86e1127e 0xbec25e8ad105f6))))) (q (q (q (q (w 0x7e40d98844927f 0x1454198851706be 0x19ac2f685f109da 0x15541f183c509ca) (w 0x4242ed86170af2 0x1bcc0918a150216 0x1b8437382fb097a 0x42e37586e90daa)) (q (w 0x8ac5028397064d 0x15d44168214931f 0x145c1e281df032a 0x14b427685af13b2) (w 0x21f422d8579059e 0x174430b86050c02 0x1bac25e8325142a 0xf1455341df8e6e))) (q (q (w 0xc9c21d839709aa 0x42c4c781df102e 0x1cdc49b82db02ca 0x2b4449f82fb11de) (w 0x2322085c4bd05f6 0x1cdc49b84bd0e42 0x23bc08586df03bf 0xb3e15089768217)) (q (w 0xf1438e43978f32 0x24841cb87a68e3b 0x1b943b58ac305f6 0x185a085c4bd0216) (w 0x285408485d915ae 0x1b9c2da8a930246 0xbec49043978dda 0x1b943b58ac30f4e)))) (q (q (q (w 0x20b62768a8e8e43 0x21f649d892b14fd 0x8bc128825314bd 0x94e400810a84a3) (w 0x23be25e810712e9 0x20ac22187f90b99 0xc7438e833909aa 0x282c1fc86b90472)) (q (w 0x12f409182f31192 0x5540af810705b6 0x8e438e48ef91de 0x13e443c84d5127f) (w 0x94a4c7c87d12ef 0x1552129c10b11de 0x205a502c3c50796 0x281452fc4d50876))) (q (q (w 0x94c39b8a7f926e 0x1c7452f4a8f8dd2 0x42c49b8a8f04a2 0x94a128c2530e6e) (w 0x231a0efc25103be 0x2b3a128c005012e 0x8e438e84d50876 0xf8c4f88595063a)) (q (w 0xb6c25e84e909ce 0x20ac12e42538f3a 0x1354165843b0886 0x1ac411c871d0672) (w 0xc74129815502be 0x135c16d823514f6 0x21e450284d4846b 0x1e7449b823509f2)))))) (q (q (q (q (q (w 0x8d63ce898f0dca 0x8d439b879d14fd 0x275211ac10b03be 0xf941f483cd0af2) (w 0x1df427484e707c6 0x296430242538f36 0x57c35882d5127e 0x1b9411a85eb04a6)) (q (w 0x16d425e810b03be 0x77e2a782c68217 0x23dc30282510ff1 0x8d621d84430b9a) (w 0x48c50582fb0ee5 0x94e1cc82de84a3 0x774174425d9592 0x13f4336808d0c9a))) (q (q (w 0x11e41cd83950602 0x41c47e88c90e0a 0x1f2437688050caa 0x133412e87ad0f8a) (w 0x42c25e85b50892 0x26642f6896c858f 0x1e8416fc3ed100a 0xb1c266c7a30f4e)) (q (w 0x193a163c10b097a 0x66441045958caa 0x1b8436a85948bdb 0x216c36f4595820e) (w 0x185408386ef0b2a 0x2652091c1230c2e 0x22c423c85c70c1a 0x14bc1f688050caa)))) (q (q (q (w 0x1c043b387750ee2 0x48e09182fb05fa 0x16563bc8ab70de5 0x42c25e87370246) (w 0xd7c2f64123858e 0x2a1c32a84791112 0x1b9c37586d50db6 0x129c25281090dde)) (q (w 0xc7440b83f91192 0x1cdc49b8123097a 0x1bca084c10b058e 0x42440b83f91192) (w 0xb1c39b8937097a 0x185413485f68213 0x145c0d9864f0b8e 0x11e4383863909e6))) (q (q (w 0x2a1c45886550b4e 0x16d425e83e707da 0x1c243cd877d0ab2 0xb1c39b879f0a5e) (w 0x4243d3810b0f46 0x41c12e86ec8213 0x1cdc08584bd04a2 0x28542e888708247)) (q (w 0x232436f86e905f6 0x205c49b84bd07f2 0x4240858123126e 0xb1e04b86d68247) (w 0x17221afca2b10e1 0x1bb22f6c6010a3a 0x1f52306c6ef04a6 0x1d240af86398162))))) (q (q (q (q (w 0xb54306872b0d72 0xb5453c464d8c0a 0x1e760af8a028daf 0x27843ce86d70d71) (w 0x1784306872b0f8a 0x152c25e831d0c9a 0x48c085873709ae 0x2324549460d8212)) (q (w 0x205c1fc85c30ade 0xd441e583bf06be 0x12f43068937046a 0x48c515810b05b6) (w 0x2b0c27441238212 0x48c3d183ed097a 0xb5422e460d8216 0x1b940af86b110c6))) (q (q (w 0x5542a58a7b07da 0x12f439b87a11406 0x1e8c26b81090c1a 0x1e8222ec10b0246) (w 0x205c2e189531332 0x174409187a3097a 0x13541df810b06be 0x183449b845d046a)) (q (w 0xe5a084c2db0212 0x41c36f86f305f6 0x1cdc25e844904a2 0x2b1a085c4bd0e42) (w 0x12f439b810b1276 0x13541e2834f08da 0x139a085c109087e 0xa1428d41239586)))) (q (q (q (w 0x1dd455b86ee846b 0x155445e8a6d150e 0xf141a7846d0b2a 0x11b425e81230796) (w 0x42421f84d5126e 0x594273410b8216 0x11b425e810b091a 0x23bc400410b8212)) (q (w 0x9743e241238216 0x4242368123100a 0x27543d14123897a 0x11b425e8123100a) (w 0x10fc26a83cb078a 0x1e8a091c10b0212 0x18d40a9425187da 0xc041cd83d51566))) (q (q (w 0x41c38288fd05fa 0x1c543c287bf0e96 0x201437787cd0f62 0x20143d1425d89ca) (w 0x11b418e855504ba 0xb6e0af86ee84bb 0xd7e27388050d76 0x12f4236848d127e)) (q (w 0xf141e5873704ba 0x10fc49b84d5069e 0x42c09184bd0212 0x42e1cc88908213) (w 0x173a091c36510ed 0x9762328901012e 0x3aa1cbc22b07e9 0x1bba1cdc0a3018e))))))))) (q (q (q (q (q (q (q (q (w 0x1a433043f587da 0x135e3f1877488bb 0x23722a5c3ed14e1 0xe644cc894b0ba2) (w 0x13541a7893a8b2b 0xd3e49b843f0936 0x282a24dca2b10f9 0x11f41f284fd0202)) (q (w 0x22f4274894b08f2 0x21f438e88568c1b 0x1b74115860d0eca 0x1d6c2da84bd0892) (w 0x1b72306c75f0eb2 0x1d44306863582c2 0x1d5a306c3230212 0x1836084860d0646))) (q (q (w 0x193611882370d39 0x129236bc3f911f1 0xd2382c46507f2 0xf141a7460d8c1a) (w 0x126c21f848d09aa 0x126e31a8750869f 0x21e426a822b0e39 0x183601a860d09f2)) (q (w 0x18d63ab83230e51 0x13f4276857d0abd 0x1c7426a842b10f2 0x282c32a808b0472) (w 0x16d425e8449110a 0x1d7c1cc860d0eb2 0xc6c08487650212 0xd3c4bb44fd8c1a)))) (q (q (q (w 0x1d5a1a7c60d09fa 0x1834084834f0636 0xfe4416810a869f 0x12f43af87611296) (w 0x4241a780350646 0x1a2417788628217 0xfb418288910326 0x1d443b0839910ba)) (q (w 0x144437e875f0eb2 0xda40d3852a89fb 0x12f419184fc8afb 0x13f61a781090b6a) (w 0x68e1b481a30a51 0xd2306c3ed10c5 0x13f6084863509fa 0x13f431ac31f0069))) (q (q (w 0x12f408584cc89fb 0x12f42ca410b869e 0xd7a266c7610ebe 0x24521afc46d091a) (w 0x1f14560859587da 0x205c1fc8a931296 0x13f4085893706be 0x133418d84bd069e)) (q (w 0xf321afc34f0212 0x1df4402896d0a62 0xebc1f6857b0f36 0x21e42da84bd09aa) (w 0xd3c3d187a10bd6 0x13e4085835f0f3e 0x10ec556410b89fa 0xf2c1df8814869f))))) (q (q (q (q (w 0xf36501876086bf 0x1b7410881610e3a 0xefc1e584bd0aea 0x13540848751006a) (w 0x24dc0858737069e 0x13541af80348213 0x24dc39b834f0212 0x2842084c6350216)) (q (w 0x42e0848817069e 0xd7e46b85430c61 0x133650986e30db5 0x3ee0a687d501f5) (w 0x1634524827d0bcd 0x18c602c813a89fb 0x19b2371c9970955 0xf7a23fc47b08fe))) (q (q (w 0x1534144472186a6 0x78a144c6090c0a 0x78e302829f0642 0xa7e1f284c109d1) (w 0x1bc2394c3bd07ed 0xb1407b473782c2 0x224a07bc1a10a8e 0x28220d0c6f70412)) (q (w 0xc2a37bc2310b16 0x2040a6479d8382 0x1392040c0ad01ae 0xc7c3bb47e388e6) (w 0x1f4c07947f98e6a 0x1cdc3fc48018276 0x3ac3e9807c8e6f 0x20861e38574902b)))) (q (q (q (w 0x17409d80e500f9 0x216e20084aa905b 0x982438c2430ec1 0x8043004261856e) (w 0x284421142b78b1a 0x21de2a685b08847 0x3cc078802908ed 0xb5c01887ff03a6)) (q (w 0x77e2a781df046e 0x1d5a23bc40108b1 0x19aa07dc6cb01f6 0x148a365c56f077a) (w 0xcda43ec8d306fe 0x11441f047ef8fde 0xf6422c445182a6 0x1ea1ecc4ab02a6))) (q (q (w 0x152463c06b005e 0x28d43b4831b063a 0x2376463803491a7 0x1ec094802301d5) (w 0xcda011c02f00fa 0x151c2d841298542 0x1741f9807c91df 0x23de051813a87e7)) (q (w 0x180247cc4bd128d 0x15ec30946018a3a 0x99c042862291fb 0x864199828b051e) (w 0x258a133c3370436 0x85c19b4623837e 0x24ee1cc8562926f 0x10ec257809d0849)))))) (q (q (q (q (q (w 0x12be23688c4884b 0x1c9a49fc39307b9 0x12aa02ac0550646 0x1d2420087278732) (w 0x75c42249638e82 0x53c173803d002a 0x643124977829a 0x263e3e889cf0076)) (q (w 0x265e23784710cd9 0x21124eac35b08ad 0x6f400981f704da 0x36419b808101ae) (w 0xbec30b401382a2 0x12c408f84b48103 0x3660ac871681af 0x19f2009c0130665))) (q (q (w 0x1b92066c0cd019e 0x33e36184570f16 0x47e3b282ab0ea1 0x1d3437887370659) (w 0x1e8c083876082b3 0x9b61dd8586837b 0x18621ddc5d30b79 0x90c174403f807e)) (q (w 0xd042af87828cfb 0x41c37146c3867a 0x10b420646e38faa 0x1af238bc45708b2) (w 0x1d34378848d02ba 0xc7c3bb82fb064a 0x224c3e5415d8e6a 0x85c27583e307da)))) (q (q (q (w 0x3044ea87c1112e 0x1ddc3a6815d0f2e 0x1bc439a831f064a 0x17720aec46d0e6e) (w 0xbec0408613086e 0x1d8c39b8896863f 0x188415189128f83 0x194033863d1086)) (q (w 0x1ed43c381591166 0x1d3437887370e32 0xa8c4c7817e82b3 0x211638c87b50f0e) (w 0xb7431081ed0519 0xe4c422833305ea 0x3d408180ff096e 0x1cdc38c87b50f0e))) (q (q (w 0xbd40bf48458de2 0x194421862505ca 0x5340a780b7017a 0x211425e8a02931f) (w 0x1e1c4c781070f4a 0x1bc439b87190f6a 0x86439a83250e9a 0x1f063b187c10436)) (q (w 0xa9c17b8649029d 0xcdc19a80bd0546 0xbd4310464982a2 0x21160a581ed05ca) (w 0x534146863d12f9 0x1e5a422c843108a 0x9b2371c4cf0dc6 0x1744309861503f2))))) (q (q (q (q (w 0xaac3e7815d0c0a 0x1fec15081bb0546 0xbec39b8719112e 0xd42ac83250e9a) (w 0x1e94207888a82bb 0x5644c78797020e 0x1cdc38c87b50f0e 0x5661a6874d0de2)) (q (w 0x158c07a89bd0f49 0x7c40fc82e71276 0x6ec3fd426d83ee 0x1cdc13681590ac7) (w 0x19c422493b8f8e 0x192417b82a700ca 0x1b42324c335066e 0x41c07c87a509a2))) (q (q (w 0x2ac23287968da3 0x10ec368814d1166 0x1bc43a686491276 0x1e1c3da87190e6e) (w 0x19242b1898e8da3 0x1ed438c87370de2 0xef453e45638f0e 0x41c3d284b71277)) (q (w 0x1c74136856301ea 0x1cdc3788649042e 0x158e3c387b50e32 0x1e5c3e7848d0d79) (w 0x1f5426785fb0162 0x5643d281bf0376 0x10fc21c826d1116 0x19243e386d108da)))) (q (q (q (w 0x1c6439b86f10e9a 0x1b8a0acc7870f6a 0x9b637887370732 0xa8415582890f9d) (w 0x1e9444587fb0f6e 0x5641a8883104da 0x85c3e585630f6e 0x1cd4192874d0c92)) (q (w 0x1ed438c87370de2 0x1f040ae87c70f0e 0x12f4040426d8ec6 0xd444d3857904da) (w 0x192410b856302b2 0x1f1c39a83250e9a 0x1e1c3e087cb02ba 0x1cdc3db87190f6a))) (q (q (w 0x5663fc87630de2 0x18ea0aec3bd1359 0x1c84234426d812a 0x133e0b38a068513) (w 0x3a4076838d10cd 0x18ee0b5807c8ac7 0x1af637688690ddd 0x1b4627386ff08a9)) (q (w 0x208223bc35b08ed 0x26bc3d046e3877a 0x181421e84288de3 0xe24394443d8cce) (w 0x199e0aa80728713 0x11320f2c1e50ae1 0x123c16c444d8986 0x1a542ef892b11ae))))))) (q (q (q (q (q (q (w 0x4ea16cc187031a 0x26bc3bb46ff81ea 0x139a38cc7730ee2 0x153c2d8471d88e6) (w 0x80e28682028e43 0x5ac11982d10671 0x3de11b80f682d7 0x48a394c3cb1575)) (q (w 0x2af42aa4123868e 0x1d3651588e88e6f 0xd3a3b1c0991291 0x5c44e6434f8692) (w 0x188e28186228eef 0x77a011c1670045 0x59c41641df82ce 0x33e22480ce8f0f))) (q (q (w 0x2192331c33f0cc5 0xd2c09147979456 0x6360c6835e8247 0x1a1a5c48d12bd) (w 0x27721afc2d10596 0xb66504889305b2 0x11823d2c8530db5 0xc0448345c38b86)) (q (w 0x163e2c785ae8f6f 0x12ac25280f51465 0xb1e16385cc894b 0x16a22f6c5df0bd9) (w 0x162436585af039a 0x1140a141cd9362 0x4f2022c1250242 0x41c39341218416)))) (q (q (q (w 0x7ae51681ea8417 0x1c9e20f825b0b9d 0x13a23e0c04b0249 0x4fc36047c7942e) (w 0x2a8c3bc47cb82aa 0x1fe63d286f28f9f 0x1f3208fc11f0e71 0x20863a587750556)) (q (w 0xbba416c4410bd1 0xaac3fd48318546 0x21963ec839a90a7 0x4f2050c0c70141) (w 0x80c2bb4045808a 0x89c0e942038ade 0x25041224867833e 0x10fc3e986f4848b))) (q (q (w 0x139c2a584e48deb 0x222e1f687748a97 0x1d821c8c3a70721 0x89c39048e987da) (w 0x7462f081d08e43 0x5ec04a817d0b9d 0x23cc1d38465096a 0x28f2483ca8d0836)) (q (w 0x252627384eb07d2 0x185c41e81f90c41 0x25f619a83330376 0x1dda4c7c37b1479) (w 0xb94171804103e2 0x150c37a896e934f 0x119428f81e2935b 0x78e06582c908d2))))) (q (q (q (q (w 0x9ee078827b01d5 0x147e35882a90ed5 0x1d024d7c04f07a1 0x11c426449bd94aa) (w 0x422264c4e90fb6 0x144fa49cd90c2 0xa662da829893bb 0xec61d883b90abd)) (q (w 0x145e0e081b50a2d 0x27c650483c71125 0x11924fac4f71551 0x23c41324a05890e) (w 0x23c627b83631432 0x104447f886f143d 0x1de442488de940f 0x27140e646bf8d7e))) (q (q (w 0x1d7c277875c839b 0x237e4fc87489093 0x2c44d283230ea1 0xd435682610e76) (w 0x31c064811493f3 0x28464f483e09417 0x129a50fc06b0069 0x106c36c4a2d8986)) (q (w 0x12c08981148db3 0xe4c0318a109467 0x284650f8a330976 0xf942718925132d) (w 0x1db403188c311ca 0xe436f87010ece 0x28441fc8421022a 0x1d9e2888449143e)))) (q (q (q (w 0x1b2436f86c10599 0x1cec360832c9187 0x18c46187510642 0xa42190c7670dbe) (w 0x22a411d80c1032a 0x108444d85cf0e76 0x1dc427b8851022a 0x1b7c50f84490642)) (q (w 0x25c4fa8a1c8643 0x13dc4288931022a 0xc843b48a1f0ede 0x282c0b281508ecf) (w 0x287443080ab009e 0x1da436f876f00c6 0x254487476f8642 0x287c3b7804b022a))) (q (q (w 0x1d9c19087690836 0x22d450c83508643 0x1da626187e28ecf 0x1e6c3da88db0f19) (w 0x2023b7c5070a02 0x1e3644b84e90b3a 0x1ed626384791009 0xccc27385f11429)) (q (w 0xad42f9837690a3 0x270451f43778566 0x20143da8a3d0bc6 0x17d429c82a507da) (w 0x22d654585708bc7 0xd441bf85c30d25 0x16341a881351236 0x20cc4f888571256)))))) (q (q (q (q (q (w 0x238c4d141358a86 0xb1c30245c391da 0x1a4e20885df08ca 0x112e2a7844b0c11) (w 0xd242428411102d 0x180630084609187 0x1182163c2c70c0d 0x17b642b83510bda)) (q (w 0x976230851d04b9 0x173428e809708d5 0x147439345c98b92 0x17242fe846104ba) (w 0xc7e34d831e84bb 0x15844e882ef0b6e 0xbec47e857b1356 0xc7e177831e8b93))) (q (q (w 0x1fec17281450519 0x51617d82a3047a 0xedc17783f10cd9 0x168a303c1450102) (w 0x27442e485b714ba 0x23f421b89ab0ac2 0x15ec04083b705f6 0x16dc1bc89388b6f)) (q (w 0x218c2d182a7076e 0xbec47e84370fe6 0xf6a2dbc57b0102 0x5422b455d8aba) (w 0x22c204862507be 0x15742e08891093e 0x1c6c336837506f6 0x23f421b87b90f12)))) (q (q (q (w 0x7642bd808105f6 0xc2a0ecc67f0eca 0x7641a1865f09de 0xc7c17780810b3e) (w 0x8640bf87650af6 0x7663dc821b0e36 0x7644b686070de5 0x172418f824310aa)) (q (w 0x1ee43c4871b0b6e 0x20417d88fd086e 0x7663b287c90af6 0x1d940ec81450de5) (w 0x5c40ba8560828b 0x16744a884ea83b3 0x56619181588687 0x13ac25f83e90cd9))) (q (q (w 0xdd614f847f09ce 0x4040a680870955 0x127e49f84ba810f 0x127e24f80f5029d) (w 0xf622aec3ed13a5 0x1cd21ecc4030172 0x150c43e415982b2 0x9ac19944038342)) (q (w 0x9ae177892711fa 0xa322cfc9271489 0xb760a6833305ba 0x1c8a2e4c67f0e2d) (w 0xc52303c31d064a 0x174c47e4717941a 0xbec16787fa8e47 0x13dc4e288ca859f))))) (q (q (q (q (w 0x215425085be8e6b 0x12862e9824305da 0xf6a3c4c9e702b1 0x116423884e3112a) (w 0x12a246dc35b13aa 0x1c1a487c3db09c2 0x139248dc4bf0982 0xd42260c4c107ca)) (q (w 0x202349c8570d26 0x215c4ae492b8af2 0x56249cc4d309a2 0x1d9c48349319262) (w 0x1aec05a874a927f 0x15063458540816b 0x5621b5c50f06d5 0x210c171450f8b9e))) (q (q (w 0xc6c27b88a48b9f 0x210e4ee81588d17 0x16e617285b9094d 0x25460d08acb0b85) (w 0xfac2d3832f0bf5 0x171c52143eb8a72 0xbbc19882b3056a 0x1fcc36e49ab8cda)) (q (w 0x7e42c347f38dbe 0xf6608083d88b0f 0x269a4adc95b07b9 0x27060dd82430546) (w 0x274a02bc06900ad 0x206c0ac49dd82b6 0x279e27b81d09037 0x56220dc41b02b1)))) (q (q (q (w 0x17840ac425584aa 0x17362e681588bc3 0x13d227bc4f702b1 0x16d421444f58b6a) (w 0x104620881588853 0x56220ac41502b1 0x16d421344198832 0x10862108158884f)) (q (w 0x97a20fc41f02b1 0x177c0ac425f8b6a 0x96e12d81588bbf 0xe3a12cc25902b1) (w 0x21840ac438f8b6a 0x13ee2da84fa90c3 0x562439c5b510e5 0x13140ac487b90f6))) (q (q (w 0x26264c48158898b 0x5624cec5b51339 0x1f5c0ac499b9336 0x21e643c81588faf) (w 0x25ba47fc8ff02b1 0x245c0ac496f8b6a 0x259e2da8966922f 0x6b2403c80702b1)) (q (w 0x16d414d41ad8b6a 0x1cb639681588537 0x562437c86f02b1 0x250c0ac45ff8bfe) (w 0x24d649a81589287 0x56222dc45b02b1 0x16d43cb484b9096 0x236646c81588f2f)))))))) (q (q (q (q (q (q (q (w 0x5623a6c5b50e99 0x1a7c0ac48cb9196 0x1c4e38981588d3f 0x5624afc95f02b1) (w 0x16d4470495992b2 0x2406480815891c3 0x5624dfc9bf02b1 0x288c0ac43b38766)) (q (w 0x284650e8158941b 0x5623efc7df02b1 0x29d40ac45698ad2 0x287653b81589433) (w 0x562511c5b51511 0x226c0ac4a339572 0x1ca62da87289137 0x56241cc5b51071))) (q (q (w 0x4240ac4a359552 0x290e55f81588213 0x56252aca8d02b1 0x25740ac4a599596) (w 0x13f62da84fc92bb 0x108a0c6c5b50319 0x16d42f344238b6a 0x27ae4f581588bcf)) (q (w 0x10f216cc2d902b1 0x16d438c443d8b6a 0xd2e1a581588e33 0x562409c81302b1) (w 0x241c0ac43fb87f6 0x27364e68158920f 0x5620e8c1d102b1 0x1c9c0ac43918722)))) (q (q (q (w 0x23c647881588e4f 0x5624d6c5b51359 0x1d9c0ac49f593ea 0xc8619081588ecf) (w 0x1dba2f6c5ed02b1 0xb1c0ac45b58b6a 0x1dbe5038158858f 0x56226cc4d902b1)) (q (w 0x230c0ac4135826a 0x97612e81589187 0x56236cc6d902b1 0x1a4c0ac47358e6a) (w 0x24e649c81588d27 0x56249fc93f02b1 0x25440ac468b8d16 0x281e530815892a3))) (q (q (w 0x1d820acc9e702b1 0x106c4fb44d789ae 0x2976154833293cf 0x88611282210015) (w 0x4fa112c4ef0ac1 0x1c6252fc08f024a 0x1d82530c73b0486 0x56c3764a71936a)) (q (w 0x19541ff46cd8d9a 0x12be25786c48cab 0x1b14257815b0db5 0x29d61a38a80895f) (w 0x29de25884390359 0xc6c53dc2611105 0x24c21388570e9e 0x1d1409f813d0786))))) (q (q (q (q (w 0x10e4257811908da 0x11b453d874e8127 0x15450986d094f7 0x29ec1e188569427) (w 0xc3418780a90276 0x25ac50784390126 0x22fc25781190e8a 0x11b4354815f1426)) (q (w 0x16ca049c4af0232 0x17d43a582170a5a 0x24a43918161066a 0x4fc179830d0e76) (w 0xe841e083c30e92 0x134c161874f077a 0x1d143ec848b091a 0x24c257811908da))) (q (q (w 0xc3e15088828153 0x124c051838d01d2 0x2ac5078439084e 0x11b427386d1097a) (w 0x1d3c02a84af0232 0x58418d873a871b 0xe360548093071a 0xb0c21383c311ed)) (q (w 0x1244247888109a6 0x24c054838d1282 0x24e25787450232 0xc6c39d81611179) (w 0x2a63a086db08da 0x2a208cc0e500e9 0x1cea049c6db0126 0x23e40b080a985d6)))) (q (q (q (w 0x7e431442eb8db6 0xbec44b8a3d0c26 0x1d0c15982b50bde 0x1d3c39c873d0df2) (w 0xe361bc846d09ce 0x1fec1c685d30be9 0x1f6c236874f0e72 0x1b6c23680a902c2)) (q (w 0x1ccc05440938126 0xe3610283148153 0x109e2e684430bd1 0x1fea248c22b10ed) (w 0x21522f4c7390152 0x161430b45ef81ea 0xa3400d828a8b0b 0xd7c01780f28037))) (q (q (w 0xd7e2398a848517 0x24c451a80971421 0x215c26247339286 0x220427c887b0e8a) (w 0x288403b47db8836 0x1de3a283ed0e96 0x13c02480a909d2 0x257c40386fb070a)) (q (w 0xd4425e8a0d0fb6 0x21ec25a88611102 0x24c412d89350836 0x1f6e3a284f90e66) (w 0x2a450788c50d89 0x1ccc403846d0836 0x242c3ed48778e8a 0x215c4af895d0df6)))))) (q (q (q (q (q (w 0x24c412d841b1102 0x257a12dc7450e66 0x96c08e88d9128e 0x1ccc20d80a9098a) (w 0x96e43c84bd0e8a 0xd441e1807709d5 0x84236886f0fc2 0x236436c895f06ca)) (q (w 0x295425a8877023a 0x24c449a873304b6 0x8620d87450152 0xf8c1f685550e95) (w 0xe842b3885709d6 0x11ac1b2836909f2 0x8420d87450152 0x1de4af846d14aa))) (q (q (w 0x2ac054814d0db5 0x106c25a80f500ee 0x14742d4831880ef 0x1f841a8897106da) (w 0x17341c0846d0882 0x25404d846b09b2 0x12d402980770df6 0x106c3a280a914aa)) (q (w 0xc8c38f40778042 0x96e1758076823b 0x1ce436d889d0d89 0x25437d890b0722) (w 0x1364055895f0152 0x2582175c41b04b6 0x13a42738a0308f6 0x2a439e87430703)))) (q (q (q (w 0xdbc2ac8077097a 0x1aa440384f706da 0x1744010817d018e 0x21841d3817b0b9a) (w 0x96c4af84d905d6 0x12f430a42eb8836 0xd8c4e186c50606 0x96c403802109f2)) (q (w 0x1b6a181c0770e8a 0x17442e6823b07de 0x1b1420d87390606 0x8427c83631386) (w 0x1dc3a2825b100e 0x19c2010c11d05d6 0x11bc23884e90c82 0x2a439e874309d6))) (q (q (w 0xfb40108055093a 0x71424c40778ab2 0x29644d184031492 0x13ac1db8904823b) (w 0x1cf43a1871d1176 0x8402a849d0152 0x1cd408e874f101a 0x476010874509ee)) (q (w 0x1fac45d83e506f9 0x1cf43a1874f101a 0x8402a849d0152 0xbae276891084b7) (w 0x96c24783fb0bbe 0x84266842b082a 0x145429689e28607 0xdf64e2858909da))))) (q (q (q (q (w 0x96c38e842f11c9 0x154054874f101a 0x202c39d425b8042 0x250405482450c12) (w 0xd4412d854d0e8a 0x13343a2830306fa 0x1dc3a5811d0e8e 0x26d203bc7390042)) (q (w 0x9163a5811d8152 0x1dc0108055089e 0x144fe894c84b7 0x23fc50e890106d6) (w 0x27142a28351082a 0x1e243eb81c904b6 0xd4c1ad874709ee 0x8402a874500ee))) (q (q (w 0x17d41bc888e80ef 0x139c27583b7098e 0x14440e1874f1252 0x11b4054873d0e86) (w 0x1fc20e1c4f50e96 0x27520e4c46d0152 0x15412dc747099a 0xcdc39d430388da)) (q (w 0x235c10b82390542 0xd4422083031126 0x1d144a088570392 0x2a427583ed0e96) (w 0xe5c38f41c988da 0xfb43a581c904b6 0x15423680a909d6 0x7263a2894110ae)))) (q (q (q (w 0x1c8c52982690571 0x19cc32e868f12fe 0x220c2fa83790382 0x1be43a184c71252) (w 0x1d3c1db846d0e7a 0x24c0b48a7a8383 0x72425787450fb2 0x59c0e4809284b7)) (q (w 0x724257825b092e 0x35427781c08127 0xd1433d858314ea 0x13ac3a785f506f2) (w 0x131c39e83af0e86 0x11b445e892909ce 0x24c23384490152 0x13c44e2872e8383))) (q (q (w 0x160c27681c10e92 0x28dc1a286870cf6 0x1d0426385f506f2 0x112445e84e709d6) (w 0x11b43a784671252 0xebc054873d0e86 0x11b408e41c18126 0x27140e188de823b)) (q (w 0x22f43a0809309da 0x4743a580a908da 0x70c4b487468393 0x7240e085eb0e92) (w 0xd1433d8a370d1e 0x13ac45e811d07d2 0x11b427384c70e86 0x1cf404983af0152))))))) (q (q (q (q (q (q (w 0xe842c483d08383 0x4743a5805d0382 0x13ac3a084bd07c6 0x2a423688bd09ce) (w 0x27c208ec093095e 0xc8c08e41c18456 0x44c08b86fa8387 0x59c3c388c70393)) (q (w 0x12f44da874b0456 0x2a427583e309ce 0x96e08e84af08da 0x24c1a68347092a) (w 0x1c1c01f885a8573 0x41c1b8801d0172 0x33c35387e9097e 0x139c27582b90e82))) (q (q (w 0x1be43a1846d00aa 0x24c1d780a90e7a 0x760e187390db6 0xfe05480650fd1) (w 0x2b401f862706e9 0x1be43a187d5015e 0x123435480a90e7a 0x1b6c0e18739003a)) (q (w 0x1943138948807f 0x53c0a68011015a 0x1be43a180f50392 0x1aa436d84af0e7a) (w 0xfc3a0801d091a 0xb0a00ec46d0152 0xd1c11585af0782 0x743a280a90632)))) (q (q (q (w 0xfc3a084eb07c6 0x24c25780a908da 0x96c53a401d823a 0x1d0200ec01d0126) (w 0x2a4236801d117a 0xfe139825e803b 0xd42049c4711111 0xa62056c49313e2)) (q (w 0x16fa057c9731182 0x100442a88870c1e 0x14dc2fb40cf8486 0x70e11c8832823b) (w 0x20a212dc2a112f5 0xae60c888130d5e 0x62c4ed8ab5112d 0x20cc10b8191031e))) (q (q (w 0x96a181c9cb0eb6 0x1d1455a87fb148a 0x1d6c4ed82fb153a 0x96e0c8818b031e) (w 0x21a410d826b131d 0x13fc30689b51406 0x62c4ed877f0e1a 0xc0c3d9818f0322)) (q (w 0x14240f287af156a 0x62e01a825b0a1a 0x57c374418f8636 0x62c16a882e8323) (w 0x1ecc0c889b483cb 0x28ac23681e50d6a 0x13fc2f188828323 0x1eec3a2877f0e1a))))) (q (q (q (q (w 0x63c15c819111c2 0x7963d9818b063a 0xa942f985c71161 0x1ed43a2877f0e1a) (w 0x63c15c88e1132a 0x1ecc1f6818b063a 0x6443dd81e508fa 0x1eac0ca852483cb)) (q (w 0x23840f2894f130e 0x1d6c15c81910f76 0x142c28487b3031e 0x70c0c5831d0e8a) (w 0x14c09d418b8316 0x59c31840538092 0x6463f58778831f 0x14e0aa80530d81))) (q (q (w 0xd20e1c4290211 0x153c3ff41e580d2 0x7360c581cc84b7 0x6b2117c22f0b1d) (w 0xd420d6c34d0742 0x62c3f042b98316 0xc660c587d88607 0x227a18dc18b08c5)) (q (w 0x62c4c443518316 0x360c5800c86d7 0x1a005c18b0015 0x62c4b740078316) (w 0xde60c5885686eb 0x270a1bec18b0fa5 0x62c4a043b78316 0xf0e0c5872c8783)))) (q (q (q (w 0x23ea201c18b10fd 0x62c46544418316 0x11ee0c5897888c7 0xb0a247c18b1421) (w 0x62c51042c38316 0x12560c5895c8927 0x205224bc18b0f25 0x62c40044998316)) (q (w 0x7f60c581fc895f 0x23b2266c18b0ac5 0x62c37a44ff8316 0x142e0c589ac8a13) (w 0x17b2286c18b0ecd 0x62c2e145378316 0x15560c5893e8a9f 0x24e22b1c18b0d25))) (q (q (w 0x62c4a845838316 0x16a60c587348b1f 0x2192110c18b0441 0x62c14545c38316) (w 0x171e0c587328517 0x1032056c18b0159 0x1164216808b1266 0xec033835b13aa)) (q (w 0x28e2045c151029a 0x21741998335086e 0x30c22b418b91fa 0x129c254889507a6) (w 0xf7a206c4e107d2 0x22ac361442d92b6 0x156419e833b07b6 0x4f221bc0350456)))))) (q (q (q (w 0x23222f1c3b70226 0x13dc2e3877d0986 0x17b61918753067e 0xbec3fd89c1112d) (w 0x17b412185c08be7 0x1d4c141833f0682 0xcfe21b87830646 0xcfc3bd80c11279)) (q (w 0x110c2aa433f8e4a 0x266c4e289590572 0xcfc370443789ee 0xf6c1f18858867f) (w 0x1454296833d0676 0xcfc3c083410676 0xcec3e8433f8e4a 0xcee19f8785067a))) (w 0xcf627b83230b8d 0x19fc58b0e7d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,136127569615129002432285129600678718783498),(13,10847144913293225115688),(14,119309226369078),(16,986406528108871734),(17,65289668897444495090720903),(21,14564253847),(26,174),(31,851282596369686643),(34,544759510679549847462585991314),(35,127001244287006),(41,8117481728719608438817),(42,14362787926),(43,7453272829182474403979),(47,6494033124652764741768),(48,62871669612204502398615688),(59,71032472414033342697488407),(64,59379802447931),(67,409868250168680467),(69,2312449737668424188720867010928662),(71,8117414157133615882380),(73,2028466292354126579842684035416070),(80,64987511238522682488291475),(84,12214255649),(86,72846304004942242701181104),(87,9187564043226314358899),(90,8855256894083166822423),(102,8855405529915917942896),(103,4243161012352003268634),(105,963870385950048399),(107,8117553796211801292946),(108,292766415130451997),(119,8892398125847945208020),(123,1085494516071604377),(125,8043618171432110120982),(126,39216688545572550453213186462837874828),(132,121510666362994),(133,8486497689285307326664),(135,1825580289944514897476308764278790),(136,707150362641645626),(138,864771402066083904),(140,65591900280288358920470668),(142,544999333498912809),(143,9150449853955188408377),(144,544751652587908354480348020884),(145,118210990121095),(148,101709188038688),(152,7674696811760306995336),(154,9187564043225575850098),(162,74962034730069013874352183),(171,265742616665235481),(172,1121525515335147634),(174,923349534779752584),(178,12886147105),(181,106115489931417),(187,91819019944070),(188,94018043199622),(189,98416425255046),(190,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,1080993112984207494),(194,99515601338502),(197,2434171436923259975317096075903008),(198,9187564043223495450739),(199,8117274542246364086411),(200,9150449799522517778464),(201,194621209362531),(205,9187564043773251289260),(206,1324114368224616454),(208,1121528813870252205),(209,1044962121572753543),(210,18136064266755552825303066),(213,819750800968704134),(214,8670960626972396986483),(215,1035927981128999046),(219,8670987639222433071242),(222,8855419042361449373723),(224,1121528813870227631),(225,8154442783510117376146),(227,517972787932479526),(228,8080493645739030790198),(230,1085496717980836020),(232,1121525514999603314),(236,7248633891),(237,30225285546889652440727562),(238,1342130966025822218),(239,9187564034976151478425),(240,1117024664621293736),(241,75264229494199290384801945),(242,1171595),(244,33853612532238480413360162),(245,56221766037669437796352171),(246,117570471175457090184601610),(254,98967926169768),(256,1049465171511795922),(257,1058470170803470504),(261,481935193411117087),(263,16108069005),(270,30225506907821285801525282),(271,270248416590946333),(272,98967926202507),(273,1085496717511073962),(274,517973337956999210),(279,1085481873164476589),(282,3800470670434382569523),(290,131953609867318),(292,11289668611578937106450),(293,2312442299146564760276648040136722),(294,11289920815357093109783),(296,131956025802833),(297,508965587939713083),(298,99517816004722),(299,129208119345182),(300,100617327632498),(301,9187564034427402395801),(302,616564568016476080483823935602),(303,837769598330101875),(304,1116998272919207993),(306,127008761258150),(307,18943791099827918869356493720864964640),(309,8295785334684867015603541810364448),(310,120960977133715),(314,1121514518809747640),(317,7969808679346279465096),(324,972895727078998030),(325,65289115477109534427873415),(329,36271648796553706417479720),(330,1121530463204868153),(331,1121523865060548665),(332,1121528812863561843),(333,136903225057395),(335,6107537440),(347,9187577559522083528914),(348,14228750536),(351,65288746582760457151651976),(352,1121498024188764299),(353,986399382491603098),(355,616567892599378012461369319538),(358,265729972281516046),(359,9187451376808766169120),(361,131953609809974),(364,616566985978867821882864173170),(365,131948911796249),(366,19647221536770239666315286),(367,66528037658716),(373,9187577551825501216838),(374,66528171753532),(375,123616834470152191827386402),(376,544992186337779753),(385,119311240405195),(389,297137347494716228791800496162),(391,101712946683992),(395,65288783476248604570755208),(396,119311441690777),(397,7933045819780329840787),(399,19940732411275647949252554162543403042),(400,8670956108524597166144),(406,391843406298734606),(413,548919),(414,71032915284528045936205938),(415,1085496716369977517),(417,2454451369436394406170240622018592),(418,14794739153262386675778),(421,9187464955233519591538),(423,126458670014677),(424,7933050323380293140618),(427,8275485592711739642850351350562826),(431,544997684231725112),(432,297140974714950986839901093940),(435,75263159357832243644145800),(437,9150643533480191475826),(442,9187564043225978830963),(443,164715941687832997718625112885712858325026),(444,136903762043084),(446,14832836817),(448,287234129338191196944202989593),(449,128108541304966),(452,131957033410763),(454,864795044787683505),(455,1062974317032202355),(456,8670956121169920614514),(459,132506654941359),(461,65289927079803932852248712),(463,97311141617696),(472,58830449418317),(473,1049459124130234482),(475,121510733349021),(477,66528171802674),(480,136903761952921),(481,74962256311735308865028210),(486,1080966171324792864),(487,1819518574713471015),(492,50033617788947),(499,7584153677),(501,4464621020979015458849),(503,32438948716573),(505,8892253978219376779400),(506,16106790942),(509,1121520566325100658),(511,284756435575738605669514952710),(513,986406529988247702),(516,12470404365078758055954),(517,12470512453119216607250),(518,2028466292051895111417232743473178),(520,118211795902578),(522,120410819158130),(523,517961790601289747),(524,117112149532786),(525,120410953375858),(527,118211661160562),(528,120410684416114),(529,69521278381151396816289907),(530,121510397894811),(531,9150580471538388451442),(532,981901281160478835),(534,247615514129584102970457473038),(539,8892389116448727556210),(542,9187460449436949430387),(544,986407629500252314),(549,1121528812863619241),(550,409875398806208543),(552,3210107308278544547854),(557,9187577556224219463794),(558,7084337934513204150305),(561,8671010165468786425970),(563,136354006221005),(570,1080981568514555993),(571,517970588104056854),(573,995413729243398294),(575,15052993573043099418649),(583,986406526230118514),(584,1121528812326690991),(585,132503232209073),(586,69823546729544850863652978),(587,16174973137),(588,547222696003848361992449523848),(589,105565598990369),(591,8080619704189144260622),(592,4464630029826665177143),(594,56825417187133271686398026),(599,4239479217460481894408915371786376),(608,6107627597),(610,1117016966630621298),(612,8275470732594826961968748109750301),(614,66800678634040638034854036),(615,7969898749689559433364),(619,8855301948774091194429),(620,986407080079573106),(632,194620672491619),(633,194621209395299),(634,15705333875),(635,129208120270962),(636,15705358563),(637,15436898419),(638,9187564043225643245683),(639,98967590600871),(644,1085495068377948360),(645,9187564043225978699891),(646,1058472920589369458),(647,124258908258418),(649,1121523315976626377),(651,56631425966121),(655,8043645190834743615543),(667,75264155635162102235725938),(670,851282596369686674),(671,13282196222757367775272),(672,117270232225656509930209318),(677,1080969473886486616),(679,9187564043223227007144),(681,1121523315976298665),(683,1117024664621220008),(685,481939041164943371),(686,7583563805),(689,9187446934790850691186),(692,9187537021625127215218),(693,5906112541),(702,1040455773166362759),(705,75264155662188648540119154),(706,50582702751789),(707,277331515939561726011110653986),(710,1121530463808970968),(711,75264524642104469267742834),(712,1080994218401595534),(713,131957302050988),(714,7584047136),(715,131957301805228),(719,1012671525831125986356962279456),(724,72846451641947976275509362),(730,119861129666661),(731,163354313637956359947384755372892612853794),(732,4243165518150721036314),(737,64987289796530653948436616),(738,5839167568),(739,8338914727845095194738),(740,123314639863712781514752018),(741,10884029392041627942946),(742,134154512908402),(743,16616688734915927820970547124394606598),(750,13724918087124272185396),(751,136905641074802),(752,136905640812658),(753,66196068168295132548989075),(755,134704335847539),(756,837769590611574838),(759,698121168188039223),(761,34760528474059916022571040),(767,990912325082046578),(768,75264635322574959376261330),(771,1499200),(773,526983285789401168),(774,7584178224),(780,14351864145614343323654),(781,247715573771911175),(782,14499438098204019736582),(783,950307905725718559),(784,14315123789751604543522),(785,277330306866150144393750085666),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,75264229273503114548084790),(791,3318043),(793,1121528814138876109),(794,193),(795,14499591248083033849922),(796,3357573164031870754841),(797,7674714826158548025480),(798,117570471193471488694116358),(800,6241755206),(802,3350823),(803,85214298890262),(804,2028404388097574244853803695472671),(806,1085469776858718266),(807,299616854756740847033538379810),(808,13060808272824979218470),(809,544971292731129894),(810,299616249814139143052050251782),(811,3350835),(815,58830449516621),(816,864771402066083873),(817,2332724718724998253256490438705158),(818,3219787),(819,792711609139134497),(820,3318099),(821,1062978719844090060),(822,15052993570294320398402),(823,9150666051479267909830),(824,2150183033198864495656684560629826),(825,14942313105852063088706),(826,1121523315305160857),(828,3187027),(830,517946396431958042),(833,1116972981198831736),(834,2454431560583041301546289728946210),(837,71335294367415393269940338),(840,123314861323729655803740198),(842,136905372631213),(843,3357699279667662995487),(844,4464621020978478514208),(846,837768498281513018),(847,1117016964482875506),(848,481941791085092944),(851,517963990832963606),(862,131957099659294),(863,9150449835259330002999),(864,12886179873),(869,1062978719844090065),(870,128653330300961),(872,8080367507011749019670),(875,972895727079022663),(881,129206643695786),(888,70730203750352729691340850),(891,1121528814138876077),(895,8117288054694178029595),(897,594245071879327059109264850984),(898,7969961796231957798986),(899,14315123807345938333762),(901,981883686357368922),(905,8671014676764995158130),(907,75264524642091273853288628),(908,70730646814484620961644594),(910,66526628208672),(912,1121528812326477993),(913,544998784414605372),(915,1017931725836279922),(916,1067473522573025395),(917,481935743770910751),(920,116009685147786),(923,9150670557827942711496),(934,1121523865396904051),(938,1117010367815032890),(945,8634067138824306352275),(948,66526561099856),(951,8338896712343852466290),(955,32040223802813787805122570),(963,544759209186050283942687490201),(964,1058472919313989746),(965,8043744286519219970071),(966,508957339790303264),(967,2434136767347830231678982132613144),(968,14563278880),(971,75264487744112722489966707),(972,35738154893343),(974,297137347494716231541116469282),(978,864791192133902366),(987,63778855542829),(992,981886983751221391),(995,119852136398878),(997,8117432186925086769185),(999,136352327729185),(1000,7583907910),(1002,409860003831472150),(1003,1058473471284658290),(1006,544999334170386520),(1007,1058472919582457970),(1009,66526628208720),(1010,109407313256530),(1011,517972787999858726),(1012,409860003831472142),(1013,66526292607008),(1014,9150548933140145455136),(1015,36574175408367542557081632),(1017,864793386795008030),(1018,136355885252793),(1019,66527701721141),(1020,1116998272918429726),(1021,35738087784480),(1022,14362820694),(1023,1121523864993988761),(1025,62129588420650),(1026,7584055384),(1027,986407080079966322),(1028,963870386218524806),(1029,101709188128800),(1030,1117010367546597430),(1031,75263602133733207933354120),(1032,2434136759790973803798492227059736),(1035,1035946675981140168),(1036,7584047192),(1037,1062978720179241074),(1038,4243233078744281964594),(1039,123615100291544634567647238),(1040,9150666030035837517881),(1041,614054529363309102598229131288),(1042,66524815990816),(1043,1053905541636317214),(1045,118211795427475),(1046,136355885293748),(1048,1012669107979486758199131250722),(1050,1040450275608019079),(1051,50581561876533),(1052,69521278376613707965841523),(1053,792727553399939208),(1054,50581897388064),(1055,65289669010057027776749704),(1056,130307833036972),(1057,1035946121862733938),(1058,9135121246392914320891094153031535434934031302662),(1059,136347294523422),(1060,8634112156672665083962),(1061,8855495628300301713522),(1062,9150666051479267508390),(1063,129207784136843),(1064,4464526447035571208224),(1065,544971292999606304),(1066,517946946456313882),(1069,517963990765748250),(1070,62129588371516),(1071,70726329902555008782991400),(1072,986406529451376754),(1073,62129588273200),(1075,72846340961464289745772680),(1076,7584178280),(1077,9187523502575880781906),(1078,8634112159971199967296),(1080,8855274888140710928435),(1081,1121523865061326963),(1082,544997684231667760),(1085,1017933926604423282),(1086,1044962122311319761),(1088,120410617782426),(1089,66528171720760),(1090,6107578442),(1091,517964540790104090),(1092,247615514018863101733507317766),(1093,131954280898624),(1094,73752592532275843088703636),(1096,62129588420682),(1097,1121528813870252208),(1098,247615514129579596624601300998),(1099,35738087718944),(1100,9187514494833447813320),(1101,1017933924591100018),(1102,265729972281516054),(1104,6107512858),(1105,62129655570505),(1106,8707921672960638042284),(1107,1080993118353195178),(1108,1040455773099180166),(1110,1121523315976634537),(1111,544983387359035417),(1112,7584186472),(1113,391843406298734618),(1114,1080993118353334442),(1115,9150404801458388541468),(1116,120960977551507),(1117,8120770592),(1118,6107627552),(1121,1121522765482598514),(1123,7674638264415596781703),(1124,414381199000559647),(1126,14026506328),(1127,8892389116999019921579),(1128,396364600662482975),(1129,14362001441),(1130,16442425404),(1131,1121530463808970936),(1133,255045874595977955635219316742),(1134,936845490254979207),(1135,8634112154473641828406),(1137,124806650757288),(1138,56630755123282),(1139,17044175241223),(1140,131953878245434),(1141,522480785270726711),(1143,1085494517749383337),(1144,8671010164368401842290),(1145,118761685926023),(1146,14563549276),(1147,66496823744058005826723980),(1150,63779258589244),(1152,8338874179505261527154),(1153,517970588104065111),(1155,8670960626972531286130),(1156,1121530461929537689),(1158,102158438020457321854566470),(1159,409868252718833690),(1161,391843957598208031),(1162,6107562016),(1163,1062978720179503218),(1164,73752592536779443454320793),(1165,14315123812294747291714),(1166,62129319895114),(1167,128101225758808),(1168,4464526432741584273439),(1169,30225396254380090508771338),(1170,1012661248707141040763291418634),(1171,15089887047995372142626),(1173,130298302439483),(1174,2028456387322249135360833805762570),(1175,1035946125889290374),(1176,1017933926738837618),(1179,97311141593120),(1181,132504910127280),(1186,1085496168560664777),(1188,1837523629454671904),(1189,58830046847058),(1191,544999334170386488),(1193,1080993118353596618),(1194,65288783381671362860073107),(1195,8855495625551522644155),(1201,70730204047590304023756826),(1202,522480784196984887),(1203,8523377665534265466995),(1205,990912328102273181),(1206,62129588469840),(1208,130306826453197),(1210,7932514332890752081946),(1211,1193225992035504769351963476334033625973735442),(1214,117269494265800675729621024),(1216,968389381894381703),(1217,1825580289944514910987658006249487),(1218,972895730301067417),(1219,517946396499173414),(1221,2312449737668461176812097617018914),(1222,127008760782983),(1224,66528171884636),(1225,1062978719844090057),(1227,15052993573043837698114),(1228,63779258589276),(1230,8043753311868605218931),(1231,34458149440711615975153682),(1232,1040450275608436886),(1233,1121528813870399654),(1234,517946396499173398),(1235,262473513687866013821801209896),(1236,132502963167313),(1237,164715442963623635516992263650492511846434),(1239,71334740861516985543000203),(1240,129207784546474),(1241,123615616849935886723506194),(1242,7584022560),(1243,396364601467789343),(1244,116006262300722),(1245,1080966175620202523),(1246,8043618185727237677083),(1247,986406527370879090),(1248,2332739577933814436715941182496817),(1250,1085496717980950733),(1251,12175328519692197920838),(1252,8117553791805231087658),(1253,187),(1254,995413728706117746),(1255,7583907854),(1256,35738087735338),(1257,5368971293),(1258,56630755123222),(1259,118761685377159),(1260,98967590600734),(1261,864790096045736000),(1262,5368963101),(1263,1085496168627437740),(1264,1053941280395296874),(1266,132506923630797),(1267,8634062633022300176498),(1268,1035945574924869696),(1269,1058473471284396146),(1270,127008760971335),(1271,995415378779332754),(1272,1121528813870227632),(1273,58829979648070),(1274,1058472916428152946),(1275,1053962723422060682),(1276,74960485185570016082788383),(1277,126449676247070),(1278,1085496717980590253),(1279,990912328102027403),(1280,1058466873409249419),(1281,7584055328),(1282,968391031967129750),(1283,1121515066619011186),(1284,1121528814205984944),(1285,7932964726946336424000),(1290,7785373756),(1291,14630494238),(1292,1058472919582482546),(1293,118761685925911),(1295,1171591),(1297,8670987648570161209459),(1298,8121000024),(1299,106114953126000),(1300,968367938397724810),(1302,6107578394),(1303,544971292731113504),(1304,1067467472507240590),(1305,1017931725567844466),(1307,1824012830908153922),(1309,1058470171944280203),(1310,1837523629790265410),(1311,123617129618052973334986786),(1312,94012204048437),(1313,1053963273782337650),(1314,544971293066715168),(1315,9150404751430206619678),(1316,1121528813870317752),(1317,9187500967539139477657),(1318,50032946708506),(1319,792721504743784529),(1320,4381530368342877992106098368331910),(1321,247616118039010515035940519970),(1322,990912328974811250),(1323,8117490718327281238164),(1325,66196547657538609962229900),(1326,292766964819165209),(1327,544759510679549847462585925770),(1328,579425458704555253046377447483),(1329,544992735355478071),(1330,56631426211878),(1331,1080962878159519856),(1332,4243192539750297198647),(1333,128657491050589),(1334,126456722931745),(1335,32437673631766),(1336,1080966171056357408),(1337,66528171745340),(1339,8117553800061971415155),(1340,106115221528733),(1345,990912328639283339),(1347,66528037625944),(1352,1117024663345430617),(1354,62129319895054),(1355,1012671526310898963758530707488),(1356,131948912058401),(1357,1044962120431689863),(1358,183),(1359,6789108968389319221384),(1360,6936682921528952782988),(1362,7718191139),(1365,120410617757789),(1367,8080538681735304495137),(1377,119859653066785),(1378,128655746220065),(1386,1974449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401079 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcee19d8a9d0e79 0x87a1a0c46d059d 0xd4425a421f85f2 0xf1c4ab45558742) (w 0x1c4a2f6c4f7122e 0x183e2cb81870aae 0x4160328105029d 0x1702318c4970b5d)) (q (w 0x14a232ec5150dae 0x20d439883510a8a 0x12d21a8c8f306d2 0xae2347c40f069e) (w 0x5b40304693881e 0x5b609182b880c3 0x11ee26a843b08f5 0x268226ac4f70d3d))) (q (q (w 0x17ea34fc2b90a1a 0x1e9c3b587410556 0x8bc34546a9917a 0x5540ae422f8b12) (w 0x245c365822f0d52 0x14b427b83c30b12 0x17f422d422f8fae 0x6a400f841b045e)) (q (w 0x14343eb878908d6 0x26342be88f108da 0x13dc001883506d2 0x107c3b7836a803f) (w 0x1192117c4f70012 0xf0e286869f0822 0x5e42fec1e70069 0xf0c4d8801f045e)))) (q (q (q (w 0x17f44d8468b89ee 0x7aa2fec4f70786 0x95410981ab030e 0x28cc12e850f13d6) (w 0x17f40bc841f0e4e 0xf0c4d8801f0d16 0xdcc2fa41ab89ee 0x1c3a0f5c5350a2a)) (q (w 0x9560b7817514ca 0x97608281ed1235 0xcec27584e707d2 0x107e19d892c8787) (w 0x7c01483690f11 0xa61fc8884803f 0x1dd229aca990ee9 0x135c19945fd8452))) (q (q (w 0x56c377468b8eea 0xa1c172415b8d9e 0x135c3b0814d0d16 0x18d401a83250e96) (w 0x56c377811b01ea 0xb6c1c0411b8226 0xae41b789f70ab2 0x1aec2e685d10886)) (q (w 0x2424780c7012e 0x12d425e88810f62 0xe0619d84210236 0x46c05a84750da1) (w 0x299a05ac3810f2a 0xd9c07981cb040e 0x59c019807b00ea 0x18c4dd83b70146))))) (q (q (q (q (w 0x13a40a8814d07c6 0x30437783c1097a 0x12d41c087950dde 0x2d4210811b1102) (w 0xcc40740b58e96 0xf0405181610eea 0x56c16d83b70d76 0x220405a81550dde)) (q (w 0x2d6210811b096a 0x3cc04b87f50b99 0xcc0518169099e 0x299c02d8498840f) (w 0xb2c16880e1144e 0x20b42e640e182d2 0xce4114803486cf 0x25c1b383110453))) (q (q (w 0xcc10380e1099a 0x1b42070c1690146 0x5a637780c105b6 0xedc0b480e10d75) (w 0x46c25a888109a2 0xe0454887950842 0x1b3c0ad889c81c3 0x3043b080e102b7)) (q (w 0x3861c087950dde 0x1dd40b4c16110a5 0x1f343b086ef01c2 0x173417d88d481c3) (w 0x108418e82590eea 0x1d2c05a80e0840f 0x12f41038760816b 0x108405a811b096a)))) (q (q (q (w 0xf5c27540b59396 0x54423a80e188ae 0x5843ca86bb0166 0xbb416487cc8167) (w 0xbec25e84d3099a 0x87c36781670242 0x24411d811b0dde 0x1d84002800902f6)) (q (w 0xc743ba824f016a 0x59c44e86ce840f 0x178c0ad421f82aa 0x24410f80e90066) (w 0x1bbc002800902f6 0x97c13886ef0182 0x1d84103874b007e 0x110201fc795016a))) (q (q (w 0x1f3430186050716 0x27c11d811b115e 0x1e5401f874b0d76 0x24605a825f04e2) (w 0x12d425e84750a95 0xfc04f811b063a 0x5ec20140918122 0x46c04f80050012)) (q (w 0x46c201809082b7 0x27c002800902f6 0xf3c0cc86248123 0xcec06089130522) (w 0x24413b825e813f 0xfc0594091816a 0x24418e815b0eea 0x13a201fc6ef1396)))))) (q (q (q (q (q (w 0x6741f2835b0c82 0x18943138643132e 0x544081806701c2 0x1dd2048c33b029a) (w 0x6d404881610c6a 0x1c5403f828d0522 0x272c3b082430f62 0x1bbc3ca80c1016a)) (q (w 0x24454e874a8123 0x2406684028123 0x2ce048841d0236 0x1f3413a83b70969) (w 0xa3436782a1055e 0x1bbc35d80b102ae 0x1b3a066c74b0486 0x33405080a307de))) (q (q (w 0x46c059874b0486 0x1bbc05a89cb0ec2 0xfe048841d007e 0x2048c33b04b9) (w 0xcec31240018676 0x2d619d86268167 0xd12066c33b1249 0xcec339411b8676)) (q (w 0x56e19d870682af 0x18da103c33b0cd9 0xcec30c421f8676 0x96619d861c849f) (w 0xd8212ec33b1365 0xcec338425f8676 0x9d619d864e84e3 0x1a1213bc33b103d)))) (q (q (q (w 0xcec51b42af8676 0xb6e19d898a8593 0xd5a1a2c33b1479 0xcec0f643578676) (w 0xd8619d863c83db 0x260a087c33b021d 0xcec23f43678676 0xe2e19d89768703)) (q (w 0x4a201c33b1089 0xcec32440138676 0x11d619d878e8883 0x252223fc33b132d) (w 0xcec26444998676 0x135e19d85b68993 0xd0a1bbc33b06ed 0xcec52943438676))) (q (q (w 0x16de19d85ce8a97 0x26aa2e7c33b1235 0xcec04546198676 0x936126828e8117) (w 0x27ba19dc34f09b5 0x215439d41c38386 0x2774362461d8ea2 0x1d7c42987c88c4b)) (q (w 0x188a313c7490ee6 0xcdc1f4826f03ee 0x1fac2fc85fb0f32 0x106c25a426f82c2) (w 0x18f6127815a8c6f 0xd9a321c64108fd 0x192623b835b082e 0xb922adc39d0ab5))))) (q (q (q (q (w 0x2a82327c2e30082 0x1882336c221014a 0x8ac2fe4671849e 0x19ce27b89008bfb) (w 0x2a222ec06b08b9 0xf04079468590aa 0x181c05442d785ae 0x1da4239840d0d17)) (q (w 0x41c3b687010f9e 0xedc25c440d8dbe 0x198225cc3490226 0x1e4463869f80b2) (w 0x1174360816502aa 0x77c2f2854e8d53 0x238c10141df8b1a 0x111c25e89908407))) (q (q (w 0x8bc076841304fa 0x15e40f38a2902f2 0x5542b785770afa 0x121c0ef87cf014e) (w 0xcfc10186c102ca 0x8542908460845f 0x2814064818503ce 0xbcc5394447890e)) (q (w 0x103c21d8ac3008a 0x13dc415845d088e 0x5541918203045e 0x77c3e7822b014e) (w 0x594360833f090e 0x6040f38214845f 0x151c2e181a308ba 0x5541178031033e)))) (q (q (q (w 0x8ac1a686c102ca 0x854467887c8303 0x151c0cf822700f6 0x219c239830e8347) (w 0x67c2a388d313d6 0x29c16b87cf0302 0x89c360803107e6 0x161a0c0c15502ca)) (q (w 0x2041f285db0daa 0x17e446882fb0662 0x2b0c20684c30ed2 0x106419184b90936) (w 0xa8416288830152 0x6c42ac859903a6 0x29c16b87cf08e6 0x89c360803107e6))) (q (q (w 0xd6c22e815502ca 0x6060c08a6d11a6 0x31440483230241 0x29c0798a9f087e) (w 0x7140e78180818b 0x624035845d018a 0x55436081650062 0x1fe444182da80d7)) (q (w 0x11cc3b488d10daa 0xf8c05480c586b6 0x1f3c215807b064a 0x1b041f980a705ae) (w 0x89c0aa81650062 0x178c19183148303 0x6261a481870312 0x11740c483a900d5))))))) (q (q (q (q (q (q (w 0xc41f980a700d2 0x5540b282270d82 0x68c0c08a6c80d7 0xc40aa88d300d6) (w 0x1a7c039406b82ca 0x170c075845d0192 0xfcc053806b090e 0x89c36081650062)) (q (w 0x125c354406b82aa 0xae42a885b08303 0xc41f9806b092e 0x55411381650d82) (w 0x6261f6849e80d7 0x1a5c238846f1111 0xd6c481840107b2 0x68e1ad83e0833f))) (q (q (w 0x1e720d8c8710e95 0x26d413481c586f6 0x16320e7c335066e 0x66a0e9c9f106f2) (w 0x29220c6c543031a 0x74a0cdc9f106f2 0x17da0cdc19b04fa 0x8dc47741e78c46)) (q (w 0x53c03383fe844f 0x16940fd81ce845f 0x41c3a841fb8b4e 0x24411742378ed6) (w 0x93c2e74091829a 0xf6c1ee801906e6 0x6608281010946 0x56a162c4c31321)))) (q (q (q (w 0x4140f683c308f2 0x2461f48090861f 0x9ee064802f04f5 0x602191c2ed0f9d) (w 0x174450a41818456 0xea62e98964867f 0x1ca1eec3a30585 0x20fa03dc07b0792)) (q (w 0x16c15c800706ca 0x275c03a400780ba 0x18d40b28155005e 0xf8631a816486cb) (w 0x3c407580a7000d 0xf84064802f04f6 0x18d4360815506ca 0xbc50f8074800f))) (q (q (w 0x1b0418c805d02aa 0x18d40b280070c6a 0x18d40178164800f 0xfce2ba8ac486cb) (w 0xf1c0ae83e310c6 0x3c40e581fd042e 0x48c15c807b04f6 0x29c24b853513ae)) (q (w 0x5941b280c901d6 0x55431a80070d82 0x29b410b887481d7 0x554013836900f6) (w 0x12343e7836507c6 0x121c24b85350632 0x18d4003816501d6 0x18d44c08164804f))))) (q (q (q (q (w 0x1f3c2368a868247 0x121c24b8535091a 0x18d4003816501d6 0x157c1cc8ac282bb) (w 0x942ab852709da 0xe3418a807b030e 0x4ec56280a50af6 0x55421481250356)) (q (w 0x12341c386c106ca 0x121c24b85350792 0xdf40ae8a6d0006 0x9c0918005000e) (w 0x59406480eb0632 0x13b433740258c6a 0x9452a85d30b76 0x48c1fc815d14da))) (q (q (w 0x12343e7837d004e 0x3ac24384970606 0x272c31a800702ca 0x2b141cc84a4804b) (w 0x11ac1fc84290bda 0x2b0c5438a6d06d2 0x11b4064800512d6 0x14d4181848d0f9e)) (q (w 0xdf40128487092e 0x1c18c83c902aa 0x18d40b280eb0d82 0x2a44b2811e800b) (w 0x14a409181a907f2 0x17d4536852d06d2 0x295444185d3150e 0x14d4012800514be)))) (q (q (q (w 0x1f3c24b83030792 0xdf424684870632 0x59436080eb08da 0x18d40aa8003000e) (w 0x107408984b28007 0x144ff8660800b 0x1631a86c10006 0x19b2003c1810069)) (q (w 0x75441d82e305e6 0x554121803500ae 0xc33080590936 0x18d40b280330d82) (w 0x9e54e80a8804b 0x144e683b7004a 0x1b040018661022e 0xc6426740258c6a))) (q (q (w 0x9406380a3076e 0x1b040b2800509a6 0x2941c640058c6a 0x9602c818f027e) (w 0x125c10b88630a69 0xcc03a807307c6 0xe8c52d8ac50572 0x55402c83a7009e)) (q (w 0x13e31a86c102ca 0x134c1db80330b85 0x4f4139812080af 0x28c20e80a100ae) (w 0xc0aa804f0cc2 0x2abc31a86c102ca 0xc31a86c1000a 0x215419589a4800b)))))) (q (q (q (q (q (w 0xf2447b8428809f 0x6aa02bc34d078a 0x1f3c4f98ac50942 0x5941f1848d0056) (w 0xdfc001836d06a6 0xfe41d4402b8c6a 0x128203dc4650356 0x31c22f867305f6)) (q (w 0x2b0c24d816500f6 0x1ee31a80a9000a 0xae41fb858b03bd 0x29c0c740a1878e) (w 0x48e24b850b01d7 0x9402680db0ccd 0xfdc1e286e3031e 0x554365838f0246))) (q (q (w 0x19cc360805902ca 0x284063845f0cc2 0xbec015807b0f9e 0x145618a9d0152) (w 0xdfc001836d0936 0x13631a81650d82 0xd3402b809d0851 0x11940d584fd07ee)) (q (w 0x55403d87cf009a 0xc1b686c102ca 0x2a417d802b06fe 0x126c0028ac3153a) (w 0x27cc562402b8c6a 0x1456183e30056 0x1862015c3530c6a 0x17642cd8ac503b2)))) (q (q (q (w 0xfac0d585070bb6 0x12842fc85fb0662 0x12343e7846d0556 0x9c17d863502ca) (w 0x2b0c29a8a8714da 0x59424687cf08da 0xebc24384970c6a 0x13631a81650632)) (q (w 0x1f0419882170ccd 0x11409d82ab05e6 0x32c06380dd0152 0x140aa804d01be) (w 0x12343e7849b0d82 0x59418c83c906fa 0x1044230404d8c6a 0x10ec37f804e80af))) (q (q (w 0x55423484610156 0x125c03dc0a700ae 0x1640b289850152 0xd2050c6350d82) (w 0x1441988217042a 0x11409d82f30f82 0x48e110803481bb 0x48c0398069064d)) (q (w 0x55406e80a501b6 0x654360805902ca 0x2ac3e782ab051e 0xb0418b40dd8152) (w 0x2b12038c22100e2 0x8541cc81af1036 0xf1c07a80510956 0xcc06d83f70276))))) (q (q (q (q (w 0x1a403880730062 0x1b0402c816502aa 0x261456180dd006a 0xc33080a102ca) (w 0x26741fc84690936 0x18d402684610386 0x16403d80050056 0x126c36080030cc2)) (q (w 0xac02689850152 0x11a2034c63502ca 0xac0268069018e 0x1192015c63502ca) (w 0xae41e2813b013a 0x5541cd84cf00da 0x1872026c0a3018e 0x130c39540698c0e))) (q (q (w 0x1a44fa806d958a 0x2b0c24d800306da 0xac36f8005046e 0x50c179813b0916) (w 0x55418c83c906fa 0x18d436081650146 0xf2409d809d08d6 0x28c026831906fa)) (q (w 0x1b040b28155018e 0x2064561404d8c6a 0xac24b8775000a 0xa42034c63508da) (w 0x27cc1348777036a 0x90c33e89a503e6 0x2ac06580a90c3a 0x8dc3b6842908ca)))) (q (q (q (w 0x1c631a86df000a 0xf1c038891700d9 0xdfc1b682b9077a 0x126c0b283e306a6) (w 0xac36f80051586 0xc02686610072 0x2b0a026c0690c6a 0x1b7c0028237145a)) (q (w 0x11841fc86350056 0x112026c04d00d2 0x1b040aa80090216 0xc6a034c635000a) (w 0xbcc03486610826 0xc1b689850c3a 0xd2436f8005046e 0x5940538487069a))) (q (q (w 0x2222034c6350d82 0x2ac203847d11ce 0x232425484e50f9e 0x2b0c25e837508f6) (w 0x32c30e406d8c6a 0x59446483f908ca 0x130c31a86df0936 0x2b0c0aa804505e6)) (q (w 0x1b0436f8005046e 0x1c0424d806d0c6a 0x1b7c00282370eda 0xd34034882b0c6a) (w 0x59405384870856 0xcfa034c6350d82 0x20ac022891905e6 0xfdc03481090822)))))))) (q (q (q (q (q (q (q (w 0xd241a68487014e 0x1b04561802b009a 0x1431a815502ca 0x28a44aa402b87c6) (w 0x19ac2b883a50cc2 0xa8416285790ade 0xf840018155129e 0x1456186c109f6)) (q (w 0x18d43e785d314da 0x14d44c98736809b 0x15e427d802b009a 0x1456187cf058a) (w 0x90c013404d8c6a 0x174c56284ef0b7a 0x2292034c6350f9e 0x14d42d9822b0462))) (q (q (w 0x11b42fa87dd0a5a 0x174c27d802b009a 0x1f3c16280690af2 0x126c0028ac314da) (w 0x18a4103404d8c6a 0x1b6063884280d3 0xf442c48a870a69 0xcc2038c7cf074a)) (q (w 0x2a743c387f9042e 0x12ac36f82f301ea 0x2b141cc820b094a 0x554236831900e2) (w 0x1c631a805914da 0x1f403a87c10049 0x11a41b6838500f7 0x24bc1fc80710143)))) (q (q (q (w 0x126c084802b02aa 0x198402c80051586 0x1b0400183e100da 0x1f2038c635009a) (w 0x16405280db0246 0x2b0c1fc8a2c81bb 0x37c40b41238c6a 0x1f0403a80330246)) (q (w 0x1c406e813b01ea 0xc0aa866100b2 0x42431a86c10056 0xf84026806d000a) (w 0xa844d280a8809b 0x20e430480ab0196 0xcc4ce85c30706 0x424085834f068e))) (q (q (w 0x59424686c10006 0x1ffa038c63502aa 0x2694150843d0402 0x20e405580cb0152) (w 0x108a085c48d0006 0x28c415892f099e 0x1b04001810b018e 0x42e31a8165091a)) (q (w 0x119415c809d14ad 0x48e06380a31056 0x13431a810b0935 0x1f0403c410b800a) (w 0x164022818f071a 0x2840aa80dc824b 0x1b43308059024a 0xc038810b140e))))) (q (q (q (q (w 0x123424d86c1000a 0x18d40aa802b02ca 0x16403d404d809a 0x7fc4a583f280e3) (w 0x27409c8279001a 0x1194076803107f2 0x28c06381550736 0x3631a80051586)) (q (w 0x8ac236891f0b65 0x174c25e88f50a6a 0x1ee01a86350f9e 0xefc084800d091a) (w 0x1415c805d0796 0x3625e882b0056 0x267a050c48b099d 0x12a4255855f085e))) (q (q (w 0xeb41cc83d10af2 0x2428889f5158a 0x1fe56180f500fe 0x243a06ec5790589) (w 0x1fc06e83d10726 0x2b0c3e7846b06a6 0x4ec24680f5013a 0xae4006805d0246)) (q (w 0x18d40aa84490142 0x20ac063802b000a 0x18d436080a3009a 0x1d340f18684801b) (w 0x12f456181070646 0x14084849b05f6 0x1dda03fc635009a 0x27440fa85d70436)))) (q (q (q (w 0x20450a885d0b4e 0x14b40f180a90486 0x1b9c17d84bd0e9a 0x1f3c285853507ea) (w 0x126c17d807f05da 0x3433080391586 0x4244b384bd0006 0xe631a804d000a)) (q (w 0x19c1fc8a1b02a5 0x1b7c3e78655094e 0x1fe31a876d0e02 0xe4c2bc851d0ae5) (w 0x2b1425485a108c2 0x129c12981d507f2 0x14b40f180a90cfa 0x142c29a888b0e9a))) (q (q (w 0xe436f823700fe 0x126c25e810912ce 0x13431a80051586 0x1c406d84648073) (w 0x49203fc0a70852 0x29c076804504f2 0x55406584650852 0x1984360802b000a)) (q (w 0xe431a8003001a 0x3d41798854813b 0x55403f813b008a 0x16424d802b000a) (w 0x1b04001800d0cc2 0x27405480390c6a 0x1c606d807080ff 0x164202bc88d00ad)))))) (q (q (q (q (q (w 0x15c15c83d115aa 0x2c13f827901da 0x1f7c0188033040a 0x1f04028807500f2) (w 0x55409d8053008a 0x16402680050056 0x1b04001800d0cc2 0x11603f80390c6a)) (q (w 0x14015815500e1 0xe4001800d0cc2 0x14631a86c1008a 0xc403e81cb01e1) (w 0x8344d7807880af 0xae402b800b071a 0x554028846906c6 0x198402c804d0056))) (q (q (w 0x29401c8003001a 0x18d43608045014e 0xae410480fc80a3 0x1e401880330016) (w 0x1443e587c100ea 0xe402280a5014e 0x554360866100b2 0xac00280030c6a)) (q (w 0x1f0408c400b801a 0x1b040aa87cb0286 0xae41e5807a8073 0x424246848b090e) (w 0x164002802b0072 0x1b04001800d0cc2 0xbb201cc6350016 0x943c34045897a)))) (q (q (q (w 0x963608155008a 0xc00681e50cc1 0x2b542c940458c6a 0x4240d5805307a2) (w 0x14631a86c100b2 0x1b0402c805307a1 0x14c097802480a7 0x394102805101ba)) (q (w 0x11403a807901be 0x1f3c02c803905e6 0x1b0456186610572 0x2c243848b091a) (w 0xc31a8155001a 0x594026802b000a 0x97a001c9cb0c6a 0x214441e83e9086a))) (q (q (w 0x245445e8a150b72 0x1652682fb0986 0x5fc27081f70c2d 0x9d40ab85a10b46) (w 0x1f8a005c5d907ce 0x17d400583f10c16 0x11cc2fd82ad054a 0x1ae40af86ec8017)) (q (w 0x2a7c04a84ae801b 0x29ac40240258146 0x125c18187c5096e 0x11b41be80a70256) (w 0x9406980f101d2 0xc18e807300fa 0x278416882330062 0x55456283130622))))) (q (q (q (q (w 0x173435387a0804b 0xae421c802b896a 0x14f40698131070e 0xc3418e800311a6) (w 0xc4c18889e10466 0xe6055846d158a 0xe404b80990055 0xb5c23680ab105a)) (q (w 0x4b402e80f301d2 0xc401281370266 0xc4418989e105a2 0x2b1400188d302aa) (w 0x27841658228804b 0x940b5815500b6 0xa2c528402b958a 0x12f447a8a79063a))) (q (q (w 0x8e405287c50286 0x55453c833913c2 0x2b14012816b0006 0x39c31d40318056) (w 0x12c007403986fa 0xe446680790046 0x5545508143097a 0xb543e484730056)) (q (w 0x2784116800311a6 0x940b580310596 0x2a6c0074023958a 0x4fc1ef804b06a6) (w 0xd7c40287bd097a 0xf8c24b87c503c2 0x38c02f807d00c6 0x11cc1168023014e)))) (q (q (q (w 0xb5416587c913c2 0x234c0aa80310542 0x2b14012816b0006 0x221c213400f8056) (w 0x109425e82d50596 0x1782011caa101ea 0x11b423382810d4e 0x29e426680ed13c2)) (q (w 0x1bb43d080c10046 0x2a84089809b012a 0xac00780a3011e 0x234c0aa802502d6) (w 0x2b1418e87490006 0x772006c6cd001a 0xf417f80b30c96 0x2f405b867d10aa))) (q (q (w 0x3e53782cd01f2 0x8e3ea829f061d 0x196c18085850235 0x20da012c2bd1022) (w 0x1152012c02504d2 0x13aa015c3fd08de 0xd1423f845706e2 0x2d423f40318996)) (q (w 0xf607a86d08073 0x17ea022c06704ed 0xa42025c4eb1352 0x113c12e404d8486) (w 0x22c3cf40518172 0xbec52e40538e12 0x4e01d801280af 0x1b7a01dc0e102a1))))))) (q (q (q (q (q (q (w 0xbdc19a405993f2 0x1c64fd845680b7 0x5340a8851f0025 0x1c243cd876b0e82) (w 0x1ce20a83fa8027 0x56a03ac54b14b9 0x131c1f4890d0cf2 0x1ee27384eb0c82)) (q (w 0x1f63ba85fd1125 0x68a038c03b00e1 0x198c032814f0086 0x2fc32083e911ca) (w 0xd6c4ea84e709d6 0x23e150893680ff 0x54a04bc3291381 0x18fc12c80650206))) (q (q (w 0x269414882ad033a 0x30402640998486 0x1fe434c86ee809b 0x1fa04dc6df0de6) (w 0x3043a180c10df2 0x2764da87be80ff 0x28602886431405 0x272051c07f00e1)) (q (w 0x258a038c07100fe 0xbec0c5407f9166 0x296297800a813b 0x1b7c50b82fb10b9) (w 0x2ce1158630814f 0xedc2748033149d 0x1da065c167097a 0x11cc01d40778182)))) (q (q (q (w 0x36e2e5801a81a7 0x1a2206ec05108fd 0x1ee206fc4f3016a 0xf5425440e3944a) (w 0x19c31e40e589d2 0xc3c025815108f2 0x1d9419b88bb042e 0xa7c3ac86fd023e)) (q (w 0x8dc0838101137a 0xc1c0f3404b820a 0x209419b88bb01cf 0x47c3b28a450ba6) (w 0x130c07240e98dfa 0xc9402540ed829e 0x1da2025c03501da 0x3040a988a107aa))) (q (q (w 0x234c3e781070152 0x126c01a83250006 0x2a743a0404b8096 0x1dac3d382fb148a) (w 0x12e0258ac30eae 0x1ff2079c2fb10a9 0x3f605580c10356 0x4263b2811f1105)) (q (w 0xf0a085c5950ec1 0x3b2011c02308fa 0x3b6025810b020e 0x1f5454e80230e75) (w 0x1d443b5876d0e02 0xfb40e785a68047 0xaac3fd87568217 0x2a7407687a70e82))))) (q (q (q (q (w 0x3b4011877881db 0x115a089c1610047 0x10b40a48065083e 0x11cc26084e5097e) (w 0xc46983d907da 0x1dd43b5876d0e02 0x8c08987790096 0xf9426584e88047)) (q (w 0x18a41c084988097 0x208c089c04b0562 0xc140734119847e 0x1bf4084833308fa) (w 0x39e3b285d3023e 0x166428880e90e71 0x15642f940e9953a 0x184a08dc74f0f72))) (q (q (w 0x1fec0dd81e903f2 0xbec2e98825112e 0xb0a091c7430df2 0x48a092ca010aaa) (w 0x2a74074811b02d2 0x2a5c1a240e98b32 0x26d4274847d0fde 0x1bf43b2876107da)) (q (w 0x1d3a08dc0e90eb2 0x1fea091c7b90be6 0x1be41bb412b9042 0x1fec15585f10e86) (w 0x4b64da847d08f2 0x156454e81230256 0x36a074c11b01d2 0x46e17b82f50436)))) (q (q (q (w 0x1d5454e811f04dd 0x14442cc84370ffa 0x1d9437e80e90046 0xc9419e87ec8257) (w 0x4ac3b083ed006a 0x11fa095c0e90046 0x53403382770096 0x1c6c097c1510076)) (q (w 0x34e03b80d30f72 0x86c03280670805 0x4c622081510432 0x1ff202dc05b0215) (w 0x8c54e85c701a6 0x34e09580e909ee 0x5ec4f5884f0765 0x6ac00f8931053a))) (q (q (w 0x26e4230401f89ee 0x1b241db848b06c6 0x1cec12185d307de 0x5b408a40e98ea2) (w 0x1b240ea8a010446 0x12c420783ef1392 0x1de401180e91172 0x3a63a8873b0486)) (q (w 0x1ff423980c10075 0x1cec02c80e90217 0x3a606987790c0e 0x119408ac41d0229) (w 0x42c18c8a0b06a2 0xe9c303873b00b2 0x1de401180e90742 0x1dc01d405981a6)))))) (q (q (q (q (q (w 0x10dc3fe84730c0e 0x34c3bc802300b2 0x119441a811480b3 0x3c3648a011416) (w 0x1ff435686070e76 0x6442368481097a 0x156401189b509d2 0x222c3bc87510e02)) (q (w 0x3e06980590eea 0x7c074c1910ff9 0x34c02c888b0046 0x171c0744115801e) (w 0x222c00784f7022a 0x3e069802300b2 0x213430781871149 0x60c1d081a904ca))) (q (q (w 0x13dc44d801f036e 0x27d4339401f864a 0x16627b887b082a 0x181c069c161001d) (w 0xd74202809881d3 0x11cc46885bf0133 0x2a42e982430182 0xc469851101d2)) (q (w 0x34c3a887790e02 0x2644db40e9801e 0x1f5a04cc0c111a2 0x245c42580ef0fca) (w 0x134c1b583f9095a 0xc469847309a2 0x17c4ed40ef8ef2 0x3dc15f84d50926)))) (q (q (q (w 0x2a430f867280bf 0x5542d4805f0153 0x1de400188d308e6 0x2804330802f0642) (w 0x34c36080ef0bfe 0x3c0b2802301d2 0xbc00f80a8805f 0x8c0778a010bfe)) (q (w 0xc46984730d82 0x3a40698779001e 0x7e060812e801f 0xbe3dc871b0e9e) (w 0xf74349405f8e3a 0x1262054c117096a 0x40c0a580cd08fe 0x7a2069c12f0096))) (q (q (w 0x27440dd82a303ae 0x1d3c12184410ff6 0x16643dc871b0eca 0x3a654e800f0c4e) (w 0x39e39c80e7145d 0x1d0c37c82b503d1 0x214c3fd88250f6e 0x3a407388970ba6)) (q (w 0x2a742cc85110c4e 0x5143e640e7801e 0x86c2a540e98e9e 0xf3445d8a2f148a) (w 0x1d6437e87610e72 0xbd40d980da81df 0x28bc522898705ee 0x1ec43a588210362))))) (q (q (q (q (w 0x141445840f78e2a 0x4b407b41158a06 0x46c52240f78a22 0x3a407b80ee8237) (w 0x58400780e7153a 0x81c23c849881cf 0x6a074c04b1176 0x28fc2fb89870372)) (q (w 0x174c3db80e90c8a 0x1dcc303873b0486 0x1c043b687510ef2 0x6e0738511001e) (w 0x1a2c001809911a5 0x6c00188d308e6 0x39c38087510ef2 0x5cc4e8401b8a22))) (q (q (w 0xbe40d280d88133 0x12406540d981f2 0x3d4430863713ce 0xbec3fd81a50d7e) (w 0x1ee438d8441042e 0x1ff2024c0d90da6 0x6c0118049005e 0x2a743a787650f9e)) (q (w 0xee412f402f801e 0xbec27480810c2a 0x97c3db86288093 0x12426580310197) (w 0xa8c368847108de 0x53416e80f5054e 0x93432940498182 0x7a407481b30cae)))) (q (q (q (w 0x28bc3cc830503ee 0x1ce437e87590b32 0x6c54e802f023e 0x3be0b4802081cf) (w 0x1be415a82770715 0xbec3fd8825068a 0xfa406080b9017e 0x1fac31380e30076)) (q (w 0x1ff42398a9d00be 0x17e077800f005e 0xbc00d802301ce 0x123c3fe40e3953a) (w 0x6cc23e854a81cf 0x28bc3cc82df0d32 0x1ce408f876104ce 0x17c3ac86fd0ebe))) (q (q (w 0x2a74017801b0046 0xbe0b0800f01c6 0x181a01ec03d0299 0x1140a6405f805e) (w 0x2dc05a404582a2 0x3a4071c045017a 0x171c276855b01df 0x1dcc3a8876d0e02)) (q (w 0x3de39d810b0e76 0x15940ca82e10521 0xf5c29484ed08a2 0x13942a284c507a6) (w 0x30425e83b709a2 0x23441a989b707f2 0x290c2ff800681f3 0x1b043b9875101f2))))))))) (q (q (q (q (q (q (q (q (w 0xc46984730e76 0x3c00d805f01ee 0x1e01787790046 0x24041c984ed1121) (w 0x201425e85ff0962 0x26dc1fc80070eea 0xc46986c108e6 0x1de4011801b01ee)) (q (w 0x17c39d800f0ee6 0x18dc3fe4007805e 0x208415581448037 0xd843cd86208047) (w 0x1940a7402f820e 0x18840f6836100bf 0x86c05e833305ea 0x110409880970432))) (q (q (w 0x1ee401a83250e9e 0x25e3e687650e36 0x90c51782ab0235 0x1efc3d4870f0e8e) (w 0x16083800481ef 0x1ce408f811d0b3d 0x1d742e980e9153a 0x1c3ac86fd0eca)) (q (w 0x42e2c3861281f3 0x184c37c82b50b0d 0x12c17d87fb104a 0x48c44b85d310a6) (w 0x15642cc80f9153a 0x46e1b0862081f3 0x11e423e83770bed 0x1d7429785d30fba)))) (q (q (q (w 0x1d6437e87650ec2 0x1e6c2f98740823b 0x1be423e83768247 0x208415587dd0e86) (w 0x248419980f7098e 0x25c54e85d305f6 0x3e42ac8007023a 0x3de32b80e8812f)) (q (w 0x11e415783b109d1 0x4242fb83070a96 0xa0c1558a4505e2 0x16f404680f70492) (w 0x174c2dd882503d6 0x1d943af875d1092 0x16f207bc7590dfa 0x1c6c3dc87b70232))) (q (q (w 0x75c2bf856081f3 0x44c2eb88228213 0xa0c38d87b901f2 0x225c17d83330376) (w 0x46615181e881f3 0x6ec08480f90e9e 0x1f2427788970666 0x16643dc871b0f86)) (q (w 0x1c04b80f705f6 0xacc15a810a81f3 0x225c49083330996 0x1a2085c71105f6) (w 0x1d1c3a186f903d6 0xacc15a87b711be 0x42c26584c70556 0x174c17d89210666))))) (q (q (q (q (w 0x3dc2cc80f9153a 0xd12034c007012e 0x9ac2bd80f99146 0x1f0c3e487cd10ba) (w 0xd0a085c7b90e36 0x7aa08ec7c50e22 0x1c8c3df870309de 0x132c26381f9023a)) (q (w 0x174c41289210c26 0x225c3fd81bb0216 0x1c07b806905f6 0x7e42b04069812e) (w 0x7c40f4409783ae 0x38c54e873a81ef 0x1db4380810301d2 0x1a43bc810b8ea2))) (q (q (w 0x14641a98984823b 0x5fc51f81b50e76 0x1ff416483450d5a 0x11b4239847d0902) (w 0xc0415785f70bea 0x184c3fb84cb098e 0x1d443b687011322 0x91c05a412b8ba6)) (q (w 0x75417480e900ca 0x5409585790ae2 0x13ec08e814d029e 0x1dc43a8876d0e02) (w 0x3a600380690ef2 0x174c0748a9d14c1 0x1c03487510ef2 0xfb400c8a0280d3)))) (q (q (q (w 0x68c0a5808a8033 0x2ac06080e681d3 0x86c10c840281cf 0xd208ec44100ca) (w 0x12f448340b38166 0x4ae4da8a0308da 0x4b63a781a50665 0x25f2099c4c312e9)) (q (w 0x93c08784bd0612 0x10c04180bf096e 0x1274074808b0726 0x1414309408381ea) (w 0x2241b340e98a0e 0x49c044c28d02a2 0x2ac39c86fd09b6 0x123c31b88810d1e))) (q (q (w 0x3b424e80070836 0x3d454e811f00d2 0x3043aa803c821f 0x3b4087811f8ffa) (w 0x43e0a68a9d0e72 0x15ac52a84d30d8d 0x1aac23683190742 0x43c05580b109b2)) (q (w 0x1a400385c709f2 0x47c54e873901da 0x43e54e80ed0e72 0x123c06480c70d05) (w 0x13e445b80f50722 0x171c06c8853034a 0x32617d83330042 0x1f0c3a780c10115)))))) (q (q (q (q (q (w 0x3243fe849d0e36 0x43c17d833304c2 0x1a40768007153a 0xd141b88452823f) (w 0x52c25a80cd07f2 0x1c743f586d1097a 0x47c42986f9101a 0x1ff407480f50206)) (q (w 0xbec19982610192 0x1a40768a9d021e 0x21412540c9800e 0xb94173814d0566) (w 0x3a4064812d034a 0xbec44b83330376 0x1a60348a9d021e 0xe4406b82230675))) (q (q (w 0x2620d8009137e 0x21626180e50fd1 0x19419280ef0e75 0x1c04085814f006a) (w 0x1a43bc87510eda 0x22c54e807680d3 0x5840344077893a 0x23405a85c88193)) (q (w 0x54c473845900ca 0x11cc4688026811b 0xc4f488d30ef2 0x1e03480c9000e) (w 0x502034cad51125 0x1c5c07a812100de 0x9f4222814d01f6 0x1194524858d0156)))) (q (q (q (w 0x142c24b848509fa 0x1d5a037c0070536 0xccc2dd840105f6 0x29242c682a10ba2) (w 0x1ff443e84ed0f22 0x150c03483e300de 0x162c27f4069800e 0x734286866b115a)) (q (w 0x150c0ac84f713d6 0x326225858e80df 0x153c2f081290c05 0x6844498227042e) (w 0x33600380690a86 0x180c0478a9d05b1 0x1bc06684970bbe 0x1a6003854300d2))) (q (q (w 0x6f438a87b10121 0x86c19b406f84a2 0xb4c1f6806e811f 0x1d84079874a80df) (w 0x24543ab4091837a 0x2f4151802e819b 0x4c4199821b0432 0x1c243a088550882)) (q (w 0x33408a82fb122a 0x1a454e806f0122 0xdec4b689c680df 0x246332821f06e6) (w 0x35e128800511d1 0x186a047c2a7011d 0x35c48a40e580ce 0x1e6c384813081af))))) (q (q (q (q (w 0x1e82076c7570f46 0x3b407e80ef813a 0x1e6c38480070bd6 0x35c3ab87a30e82) (w 0x1a654e806900de 0x1ff41ea8029102d 0x11b448a847702a2 0x444444029917a)) (q (w 0x1c14211836d0856 0x67a008c81708d2 0x2ac00887fd017e 0x8bc14c81010052) (w 0x245445e83e908da 0x1d6437e875d0986 0x16242a685628023 0xa624b85af0b62))) (q (q (w 0xb3c10384dd00a1 0x11b4238846f0096 0x41c099405180f6 0x1fec296829680df) (w 0x35e17d896d11fa 0x48a008c0110ead 0x162ac8011000a 0x24a066c8e90199)) (q (w 0x1c423780b9154a 0x1ff42da840110b6 0x1fa4083806f002a 0x1406681230faa) (w 0x156454e8069000e 0x230c1158028800b 0xf6401c803a802b 0x39400a87fd0182)))) (q (q (q (w 0x1d5c39c829f020a 0x14a014c7590dfa 0x1ff422680398f16 0x4cc3fe4053802a) (w 0xc9c029802880e3 0x140038a9d00d2 0xa622687fc800b 0xa22029c0cd00de)) (q (w 0x11b4055878b023a 0x1e8c2758131017a 0x1c243cd82510e82 0x2a7400280cd00a6) (w 0x460088006800b 0x14e083807f00e1 0x4c35840718022 0x1024236848d016e))) (q (q (w 0xfe43a08449056e 0x1ff4202809e8027 0x1744218867f0026 0x25c37885c101c6) (w 0x110412184ef0ab6 0x1c243cd87410f42 0x1c00880710f3e 0x11d4298865c8023)) (q (w 0x197c055878b0182 0x2c4277846d0866 0x13ac27482430262 0x9443a087a30246) (w 0x14c3cf87090f36 0x1c2f58011019a 0x460028a9d00d2 0x112445e840b1109))))))) (q (q (q (q (q (q (w 0x30423f84568027 0x19ec00987fd06b6 0x4140728001016a 0x1d7c1cc8087053e) (w 0x1d6437e875d0e72 0x4c014806f0027 0xbc0f7870a80a7 0xa8c2468a0704b6)) (q (w 0x1ac415081a5054e 0x1c2417d80570ff6 0xe43fe402f81ca 0x14c3ab8741005e) (w 0xbc03780cc805f 0xa601780cd0052 0x1c243cd80ef0f45 0x4401780cd0052))) (q (q (w 0x1a400385eb000a 0x12241ba4005953a 0xe841bc40118a16 0x4425a84b709fa) (w 0xde42f384648053 0x63201cc9f103a6 0x225c3fd82170542 0x1a64a984b680a7)) (q (w 0x1be38a87b101a5 0xd1c1a484890929 0x1fe08b83dc80e3 0xa62043c40f1131) (w 0x2844da40938912 0x1d84474835b0116 0x25e12a87590eba 0x274c044c0890299)))) (q (q (q (w 0xe41f182a10156 0x2b54449818d0336 0x12d201cc7390dfa 0x384236837509fa) (w 0x22cc060832d01ea 0x127439c80390ffa 0xe60038053000e 0x2d433183e50991)) (q (w 0x105c22c80650c92 0xcb445980e508e2 0x1ce4051835b0182 0x2863ac86fd0eba) (w 0x248c0ed81f10669 0x157c3f3839d032e 0x15e42968263044a 0x18c434a85b10d3a))) (q (q (w 0x125c3ac822b0e42 0x27143af8849006a 0x13ec3ae87390572 0x98c0f440b7810e) (w 0x42428b86950c56 0x17a446f8873112e 0x1d0c37c801d0e92 0x17ca05cc5990e8e)) (q (w 0x7c408c40bd8f5a 0x1fec4e880e90376 0x2f40ec82fb112e 0x90c11586310af2) (w 0x166415c89c50172 0x21c05b803509f6 0x3a409740938126 0x2d205bc0c105f6))))) (q (q (q (q (w 0x105c05f827700be 0xd6c025812f08fe 0x2dc3a387430146 0x17e3fe80a104aa) (w 0x1400380390126 0x7ec19a4039953a 0x11841fc886a8127 0x1ec2050c54906c6)) (q (w 0x5f202dc44100b6 0x23cc221826d1506 0x28e207860108ca 0x28c43985490571) (w 0x1b1432382c28147 0x147423480ab14de 0xd1c1a683a110e6 0x13d439c801d0146))) (q (q (w 0xedc1fb8060816b 0x31c25a8881006e 0x6242328063012a 0xde51d8183083a) (w 0x1d8c06880eb0755 0xae420784650966 0x14b44344061876e 0x724030834d10e6)) (q (w 0x15f401b87490c4a 0xd405a85130aa6 0x1400e874b05a6 0x1860038a9d0072) (w 0x4440a680ab1069 0x12f4050812501ea 0x15742368a030d8e 0x13b424e8a710ec2)))) (q (q (q (w 0xa5416e409589ea 0x119423080ab0a3a 0x139c1d08aaa8143 0xfe4050846d06f2) (w 0x90c2de85c10ba2 0x25604a84f509da 0x1d7c4b6837b0a7d 0x244289868d006e)) (q (w 0xd426385530afa 0x12c236808f1406 0x1d64538876111d2 0x254288849d0bd6) (w 0x18400380050072 0x49417d85ee806f 0x17ca050c6cf076e 0x156428980a1022a))) (q (q (w 0x3fc33840a181b2 0x193c15382a303e2 0xbec3fd89d110aa 0x1c543d8805b016b) (w 0x2f202dc24301ca 0x1c4205cc3ed01ae 0x2f60b881751006 0x16c4da846d0171)) (q (w 0x14442f580370142 0x1401c8061012a 0x12c06e4037800e 0x1be412282d3025e) (w 0x11fa02dc7430e72 0x12c04980891062 0x1bf43b088e90aba 0x2da030c0c10eb2)))))) (q (q (q (q (q (w 0xec030804d02de 0x1ff402d80898182 0x1c2f58511006e 0xe454e8005093a) (w 0xb9407a8124806f 0xaec241823f06de 0x196434081130e92 0x35c36284bd0432)) (q (w 0x12c26380910376 0xbec2ae878d112e 0x9142f4874b05a6 0x1d0c39c86f9003a) (w 0x76224849d0bd6 0x1d6219807508e9 0x1d41b780870f2d 0x12c236808f1406))) (q (q (w 0x1d6437e8a710ec2 0x1d600e84490bd6 0x1c543d880b50881 0x17ca048c24301ca) (w 0x24e4da846d01ae 0x1d404883ed022a 0xe401b805f003a 0x7654e8005000e)) (q (w 0x106c29b81c1064d 0x191c440403780e2 0x147416385df092a 0x106c26c88070156) (w 0x2c4323405f8b8e 0x12341bc86ab1102 0x17e010841b00be 0x1aec03ac34b02f9)))) (q (q (q (w 0x1b3c02b85830152 0x472038c071007e 0x1c40c480bd022a 0x13dc20d80d901ca) (w 0x842e3803700be 0x1c00e8a9d000a 0xe5c38982d8806f 0xc9c02fc5430456)) (q (w 0xdc003801d153a 0x16e02d87fc80e3 0x45408e81710131 0x544033806100de) (w 0x30401e80c1029a 0xdc3fe807100b6 0x1424e85eb0a22 0x14201bc007153a))) (q (q (w 0x1be439c8743093a 0xd6c04580210ffa 0x1d1c37c80210ffa 0x177c4844021893a) (w 0x143c39880f0807b 0xa44147823b0542 0xae41328033032a 0x13dc1d383a108c6)) (q (w 0x1460ba80de8067 0x16e00180a511a5 0x12f43ab80970035 0x1d644da8a030032) (w 0x6607a87610dfa 0x1ff42e380130ead 0x4e27c87390182 0x1940a78043139d))))) (q (q (q (q (w 0x10e1fa87c68037 0x18620e826d08c9 0x1ff2032c8bd00f5 0x2ac32e406f8b8e) (w 0x1c64138243134a 0x1bac413884711d5 0x69c01a407b8dba 0x24610980348117)) (q (w 0xd204ac2110069 0x15a401a409793fa 0x28651d80348133 0xd2052c57d0069) (w 0x70401a40a9872e 0x2de2488034816b 0xd205cc33d0069 0x1ac01a407d80fa))) (q (q (w 0x17e02f803480d7 0x234a00ac0150069 0x1b5402d40358006 0x153415c405b8dce) (w 0xd42398882817f 0x13c412183ba818f 0x64a068c511008e 0x5fc08487b7108e)) (q (w 0x1a1c068857b0fee 0x2c29c853b0592 0x1b9c36a8511100a 0xd437984730dde) (w 0x13b453484f68017 0xbec02d833281a3 0x16e31a86df0dba 0xf8c270892b0b59)))) (q (q (q (w 0x14b42fc8431018a 0x85c531847311ca 0x1bbc1998331006a 0x1b7c3fc82fb00b6) (w 0xa0c36e86f30dd6 0x245202dc635000e 0x14042de40c587c6 0x5bc08d40d38a0e)) (q (w 0xcb402688b3002e 0x1d4400e86dc802f 0x38c1ab40d78c6a 0x280c00d8915098e) (w 0x1dd436f888b0096 0x18d4380804b8ee2 0x35c12180d30ab2 0x90c2ac80d30be6))) (q (q (w 0x15e42b940d981ae 0x221404081d50726 0x41c36f8a1713a2 0xd45618401019e) (w 0xfe425840cf8486 0x3041c9845912a6 0x3763ba86df0fa2 0x83c04084bd0f95)) (q (w 0x3d42b888b50af2 0xbec4e8885503aa 0xd4067835b01ba 0x18d4536849b0486) (w 0x17ca06cc0d909f6 0x15206fc24301a6 0x6406688b30256 0x36414187610dba)))))))) (q (q (q (q (q (w 0x1c043b6804a8033 0x4c2025c5590c6a 0x1a42070c2fb01d2 0x1efc072804500a2) (w 0x5cc0d2810301c2 0x269c1208287050a 0x1fec44b81bb0546 0x152022c2fb01d2)) (q (w 0xbbc3c6812b0062 0x5cc14380450dde 0x3a40dd82a3134e 0xa0c17d88970ff6) (w 0x1402140318ab2 0x16c2f586350062 0x6600c804b01b2 0xc644589150ed5))) (q (q (w 0x2340cb80250519 0x51c26f84710a36 0x171416d80c109da 0x222c36f80dd152a) (w 0x59406a876d0eea 0x10e24e803506b6 0x11c4040858104e1 0xfd42e282db09be)) (q (w 0xd41ad81610a6a 0x12e175845a808b 0x10c17d80e90089 0x29b42f58559093a) (w 0x236a021c03504aa 0x1b7c54a80c100ce 0x11601a876d0eea 0x11c42ba8a4104bd)))) (q (q (q (w 0x17141c983950af2 0x285448e8081100a 0x58429a8a1707ea 0x2b0c02282fb006a) (w 0x29b424d82550086 0xd406c85eb0c6a 0x4ca00cc05b0032 0x22f2021c76b046e)) (q (w 0x1822022c4c30682 0xf61e0803d017e 0x18d43a880390db9 0xa6404382b88073) (w 0x7c36f406786f2 0x2362f980878e02 0xa0c069806700aa 0x90c27d89c50ab2))) (q (q (w 0x6402d86350072 0x11c40da802480cf 0x134489802b09be 0xd436f80c111a2) (w 0x90c069816501aa 0x20427083da8057 0x15c42bb85790726 0x95401589d103aa)) (q (w 0x29b424d835b0486 0x17ac31a8067006a 0x212033c4fb00b6 0x18d436f876b046e) (w 0x19c2ac803901be 0x33c24d40818032 0x13ec31a80670102 0x21c00a805480cf))))) (q (q (q (w 0xa0c31a87510eda 0x20602d801900ce 0x1b7400a807700a9 0x1d200ac6fd0eba) (w 0x262e3800900da 0x1b64e2880b0079 0x269c37589fb0469 0x3a415382a3003e)) (q (w 0x13b417d88970ff6 0x2402a825500da 0xa0c04080150ab2 0x26033805b0032) (w 0xd8402882850a81 0x3944d3810301fe 0x1a8c15382a3034a 0x1fec35b86a50d66))) (q (q (w 0x2444b805705f6 0x542cc85eb0ab2 0x16c00c82830102 0x114372400980ce) (w 0x2404080050dba 0x1842004c05b0c6a 0xf6c13885d1076a 0x137c23784710096)) (w 0x1b7c468846d09c6 0xd6c2ac82830eda 0x15806a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,8043645209524763361311),(3,136352328269855),(4,1058472368751960096),(5,74962256293626342623420446),(6,15704342561),(7,9150643533478849101855),(8,9187564043225978822771),(9,4746653355894327894495442803875863),(10,5050901881160375727363318260097057),(11,19109680895787931360906164310047457311),(12,1080993118621745207),(13,62124554706955),(14,7084387457061439668255),(16,41376886865288305401065432207010824223),(17,5030631863653716082620571698274359),(18,163352153338187453136410934093309165191192),(19,442401),(20,616566986015761324875904663667),(21,3894519784269749359017571582754849),(23,338961285193281095766074667830361163300895),(24,1080983770221772832),(25,319903810806438050718490732346165577572374),(26,704545),(27,8523260555441211703327),(28,1085469772495667232),(29,396364598112149526),(30,9187564028380088311922),(31,131956093378672),(33,65894390133742372460429343),(34,1121446339356876832),(35,127001244287006),(36,2442094953718894689837569880276321162011869215),(38,4243142982560062423071),(39,34759015656392787813941270),(41,75264524642048934333079584),(42,14362787926),(43,292766415063351321),(44,71032915284526946693070962),(45,136354878406711),(47,75264524642103368682487922),(48,990912329042026643),(50,4206308057152865484832),(51,1058472368752451639),(52,8855495625552529277082),(53,1085496715698839585),(55,8338914711901907599446),(56,38884300409532155390662038447431540766),(57,1121520566727778418),(61,74962034928263681496506398),(62,9187518994583374397504),(63,986401031759044747),(65,298106297011017832525619079657623679918107),(67,58032129082165298209415200),(68,326701979229176833697049930940763028586527),(69,15503515783),(70,475403735614060097571914178592),(71,508942495712092192),(72,1400999),(73,5050604751674145686277816741978144),(74,1450155),(75,132506923581613),(76,1121525515335049330),(77,74962256118053579335663646),(78,2434171436923259975317096008794144),(79,19442048741961762173820298255419981834),(80,129207784661131),(81,616563963406010338278819594355),(82,127008761372807),(83,8043645169395407740958),(84,16175128777),(86,72846304004942242701181104),(87,9187564043226314358899),(89,16175169748),(90,136905372786893),(91,136905372598473),(92,8671010166568364982386),(94,15704399907),(98,14026498080),(99,66528171458593),(100,9187564043225643221106),(101,4560665747579303888282556827700123150196211746),(102,1080983769819070496),(103,581900130816582126242657394721),(104,71032915320488666857955383),(105,7718346802),(107,102262299377696),(109,2069053384507318309965187319660578),(110,4868360205007254377346337960624183),(111,4243228554251785920544),(113,123614842019113204191584266),(115,66195551506313385737445399),(116,827452),(123,33853612532238480346251298),(124,15053052130285427916893),(126,71032915135853724371771415),(132,58830449238061),(151,30226355489565626689904662),(154,9187564043225575850098),(162,74962034730069013874352183),(172,1121525515335147634),(178,12886147105),(187,91819019944070),(188,94018043199622),(191,14905419600110310195234),(193,1080993112984207494),(194,99515601338502),(197,2434171436923259975317096075903008),(198,9187564043223495475315),(206,1324114368224616454),(209,56630687907854),(210,18136064266755552825303066),(214,8670960626972396986483),(222,8855419042361449373723),(226,297137347494792792734781767714),(227,517972787932479526),(230,1085496717980836020),(232,1121525514999603314),(239,616566985868119814990397153433),(244,33853612532238480413360162),(257,1058456975187476648),(259,1837523629186318408),(270,30225506907821285801525282),(283,8043645209524696244251),(298,15435751459),(299,129208119345182),(329,36271648796553706417479720),(348,14228750536),(359,9187451376808766169120),(364,616566985978867821882864173170),(375,123616834470152191827386402),(389,297137347494716228791800496162),(399,19940732411275647949252554162543403042),(418,224307083714632),(431,544997684231725112),(442,9187564043225978830963),(444,136903762043084),(452,131957033410763),(463,97311141617696),(480,136903761952921),(487,1819518574713471015),(506,16106790942),(516,12470404365078758055954),(528,120410684416114),(557,9187577556224219463794),(575,1837523629521952844),(587,16174973137),(589,105565598990369),(619,19940712114008344683219228701697114146),(634,15705333875),(635,129208120270962),(636,15705358563),(638,9187564043225643245683),(644,1085495068377948360),(646,1058472920589369458),(651,56631425966121),(666,131954281152545),(677,30226576909058350736801826),(685,58830449238027),(715,131957301805228),(731,2028389531003566467373077434023942),(738,5839167568),(739,8338914727845095194738),(750,13724918087124272185396),(751,136905641074802),(752,136905640812658),(774,7584178224),(791,3318043),(793,1121528814138876109),(794,193),(796,3357573164031870754841),(802,3350823),(806,1085469776858718266),(807,32989308665867),(808,13060808272824979218470),(816,864771402066083873),(820,3318099),(824,247603725516224686323537100806),(826,1121523315305160857),(830,517946396431958042),(842,136905372631213),(848,481941791085092944),(862,131957099659294),(864,12886179873),(891,1121528814138876077),(908,70730646814484620961644594),(913,544998784414605372),(916,1067473522573025395),(955,32040223802813787805122570),(964,1058472919313989746),(966,508957339790303264),(978,864791192133902366),(999,136352327729185),(1000,7583907910),(1002,409860003831472150),(1003,1058473471284658290),(1017,864793386795008030),(1020,1116998272918429726),(1021,35738087784480),(1023,1121523864993988761),(1026,7584055384),(1032,2434136759790973803798492227059736),(1038,4243233078744281964594),(1056,130307833036972),(1063,129207784136843),(1065,544971292999606304),(1066,517946946456313882),(1070,62129588371516),(1071,70726329902555008782991400),(1073,62129588273200),(1076,7584178280),(1078,8634112159971199967296),(1081,1121523865061326963),(1085,1017933926604423282),(1093,131954280898624),(1098,247615514129579596624601300998),(1099,35738087718944),(1104,6107512858),(1107,1080993118353195178),(1108,1040455773099180166),(1112,7584186472),(1116,120960977551507),(1124,414381199000559647),(1128,396364600662482975),(1131,1121530463808970936),(1133,255045874595977955635219316742),(1134,936845490254979207),(1139,17044175241223),(1150,63779258589244),(1161,391843957598208031),(1171,15089887047995372142626),(1181,132504910127280),(1186,1085496168560664777),(1193,1080993118353596618),(1206,62129588469840),(1208,130306826453197),(1219,517946396499173414),(1228,63779258589276),(1233,1121528813870399654),(1234,517946396499173398),(1240,129207784546474),(1242,7584022560),(1250,1085496717980950733),(1251,12175328519692197920838),(1253,187),(1256,35738087735338),(1260,98967590600734),(1263,1085496168627437740),(1266,132506923630797),(1268,1035945574924869696),(1270,127008760971335),(1272,1121528813870227632),(1274,1058472916428152946),(1281,7584055328),(1284,1121528814205984944),(1292,1058472919582482546),(1297,8670987648570161209459),(1304,1067467472507240590),(1315,9150404751430206619678),(1316,1121528813870317752),(1317,9187500967539139477657),(1328,579425458704555253046377447483),(1329,544992735355478071),(1332,4243192539750297198647),(1334,126456722931745),(1339,8117553800061971415155),(1358,183),(1377,119859653066785),(1378,128655746220065),(1386,1974449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401079 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x30c08680010c59 0xa34172864f0176 0x74404b89d88003 0xf42c58a4a803f) (w 0x145429689e50b56 0x584035801f09da 0x41c473401f95aa 0x1b7c060801511b6)) (q (w 0xd6c12a801f0eda 0xd4536849b02ca 0x6431a80670012 0x18d424d400980b6) (w 0x1bcc239809a802b 0x6cc0b780da8033 0xcdc4c382f705ea 0x7e12180d30666))) (q (q (w 0x31c36f88530de5 0x1b7414186f30f4a 0x95c31a8009001e 0x3e0048635001e) (w 0x18d43a880890db9 0x3c2f580090a22 0x90c069808c8097 0x1462ac86350096)) (q (w 0x2940c187d1007d 0x1274141805100aa 0xfe00483530142 0xc0b288dd1151) (w 0x14ac1c4803f02aa 0x24404a83930a4a 0x18d445385970ade 0x213c0bb403f8012)))) (q (q (q (w 0x441bc802900c2 0x268c29180af005a 0x24007803f0a86 0x213c05281788023) (w 0x288c03489531172 0x444e283a11362 0xfe425d40118012 0x90c33e85c101ea)) (q (w 0x18d424d804a8053 0x7542b68028805b 0xde4051402989da 0x19d45258604807f) (w 0x5942de83c10ba2 0x18d401680510486 0xfc02a84ed093a 0x3c14180090022))) (q (q (w 0x12e56a8a08805b 0x18631a849b01ad 0x19e27e83750961 0x19c53b80a90a11) (w 0xfc2a1804b0ace 0x44004800f005a 0xc01480d6805b 0x134c36080508053)) (q (w 0x15d40148055035a 0x4424e82830c6a 0x35a014c02d0742 0xc1fc85c10486) (w 0x13b4014872912e2 0xb4319802d0022 0xc2008c009001e 0x3342ac863501be))))) (q (q (q (q (w 0x2b0a016c0110053 0x18d401a80cf01a2 0x18400880318012 0xc4030402d805a) (w 0x1dac062807c8063 0x242ac863501be 0xb42cc8011001e 0x77c439401180c2)) (q (w 0x2d41e0403f8a86 0x440b286c1007e 0x3c004802d0c6a 0x81c1b989c68023) (w 0x6c071402d8cee 0x132c01686df007f 0x222c4da84e90866 0x1564380876d0eea))) (q (q (w 0x156406f404b893a 0xa431a80d70096 0x44004800f0dee 0x9432283448053) (w 0xd741aa81b5033a 0xac06a804d1226 0x1c0401a81650dbe 0x222c2e282430eda)) (q (w 0x17ac28886350ea2 0x240148035001e 0xa8c1538776804b 0x274417280010082) (w 0x156436a86e705f6 0x5840b1849d006a 0x7bc01280150486 0x3c37b80290022)))) (q (q (q (w 0xa2008c0110012 0x1d42008c0110062 0x152012c635006e 0x1f543b580b9025e) (w 0xda014c7010eda 0x156402380318c6a 0x9401480090022 0x442ac804701fa)) (q (w 0x9631a82830012 0x1e244fa808b0309 0xd4c50c80690406 0x16405080dd0066) (w 0x59404c815509ee 0xc2ac804701fa 0x18d414180090022 0xa60078025006a))) (q (q (w 0x228440284711129 0x8dc26188c911ce 0x1db43ba80291586 0x9400a80350e02) (w 0x156402380fd0c6a 0x11c0b080110012 0x9400480110ab2 0xae41bf80c8804b)) (q (w 0x1f5c0e685df0a1a 0x942a1815908b6 0x24007801109ee 0x14bc03840098506) (w 0x26c377805508da 0x1bac36e87f90032 0xa0c31a80070de6 0x3e4501400f8012)))))) (q (q (q (q (q (w 0x1b7c3b9857b007e 0x4638087710eea 0x24a00cc6350039 0x4400c86ef07ea) (w 0x18d4030824301a6 0x13a007c00f0012 0x6d404f88110206 0x304026891302de)) (q (w 0x4612180d3006a 0xbec26b832f0001 0x4436f86ef0daa 0x29a42e981090bae) (w 0x170420280d30b7a 0x35401a824309de 0x543608165024e 0x18d40078ac514da))) (q (q (w 0x8640e2400f8012 0x6e40cc86708033 0x175c0e38515080a 0x27a4084855b0b82) (w 0x1dc43b9886d14c2 0x90c06982830e02 0x38c1bd8344804b 0x26d4501801b8036)) (q (w 0x15ec3ba87011162 0x18d43ba87730dbe 0x24030824301a6 0xce018800e8053) (w 0x225c35e80191369 0x144401986d50dde 0xa8c1558009001e 0x1840148511003e)))) (q (q (q (w 0x27b40154019801e 0x1c02685eb032a 0x13d431a87010dbe 0x51200fc009006a) (w 0x2400685350e46 0x18d400c801505f6 0x424e80a68053 0x175c26b832f1226)) (q (w 0x49c069803511fa 0x27440b882fb0d82 0xa42f585350486 0x2431a800d003e) (w 0x3e00c8015001e 0x6631a80070db9 0x266427384350bb9 0x13ac1bd896c8053))) (q (q (w 0x1a6c014854b07e2 0x17ac0c58305124e 0x1d443ac86fd0032 0x1d44007808f0c6a) (w 0x243af87610c6a 0x1c36f4019802a 0x1fe41af40298c6a 0x1bbc01a86eb0f9e)) (q (w 0x1b7c01187fa8057 0x1c00480190506 0xa0c01540238c6a 0x2c31a80070046) (w 0x8c31a80070032 0x18d42e380428017 0x280c00d88688047 0x1db43808019136a))))) (q (q (q (q (w 0x18d400487730eea 0x87200dc6350dbe 0x217429982fd0602 0x138c26f896d10c6) (w 0xac4f488d08057 0x1dd43b687010032 0x6c00180350ee6 0x1b7c31a87710012)) (q (w 0xc04185402b8c6a 0x137c238885d05fa 0x132c1494033806a 0x6fc01988d109ca) (w 0x222c30688690b8a 0x1c0400585eb0032 0x6c01a87730eea 0xac28886350012))) (q (q (w 0x146200dc6350dbe 0x166c3de819906b2 0x131c3bb85b710be 0x1e3410c831f013a) (w 0xbec0748897017a 0xae3fd82a70546 0x1f140de804900dd 0x694081802b0e2a)) (q (w 0xa0c17d87fb01d2 0x2c2f58019001e 0xce00484f90036 0x1a243de82850ca1) (w 0xbbc04e864f0b36 0x225c05e802b063e 0x1fec15182fb01d2 0x11c423780ca8057)))) (q (q (q (w 0x1541ad806508fe 0xcc01586ee807f 0x17ac0048019001e 0x13aa015c01b0016) (w 0x130c265859d005a 0xc7c177809d098e 0x225c2f580bd0f1a 0x1bba016c2fb01d2)) (q (w 0xccc151802d0062 0xac0058009001e 0xae00d801905f6 0xcbc18f823d0001) (w 0x217427084c310c6 0x58c0b080bd0af6 0x14d401a82fb01d2 0x6400585eb001a))) (q (q (w 0x18d400d8009001e 0x1c03d400b8056 0x2a007c0090c6a 0x123423240198072) (w 0x2ac05880550d5a 0x90c14189a51226 0x53407f84088037 0x5fc05886390cd2)) (q (w 0x6c28b8811002e 0x175c08485c107f2 0x1dc443686df0baa 0x17ac38087730e32) (w 0x3da00bc24301a6 0xa9c44b89d102e2 0x166400b87fb0546 0x18d400c824301a6))))))) (q (q (q (q (q (w 0x3e00780090016 0x18bc0864015802a 0x40e38855079e 0x156c1ad82fb0022) (w 0x174c2eb840504aa 0x4242de85c1004a 0x13bc40e812701aa 0x18d453686c102ca)) (q (w 0x3c00680350006 0x600a82430012 0x5342e3808300a9 0xa0c0038013005e) (w 0x400484f90016 0x18d43a887590dfa 0x152007c6dd0eba 0x1b7c0118011810e))) (q (q (w 0x13e414186350eda 0x4e00780090002 0xa0c31a8007148d 0x12dc49d82b8802b) (w 0xb3c30484bd0a9a 0x39c02a803b08da 0x18d400285c710f6 0x400584f90506)) (q (w 0x3d41508897042e 0x243fd82fb034a 0x3c0098015001e 0x171c1d7803e802f) (w 0xa8c15386e5007a 0x1fec02286a30542 0x1bac37386ed00ae 0x542f580170daa)))) (q (q (q (w 0x427c82830026 0x3e005800f0012 0x25c403f84210cc1 0x1a5405b88dd1082) (w 0x55403984970166 0x4e56a81650d82 0x28c403c805d1081 0xf8c0d185af00c6)) (q (w 0x4c56186a10732 0x13e43608a6d15aa 0x18d4006803502aa 0x3c00480010016) (w 0x5436e400180b6 0x360148635000e 0x176c0f481ef13bd 0x11cc29681bf0bf2))) (q (q (w 0x85c01a859914c6 0x1bcc36a86e70fe6 0x18d400382830ff2 0xa400680090016) (w 0xa8456a818c801b 0x13d44d18195130e 0x3c56a8134801f 0x2c000800d0ea2)) (q (w 0xa0c00886350012 0x3e31a87510eda 0x18d43a8801f0001 0x3c001805f001e) (w 0x400582830c6a 0x14c00c400f801a 0x34000800b001e 0x4400180ae8023))))) (q (q (q (w 0x34000800909ea 0x85c16c40118016 0x2c1418635066e 0x24007800d0002) (w 0x1ffc32680ac8027 0x1aac4a285df0bc2 0xa841548a4911ae 0x342a180090026)) (q (w 0x44007800b0002 0x4c3fd800e8027 0xae41cf89f0802b 0x292446b89450bbe) (w 0x2400980150542 0x3c000800b001a 0xc02f40098022 0xa0c31a80110012))) (q (q (w 0x6006800b0002 0x18d439d801d0db5 0x82001ca9d0002 0x1b6c0038005006e) (w 0x2a7400086350e76 0x401340038006 0x9cb0006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h23 h39 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2401079 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1108 82),Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z411 1),Z1337,(R u48 Z2242 48),Z3726⟩,⟨Z631,(R u62 Z1509 62),(R u34 (R u18 Z2551 18) 34),Z3987⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),(R u62 Z2767 62),Z4091⟩⟩,⟨⟨(R u65 Z118 65),(R u72 Z1211 72),Z2109,Z3323⟩,⟨Z455,Z1394,Z2283,Z3868⟩,⟨(R Z667 u79 79),(R u127 (R u95 Z1592 95) 127),Z2636,(R Z4018 u23 23)⟩,⟨Z952,Z1886,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R u98 Z2157 98),Z3503⟩,⟨Z531,Z1424,(R u48 Z2331 48),(R Z3940 u79 79)⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2673,Z4040⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4155⟩⟩,⟨⟨(R Z298 u66 66),Z1286,(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨Z601,Z1464,(R u48 Z2450 48),(R Z3967 u79 79)⟩,⟨(R u48 Z787 48),Z1770,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4061⟩,⟨Z1058,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2995,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),Z2086,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1349,Z2257,Z3774⟩,⟨Z637,(R u62 Z1516 62),(R u98 (R u82 Z2577 82) 98),Z3997⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2782,Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u72 Z1216 72),(R Z2115 u97 97),Z3328⟩,⟨(R Z509 u66 66),Z1400,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3923⟩,⟨Z702,Z1617,(R (R Z2645 u119 119) u123 123),(R Z4024 u23 23)⟩,⟨Z963,(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z227 65),Z1256,Z2170,Z3521⟩,⟨Z547,Z1430,(R u48 Z2342 48),Z3946⟩,⟨Z729,(R u98 Z1736 98),Z2681,Z4045⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z4160⟩⟩,⟨⟨(R u72 Z329 72),(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z612,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R Z3974 u79 79)⟩,⟨(R u72 Z817 72),Z1792,Z2733,Z4068⟩,⟨Z1069,(R u48 (R u39 Z2016 39) 48),(R Z3017 u126 126),Z1069⟩⟩⟩,⟨⟨⟨Z88,(R u95 Z1157 95),Z2093,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2269,Z3800⟩,⟨Z650,Z1538,Z2594,Z4007⟩,⟨(R u82 Z914 82),Z1850,(R Z2800 u126 126),Z4118⟩⟩,⟨⟨(R u72 Z184 72),(R u72 Z1224 72),(R u34 Z2125 34),Z3488⟩,⟨Z518,Z1406,(R (R Z2323 u111 111) u125 125),Z3930⟩,⟨Z711,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2653,(R Z4029 u23 23)⟩,⟨Z970,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z4145⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2185,Z3547⟩,⟨(R Z559 u79 79),Z1437,Z2362,Z3958⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2692,Z4050⟩,⟨(R u82 Z1012 82),Z1955,Z2965,(R u82 Z1012 82)⟩⟩,⟨⟨(R u72 Z398 72),(R u82 Z1316 82),(R u48 Z2228 48),Z3661⟩,⟨Z616,Z1490,Z2511,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),Z3087,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,Z2100,Z3317⟩,⟨(R u65 Z447 65),(R u95 Z1372 95),(R Z2274 u112 112),Z3848⟩,⟨Z654,(R Z1550 u126 126),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4011⟩,⟨Z937,(R u39 Z1866 39),Z2859,Z4122⟩⟩,⟨⟨Z194,(R u72 Z1228 72),(R u98 Z2145 98),Z3495⟩,⟨Z525,Z1415,(R Z2327 u125 125),Z3935⟩,⟨Z718,(R Z1658 u128 128),Z2664,Z4034⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2922,Z4149⟩⟩,⟨⟨(R u72 Z275 72),Z1277,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3582⟩,⟨(R Z590 u140 140),Z1441,(R (R Z2379 u112 112) u126 126),(R (R Z3963 u23 23) u79 79)⟩,⟨Z780,Z1756,Z2700,Z4057⟩,⟨Z1043,(R u39 Z1971 39),(R u62 Z2977 62),Z1043⟩⟩,⟨⟨(R u72 Z403 72),(R u82 Z1325 82),(R u48 Z2235 48),Z3697⟩,⟨Z621,Z1503,(R Z2537 u97 97),Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2753,Z4077⟩,⟨(R u18 Z1089 18),Z2064,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),Z2077,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1341,Z2247,Z3756⟩,⟨Z632,(R u62 Z1510 62),(R u34 (R u18 Z2557 18) 34),Z3988⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u62 Z2768 62),Z4093⟩⟩,⟨⟨(R u65 Z125 65),Z1212,(R Z2111 u97 97),Z3324⟩,⟨Z486,Z1395,Z2285,(R Z3919 u79 79)⟩,⟨(R Z668 u79 79),(R u127 (R u95 Z1594 95) 127),(R (R Z2641 u119 119) u123 123),(R Z4019 u23 23)⟩,⟨Z953,Z1887,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4129⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R u98 Z2160 98),Z3505⟩,⟨Z532,Z1427,(R u62 (R u48 Z2332 48) 62),(R Z3943 u23 23)⟩,⟨Z723,(R u34 Z1719 34),Z2678,Z4042⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z2946,Z4156⟩⟩,⟨⟨Z300,Z1288,(R Z2218 u111 111),Z3632⟩,⟨Z605,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2453 48),(R Z3970 u79 79)⟩,⟨(R u48 Z793 48),Z1780,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4062⟩,⟨Z1059,Z2011,Z3001,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),Z2088,(R u62 Z3194 62)⟩,⟨(R u1 Z424 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2258,Z3793⟩,⟨Z638,Z1521,(R u98 (R u82 Z2583 82) 98),Z3998⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2783,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u72 Z1218 72),Z2117,Z3445⟩,⟨Z512,Z1401,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3924⟩,⟨Z703,Z1618,(R (R Z2646 u119 119) u123 123),(R Z4026 u23 23)⟩,⟨Z964,(R (R Z1901 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z231 65),Z1259,Z2172,Z3524⟩,⟨Z548,Z1432,(R u62 (R u48 Z2343 48) 62),Z3951⟩,⟨Z735,(R u98 Z1737 98),Z2682,Z4046⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4162⟩⟩,⟨⟨(R u72 Z332 72),(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z613,(R u95 Z1484 95),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R Z3975 u79 79)⟩,⟨(R u72 Z820 72),(R (R Z1794 u97 97) u103 103),Z2736,Z4069⟩,⟨Z1070,(R u39 Z2017 39),Z3071,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 Z1166 95),Z2094,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u95 Z1368 95),(R Z2270 u112 112),Z3813⟩,⟨Z651,Z1540,Z2597,Z4008⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R Z2801 u126 126),Z4119⟩⟩,⟨⟨(R u72 Z185 72),(R u72 Z1225 72),(R u34 Z2128 34),Z3489⟩,⟨Z519,Z1407,(R Z2324 u111 111),Z3932⟩,⟨Z714,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2654,(R Z4030 u23 23)⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R Z2911 u128 128),Z4146⟩⟩,⟨⟨(R u65 Z238 65),Z1268,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3553⟩,⟨(R Z564 u79 79),Z1438,Z2364,Z3959⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1746,Z2696,Z4051⟩,⟨Z1021,(R u39 Z1959 39),(R u62 Z2966 62),Z1021⟩⟩,⟨⟨(R u72 Z400 72),(R u82 Z1319 82),(R u48 Z2229 48),Z3663⟩,⟨Z617,Z1500,Z2512,(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R Z2749 u119 119),Z4074⟩,⟨(R u18 Z1081 18),(R u72 Z2053 72),Z3091,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1200,Z2102,Z3318⟩,⟨(R u65 Z449 65),Z1375,(R Z2275 u112 112),Z3849⟩,⟨Z663,(R u127 (R u95 Z1583 95) 127),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4013⟩,⟨(R Z938 u23 23),(R u39 Z1867 39),Z2872,Z4125⟩⟩,⟨⟨(R u1 Z205 1),Z1235,(R u98 Z2148 98),Z3496⟩,⟨Z528,Z1418,(R (R Z2328 u111 111) u125 125),Z3936⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2665,Z4035⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4150⟩⟩,⟨⟨(R u72 Z287 72),Z1280,Z2198,Z3585⟩,⟨Z593,Z1447,(R (R Z2381 u112 112) u126 126),(R Z3964 u79 79)⟩,⟨(R u48 Z781 48),(R u39 Z1763 39),Z2706,Z4058⟩,⟨(R Z1044 u23 23),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u62 Z2978 62),(R Z1044 u23 23)⟩⟩,⟨⟨(R u72 Z404 72),(R u82 Z1328 82),(R u48 Z2236 48),Z3703⟩,⟨Z622,(R u62 Z1504 62),(R Z2538 u97 97),Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R u62 Z2755 62),Z4081⟩,⟨(R u18 Z1094 18),Z2065,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),Z2080,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1343,Z2252,Z3765⟩,⟨Z633,(R u62 Z1513 62),(R u34 (R u18 Z2560 18) 34),Z3995⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R u62 Z2773 62),Z4095⟩⟩,⟨⟨(R u65 Z126 65),(R u72 Z1214 72),(R Z2112 u97 97),Z3325⟩,⟨Z497,Z1398,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3920⟩,⟨(R Z670 u79 79),(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123),(R Z4020 u23 23)⟩,⟨Z961,Z1888,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4130⟩⟩,⟨⟨(R u65 Z225 65),Z1251,(R u98 Z2163 98),Z3506⟩,⟨Z541,Z1428,(R u62 Z2339 62),Z3944⟩,⟨Z725,(R u34 (R Z1729 u2 2) 34),Z2679,Z4043⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z2947,Z4158⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨Z606,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z3971 u79 79)⟩,⟨(R u48 Z796 48),Z1781,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4063⟩,⟨Z1064,(R u48 (R u39 Z2013 39) 48),Z3007,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2089,(R u62 Z3195 62)⟩,⟨(R u1 Z426 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2259,Z3794⟩,⟨Z640,Z1529,(R u98 (R u82 Z2586 82) 98),Z4002⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2789,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u72 Z1222 72),(R u34 Z2119 34),Z3446⟩,⟨Z513,Z1403,Z2307,Z3925⟩,⟨Z705,Z1620,Z2647,(R Z4027 u23 23)⟩,⟨Z966,(R (R Z1904 u97 97) u103 103),(R Z2908 u119 119),Z4143⟩⟩,⟨⟨(R u65 Z232 65),Z1260,Z2174,Z3525⟩,⟨Z554,Z1433,(R u48 Z2344 48),Z3956⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2690,Z4047⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4163⟩⟩,⟨⟨(R u72 Z392 72),(R u18 Z1305 18),Z2223,Z3641⟩,⟨Z614,(R u95 Z1485 95),Z2488,(R Z3976 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),Z2745,Z4071⟩,⟨Z1074,(R u48 (R u39 Z2019 39) 48),Z3085,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1178 u119 119),Z2096,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1369,(R Z2271 u112 112),Z3816⟩,⟨Z652,(R Z1548 u126 126),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4009⟩,⟨Z917,(R u39 Z1854 39),(R Z2804 u126 126),Z4120⟩⟩,⟨⟨Z187,Z1226,(R u34 Z2131 34),Z3491⟩,⟨Z522,Z1412,(R (R Z2325 u111 111) u125 125),Z3933⟩,⟨Z716,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2655,(R Z4031 u23 23)⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2912,Z4147⟩⟩,⟨⟨(R u65 Z239 65),Z1271,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3559⟩,⟨Z565,Z1439,(R (R Z2376 u112 112) u126 126),(R Z3961 u79 79)⟩,⟨Z777,(R u39 Z1751 39),Z2697,Z4054⟩,⟨Z1023,(R u39 Z1962 39),(R u62 Z2971 62),Z1023⟩⟩,⟨⟨(R u72 Z401 72),(R u82 Z1322 82),(R u48 Z2230 48),Z3665⟩,⟨Z618,Z1501,Z2513,(R Z3981 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z4075⟩,⟨(R u18 Z1083 18),(R u72 Z2056 72),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1203 u8 8) u23 23),Z2103,Z3319⟩,⟨(R u65 Z450 65),Z1381,Z2276,Z3854⟩,⟨Z664,(R u127 (R u95 Z1586 95) 127),Z2623,Z4014⟩,⟨(R Z940 u23 23),(R u39 Z1868 39),Z2875,Z4126⟩⟩,⟨⟨(R u1 Z206 1),Z1236,(R u98 Z2151 98),Z3498⟩,⟨Z529,Z1420,Z2329,Z3937⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2670,Z4036⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4153⟩⟩,⟨⟨(R u72 Z288 72),Z1282,Z2205,Z3586⟩,⟨Z595,Z1453,(R u48 Z2446 48),(R Z3965 u79 79)⟩,⟨Z783,(R u39 Z1764 39),Z2719,Z4059⟩,⟨(R Z1046 u23 23),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2989,(R Z1046 u23 23)⟩⟩,⟨⟨(R u72 Z405 72),(R u82 Z1329 82),(R u48 Z2240 48),Z3704⟩,⟨Z628,(R u62 Z1507 62),(R Z2539 u97 97),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1824 u164 164),(R u62 Z2761 62),Z4083⟩,⟨(R u82 Z1103 82),Z2067,Z3111,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),Z2083,(R Z3121 u123 123)⟩,⟨(R u1 Z421 1),Z1344,Z2253,Z3773⟩,⟨Z634,(R u62 Z1515 62),(R u34 (R u18 Z2561 18) 34),Z3996⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2776,Z4097⟩⟩,⟨⟨(R u65 Z127 65),Z1215,(R Z2114 u97 97),Z3327⟩,⟨Z498,Z1399,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3922 u23 23)⟩,⟨Z671,(R u95 (R Z1600 u79 79) 95),(R Z2644 u123 123),(R Z4023 u23 23)⟩,⟨Z962,Z1898,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u65 Z226 65),Z1254,Z2166,Z3517⟩,⟨Z542,Z1429,(R u62 (R u48 Z2341 48) 62),Z3945⟩,⟨Z726,(R u98 Z1735 98),Z2680,Z4044⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z2948,Z4159⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1293 18),(R Z2220 u123 123),Z3635⟩,⟨Z611,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R Z3973 u79 79)⟩,⟨(R u72 Z814 72),Z1782,Z2732,Z4065⟩,⟨Z1065,(R u39 Z2014 39),(R Z3016 u126 126),Z1065⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),Z2091,(R u62 Z3196 62)⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2265,Z3799⟩,⟨Z643,Z1532,(R u98 (R u82 Z2587 82) 98),Z4005⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2795,Z4117⟩⟩,⟨⟨(R u72 Z172 72),Z1223,(R u34 Z2122 34),Z3447⟩,⟨Z517,Z1404,Z2309,Z3929⟩,⟨Z707,Z1623,Z2652,(R Z4028 u23 23)⟩,⟨Z967,Z1905,(R (R Z2909 u119 119) u128 128),Z4144⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2179,Z3546⟩,⟨Z558,Z1436,(R u62 (R u48 Z2345 48) 62),Z3957⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1740 98),Z2691,Z4048⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z4165⟩⟩,⟨⟨(R u72 Z394 72),(R u18 Z1306 18),(R u48 Z2224 48),Z3644⟩,⟨Z615,(R u95 Z1487 95),Z2499,(R Z3977 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2747 u119 119) u125 125),Z4072⟩,⟨Z1076,(R u48 Z2025 48),Z3086,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,Z2097,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1370,(R Z2272 u112 112),Z3823⟩,⟨Z653,(R Z1549 u126 126),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4010⟩,⟨Z926,(R u39 Z1855 39),(R Z2805 u126 126),Z4121⟩⟩,⟨⟨(R Z191 u66 66),(R u72 Z1227 72),(R u34 Z2134 34),Z3493⟩,⟨Z524,Z1413,(R (R Z2326 u111 111) u125 125),Z3934⟩,⟨Z717,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2656,(R Z4032 u23 23)⟩,⟨(R u18 Z973 18),(R u34 Z1916 34),Z2921,Z4148⟩⟩,⟨⟨Z244,Z1274,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3561⟩,⟨(R Z588 u140 140),Z1440,(R (R Z2378 u112 112) u126 126),(R Z3962 u79 79)⟩,⟨Z778,(R u39 Z1752 39),Z2699,Z4055⟩,⟨Z1032,(R u39 Z1965 39),(R u62 Z2972 62),Z1032⟩⟩,⟨⟨(R u72 Z402 72),(R u82 Z1323 82),Z2233,Z3670⟩,⟨Z619,Z1502,Z2525,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z4076⟩,⟨(R u18 Z1087 18),(R (R Z2058 u103 103) u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1205 u8 8) u23 23),Z2106,Z3321⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2281,Z3866⟩,⟨(R Z665 u79 79),(R u127 (R u95 Z1588 95) 127),Z2630,(R Z4017 u23 23)⟩,⟨Z950,Z1877,Z2878,Z4127⟩⟩,⟨⟨(R u1 Z207 1),Z1242,(R u98 Z2154 98),Z3500⟩,⟨Z530,Z1423,(R u48 Z2330 48),Z3938⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2671,Z4039⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4154⟩⟩,⟨⟨Z293,Z1283,Z2211,Z3601⟩,⟨Z600,Z1455,(R u48 Z2448 48),(R Z3966 u79 79)⟩,⟨(R u48 Z784 48),(R u39 Z1765 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4060⟩,⟨Z1053,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2994,Z1053⟩⟩,⟨⟨Z406,(R u82 Z1332 82),(R u48 Z2241 48),Z3706⟩,⟨Z630,Z1508,Z2541,Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R u62 Z2762 62),Z4088⟩,⟨(R u82 Z1107 82),Z2070,Z3112,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
