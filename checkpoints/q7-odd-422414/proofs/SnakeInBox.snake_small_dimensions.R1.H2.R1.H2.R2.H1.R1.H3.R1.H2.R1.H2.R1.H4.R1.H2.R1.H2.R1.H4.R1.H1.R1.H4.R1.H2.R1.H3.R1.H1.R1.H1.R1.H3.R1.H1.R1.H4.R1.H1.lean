import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2456980 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 56630687948871) (lf 3383707) (lf 17314234378)) (node (lf 7969822190145161576584) (lf 14295916693) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15503646887) (lf 127558852591782) (lf 15503646887) (lf 15503646887)) (node (lf 11437260579666835849238) (lf 3514795) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 2885804043) (lf 1663051) (lf 133054732320846) (lf 2885804043)) (node (lf 1286173) (lf 5973401673) (lf 1286173) (lf 1286173)) (node (lf 15772115115) (lf 129758144512170) (lf 15772115115) (lf 15772115115)) (node (lf 12416639145) (lf 3424567) (lf 12416639145) (lf 12416639145))) (node (node (lf 1695887) (lf 14832771277) (lf 1695887) (lf 1695887)) (node (lf 86441664369572614550765582) (lf 120960977551514) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11409866894) (lf 1666395641519816754) (lf 11409866894) (lf 11409866894)) (node (lf 103366643826842) (lf 3359067) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10671562903) (lf 114912858284177) (lf 10671562903) (lf 10671562903)) (node (lf 10805813401) (lf 63229100089443) (lf 10805813401) (lf 10805813401)) (node (lf 102266796671155) (lf 206715971371064) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228341791) (lf 3482023) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1237135) (lf 127008023109831) (lf 3506559) (lf 1237135)) (node (lf 32437539397643) (lf 14832803989) (lf 32437539397643) (lf 32437539397643)) (node (lf 15637749927) (lf 7047274537) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135830) (lf 3178785) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 112710479126669) (lf 120410416455883) (lf 1917034) (lf 112710479126669)) (node (lf 121506572181645) (lf 119311441764505) (lf 121506572181645) (lf 121506572181645)) (node (lf 11879686315) (lf 7315742765) (lf 11879686315) (lf 11879686315)) (node (lf 833265998702641304) (lf 3522875) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 6493974569610265067656) (lf 44535523139599) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 87971601760398) (lf 121510733455517) (lf 87971601760398) (lf 87971601760398)) (node (lf 1450153) (lf 134156727894226) (lf 1450153) (lf 1450153)) (node (lf 4094124085) (lf 3318163) (lf 4094124085) (lf 4094124085))) (node (node (lf 118209782161559) (lf 12470512453668838203410) (lf 118209782161559) (lf 118209782161559)) (node (lf 1417385) (lf 133606435250403) (lf 1417385) (lf 1417385)) (node (lf 12685058227) (lf 208914994659388) (lf 12685058227) (lf 12685058227)) (node (lf 1548465) (lf 3473779) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1630359) (lf 5973352521) (lf 1277980) (lf 1630359)) (node (lf 32437673615371) (lf 12617996333166656798742) (lf 32437673615371) (lf 32437673615371)) (node (lf 8560118009301034123400) (lf 15638003880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 31339772813337) (lf 3309861) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 43431850270731) (lf 128656686547147) (lf 43431850270731) (lf 43431850270731)) (node (lf 8117414157133615939732) (lf 51133398278171) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 130307900154029) (lf 12685025453) (lf 12685025453)) (node (lf 11584834534455804051498) (lf 3244363) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 99516339658901) (lf 114363102478534) (lf 99516339658901) (lf 99516339658901)) (node (lf 18144022470673) (lf 121510666272924) (lf 18144022470673) (lf 18144022470673)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419)) (node (lf 4094009373) (lf 3408231) (lf 4094009373) (lf 4094009373))) (node (node (lf 1253401) (lf 133605361377491) (lf 1253401) (lf 1253401)) (node (lf 1368103) (lf 1892455) (lf 1368103) (lf 1368103)) (node (lf 12416622741) (lf 3162371) (lf 12416622741) (lf 12416622741)) (node (lf 1450145) (lf 3449251) (lf 1450145) (lf 1450145)))) (node (node (node (lf 11342651529) (lf 14564335817) (lf 113262180548666) (lf 11342651529)) (node (lf 120407194837147) (lf 118761685926038) (lf 120407194837147) (lf 120407194837147)) (node (lf 1342130966025822218) (lf 1630362445917470762) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 3825655833) (lf 3244331) (lf 3825655833) (lf 3825655833))) (node (node (lf 13892722831) (lf 14027432139) (lf 13892722831) (lf 13892722831)) (node (lf 18144022454295) (lf 12765570287405265141786) (lf 18144022454295) (lf 18144022454295)) (node (lf 11476983951) (lf 202317387923504) (lf 11476983951) (lf 11476983951)) (node (lf 103916399648939) (lf 3490127) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 30238650343447) (lf 1712209) (lf 30238650343447) (lf 30238650343447)) (node (lf 10805829789) (lf 6376054863) (lf 10805829789) (lf 10805829789)) (node (lf 102816619602099) (lf 16443408564) (lf 102816619602099) (lf 102816619602099)) (node (lf 12685058205) (lf 3457387) (lf 12685058205) (lf 12685058205))) (node (node (lf 119309428007049) (lf 5973385299) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503532199) (lf 1612345298024710182) (lf 15503532199) (lf 15503532199)) (node (lf 1499191) (lf 3293443) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 3391869) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1171593) (lf 118211393167559) (lf 3408255) (lf 1171593)) (node (lf 1269787) (lf 14832836821) (lf 1269787) (lf 1269787)) (node (lf 3825606697) (lf 127008761233574) (lf 3825606697) (lf 3825606697)) (node (lf 11437260579116744491030) (lf 3547567) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 5033385995) (lf 58829979639883) (lf 1753174) (lf 5033385995)) (node (lf 121506840682651) (lf 5973401625) (lf 121506840682651) (lf 121506840682651)) (node (lf 128655344107691) (lf 129758144315562) (lf 128655344107691) (lf 128655344107691)) (node (lf 12416639129) (lf 3522871) (lf 12416639129) (lf 12416639129))) (node (node (lf 13892837519) (lf 15906611405) (lf 13892837519) (lf 13892837519)) (node (lf 86441664369572064459407374) (lf 120410617757850) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1450033) (lf 1666395641519685682) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 3391835) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118208171548823) (lf 1728595) (lf 118208171548823) (lf 118208171548823)) (node (lf 10805813393) (lf 194620672491619) (lf 10805813393) (lf 10805813393)) (node (lf 133053122248883) (lf 206715166064696) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228309023) (lf 3506545) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 1368207) (lf 14430101703) (lf 3539327) (lf 1368207)) (node (lf 50029725442059) (lf 52232641470487) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416589993) (lf 860233) (lf 12416589993) (lf 12416589993)) (node (lf 101167352037526) (lf 3277089) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 112711552868493) (lf 129207314784459) (lf 1982578) (lf 112711552868493)) (node (lf 121508719730837) (lf 119311441666201) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992683) (lf 7315742765) (lf 12684992683) (lf 12684992683)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252833928) (lf 12322848423588720623630) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 87421510402190) (lf 121510733389981) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450129) (lf 134156727894194) (lf 1450129) (lf 1450129)) (node (lf 4094124077) (lf 3514795) (lf 4094124077) (lf 4094124077))) (node (node (lf 12282224791) (lf 120410953392339) (lf 12282224791) (lf 12282224791)) (node (lf 1482921) (lf 15705358563) (lf 1482921) (lf 1482921)) (node (lf 12148170901) (lf 208914457788476) (lf 12148170901) (lf 12148170901)) (node (lf 1548449) (lf 3252619) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1630375) (lf 14027399367) (lf 113260301500446) (lf 1630375)) (node (lf 50029859659787) (lf 12617996332616565440534) (lf 50029859659787) (lf 50029859659787)) (node (lf 1400875) (lf 1925227) (lf 1400875) (lf 1400875)) (node (lf 3825655861) (lf 3326245) (lf 3825655861) (lf 3825655861))) (node (node (lf 43432789811215) (lf 128657491853515) (lf 43432789811215) (lf 43432789811215)) (node (lf 8117414157133615939724) (lf 12765570287955625001034) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 15906472108) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455804051482) (lf 3359055) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 117108525703317) (lf 114363102478478) (lf 117108525703317) (lf 117108525703317)) (node (lf 18144022437905) (lf 6376087639) (lf 18144022437905) (lf 18144022437905)) (node (lf 32439284441139) (lf 958579) (lf 32439284441139) (lf 32439284441139)) (node (lf 12685107381) (lf 3424615) (lf 12685107381) (lf 12685107381))) (node (node (lf 101715094446217) (lf 119861130461395) (lf 101715094446217) (lf 101715094446217)) (node (lf 56628540153895) (lf 1612345848116297798) (lf 56628540153895) (lf 56628540153895)) (node (lf 16443187381) (lf 3187075) (lf 16443187381) (lf 16443187381)) (node (lf 103366442483872) (lf 3187075) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 13490135177) (lf 15638077641) (lf 1523770) (lf 13490135177)) (node (lf 120409073901723) (lf 118761685827734) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550774955) (lf 1630362445917274154) (lf 12550774955) (lf 12550774955)) (node (lf 3825639449) (lf 3309867) (lf 3825639449) (lf 3825639449))) (node (node (lf 10671497359) (lf 14832738507) (lf 10671497359) (lf 10671497359)) (node (lf 18144022454287) (lf 120410684874907) (lf 18144022454287) (lf 18144022454287)) (node (lf 11812552870) (lf 202317119488048) (lf 11812552870) (lf 11812552870)) (node (lf 103916399583387) (lf 3342675) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 47832447000599) (lf 5436465169) (lf 47832447000599) (lf 47832447000599)) (node (lf 10805829785) (lf 6376054815) (lf 10805829785) (lf 10805829785)) (node (lf 133602945179827) (lf 7047159865) (lf 133602945179827) (lf 133602945179827)) (node (lf 12684992669) (lf 3285391) (lf 12684992669) (lf 12684992669))) (node (node (lf 6789122479188201341064) (lf 14564368595) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499303) (lf 127008828350631) (lf 1499303) (lf 1499303)) (node (lf 31339772796951) (lf 3326211) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745101) (lf 3416479) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1368201) (lf 127008023060679) (lf 3441023) (lf 1368201)) (node (lf 32437673631771) (lf 16443449557) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879653543) (lf 1908841) (lf 11879653543) (lf 11879653543)) (node (lf 101717107957927) (lf 3383707) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5033517067) (lf 50033081278475) (lf 1785946) (lf 5033517067)) (node (lf 103914386186389) (lf 5973385241) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009387) (lf 129207784521898) (lf 4094009387) (lf 4094009387)) (node (lf 12416622745) (lf 3391803) (lf 12416622745) (lf 12416622745))) (node (node (lf 1187857) (lf 15906480269) (lf 1187857) (lf 1187857)) (node (lf 87971601793174) (lf 1810525) (lf 87971601793174) (lf 87971601793174)) (node (lf 3288670225) (lf 1666395090623021106) (lf 3288670225) (lf 3288670225)) (node (lf 102816283967642) (lf 3473755) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12282175639) (lf 63228026216531) (lf 12282175639) (lf 12282175639)) (node (lf 10805780625) (lf 194621209362531) (lf 10805780625) (lf 10805780625)) (node (lf 4094107701) (lf 208914994790492) (lf 4094107701) (lf 4094107701)) (node (lf 1548473) (lf 3391859) (lf 1548473) (lf 1548473)))) (node (node (node (lf 1630351) (lf 15503843527) (lf 1179664) (lf 1630351)) (node (lf 50031738724379) (lf 52232641372183) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637815465) (lf 860201) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 3178789) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 112161729937549) (lf 129207314800843) (lf 112161729937549) (lf 112161729937549)) (node (lf 6936696433977169445004) (lf 119311240331416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 893005) (lf 11611234445) (lf 11611234445)) (node (lf 33539064487979) (lf 3547567) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 5570256915) (lf 12322848423588720590862) (lf 5570256915) (lf 5570256915)) (node (lf 1318945) (lf 121510666338508) (lf 1318945) (lf 1318945)) (node (lf 11879686289) (lf 134156727763122) (lf 11879686289) (lf 11879686289)) (node (lf 4094124061) (lf 3309923) (lf 4094124061) (lf 4094124061))) (node (node (lf 14429708439) (lf 133605092925651) (lf 14429708439) (lf 14429708439)) (node (lf 1482925) (lf 16242229475) (lf 1482925) (lf 1482925)) (node (lf 16443154611) (lf 778303) (lf 16443154611) (lf 16443154611)) (node (lf 1515697) (lf 3375481) (lf 1515697) (lf 1515697)))) (node (node (node (lf 891803995751956616) (lf 14564270279) (lf 1294366) (lf 891803995751956616)) (node (lf 50031738740763) (lf 119311441748167) (lf 50031738740763) (lf 50031738740763)) (node (lf 58827831877675) (lf 59930564976683) (lf 58827831877675) (lf 58827831877675)) (node (lf 31339772715033) (lf 3211559) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 43432789794827) (lf 5436448843) (lf 43432789794827) (lf 43432789794827)) (node (lf 8117414157133615890572) (lf 12765570287955625000986) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 202317388120144) (lf 15906218125) (lf 15906218125)) (node (lf 11584834534455803985946) (lf 3440975) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 116560313417877) (lf 114363102445710) (lf 116560313417877) (lf 116560313417877)) (node (lf 18143888220177) (lf 6376087631) (lf 18143888220177) (lf 18143888220177)) (node (lf 32439284424723) (lf 958549) (lf 32439284424723) (lf 32439284424723)) (node (lf 12685107373) (lf 3359083) (lf 12685107373) (lf 12685107373))) (node (node (lf 119307280490633) (lf 133055269994707) (lf 119307280490633) (lf 119307280490633)) (node (lf 161635054714919) (lf 1612345848116297766) (lf 161635054714919) (lf 161635054714919)) (node (lf 12685058197) (lf 3195139) (lf 12685058197) (lf 12685058197)) (node (lf 178126521466952) (lf 3219847) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 92919001391241) (lf 15638143177) (lf 119860592590926) (lf 92919001391241)) (node (lf 119859250954395) (lf 118211594469526) (lf 119859250954395) (lf 119859250954395)) (node (lf 15772000427) (lf 129207851638955) (lf 15772000427) (lf 15772000427)) (node (lf 3825541145) (lf 3359031) (lf 3825541145) (lf 3825541145))) (node (node (lf 1302671) (lf 15906480331) (lf 1302671) (lf 1302671)) (node (lf 86441664369572614550798358) (lf 120960977617098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11812552846) (lf 1990771) (lf 11812552846) (lf 11812552846)) (node (lf 102816351084699) (lf 3424599) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 30238650327059) (lf 5436448785) (lf 30238650327059) (lf 30238650327059)) (node (lf 10805829777) (lf 6375989279) (lf 10805829777) (lf 10805829777)) (node (lf 133603213615283) (lf 206715971502168) (lf 133603213615283) (lf 133603213615283)) (node (lf 851282596235411612) (lf 3375473) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 7969714099905612644488) (lf 14832804051) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 127558852821190) (lf 15503646887) (lf 15503646887)) (node (lf 11437260579666835947558) (lf 3350935) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14228750536) (lf 3473789) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 1630345) (lf 14430052551) (lf 3473791) (lf 1630345)) (node (lf 50029859676187) (lf 16443482325) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524455) (lf 860263) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135846) (lf 3490079) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 95118293082253) (lf 12175328519691929477130) (lf 1884262) (lf 95118293082253)) (node (lf 103914386137229) (lf 5973286937) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094042157) (lf 893035) (lf 4094042157) (lf 4094042157)) (node (lf 12416524441) (lf 3440955) (lf 12416524441) (lf 12416524441))) (node (node (lf 44532435656719) (lf 1695823) (lf 44532435656719) (lf 44532435656719)) (node (lf 87971601793166) (lf 6241869853) (lf 87971601793166) (lf 87971601793166)) (node (lf 1450157) (lf 133605898215603) (lf 1450157) (lf 1450157)) (node (lf 1548349) (lf 3490139) (lf 1548349) (lf 1548349))) (node (node (lf 14429659287) (lf 63227757748243) (lf 14429659287) (lf 14429659287)) (node (lf 160532187676712) (lf 194621209395299) (lf 160532187676712) (lf 160532187676712)) (node (lf 12416622771) (lf 208914994790460) (lf 12416622771) (lf 12416622771)) (node (lf 12685025441) (lf 3424627) (lf 12685025441) (lf 12685025441)))) (node (node (node (lf 1368215) (lf 15503909063) (lf 1245208) (lf 1368215)) (node (lf 32437673615379) (lf 12617996333166656897046) (lf 32437673615379) (lf 32437673615379)) (node (lf 15637881001) (lf 15638249672) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 3260709) (lf 1515577) (lf 1515577))) (node (node (lf 1171471) (lf 119860593524939) (lf 1171471) (lf 1171471)) (node (lf 8117288054694580748428) (lf 1794139) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 892973) (lf 15906218155) (lf 15906218155)) (node (lf 32439015923739) (lf 3293509) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 5570453523) (lf 12322848423038629232654) (lf 5570453523) (lf 5570453523)) (node (lf 18144022470681) (lf 121510666338460) (lf 18144022470681) (lf 18144022470681)) (node (lf 11879653521) (lf 133605831098546) (lf 11879653521) (lf 11879653521)) (node (lf 4094074909) (lf 3342691) (lf 4094074909) (lf 4094074909))) (node (node (lf 14429905047) (lf 133605361361107) (lf 14429905047) (lf 14429905047)) (node (lf 12081004712) (lf 16242262243) (lf 12081004712) (lf 12081004712)) (node (lf 12685090997) (lf 25636356158) (lf 12685090997) (lf 12685090997)) (node (lf 1515681) (lf 3424633) (lf 1515681) (lf 1515681)))) (node (node (node (lf 10268844169) (lf 15638012103) (lf 1490998) (lf 10268844169)) (node (lf 102815008792731) (lf 118761685926086) (lf 102815008792731) (lf 102815008792731)) (node (lf 1342104577746755594) (lf 1630362445917470794) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 3825655849) (lf 3309863) (lf 3825655849) (lf 3825655849))) (node (node (lf 1187983) (lf 6241787981) (lf 1187983) (lf 1187983)) (node (lf 1302559) (lf 12765570287955624935450) (lf 1302559) (lf 1302559)) (node (lf 11879669927) (lf 202317388120112) (lf 11879669927) (lf 11879669927)) (node (lf 11584834533905444192282) (lf 3457359) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 1237015) (lf 113813011087502) (lf 1237015) (lf 1237015)) (node (lf 1297054836503805968) (lf 6376087583) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 63225878470707) (lf 958517) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107357) (lf 3391851) (lf 12685107357) (lf 12685107357))) (node (node (lf 119309428007061) (lf 133055538430163) (lf 119309428007061) (lf 119309428007061)) (node (lf 1384615) (lf 1612345848116068390) (lf 1384615) (lf 1384615)) (node (lf 16443220149) (lf 3227907) (lf 16443220149) (lf 16443220149)) (node (lf 1679561) (lf 3375485) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1812062219) (lf 14564270217) (lf 1687630) (lf 1812062219)) (node (lf 119859250970779) (lf 1777753) (lf 119859250970779) (lf 119859250970779)) (node (lf 129205167038635) (lf 129758144512202) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416639157) (lf 3408183) (lf 12416639157) (lf 12416639157))) (node (node (lf 13892837519) (lf 13758980237) (lf 13892837519) (lf 13892837519)) (node (lf 86441664369572614550798350) (lf 120960977617050) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11812520078) (lf 64329148424243) (lf 11812520078) (lf 11812520078)) (node (lf 103366643826858) (lf 3490135) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 47832447049751) (lf 114912858316945) (lf 47832447049751) (lf 47832447049751)) (node (lf 88521223381137) (lf 1859683) (lf 88521223381137) (lf 88521223381137)) (node (lf 133603213631667) (lf 206715971502136) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228341815) (lf 3408241) (lf 4228341815) (lf 4228341815))) (node (node (lf 7969822190145161576596) (lf 16443416787) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1892519) (lf 127558852821158) (lf 1892519) (lf 1892519)) (node (lf 11437260579666835947542) (lf 3449251) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1630279) (lf 3359103) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2456980 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a10cc21903f9 0xfc41f7442d860e 0x10be04a841a87df 0x7f2218c2e905f9) (w 0xc1c1ae44338556 0x1026204836e886b 0x10e61c384378702 0xffc1b7443b8182)) (q (w 0x10f61f68385870a 0xe4221fc40107d9 0x7d407383af0792 0xd8621e836083eb) (w 0xe721c8c43d0869 0x8b415e43af887e 0x10f621e835e887f 0xaf2220c1090621))) (q (q (w 0x2412a444384e2 0x111e11c8218888b 0x10041ee444984aa 0x7f21ffc3ff0897) (w 0x502130c25f04c2 0x3ec0c5444d8242 0xa6a032c065089f 0xb4c212445180ce)) (q (w 0x25405f42d38846 0x1126224825688a7 0x115621282d70829 0xd6222bc0ff0601) (w 0x7241b3445982e6 0x7bc064435786ae 0x111e13d844683df 0x3ba22dc0fd05fd)))) (q (q (q (w 0x18c064445d834a 0xede1f083b688bf 0xe821dcc3cb0771 0x10041e0437f86fe) (w 0xf061fd83a48743 0x1172202c40506dd 0xaa4219445d834e 0x118616c84228867)) (q (w 0xef21cec4010739 0xfec1fc43bd87e2 0xe061c0838688c7 0xe4a1c3c14701dd) (w 0x10521bec0e706fa 0x484191439385b6 0xe7e1e0839e88cb 0x1521e1c3fb0785))) (q (q (w 0x2ae0ba82890156 0x108a0bac30705ed 0xb8421442f78726 0x21c21243938856) (w 0x5640df40878822 0xb1c212446783a6 0x10041ea44698822 0x3b40d4440187da)) (q (w 0xfc41f341a981d2 0x8ce11c823287cf 0x8c21eac44b07a9 0x11ae15f82c30476) (w 0xc6a236c3ed06c5 0x10921eac33907aa 0xdc2237c41f05aa 0x39c000838d07e6))))) (q (q (q (q (w 0x11c61fd83e487e7 0xbe41f283fb07a1 0xa2e145828d068a 0xa361b983710001) (w 0xd0a17cc46307bd 0xe7c0c1437186a6 0x6041d7836286e7 0x4a60948122873f)) (q (w 0xebe1b68157036d 0x32a1c1c3830751 0xfc06443a980ae 0x66406d840e87a3) (w 0xf96116825687bf 0x1184169822d083d 0xece22583b288e7 0x112e20f82dd0829))) (q (q (w 0x50223ac455045a 0x4f223bc0f10226 0x118420f44798242 0xf661f083d888c3) (w 0x4ae09581310279 0xf5a082c1050279 0x50c09f413187f6 0xd8e182836287af)) (q (w 0x32a1f0c32706d5 0xfe01f847b801e 0xce223ec2710585 0xfc41e9447f864e) (w 0xfc6104825687a7 0x120600780130539 0x94a241c28303f9 0x85414c44858086)))) (q (q (q (w 0x122611d82be890f 0xa72223c4470535 0xf6418d448b8416 0x123e0218256891b) (w 0x5560a9815507e5 0xb421f9c1d50385 0xa62167c2cf03f6 0x10cc22842d184e2)) (q (w 0xa1e143834888a3 0xa72248c22d04a1 0x12241614487890e 0xd861a983608913) (w 0xdbc15983c30805 0x86c10983008927 0x125e1938316892b 0x126604a81e10179))) (q (q (w 0x126e0f080850179 0x50224ec2090539 0x10dc1e34105820a 0x127e04c80c6886f) (w 0xdba24cc4390931 0xfec20144a18806 0xd9a1fcc36f07f2 0x101c1b7440387ee)) (q (w 0xefe1e583be880f 0xdbc0db83830815 0xe8e1d683a2836f 0xeb61b7817f0816) (w 0x128e14b80110531 0x32406580d90139 0x94c0068250894b 0x82c004825684a3)))))) (q (q (q (q (q (w 0x7340d944a78916 0xd3c0b683588953 0x3c0c444ab8692 0xba42554189830e) (w 0xffe1ff836e895b 0xc0a179c30705e5 0x1282220c2fd0882 0x6d41d2c3a507f6)) (q (w 0x12be04a82b687f7 0xf1a115c22b0579 0x2406343c78796 0x12c604b83cb818a) (w 0x6ca117c22f063d 0x75c0e043a5874a 0x12d610482968967 0x2fa25bc0f105e9))) (q (q (w 0xf7c22544b98066 0xde61bc80008977 0x21bdc37b0001 0xddc000437586ea) (w 0xdde1c680e68003 0xdba073c38f01cd 0xfd41ba436f8816 0x61f5800086eb)) (q (w 0xde2073c3db01cd 0xeac1bd43798792 0xe3604684a886f7 0xce2108c21103e9) (w 0x9f4143433987fe 0xd2c13f834e850f 0xe3e1bd83ba84ff 0xce21d5c2630699)))) (q (q (q (w 0xe0405e4339864e 0xf1c1f143c98812 0xe3419f82b487b7 0x4bc199433f86d2) (w 0xe3618f8325025f 0xb8421a8401092d 0xcb40fa43e386a6 0xffc19a432d865e)) (q (w 0xe36116838c865f 0xcfe163808d067d 0x124a1f5c00d0539 0x18c14c43f58446) (w 0x20c13182b487ff 0x102e174831e8803 0x10d6181821705fd 0xba4205823b045d))) (q (q (w 0x102e107829a845f 0x7140e1816902c5 0x8c611882c082c7 0xb2616582c903f9) (w 0xc7c1928243025d 0xb2e036840a825f 0x862249c06d0535 0xaf210cc2830482)) (q (w 0x9040fe42bd84ea 0x12f601380488953 0xcfa0c4c15f0311 0x7ec15e433f839a) (w 0xbf215ec38d025e 0x111414d438d8412 0x8b415e44458416 0x12fe16482c0857b))))) (q (q (q (q (w 0x1102260c35306d1 0x3cc17a44c3843a 0x17c06043098612 0x131618283008183) (w 0x9da263c16902c1 0x130c17e44c984f6 0x87408683108987 0x8fe11f802c8997)) (q (w 0x712220c2e90881 0x3c09f44cd8242 0x13460a5813e899f 0x1122269c1130279) (w 0x122c105829b04f6 0xc2c186832c89ab 0x23c048837a89af 0x70c0b481c489b3))) (q (q (w 0xa1413d8348838b 0xde01b813e84f7 0x4a609f81290281 0x3ba26dc15d037d) (w 0xa6a26ec1db03b2 0x3e409d44df801a 0x4f4005813a81f3 0x82c020825689c3)) (q (w 0x128a271c44b05ee 0x1bc17b44e58506 0x112c25382f689cf 0x124410c8296894f) (w 0x3c14d443f887e 0x13a600484488923 0xc0c18280f1073d 0xfb41b1439f85fa)))) (q (q (q (w 0x5fc240839d0602 0xe7c177834d02a2 0xaa4142840f0332 0xa7c02b843f06da) (w 0x82425a84e7082e 0x112c17b849d08aa 0x127410484b509d2 0x109a1b1c44b05ee)) (q (w 0x10fc214836307c6 0x112c2538221053e 0x10ac17b829708aa 0xe7413d84e8873b) (w 0x10fc14b829d05d6 0xd8c22a844b05ee 0x9ee17b844b0416 0x70214bc283057d))) (q (q (w 0x11221b1c13f03d2 0x1154135844b0082 0xa5613d82f7052a 0xd141f483d9092d) (w 0x10a4110842b04c6 0x124424a84270726 0x9ac11481fd0406 0x9ec13882950896)) (q (w 0x138c23a82f708aa 0x55c1b1841a868b 0x9c4215834502a2 0x105c00484910576) (w 0x7f4101829b09ce 0xbdc13d826b0452 0x112c22a84e3052a 0xbdc2258295088a))))))) (q (q (q (q (q (q (w 0x122414b81fc8407 0x7f614e8299042a 0x4fa114c03d0405 0x324240826b83e2) (w 0x8a4101846100da 0xdfc25d817c84f7 0x4f408983af074e 0x3ec20b815703e2)) (q (w 0x9c4215826b01e2 0x106c03680c904f6 0x11841b680830136 0x9ee101822908de) (w 0xa560f884d3075d 0x8a413d806d0195 0xa6a13dc20308c2 0x1b416942978992))) (q (q (w 0x80c06480c70136 0x1b410140c78836 0x8a416984d505a6 0xfc09f42f784f6) (w 0x31c17b809b03e2 0x9ec11482030836 0xb0413e84a8807f 0x84e10980c78586)) (q (w 0x3c24784730251 0xb0e101806d0022 0xfc0d5827b0452 0xa54145837285ef) (w 0xa2e1b6815705c2 0xd3c1a4816d02c1 0x108c14582958856 0xaec21482eb0902)))) (q (q (q (w 0x109c20b848f045a 0x3c407f80fb0026 0x32c064808304d6 0x9ec114820305ee) (w 0x952145c03f0356 0xaee24782338466 0x123c17bc44704a9 0xa2c169820b0916)) (q (w 0x80e101822904f6 0x80a145c32b06cd 0x9ec01f81ab0586 0x1b4064403f8452) (w 0x80e138834e8357 0x9c41a4816d069d 0x5b40b0834e82db 0x3f40c5416d84e2))) (q (q (w 0x9ee14283588453 0x94a142c2090605 0xd0a109c2570426 0x55c0be42c388e2) (w 0xfc417b849c85a7 0x85c14d42f78412 0x341814217843a 0x85c187432b8016)) (q (w 0xc3e0088302842f 0x77c0a981c90361 0xc8411e832482a7 0x936100824c847b) (w 0xe6a192c0290095 0xe1a08bc11706f2 0xf406443438292 0x46c270434580c2))))) (q (q (q (q (w 0xecc125434981de 0xdb412d822308fe 0xd2c13f845886c7 0x5be0b781be86e7) (w 0xe4e08581070275 0x1f2139c27d04e5 0xf4065401b8036 0x46c09581c2873b)) (q (w 0x5be0b3816e8257 0xb920efc1df082d 0x6aa172c37d079e 0x1b41ce403b8076) (w 0x63607d818c873b 0x70a0d5c03d0355 0xd4c210439f8136 0xebe1a2840e874f))) (q (q (w 0x105c1d9c1e30829 0x113400780c887c7 0xd441d543e9807a 0xfa61f484288757) (w 0x96c23f83db056d 0x107c20684690446 0x4415d842506da 0x26c04184b10192)) (q (w 0xf41f483130796 0xf521b6c14b0286 0x7ca1eac22304b6 0x4fc0dd800f03de) (w 0xf41e5836d09c2 0x48427041ef87c6 0xf6e07f813e86db 0x3dc01b43e98656)))) (q (q (q (w 0xfc600484ce806f 0x40c0b282370421 0xd9c1b28335024e 0x48c1c94103866e) (w 0xc1c19b412781d2 0x84611182b682cb 0x10c211bc327065d 0x94a10ac21d042a)) (q (w 0x86c188421d845a 0x108c151840e8437 0x434084813e84a7 0xb1415f8468865f) (w 0xcd616b84ae857f 0x12e2037c06f0319 0xb5c229418d85ba 0x30616d80c085af))) (q (q (w 0x30216bc1e105ad 0xb541fa40c183c6 0xaee02182ba85b7 0x9fe13f83590695) (w 0x84a1acc00907d5 0x240c54213845a 0xbfc21a831086cb 0x78401e841486cf)) (q (w 0xfd60ef80fb027e 0x1086206825b083d 0x51c077819f089d 0xfd60ef83f50292) (w 0x1052218c15b030d 0x8f419941e183c2 0x1ac1fa423d8642 0x3ba035c1df03c2)))))) (q (q (q (q (q (w 0xdca0efc1d503a6 0x56407741e182be 0xfd6183835e82b3 0x138221fc0f70275) (w 0x111e090844583e2 0x11fa224c1f103dd 0xd9217cc3e105f2 0x4cc190400b8016)) (q (w 0x4041b34133847a 0xc861fc84c08203 0xd9615a83ab06d1 0x10241c283c707ee) (w 0xeae0a480f886d3 0xa841ae43f98242 0x5fa150c32d09ae 0xe4c077417f82ae))) (q (q (w 0x88c212435d82de 0x15c14c4393883e 0xb601680b48897 0x1032169c06b05a5) (w 0x9c40fe40d381a6 0x114e035840683fb 0xe9222ac05f0301 0x2406243a580d6)) (q (w 0x6fc0f484e088b3 0x91419941e98242 0x2b401482cc8667 0x61409d40ad8162) (w 0x96c19c4185837e 0x48409984e088c3 0x6260f0818888df 0xd9a0f0c03f0709)))) (q (q (q (w 0xdf217fc2ff065e 0xcba1bec1970326 0x3f41818367001a 0x71c0f9445b88b6) (w 0x11c623884a088e7 0xbfa23ac3d90631 0x4fa17fc0ff0656 0x7a2005c00b01f6)) (q (w 0xfe41c3415f82be 0x119c0af82ed06da 0x484237844503de 0x7a6048828c82bf) (w 0xe1e193847508a5 0x114e11082590909 0xc561b58315056d 0xd9623183c306c9))) (q (q (w 0x4fa233c02f09a5 0x10e40c64485805e 0x7a604781e88873 0x8a2244c05d0519) (w 0x1041ed422987e2 0x47c19883228917 0xc8e0a883a4823f 0x602198c1570749)) (q (w 0x632247c0f100ae 0x36c2088415010a 0x10420c6c0cd01c2 0x5340f940d181a2) (w 0xa7224ac1db01c6 0x130c14d449d85f6 0xe601c84d4894f 0x952104c209094d))))) (q (q (q (q (w 0x3c1b3421b8436 0x11b61c2846c84ab 0x3840f94307860e 0xd4c1c844a783ae) (w 0x4d609a83328953 0x6d20d9c06b0365 0x1ac0d841b580d6 0x93616c824c8363)) (q (w 0xfea0dbc06b036d 0x1ac0c642d980d6 0xcce035833e831b 0x117a16ec2dd0871) (w 0x78c22a433f81b6 0x5fe035817e83c7 0x8c2108c2d50421 0x11ac13a827d03f6))) (q (q (w 0xd6400682968463 0xa5e193842884eb 0xc34185825d03e9 0x96e12d824c83eb) (w 0x976129842d08d9 0xb5621584a9084d 0x34620680d10829 0x10f2067c0cf0821)) (q (w 0xc2e2158353085a 0xa9c152832d0205 0x9520cdc19d0336 0xe3414282090212) (w 0x73404281b28213 0x71c08981b0833b 0x48e091813a8367 0x62c0ff80f102e9)))) (q (q (q (w 0x1a603481a30536 0x1a6034819b081d 0x61a0bac1ff05e5 0x3ec0a3814902b2) (w 0x3ba0acc44f07e2 0x7940c2818b8236 0x5640cf81ed0342 0xb54032825282b3)) (q (w 0xd0a032c41b00d6 0x19400580fb0862 0xa7c034406582b2 0x10ac16a830b06a6) (w 0xe141fb83dd085a 0x109c035840507a6 0xd0a034c1590836 0x1a4037800b02b6))) (q (q (w 0x11c41a0400b80ca 0x106c215806b06a6 0x54416f834302b6 0x3f40c3845b0452) (w 0x4fa005c1590016 0x3ec032c3f109be 0x109c183825d053e 0x2c0d181ed031e)) (q (w 0x1a60ac841b00d6 0x44c08e83870851 0x3f4080813b05be 0x68420d80ef00d2) (w 0x564005819f03da 0x1a614f844a8017 0xb32037c1330279 0xa0403e40fb850e)))))))) (q (q (q (q (q (q (q (w 0x18603083d081fb 0x1f4040817100a9 0x34004829a80fb 0xfc04a82b48203) (w 0x103c06984148267 0x1ac191836881a7 0x7e41664159807e 0x90c07d415b83ee)) (q (w 0x56207dc22f05d2 0x2340ac4185812a 0x3641e54159839a 0x128c13182b50106) (w 0xfc03584a10786 0x128c1318133082a 0x12841e182cf058a 0x61e212803f00d6))) (q (q (w 0x10520cdc4370669 0xf0c1084185830a 0x18c06284a10106 0x1ac06c803f055a) (w 0x10520cfc429083e 0x1ac162819f0336 0x107c21482230506 0x56c1678425007e)) (q (w 0x1004062419b830e 0xfc19f806307d6 0x30c01980d680c7 0xddc1c584890932) (w 0x12ac16f830901ce 0x7240e5822504c6 0x61404a83350266 0xe041e98063082a)))) (q (q (q (w 0x128420484050786 0x109420f8427082e 0xfc005807100d6 0x3ec05082ad01c2) (w 0xa0c167815b0336 0x1142031c2c5030e 0xb6c21440e7840e 0x7040ae818a81f7)) (q (w 0x36425841338386 0x61e1078456830b 0x62e10780ff0605 0xd1c1ac419b85be) (w 0x43c0f980a30382 0xc041888149065e 0x75c10780ff0316 0x18c167815b0836))) (q (q (w 0x43e0d384a68147 0x6241f180fb083d 0xb1420d818505d6 0x12ac13182cf00c6) (w 0x109405182eb050e 0x18e031841a8147 0x3ee121823b08c9 0x3ec166827d09c9)) (q (w 0x2f2031c0630146 0xfc05f40a3807e 0x2fe01f80c2817b 0xaca061c03f056d) (w 0xfc14840fb807e 0x61601f829282b7 0xae20c4c03f051d 0xfc125418b807e))))) (q (q (q (q (w 0x68601f824e833f 0xd820d1c03f0875 0xfc24d41c1807e 0x79601f83ac8393) (w 0x10120fcc03f06dd 0xfc2504207807e 0x8a601f84088413 0x6da117c03f080d)) (q (w 0xfc1e441b7807e 0x92e01f83328487 0xe4211bc03f046d 0xfc190424f807e) (w 0x97601f83a484ab 0xe1a140c03f08c1 0xfc18a4283807e 0xa1e01f8338850b))) (q (q (w 0xb62147c03f06c9 0xfc1984291807e 0xa9601f83068527 0x2a153c03f08d9) (w 0xfc24c400b807e 0xab61e38228807f 0x9d2159c3bf02b5 0xb141f042758012)) (q (w 0xade04280bc856b 0x2fc15cc3810451 0xb362318208858b 0x2be05780750095) (w 0x95a082c1210209 0x71c15a42338466 0x566163815884af 0x822147c2c7051d)))) (q (q (q (w 0x123411742b58586 0x46c0a384e08587 0xc9c0f08402859f 0xb0e11182c285ab) (w 0x804159c2b30451 0x73c0e8837685b3 0x7461df8228839f 0x6da16dc3530681)) (q (w 0x9e413441b782ae 0x462179c15b030a 0x87c24143038736 0xb5a03fc07b00fe) (w 0xecc162421f8572 0x1ac20d42b9816e 0x56e02d815a858b 0xfc216bc01304d5))) (q (q (w 0xc1e0bc81ef03e2 0xb5e0bc82d703dd 0x26c16b84470465 0x5e40f783070196) (w 0x107c20a82c50086 0xf8a065c00b082e 0x32c05b81798016 0x6ee0dd84e08197)) (q (w 0x80c138849d05d5 0x53c0d381f28407 0x1ac15b423381ca 0x39e0fb80e6856f) (w 0x32a0fbc3d50195 0x1ac01f42d786c6 0x434020821a807f 0x43610684570916)))))) (q (q (q (q (q (w 0x836165820f0985 0x104210dc1cb0515 0xa2e20d842502b2 0x792067c0cf081d) (w 0x1054207819900b2 0x107404a8418860f 0xc1c20b43098826 0x47608e84e0860f)) (q (w 0x107c21482970585 0x10840cf42c3884a 0xc5604f80b08617 0xa9a166c2cd07c1) (w 0xab41084321853e 0x67e111819e855b 0xaa613682a90531 0x81410a84910869))) (q (q (w 0x7440c2420585d2 0x856138835883a3 0x127a191c1d309b5 0xc7a196c09908b2) (w 0x94209ac23f026a 0xc3a11dc2410476 0xa7c1524241801e 0xc7e03684a4861f)) (q (w 0xd0c037832305d9 0x106a037c12108f2 0x30a0afc06b02be 0xe8408b80fb009a) (w 0x7dc09283dd0062 0x88c17c847f05ae 0x1ac2148297081a 0xabc06c846902be)))) (q (q (q (w 0x32c12380dd0842 0x5e400582c503de 0x2c22482c48063 0x67c233831a8187) (w 0x37421083b707b2 0xc9c11180c3048e 0xb140f781790196 0xa340e740c38016)) (q (w 0x3ec1b5804d0116 0x30c1e283fd0422 0x10342088031028a 0x32c2148223064e) (w 0x36423480dd02be 0x5e400582c503de 0xf7c20b4031855e 0x10a4156841e8117))) (q (q (w 0x1ac0f480a28187 0x2be06f80ae8147 0x2600780090899 0xcdc0b2830d05c9) (w 0x37e0cc8180801f 0x32207dc2a302b5 0xeec1794117891e 0xb0412b81c2828b)) (q (w 0x125c18c82210226 0x73412a415b864e 0x67e1a982d482bf 0x70e19481150631) (w 0xad20e7c1cd04b9 0x55c12a82930562 0xd3c21541f786a6 0x88e019825a8423))))) (q (q (q (q (w 0x62a12ac0830965 0x10aa112c093044a 0x574215425784e2 0x96e1a5842a82bb) (w 0x10aa12ec34d0855 0xcf4177427185d2 0x9de19e8276851b 0x10aa136c26d0855)) (q (w 0x11f4215426f84de 0xab619e82ec8547 0x10aa158c4ad0855 0xcf415e42d78882) (w 0x5b60b6842a857b 0x10aa0b1c33d02c5 0x9fc21542e586e6 0xb46168842a84ff))) (q (q (w 0x9d20fec1fd0855 0x18c2154275867a 0xba6221842a80c7 0x10aa099c1330855) (w 0xcf41d3415982b2 0x8c619e823085db 0x1322147c28f0855 0x80c21542ef867a)) (q (w 0xa2e145842a8407 0x10aa102c2050855 0xaa421542f98646 0x85610a842a8553) (w 0x106c050824b0515 0x82423183c30782 0xc7a125c4250062 0x92c208428b807a)))) (q (q (q (w 0xc04265813e8497 0xf407f820f0596 0x4c18784928597 0x1ac1ef81f1027e) (w 0x105c1ce809b0836 0x32416584270016 0x822165c03d00da 0xe4c0c583c30062)) (q (w 0x26c04184250852 0xc601884248317 0x1202180c20b0575 0x4c04d849305de) (w 0x844131818a85df 0xbac27081bd05de 0xe7404d830101fe 0xf403680c903e2))) (q (q (w 0xf403680c904d6 0xf403680c9088e 0x73414281b48317 0x792046c08d058e) (w 0xb8423a41b582ae 0x27c05941bd845e 0x7ec144807e8167 0x736138846e80ff)) (q (w 0x1ea0fdc0310585 0xa3412040198032 0x7c406480090192 0xad2108c03d07b6) (w 0xc9c0de422f84ca 0x99613b8062837b 0x37a135c14703e5 0x80c21140df80b6))))))) (q (q (q (q (q (q (w 0xea402d8151013a 0x604169817d07e2 0x27603580f10272 0x138404e803d027d) (w 0xdfc06d840f01b2 0x1ac0058417040e 0x45c094409d8836 0x106c035820706fe)) (q (w 0xaea08bc00b082e 0x11a406183d10022 0x7bc04b809b084a 0x45a008c0830016) (w 0x461e58011007a 0x106c04682cb0849 0x114c18d41178316 0x5040a18113050e))) (q (q (w 0x16c0c080f1027e 0xfdc09881170846 0x8241e3837f0706 0x8a410381f903c2) (w 0x10440058417052e 0x4406d840f01b2 0x10a412380cb0086 0xa1c1cf80308087)) (q (w 0x45e0a181e7026e 0x11ec089809b03f5 0x10842148117027a 0x45e021801101ba) (w 0x7ec04d82310265 0x5040a481e70226 0x440c58117027e 0x50c14041178086)))) (q (q (q (w 0x45c20d809d00d6 0x4406e840d0852 0x4601e8043083e 0xd14008800b0115) (w 0x2c20b8199081e 0xd9c21340118022 0x10e146835307ea 0x52c01780d30345)) (q (w 0x96a045c13b0282 0x22c089831905be 0x60407882970086 0x8241f7837f0262) (w 0x59c2078059040e 0x105c1d981a502e6 0x2c2148011082a 0x5841724043831e))) (q (q (w 0x44c08d831905be 0x2760a3800b0276 0x44c18c82df04fd 0x3c40be815109c2) (w 0xa5c0a3818f013a 0x824098820706fe 0x441d9804301de 0x276214800b082e)) (q (w 0xb3c07882d30835 0xd4c1fa842706ce 0xfbc1bf809d051a 0xecc02180ef040e) (w 0x63c00584170022 0xae412a80ce8087 0x54424283b30346 0x103c02c83b3060e))))) (q (q (q (q (w 0x440058417082a 0x10c08381a70216 0xa0a021c043024e 0x7cc0d68143001e) (w 0xd440bb821b05aa 0xd5c1ee825b04fe 0xc82007c1e107ee 0x108c0aa829b061a)) (q (w 0xae402b805f02f6 0x4ec09e82fb005e 0x11fc0fa840c813b 0x2740a1814b066e) (w 0x4540d782d506aa 0xc640128113035a 0x3c16f82eb092e 0x82409883dd082a))) (q (q (w 0xecc0f083f706ae 0x10c20d8297082e 0x3e21480110016 0x11fc213810d0841) (w 0x960a1814b02ca 0x105c1d981e107ba 0x3e4175409d8016 0x6c413f80ef0226)) (q (w 0x7cc0e381d903b6 0x3c0ce8411013a 0xecc0fc8383082a 0x10c20d8297082e) (w 0x3e21480110016 0x3c263802503e5 0x10c0f083dd052e 0x105c00883b30852)))) (q (q (q (w 0x10fc0ef400f8016 0x5741a181f30372 0xc6416f8366804b 0x109c17c8113026e) (w 0x5240a3816501de 0x6ec0ad409d8286 0xb3413f846905be 0x7cc0e381d303ae)) (q (w 0xa5c0078025013a 0x4c40f083f707ba 0x441d980430412 0x3e214800b082e) (w 0x78c02f835b0565 0x4240ff80f10846 0xc1421082fd06ce 0x59419b847f084e))) (q (q (w 0x7cc0a181490296 0x3c146819f038e 0x81c0f0837f07ba 0xecc2148043052e) (w 0x4420a800b082e 0x2f40418132801f 0x107c2108249006e 0xc6c12c822104a2)) (q (w 0x8dc1c08131037a 0xa5c11482090226 0x7ac0f88445085a 0x2c20b83b3084e) (w 0x3c0668011082a 0xb7c1f440258852 0x44c10481310632 0xecc0f88445052e)))))) (q (q (q (q (q (w 0x3c008800b082e 0xc2a012c0250852 0xce20f840d0066 0x103c09480f101bd) (w 0x214017841101c2 0x81c12181a306fe 0x105c1d9842300be 0x106c06684150016)) (q (w 0x10e008800f004a 0x88416f8297062d 0x10a400582a302da 0xddc17081c2813b) (w 0x60c0ca819101ea 0xe5404e815702fe 0x38420780a306ea 0x24404784250822))) (q (q (w 0x90c01f81c90106 0x106c066800b082e 0x81c1bf82290702 0xfe21482090262) (w 0x27620d8157039d 0x2740b6808d0849 0xadc01782f705d6 0x103c0708411010a)) (q (w 0xfdc01f805700b2 0x7841c083c70706 0x2c20b822903f2 0xecc20d8429019a) (w 0x9420a800b082e 0x2360218011001e 0x103c072818d0819 0x8a401f838100b2)))) (q (q (q (w 0x107c20d800b082e 0xecc0128043011a 0x4420a800b082e 0xe3c134400f801e) (w 0xb640e88279009a 0x68c121801f0402 0xfe02084d4804b 0x10e01a80930179)) (q (w 0x41409581c501dd 0x81416b404d8242 0x62c0bc408d841e 0x8c2035c06b0836) (w 0xb1404d80cb048e 0x132035c06b02f2 0x5e404d806b007a 0x42018c031058a))) (q (q (w 0x1ba018c031039a 0xf8c0188011007a 0x9c417f40118016 0x4600882c48063) (w 0x6cc0f9404d8412 0x4405e406b8276 0x24e00880be80df 0x60a04dc0110301)) (q (w 0x440d1409d8022 0x2f600881c08147 0x78205fc01103c9 0x440fc40cb8022) (w 0x386008820681bb 0x90a072c0110451 0x4412740f98022 0x41e00882dc820b))))) (q (q (q (q (w 0xa9a084c0110549 0x44183410b8022 0x45e008821e822b 0x7da061c0110185) (w 0x440cf411b8022 0x4ae008815e824f 0x37a098c0110369 0x4404540df8022)) (q (w 0x9600880248117 0x8ba021c0110085 0x33c20a40118022 0x4ce1328272819f) (w 0xf4209bc2710529 0x6a424a413980da 0x52c0f941518016 0x5cc0b3825c82ab))) (q (q (w 0x57e13a808c82b7 0x25e04b80990515 0x33404b806d0189 0x35401d840c812f) (w 0x103c06680970822 0xde0a580368077 0x95c04bc09f0159 0x7cc0b8815b04da)) (q (w 0xdb40a880ef03b2 0x4c204cc00f0296 0x106c01b80990332 0x3c0a5805906da) (w 0x33406980cf082a 0xec207800b082e 0x8e40638274806f 0x10cc01480490096)))) (q (q (q (w 0xae2014c01d0556 0xe2411280950912 0x35c20d841f084a 0x98c20a80e5078e) (w 0xbc014827b04ba 0x12412f8239018e 0x29c05782ab0866 0x1ec05280810156)) (q (w 0x69c087816100ce 0x3ac0a78233003a 0xdc050804500e2 0xa6066800b082e) (w 0xee07780270165 0x9c05a80770201 0x11601484dc804f 0x7cc0d2802901dd))) (q (q (w 0x16601b80cd008a 0x39c25e82c9004d 0x7cc01b8059002e 0x25a013c0cd008a) (w 0x11618a829904fa 0x10cc03c82190649 0x12a022c315008a 0xec054813304c2)) (q (w 0x14c03b80730532 0x19c0f981a5008a 0x9c01480cd006e 0xd22013c02909ba) (w 0xdc01384a7034a 0xa62013c14b0052 0x30a014c07d01fa 0x92c0438469023e))))))))) (q (q (q (q (q (q (q (w 0x12c10a8239084a 0x10cc05e802b0092 0x5c01c8029053e 0x7cc0c780cd00ce) (w 0x3bc066814d006e 0x5e01b80270466 0xa605e806902fd 0x20200bc0170829)) (q (w 0xfe4213402b80ce 0x10a4015829f020a 0x71c0ee8353024e 0xdc0d380cd003a) (w 0xae013801701de 0x104420d80850525 0x2c20b802b03aa 0x105400b81c7004e))) (q (q (w 0x3c08e81dc8057 0xe600b80270296 0x19c154805500f5 0x33401b81a7003a) (w 0x9c01c81d501de 0x109200bc02b002e 0xa4c147825d04ae 0x104420d8085009a)) (q (w 0x71c0058417082a 0x52c0f9817702d2 0xdc00b81a5019a 0x74c0aa401d804e) (w 0x33400b81a5003a 0x1c14e4017806e 0x1ec03f82c90266 0x7603380e7007e)))) (q (q (q (w 0x91411f8465001d 0x69400e802d016a 0x334076803700a2 0x9e00b80d103b2) (w 0x4a417482ad0269 0x61c11f8027013e 0x2c405a80050006 0x39c00e807b0622)) (q (w 0x69402881d900ce 0xdc06680eb01da 0x138200ec01701a2 0xd0c0f9845d025a) (w 0x9e06880cd016a 0x19c22e801901dd 0x33401381db0033 0x7400b80d1006e))) (q (q (w 0xaac033801a804f 0x34401b80cd0592 0xd0a00dc027002e 0xfd4213402b803a) (w 0x32c14f83ed0816 0xb60318353017a 0x82c11d84330535 0x63c016403980ce)) (q (w 0x19c013801b0072 0x640ed802b03e6 0xdc06680d1003a 0x19c01b4019802e) (w 0x204003829a8037 0x1e00d8037019a 0x33407781db04d5 0x7600b80d1003a))))) (q (q (q (q (w 0xcac0af831d097d 0x44409d813f042e 0x29407b812301a2 0x3a40a481f3094e) (w 0x1c1558075003a 0x34401b8019019a 0x192003c01b002e 0x7b401b801900ee)) (q (w 0x6c14d8013000e 0xdc00c800700ee 0x33401e845e800f 0xc0a003c037000e) (w 0xec4113401786f2 0x55c04e40198002 0x760a3811c8037 0x9e07a8379072d))) (q (q (w 0xae2015c42f0849 0xe541ba80350122 0x5fc04e819701ea 0xb606e83a302ae) (w 0x108a00dc05f0035 0x4da01bc05f011a 0x136407c403984de 0xec02e837a8077)) (q (w 0x8d401180188077 0x84a00cc24d0342 0xdec0a240238082 0x24c0c28035009e) (w 0xbca01ac3bf0702 0x641dd83b5077a 0x2e405d808f09b2 0x6600384230402)))) (q (q (q (w 0x3e201ec12f0581 0xdc00740418056 0xde00584170082 0xc24016c08f0059) (w 0x3a020c0b701f2 0xa4c09281190626 0x45c01080010732 0x109404a81b700ba)) (q (w 0x106c01b82f10082 0xde00584168003 0x8ac00740018002 0xa6424382c90866) (w 0xdc40ce82630822 0x15c02f842302ae 0xb407c40418836 0x4541f383830082))) (q (q (w 0x106c0ab80e101ba 0x417880b70016 0xbb40cd83408003 0x3841f3841902ae) (w 0xb6000805f0846 0x7c0478197004d 0x28c07c80bf013a 0x55c070837f005a)) (q (w 0x617880010832 0x400fc031001d 0x6086800b082e 0x5241b382df05b5) (w 0x63c00d80f100d6 0x2fc1bf83e70706 0x3340ab80e101ba 0x108c005841700be)))))) (q (q (q (q (q (w 0x6000841b000e 0x2740c780f100d5 0xe0c070837f017e 0x63c239402781ba) (w 0x6000801e805b 0xdfc0db84770035 0x17c15c802f01c2 0xc600084268037)) (q (w 0xddc0c780f305a5 0x71c0e581f303d2 0x54c0d8814b01c6 0x88411681130066) (w 0x1044041803d047a 0x2c20b8157010a 0x3941dc801d055a 0x3741c180e106fe))) (q (q (w 0x19c18e808a803b 0x5b40fe82a300ae 0x107a020c00b016e 0x304012802f0426) (w 0x3c4020842300be 0x13641e782e705ea 0xe041e9801d085a 0x105c01580e501c2)) (q (w 0x3c18980010016 0x7601880950106 0x1740108125002d 0xa7200bc293036e) (w 0x5b412b82df02ea 0x15c211806f002e 0x3e402f838107a6 0x105c21380e501c2)))) (q (q (q (w 0x3c18980010016 0x5c20b4021803a 0x39407c838100de 0x7400783130016) (w 0x134417384b6802f 0x41c01d840d079e 0xbc07083d30086 0x105c072838100de)) (q (w 0xfc20f40258016 0x10b402f8423004a 0x15c20b8427084a 0x2c010801701f2) (w 0x7400783130002 0xf41108032802f 0x9c041814b057a 0x33415681570036))) (q (q (w 0xee420b842300be 0x6e005800701ca 0x20c00c8023083d 0x9a00cc2af0626) (w 0x88c01a840d0296 0x3941dc805f0402 0x4c1eb833a803b 0x107c10e83e504b2)) (q (w 0x6415c802f003a 0x108c02f80cd085a 0xf7421382af082e 0x6c00580070196) (w 0x4e00b8001001e 0x3c4148802d0135 0xdfc09e813f0226 0x11c19d401981c2))))) (q (q (q (q (w 0x50c0a5842d081a 0xf7420b80cd0032 0xae4017800b0196 0x17c00080130056) (w 0x5c20b80070846 0x109a000c41b0016 0x42408581ff098a 0x37c0cc80fb01e2)) (q (w 0x1842118253081e 0xefc1d184150272 0x105c00080e501ba 0x420a40078016) (w 0xa841ff84228027 0x65c0cc8103081e 0x98c13c829f0326 0xd4c1b8810506be))) (q (q (w 0x106c2138157085a 0xf741f683f707ce 0x5e00980cb01c2 0xde42088089039d) (w 0x8342118267065a 0xd0416f82e3079a 0x3841f3835306e2 0x420a841b02ae)) (q (w 0x6600b82f10626 0xb8c1e7837d0051 0xd040e582630846 0xd4c08d83710022) (w 0x3741d1815705e2 0x106c21280e107ce 0x3c00c80170626 0x80407d83ae8023)))) (q (q (q (w 0x107c21381ab0846 0x4c00380e5077e 0x90419580c8800f 0x4c008800704e2) (w 0x1e0058417001e 0x4ac1b88263057d 0x3841f381cf0106 0x36420d841102ae)) (q (w 0xb42008c0070026 0x94c0ac842500da 0x106c2138109053e 0xf7c06c841101b6) (w 0x622009c001082a 0x108c129826300b6 0x109401c816d0562 0x9c40728159077e))) (q (q (w 0x103c20d800b0026 0x105406c841101b6 0x3c00880070002 0xab42374001806e) (w 0x52421f40078002 0x48416782f901de 0x1e00780070002 0x2008c15d0001)) (q (w 0x484000401383a6 0x660df8000802f 0x200dc3f30001 0x5bc000401d889a) (w 0x8e1ae80008043 0x2012c4cd0001 0x58c0004027859e 0xae17c80008053))))))) (q (q (q (w 0x2016c46f0001 0x84400040098012 0xb6016800e8003 0x5c004802100f5) (w 0xc002801c8013 0x16146802c8007 0x3a00ec025001d 0x5e014800f802e)) (q (w 0x3ba00dc00f0035 0x74008801b0756 0x46003800f002e 0x15c037802f0029) (w 0x105407280f90702 0x3fc0018141001a 0x3c0088083000e 0x9c00980ee801b))) (q (q (w 0x3600680048023 0x5ac06980030011 0x440f980190296 0xeac01380ef0046) (w 0x3400780cd000e 0x9c0774003800a 0xc00383ab0056 0x7a001c00b001e)) (w 0x180070002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456980 : (runProg 5 (evenMask 217) (s2456980,get4 s2456980 0) p2456980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h67 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2456980 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1763,Z3881,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z616,(R u98 Z2152 98),Z616,Z616⟩,⟨(R u67 Z963 67),(R (R Z2645 u119 119) u123 123),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R Z1366 u59 59),Z3337,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u1 Z206 1),Z1852,Z4111,(R u1 Z206 1)⟩,⟨Z671,(R u60 Z2231 60),Z671,Z671⟩,⟨(R u87 Z1064 87),(R (R Z2748 u119 119) u125 125),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u96 Z1425 96),Z3575,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u87 (R u67 Z345 67) 87),(R u98 Z1942 98),(R u87 (R u67 Z345 67) 87),(R u87 (R u67 Z345 67) 87)⟩,⟨Z749,(R (R Z2326 u111 111) u125 125),Z749,Z749⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2934 u59 59) u61 61),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3733,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z543 67),Z2044,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z815 96),Z2499,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1569 63),Z3830,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1789,Z3885,(R u67 (R u65 Z125 65) 67)⟩,⟨Z626,(R u98 Z2161 98),Z626,Z626⟩,⟨(R u82 Z1000 82),(R u60 Z2656 60),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3469,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z288,Z1880,(R (R Z4136 u48 48) u112 112),Z288⟩,⟨Z715,Z2253,Z715,Z715⟩,⟨(R u82 Z1103 82),(R u56 Z2757 56),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1444 u124 124),Z3596,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z400,Z1962,Z400,Z400⟩,⟨(R (R Z775 u95 95) u111 111),Z2362,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z2959 u123 123) u125 125),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u62 Z1507 62),Z3756,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z548,(R Z2089 u33 33),Z548,Z548⟩,⟨(R u82 Z906 82),Z2525,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3839,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u34 Z1810 34),(R (R Z3952 u48 48) u112 112),(R u67 (R u65 Z129 65) 67)⟩,⟨Z632,(R Z2195 u59 59),Z632,Z632⟩,⟨Z1021,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1021,Z1021⟩,⟨Z1397,Z3495,Z1397,Z1397⟩⟩,⟨⟨Z304,(R (R Z1901 u69 69) u97 97),Z304,Z304⟩,⟨Z720,Z2283,Z720,Z720⟩,⟨(R u82 Z1113 82),Z2789,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1469 u61 61),Z3665,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z497,(R (R Z2005 u111 111) u119 119),Z497,Z497⟩,⟨Z779,(R (R Z2379 u112 112) u126 126),Z779,Z779⟩,⟨Z1235,Z2965,Z1235,Z1235⟩,⟨(R u62 Z1520 62),Z3786,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨Z565,Z2102,Z565,Z565⟩,⟨Z917,Z2594,Z917,Z917⟩,⟨(R u82 Z1328 82),Z3317,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3861,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u98 Z1836 98),Z4053,(R u67 Z175 67)⟩,⟨Z648,(R (R Z2219 u111 111) u123 123),Z648,Z648⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z2722 u55 55) u61 61),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u60 Z1404 60),Z3521,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R u67 Z333 67),(R u98 Z1932 98),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z725,(R Z2302 u61 61),Z725,Z725⟩,⟨(R u87 Z1167 87),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1478,Z3686,Z1478,Z1478⟩⟩,⟨⟨Z518,Z2011,Z518,Z518⟩,⟨(R u96 Z806 96),(R u63 Z2399 63),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨Z1262,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1262,Z1262⟩,⟨(R u96 Z1538 96),Z3806,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z611,(R u34 Z2119 34),Z611,Z611⟩,⟨(R u87 Z950 87),(R (R Z2620 u55 55) u59 59),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1341,Z3325,Z1341,Z1341⟩,⟨(R u98 Z1736 98),Z3874,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1777,Z3882,(R u67 (R u65 Z115 65) 67)⟩,⟨Z618,(R u98 Z2154 98),Z618,Z618⟩,⟨(R u18 Z981 18),(R (R Z2646 u119 119) u123 123),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1367 u59 59),Z3339,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z212 1),Z1866,(R (R Z4115 u48 48) u112 112),(R u1 Z212 1)⟩,⟨Z701,(R u60 Z2233 60),Z701,Z701⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2750 u119 119) u125 125),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u96 Z1426 96),Z3579,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u87 Z346 87),(R u98 Z1948 98),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z750,(R (R Z2328 u111 111) u125 125),Z750,Z750⟩,⟨Z1182,(R (R Z2935 u59 59) u61 61),Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),Z3735,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z545,Z2064,Z545,Z545⟩,⟨(R u96 Z817 96),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1572 63),Z3831,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u67 Z1790 67),Z3886,(R u67 (R u65 Z126 65) 67)⟩,⟨Z627,Z2183,Z627,Z627⟩,⟨(R u82 Z1007 82),(R u60 (R u56 Z2664 56) 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3472,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z289,Z1886,(R (R Z4138 u48 48) u112 112),Z289⟩,⟨Z716,Z2258,Z716,Z716⟩,⟨(R u82 Z1107 82),(R u62 Z2762 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1447,Z3613,Z1447,Z1447⟩⟩,⟨⟨Z405,(R Z1982 u55 55),Z405,Z405⟩,⟨(R (R Z776 u95 95) u111 111),Z2364,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z2960 u123 123) u125 125),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u62 Z1509 62),Z3763,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R u67 Z555 67),Z2091,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u82 Z907 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1322 82),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3854,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z1826 98),Z3969,(R u67 (R u65 Z130 65) 67)⟩,⟨Z633,(R Z2196 u59 59),Z633,Z633⟩,⟨Z1023,Z2700,Z1023,Z1023⟩,⟨(R u60 Z1398 60),Z3496,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨Z309,(R (R Z1903 u69 69) u97 97),Z309,Z309⟩,⟨Z721,(R Z2297 u61 61),Z721,Z721⟩,⟨(R u82 Z1115 82),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1470 u61 61),Z3680,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z498,(R (R Z2008 u111 111) u119 119),Z498,Z498⟩,⟨Z782,(R u63 Z2394 63),Z782,Z782⟩,⟨Z1236,(R u62 (R u60 Z2966 60) 62),Z1236,Z1236⟩,⟨(R u96 Z1527 96),Z3787,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z605,(R (R Z2112 u73 73) u97 97),Z605,Z605⟩,⟨Z926,(R (R Z2615 u55 55) u59 59),Z926,Z926⟩,⟨(R u82 Z1329 82),Z3318,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3866,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u98 Z1837 98),(R (R Z4056 u48 48) u112 112),(R u67 Z176 67)⟩,⟨Z660,(R (R Z2221 u111 111) u123 123),Z660,Z660⟩,⟨(R u87 Z1051 87),(R (R Z2724 u55 55) u61 61),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u60 Z1410 60),Z3524,(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩,⟨⟨(R u87 Z334 87),(R u98 Z1936 98),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z726,Z2320,Z726,Z726⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1481,Z3706,Z1481,Z1481⟩⟩,⟨⟨Z522,(R u56 Z2021 56),Z522,Z522⟩,⟨(R u96 Z809 96),(R u63 Z2401 63),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1265,(R u60 Z3091 60),Z1265,Z1265⟩,⟨(R u96 Z1540 96),Z3823,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z612,(R u98 Z2145 98),Z612,Z612⟩,⟨(R u87 (R u67 Z960 67) 87),Z2636,(R u87 (R u67 Z960 67) 87),(R u87 (R u67 Z960 67) 87)⟩,⟨Z1344,Z3327,Z1344,Z1344⟩,⟨(R u98 Z1739 98),Z3875,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1780,Z3883,(R u67 (R u65 Z117 65) 67)⟩,⟨Z621,(R u98 Z2157 98),Z621,Z621⟩,⟨(R u82 Z997 82),Z2647,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1369,Z3341,Z1369,Z1369⟩⟩,⟨⟨(R u1 Z213 1),Z1867,(R (R Z4124 u48 48) u112 112),(R u1 Z213 1)⟩,⟨Z703,(R u60 Z2239 60),Z703,Z703⟩,⟨(R u18 Z1081 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u96 Z1432 96),Z3591,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z353,(R u98 Z1950 98),Z353,Z353⟩,⟨(R (R Z773 u95 95) u111 111),Z2329,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u56 Z1201 56),(R (R Z2938 u59 59) u61 61),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3738,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z546 67),Z2076,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z820 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u18 Z1299 18),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3835,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u67 Z1791 67),(R (R Z3909 u48 48) u112 112),(R u67 (R u65 Z127 65) 67)⟩,⟨Z628,Z2188,Z628,Z628⟩,⟨(R u82 Z1009 82),(R u60 (R u56 Z2665 56) 60),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3488,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1892,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z718,(R (R Z2275 u112 112) u124 124),Z718,Z718⟩,⟨(R u82 Z1108 82),(R u62 (R u56 Z2767 56) 62),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1452,Z3620,Z1452,Z1452⟩⟩,⟨⟨(R u1 Z424 1),(R Z1983 u55 55),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z777,(R (R Z2376 u112 112) u126 126),Z777,Z777⟩,⟨(R u96 Z1222 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 Z1510 62),Z3773,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R u67 Z556 67),Z2093,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u82 Z910 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3246 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3858,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 Z1827 98),(R (R Z3972 u48 48) u112 112),(R u67 Z139 67)⟩,⟨Z634,Z2198,Z634,Z634⟩,⟨Z1032,Z2710,Z1032,Z1032⟩,⟨Z1402,Z3500,Z1402,Z1402⟩⟩,⟨⟨Z315,(R u34 Z1906 34),Z315,Z315⟩,⟨Z723,(R Z2299 u61 61),Z723,Z723⟩,⟨(R u82 Z1121 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1471 u61 61),Z3683,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2009 u111 111) u119 119),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z788,(R u63 Z2396 63),Z788,Z788⟩,⟨Z1247,(R u62 (R u60 Z2977 60) 62),Z1247,Z1247⟩,⟨(R u96 Z1528 96),Z3801,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z606,(R (R Z2114 u73 73) u97 97),Z606,Z606⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R (R Z2616 u55 55) u59 59),(R (R (R Z940 u3 3) u17 17) u23 23),(R (R (R Z940 u3 3) u17 17) u23 23)⟩,⟨(R u82 Z1331 82),Z3319,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3868,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨Z184,(R u98 Z1839 98),Z4104,Z184⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2222 u111 111) u123 123),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u87 Z1053 87),Z2745,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u60 Z1414 60),Z3572,(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨(R u87 (R u67 Z343 67) 87),(R u98 Z1937 98),(R u87 (R u67 Z343 67) 87),(R u87 (R u67 Z343 67) 87)⟩,⟨Z747,(R (R Z2323 u111 111) u125 125),Z747,Z747⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2912,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1490,Z3719,Z1490,Z1490⟩⟩,⟨⟨Z524,(R u56 Z2027 56),Z524,Z524⟩,⟨(R u96 Z811 96),(R u63 Z2402 63),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1268,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1268,Z1268⟩,⟨(R Z1551 u126 126),Z3826,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z613,(R u98 Z2148 98),Z613,Z613⟩,⟨(R u87 Z961 87),(R (R Z2641 u119 119) u123 123),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1363 u59 59),Z3328,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3877,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u67 Z1781 67),Z3884,(R u67 (R u65 Z118 65) 67)⟩,⟨Z622,(R u98 Z2160 98),Z622,Z622⟩,⟨(R u82 Z998 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3465,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z287,(R Z1877 u33 33),(R (R Z4135 u48 48) u112 112),Z287⟩,⟨Z714,(R u60 Z2243 60),Z714,Z714⟩,⟨(R u18 Z1087 18),(R u62 (R u56 Z2755 56) 62),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1437 96),Z3593,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z362,Z1958,Z362,Z362⟩,⟨(R (R Z774 u95 95) u111 111),(R u62 Z2339 62),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z2958,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z1500,Z3739,Z1500,Z1500⟩⟩,⟨⟨(R u67 Z547 67),Z2080,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1316 82),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u96 Z1646 96),Z3837,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u67 Z1792 67),(R (R Z3931 u48 48) u112 112),(R u67 (R u65 Z128 65) 67)⟩,⟨Z630,(R Z2193 u59 59),Z630,Z630⟩,⟨(R u82 Z1011 82),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,Z3493,Z1394,Z1394⟩⟩,⟨⟨Z300,(R (R Z1900 u69 69) u97 97),Z300,Z300⟩,⟨Z719,Z2276,Z719,Z719⟩,⟨(R u82 Z1109 82),(R u62 (R u56 Z2768 56) 62),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1464,Z3639,Z1464,Z1464⟩⟩,⟨⟨(R u1 Z426 1),(R Z1984 u55 55),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z778,(R (R Z2378 u112 112) u126 126),Z778,Z778⟩,⟨(R u96 Z1225 96),(R (R Z2964 u123 123) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 Z1519 62),Z3774,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨(R u67 Z558 67),Z2096,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1325 82),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3860,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u98 Z1828 98),(R (R Z4041 u48 48) u112 112),(R u67 Z172 67)⟩,⟨Z647,(R (R Z2217 u111 111) u123 123),Z647,Z647⟩,⟨(R (R Z1044 u17 17) u23 23),(R (R Z2721 u55 55) u61 61),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R u60 Z1403 60),Z3505,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R u87 (R u67 Z332 67) 87),(R u34 Z1916 34),(R u87 (R u67 Z332 67) 87),(R u87 (R u67 Z332 67) 87)⟩,⟨Z724,(R Z2300 u61 61),Z724,Z724⟩,⟨(R u87 Z1156 87),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z1473 u61 61),Z3684,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z512,(R (R Z2010 u111 111) u119 119),Z512,Z512⟩,⟨(R (R Z803 u32 32) u48 48),(R u63 Z2398 63),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨Z1248,(R u62 (R u60 Z2978 60) 62),Z1248,Z1248⟩,⟨(R u96 Z1529 96),Z3803,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z607,(R (R Z2115 u73 73) u97 97),Z607,Z607⟩,⟨(R u87 (R u67 Z949 67) 87),(R (R Z2619 u55 55) u59 59),(R u87 (R u67 Z949 67) 87),(R u87 (R u67 Z949 67) 87)⟩,⟨(R u82 Z1332 82),Z3321,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1735 98),Z3873,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1840 98),(R (R Z4105 u48 48) u112 112),(R u1 Z205 1)⟩,⟨(R (R Z670 u69 69) u73 73),Z2223,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1058,(R (R Z2747 u119 119) u125 125),Z1058,Z1058⟩,⟨(R u96 Z1421 96),Z3574,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u67 Z344 67),(R u98 Z1938 98),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z748,(R (R Z2325 u111 111) u125 125),Z748,Z748⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2922,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3722,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z531,Z2041,Z531,Z531⟩,⟨Z814,Z2488,Z814,Z814⟩,⟨Z1274,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1274,Z1274⟩,⟨(R u63 Z1566 63),Z3827,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z614,(R u98 Z2151 98),Z614,Z614⟩,⟨(R u87 (R u67 Z962 67) 87),(R (R Z2642 u119 119) u123 123),(R u87 (R u67 Z962 67) 87),(R u87 (R u67 Z962 67) 87)⟩,⟨(R Z1364 u59 59),Z3333,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1746,Z3880,Z1746,Z1746⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456980 ok2456980)
