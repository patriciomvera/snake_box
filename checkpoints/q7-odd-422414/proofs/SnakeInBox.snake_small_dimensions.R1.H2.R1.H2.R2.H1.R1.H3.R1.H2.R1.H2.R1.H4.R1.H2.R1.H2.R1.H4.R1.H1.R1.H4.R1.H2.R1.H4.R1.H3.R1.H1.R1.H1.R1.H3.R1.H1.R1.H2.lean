import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 1417385) (lf 5436416071) (lf 68727060930667)) (node (node (lf 25840603766799) (lf 119857371365406) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 62127843434513) (lf 68727329415221)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 12685058227) (lf 118761685827734) (lf 3293443)) (node (lf 50031738707979) (lf 106115557187757) (lf 6376087631) (lf 3227973))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 1753174) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688749) (lf 50033618231379) (lf 1135043461982863540)) (node (lf 10256524826167014998022) (lf 11511056563710483300376) (lf 16711885013) (lf 3375385)) (node (lf 6862900449933387776138) (lf 9298023808194401632412) (lf 133606435250403) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861259) (lf 1053955576194228362) (lf 1974385)) (node (node (lf 82209907429036952849072136) (lf 136351925076026) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607917) (lf 981902380739747986) (lf 136904768684216)) (node (lf 31338296188951) (lf 11584834534455804051498) (lf 121510733373595) (lf 3178789)) (node (lf 846763051944411276) (lf 96718788228421268019740704) (lf 66527500754985) (lf 3359079))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 1695823) (lf 1666395641519816754)) (node (node (lf 3422740499) (lf 138552290541646) (lf 3422740499) (lf 3422740499)) (lf 1378164161628233746) (lf 14832803989) (lf 1056863)) (node (lf 972878684850667656) (lf 35738222026797) (lf 14832853205) (lf 3309875)) (node (lf 10671571086) (lf 56630687899719) (lf 59930564976683) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 7047094345) (lf 68726792478765)) (node (node (lf 43432789794827) (lf 133051511095326) (lf 43432789794827) (lf 43432789794827)) (lf 11142049619144025096206) (lf 14027448521) (lf 13724918087124272185396)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 66526426882121) (lf 3482023)) (node (lf 120407194837147) (lf 139100906021045) (lf 6375989279) (lf 3375433))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 50033081278475) (lf 1135039063399170220)) (node (node (lf 113810124955783) (lf 1966192) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446959) (lf 63228026216531) (lf 2039929)) (node (lf 87421443301511) (lf 136901614280857) (lf 14564270233) (lf 3375389)) (node (lf 1286173) (lf 4362592303) (lf 1892455) (lf 3391835))) (node (node (node (lf 2885804043) (lf 105563317338136) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 6241787981) (lf 13577380161132188991536)) (node (node (lf 114910844559503) (lf 126456722931776) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 5973385299) (lf 14020102025498824900668)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 120960977617050) (lf 3309861)) (node (lf 990895282651824268) (lf 12953551032) (lf 13282196222757367775272) (lf 3260777))) (node (node (node (lf 15944059559947) (lf 119857237147676) (lf 15944059559947) (lf 15944059559947)) (lf 11879686315) (lf 12322848423588720590862) (lf 134706483716275)) (node (node (lf 5570453523) (lf 131955757547606) (lf 5570453523) (lf 5570453523)) (lf 133053390684339) (lf 12617996333166656897094) (lf 8658067577)) (node (lf 17044376608779) (lf 68723570860085) (lf 139103053766869) (lf 3391803)) (node (lf 18144022470673) (lf 56630687883271) (lf 1630361895557480490) (lf 3506545)))) (node (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 15638012103) (lf 13429788191944845393964)) (node (node (lf 43433863536647) (lf 105564793733166) (lf 43433863536647) (lf 43433863536647)) (lf 11879702699) (lf 16174948557) (lf 136905641320629)) (node (lf 954862087519248530) (lf 1515577) (lf 14564384981) (lf 3375377)) (node (lf 120409073885339) (lf 106115557138589) (lf 1802448) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 12416524425) (lf 120410416455883) (lf 1974447)) (node (node (lf 7600842271574581174406) (lf 105565599039546) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62126769446953) (lf 133605092925651) (lf 13872528070710125068344)) (node (lf 118208171532423) (lf 864792845361676440) (lf 1794139) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 4228243487) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 5033517067) (lf 126454038577176) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 14832738507) (lf 16175145169)) (node (node (lf 936828446616682632) (lf 138551351017536) (lf 936828446616682632) (lf 936828446616682632)) (lf 8855234388183685070992) (lf 14564368595) (lf 139104664527037)) (node (lf 119307280507017) (lf 846779546229620890) (lf 68725718605909) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 178126521466952) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 133051376877596) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 114912858267791) (lf 134156727894194)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 119311441748167) (lf 8658034753)) (node (lf 32437539397643) (lf 35738221977629) (lf 14832803997) (lf 3375425)) (node (lf 35736342749201) (lf 118210990497927) (lf 130307900334251) (lf 3309941)))) (node (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 14027399305) (lf 139104127639725)) (node (node (lf 113809185431691) (lf 138550143057966) (lf 113809185431691) (lf 113809185431691)) (lf 11745452175) (lf 14027399313) (lf 139104933028021)) (node (lf 47830836387863) (lf 35737953443865) (lf 16711885015) (lf 3178773)) (node (lf 120407194820747) (lf 139101174472861) (lf 63229100089443) (lf 3457359))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 120410416439435) (lf 1892559)) (node (node (lf 26939175854093) (lf 126456320278586) (lf 26939175854093) (lf 26939175854093)) (lf 97318524493969) (lf 120410953375891) (lf 136904835801273)) (node (lf 963857191877664902) (lf 1531963) (lf 12765570287955624935450) (lf 3522847)) (node (lf 121508719730843) (lf 35737953509409) (lf 1044962122311188646) (lf 3162467))) (node (node (node (lf 13624254603) (lf 138548666662936) (lf 13624254603) (lf 13624254603)) (lf 1053944578930204810) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 936845489248239752) (lf 128656685744206) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878454323) (lf 14832836821) (lf 139104597409980)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 68725718605853) (lf 3506479)) (node (lf 87421577519247) (lf 14228750536) (lf 136904835670185) (lf 3244397))) (node (node (node (lf 25839664226315) (lf 102265185058846) (lf 25839664226315) (lf 25839664226315)) (lf 15906349229) (lf 1712209) (lf 2007157)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 118761685926086) (lf 3195139)) (node (lf 32437673615371) (lf 68723839311901) (lf 139103053717661) (lf 3506497)) (node (lf 35736342700049) (lf 963883583378350214) (lf 15772246187) (lf 3408249))))) (node (node (node (node (node (lf 141838208024582) (lf 3187075) (lf 141838208024582) (lf 141838208024582)) (lf 1482921) (lf 5973286983) (lf 62129722712141)) (node (node (lf 43432789811215) (lf 126454441230366) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 62127843385361) (lf 68727597867093)) (node (node (lf 10182981059645553156114) (lf 136355146301546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 118211594469526) (lf 3326211)) (node (lf 87421711769747) (lf 106115557187741) (lf 6376087583) (lf 3260741))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 96217938911371) (lf 1785946) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622121) (lf 63227757764691) (lf 1117027414004367540)) (node (lf 10256777027746147745798) (lf 11511308769138242388008) (lf 14564368537) (lf 3408153)) (node (lf 8043492070650799079562) (lf 9298010295745849426076) (lf 15705358563) (lf 3424599))) (node (node (node (lf 900812294115631238) (lf 86871619387416) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994520702001000833034) (lf 1053962173263995018) (lf 62129722695761)) (node (node (lf 82209907429036952849055752) (lf 138550948364346) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 31337759301641) (lf 11584834534455804051482) (lf 120410684874907) (lf 3195173)) (node (lf 990878240020267148) (lf 96718788228420168508112928) (lf 66528037642313) (lf 3424615))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 44535523139599) (lf 1666395641519685682)) (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 9003002018649834406036) (lf 1056831)) (node (lf 972878684850651272) (lf 35738222026781) (lf 14832853197) (lf 3178809)) (node (lf 10671538318) (lf 56630687948871) (lf 1630362445917470794) (lf 3408241)))) (node (node (node (node (lf 9799024774) (lf 3416479) (lf 9799024774) (lf 9799024774)) (lf 56628003282983) (lf 99135754527527676485877768) (lf 68727060930637)) (node (node (lf 43433863536651) (lf 136350046027806) (lf 43433863536651) (lf 43433863536651)) (lf 11142112670088899674126) (lf 114912858284177) (lf 13724936103172250435636)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 66526426882073) (lf 3514795)) (node (lf 102814874558611) (lf 103916399599773) (lf 14832836817) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 58829979607051) (lf 1974507)) (node (node (lf 113811198828687) (lf 1982578) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688721) (lf 50033618214931) (lf 66528306077753)) (node (lf 118208171548823) (lf 106115288604825) (lf 16711884953) (lf 3391773)) (node (lf 51131384602653) (lf 4362592287) (lf 57731273482311) (lf 3440987))) (node (node (node (lf 5033287691) (lf 113259898847256) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 7315529805) (lf 13577380161132188794928)) (node (node (lf 114910844559501) (lf 128655746220096) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 6241820755) (lf 14020102025498824769596)) (node (lf 101715094462613) (lf 103916399648923) (lf 120960977551514) (lf 3326245)) (node (lf 1302559) (lf 12953551024) (lf 13282196226605859799080) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 12684992683) (lf 12322848423038629232654) (lf 134706483585203)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 133052988022930) (lf 12617996333166656897046) (lf 8658067569)) (node (lf 32437673631771) (lf 33539064438813) (lf 139103053766861) (lf 3506491)) (node (lf 35736342749213) (lf 118211393167559) (lf 15906726115) (lf 3539313)))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 95668787273862) (lf 13490512009) (lf 13429788193594314162220)) (node (node (lf 43433863667727) (lf 131953073193006) (lf 43433863667727) (lf 43433863667727)) (lf 97318524477583) (lf 14027432081) (lf 139104664576213)) (node (lf 1237015) (lf 35737953542169) (lf 136903762043093) (lf 3457297)) (node (lf 102815008776339) (lf 139101174472885) (lf 1769680) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 129207314784459) (lf 1925351)) (node (node (lf 7600842271574514024582) (lf 113262180548666) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446929) (lf 133605361361107) (lf 13872528070709319761976)) (node (lf 711652314142883974) (lf 1116998273120764056) (lf 50033349713947) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 15638257891) (lf 3244381))) (node (node (node (lf 9597722763) (lf 128653061865496) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 15906480331) (lf 16175145137)) (node (node (lf 7674638247921714299016) (lf 117661569302606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 14832804051) (lf 139104664395965)) (node (lf 119309428007063) (lf 103366643826858) (lf 51133398294557) (lf 3359023)) (node (lf 86441664369572614550798350) (lf 1679561) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 918828891648401546) (lf 136349911810076) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 13893197967) (lf 134156727763122)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 119311441748119) (lf 8657969217)) (node (lf 50031738724379) (lf 68723839311925) (lf 16980353229) (lf 3408193)) (node (lf 18143888220177) (lf 127008023109831) (lf 130307900137643) (lf 3342709)))) (node (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 15638143177) (lf 139104396091597)) (node (node (lf 87420906365063) (lf 1523770) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 16174948497) (lf 136905641074869)) (node (lf 47830433718279) (lf 66524816023593) (lf 14564384921) (lf 3293461)) (node (lf 120409073901723) (lf 139100905971869) (lf 194620672491619) (lf 3490127))) (node (node (node (lf 110512261111943) (lf 133050571571216) (lf 110512261111943) (lf 110512261111943)) (lf 58827026571307) (lf 129207314768011) (lf 1892527)) (node (node (lf 44532435656719) (lf 128655343566906) (lf 44532435656719) (lf 44532435656719)) (lf 106114751783057) (lf 133605092909203) (lf 136905574121688)) (node (lf 963857191810515078) (lf 33539064487979) (lf 12765570287405265141786) (lf 3178785)) (node (lf 121506572181645) (lf 96718788228421268288241712) (lf 1908841) (lf 3260771))) (node (node (node (lf 10403045515) (lf 86871887822876) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 14027432077) (lf 1990771)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 16443449557) (lf 139104597278908)) (node (lf 972861642219094152) (lf 102816283967642) (lf 68725718556701) (lf 3522863)) (node (lf 87421510402190) (lf 1630279) (lf 1080992019110232232) (lf 3309933))) (node (node (node (lf 43431850270731) (lf 105563719991326) (lf 43431850270731) (lf 43431850270731)) (lf 15906218125) (lf 62127843434573) (lf 68727597867123)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 972895731106496662) (lf 3227907)) (node (lf 50029859659787) (lf 68723570810909) (lf 139103053652125) (lf 3522881)) (node (lf 10625612834976808796176) (lf 1035941177416278150) (lf 129207851638955) (lf 3424633))))) (node (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 7047028807) (lf 62129722712109)) (node (node (lf 43433863553039) (lf 128653464518686) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 14027448525) (lf 68727597867061)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 1777753) (lf 3350935)) (node (lf 87421711769739) (lf 139101174472891) (lf 6376054863) (lf 3293509))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 50033081294923) (lf 1080994218401956012)) (node (node (lf 113810124955787) (lf 1884262) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 47834460741651) (lf 1135041812513849524)) (node (lf 87421443301523) (lf 106115288703129) (lf 136903762026649) (lf 3473689)) (node (lf 8043618171440365453450) (lf 9298023808193998979228) (lf 16242229475) (lf 3490135))) (node (node (node (lf 900812294652502150) (lf 1245208) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 1679437) (lf 62129722695729)) (node (node (lf 114908697059469) (lf 113262583201856) (lf 114908697059469) (lf 114908697059469)) (lf 106114751733905) (lf 1089990970819895442) (lf 2072701)) (node (lf 84628054144109948558278664) (lf 11584834534455803985946) (lf 120960977617098) (lf 3227941)) (node (lf 990895282651873428) (lf 106115557171377) (lf 66528037642281) (lf 3457383))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 3422773267) (lf 126458199326806) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 1761367) (lf 778303)) (node (lf 1269787) (lf 68723839311931) (lf 16980353243) (lf 3211577)) (node (lf 87421510402190) (lf 47834057990151) (lf 1630362445917470762) (lf 3457393)))) (node (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 14027399367) (lf 68727060930605)) (node (node (lf 25840603750407) (lf 138549069316126) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899641358) (lf 16174948559) (lf 139104933028083)) (node (node (lf 954848893111279762) (lf 138555109113976) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443220149) (lf 66526426865689) (lf 3547567)) (node (lf 102814874558603) (lf 139100906021037) (lf 14765719760) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 105562780467216) (lf 13745036271623) (lf 13745036271623)) (lf 11879653513) (lf 12175256455500821782538) (lf 1974503)) (node (node (lf 7600842263877932630150) (lf 2031736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446957) (lf 63227757748243) (lf 13872528070710125199448)) (node (lf 118207768879239) (lf 136902151184553) (lf 136903761928345) (lf 3522845)) (node (lf 85835946946058649289785356) (lf 4228341807) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 2885902347) (lf 117657945423896) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 7315628109) (lf 13577380161131920359472)) (node (node (lf 114910844559497) (lf 131954281152576) (lf 114910844559497) (lf 114910844559497)) (lf 7084346957107568115856) (lf 7852433491) (lf 14020102025498287898684)) (node (lf 119307280507029) (lf 103916399583387) (lf 120410617757850) (lf 3162407)) (node (lf 18144022454287) (lf 12953518256) (lf 136905372803303) (lf 3342697))) (node (node (node (lf 42333143965709) (lf 128653330300956) (lf 42333143965709) (lf 42333143965709)) (lf 11611234445) (lf 14027448523) (lf 133605898215603)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 133053390676114) (lf 12617996333166656798742) (lf 8658067521)) (node (lf 50029859676187) (lf 68723570860077) (lf 139103053766813) (lf 3522875)) (node (lf 18144022437905) (lf 113812943986823) (lf 15906726091) (lf 3391859)))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 126455515512999) (lf 14564335817) (lf 139104396091627)) (node (node (lf 87420906365067) (lf 133052584837166) (lf 87420906365067) (lf 87420906365067)) (lf 11879702671) (lf 132505178579089) (lf 139104664576181)) (node (lf 17044108140563) (lf 66524816023605) (lf 119311441764505) (lf 3490065)) (node (lf 120407194820755) (lf 106115557073053) (lf 14765719760) (lf 3408207))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 120410282221707) (lf 1925327)) (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 120410819158163) (lf 136905641238745)) (node (lf 963857191877664914) (lf 1116994424494424216) (lf 12765570287955625001034) (lf 3473695)) (node (lf 103914386186389) (lf 35738222010417) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (lf 837765199746654346) (lf 13758980237) (lf 132507057660081)) (node (node (lf 936845489248256140) (lf 119860592590926) (lf 936845489248256140) (lf 936845489248256140)) (lf 8855301943827497287824) (lf 16443416787) (lf 139104127525053)) (node (lf 119309428007061) (lf 103366643826842) (lf 68725718605901) (lf 3408175)) (node (lf 86441664369572614550765582) (lf 1745097) (lf 136905372803241) (lf 3506539))) (node (node (node (lf 918828892453707914) (lf 138548935098396) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 13893165199) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 119311441649815) (lf 3162371)) (node (lf 32437673615379) (lf 35738221912093) (lf 14832738461) (lf 3440961)) (node (lf 35736342732825) (lf 118211393151111) (lf 15772442827) (lf 3252619)))) (node (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 14564270217) (lf 139104396091565)) (node (node (lf 96216999387271) (lf 1572928) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 8855378520966094717072) (lf 139104664330421)) (node (lf 47830836371475) (lf 66524816023577) (lf 136903762043081) (lf 3211543)) (node (lf 120409073868947) (lf 9298023808194401697964) (lf 194621209362531) (lf 3539279))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 1053962173398221003) (lf 1695919)) (node (node (lf 82208726765350394861289480) (lf 131953878499386) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 133605361344659) (lf 136905574121656)) (node (lf 1253401) (lf 33539064487963) (lf 121510733439179) (lf 3244321)) (node (lf 121508719730837) (lf 96718788228421268288241696) (lf 66528037642343) (lf 3309923))) (node (node (node (lf 11476787339) (lf 95667980976156) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 15906611405) (lf 64329148424243)) (node (node (lf 1812111379) (lf 133054732320846) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 14564368533) (lf 139104060407996)) (node (lf 972878684850667668) (lf 1548349) (lf 68725718491165) (lf 3162419)) (node (lf 87421510402190) (lf 47834058006599) (lf 1117020816129196200) (lf 3342701))) (node (node (node (lf 25839664226311) (lf 113260301500446) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 62127843434569) (lf 66528306159669)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 118761685926038) (lf 3260675)) (node (lf 50031738740763) (lf 68723570745373) (lf 9298154428528259072156) (lf 3547567)) (node (lf 10625612834976808763408) (lf 1035945575462789254) (lf 1062978719843958954) (lf 3449251))))) (node (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 12081004712) (lf 5973352521) (lf 68726792478797)) (node (node (lf 25840603750411) (lf 131951999451166) (lf 25840603750411) (lf 25840603750411)) (lf 11142112670088899674150) (lf 114912858316945) (lf 68727329169461)) (node (node (lf 99516339626131) (lf 133057014022256) (lf 99516339626131) (lf 99516339626131)) (lf 12416622741) (lf 48934106603545) (lf 3449251)) (node (lf 102815008792731) (lf 103916399665309) (lf 6376054815) (lf 3342661))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 58829979639883) (lf 1135037413930401964)) (node (node (lf 96217938911367) (lf 1917034) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622097) (lf 63227623530515) (lf 1135043461982617780)) (node (lf 118207768879251) (lf 136902151184565) (lf 16711885001) (lf 3522841)) (node (lf 8043618172539877081226) (lf 4362592315) (lf 16242262243) (lf 3359067))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 7315497035) (lf 13577380161132188991568)) (node (node (lf 114908697059465) (lf 119859653066816) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607913) (lf 1744981) (lf 14020102025498824900700)) (node (lf 84628054252200188107210772) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3260709)) (node (lf 990895282651873420) (lf 106115490054320) (lf 13282160193960348811304) (lf 3178857))) (node (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 12322848423588720623630) (lf 134706483716307)) (node (node (lf 5570256915) (lf 128657222615126) (lf 5570256915) (lf 5570256915)) (lf 102266662445202) (lf 47834326425623) (lf 210015311609918)) (node (lf 17044376608787) (lf 33539064504349) (lf 14832853149) (lf 3359035)) (node (lf 18144022470681) (lf 56630151012359) (lf 1630362445917274154) (lf 3482023)))) (node (node (node (node (lf 1006706695) (lf 3473789) (lf 1006706695) (lf 1006706695)) (lf 1324114368224616454) (lf 14564270279) (lf 13429734148749316948012)) (node (node (lf 43432789794823) (lf 1425454) (lf 43432789794823) (lf 43432789794823)) (lf 11142112669538808283150) (lf 14027448465) (lf 136905641320661)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 66526426767385) (lf 3383707)) (node (lf 120407060603019) (lf 139100906021021) (lf 1802456) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 113259361976336) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 12175328519691929477130) (lf 1974479)) (node (node (lf 7600842271574581174410) (lf 2064508) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695672337) (lf 120410953392339) (lf 13872528070710125199416)) (node (lf 118208171532435) (lf 136902151184537) (lf 9150562459341049888920) (lf 3359007)) (node (lf 85837127537679366701088780) (lf 4228341791) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 14027432139) (lf 16175177905)) (node (node (lf 792713258540826760) (lf 136352327729216) (lf 792713258540826760) (lf 792713258540826760)) (lf 8855301943827497320616) (lf 7852499029) (lf 139104664527069)) (node (lf 101715094462601) (lf 102816351084699) (lf 1810525) (lf 3211559)) (node (lf 17044242358287) (lf 106115490054320) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 14027448519) (lf 134156727894226)) (node (node (lf 12013707411) (lf 133055537627226) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 12617996332616565440534) (lf 8658034801)) (node (lf 50029725442067) (lf 68723570860061) (lf 16980353237) (lf 3350935)) (node (lf 35736342749209) (lf 127008023060679) (lf 15906726059) (lf 3424627)))) (node (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (lf 126455112851590) (lf 15638077641) (lf 139104127639757)) (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 11745452199) (lf 16174948553) (lf 139104933028053)) (node (lf 47830433718291) (lf 66524279119897) (lf 14564384969) (lf 3522833)) (node (lf 102815008776331) (lf 139101174472877) (lf 1859683) (lf 3440975))) (node (node (node (lf 92919001325703) (lf 128652524994576) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 129207314800843) (lf 1925295)) (node (node (lf 9346855575561) (lf 119859250413626) (lf 9346855575561) (lf 9346855575561)) (lf 106114751783081) (lf 133605361377491) (lf 136905641107641)) (node (lf 963853893275631750) (lf 1116998273120665752) (lf 12765570287955625000986) (lf 3490079)) (node (lf 121506572230805) (lf 35738221944865) (lf 15504007367) (lf 3514795))) (node (node (node (lf 11476770955) (lf 133051108442136) (lf 11476770955) (lf 11476770955)) (lf 1053937981860438154) (lf 14832771277) (lf 132506789224625)) (node (node (lf 936845489248256136) (lf 126457662455886) (lf 936845489248256136) (lf 936845489248256136)) (lf 1466419) (lf 14295916693) (lf 139104597410012)) (node (lf 119309428007049) (lf 103366643761306) (lf 51133398229021) (lf 3457327)) (node (lf 86441664369572064459407374) (lf 1745101) (lf 132506789159081) (lf 3178861))) (node (node (node (lf 1171471) (lf 1294366) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 936862535504150670) (lf 133605831098546)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 118211661586583) (lf 3187075)) (node (lf 50029859659795) (lf 68723839311917) (lf 16980353181) (lf 3473729)) (node (lf 35736342732817) (lf 127008023044231) (lf 15772442795) (lf 3375481)))) (node (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 15638012041) (lf 132507057627309)) (node (node (lf 96217938927759) (lf 1687630) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622125) (lf 1728595) (lf 1135043461982863572)) (node (lf 47830836371463) (lf 66524279021593) (lf 119311441666201) (lf 3277079)) (node (lf 120409073868939) (lf 9298023808194401697948) (lf 194621209395299) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (lf 58827026554891) (lf 981897982156300426) (lf 1080992568866095278)) (node (node (lf 82209907429036952849072140) (lf 133053390143546) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751766673) (lf 1089990970954121427) (lf 136905573990584)) (node (lf 31337759301653) (lf 33539064422427) (lf 121510733439131) (lf 3326241)) (node (lf 121508719730829) (lf 96718788228421268288176160) (lf 66527500755017) (lf 3342691))) (node (node (node (lf 13624270987) (lf 1277980) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 1812127763) (lf 136353267253326) (lf 1812127763) (lf 1812127763)) (lf 1378133375302656018) (lf 16443482325) (lf 1139544861982818492)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 12839352759550854397980) (lf 3277107)) (node (lf 10671571094) (lf 56630151028807) (lf 1925227) (lf 3285391))) (node (node (node (lf 43431850270727) (lf 117658348077086) (lf 43431850270727) (lf 43431850270727)) (lf 26941189349415) (lf 44535523123217) (lf 68727329415253)) (node (node (lf 15944596496403) (lf 131957099724906) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 972895731106496662) (lf 3285391)) (node (lf 50031738707987) (lf 106115557187765) (lf 6376087639) (lf 3178821)) (node (lf 160532187676712) (lf 1646665) (lf 1941613) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2242487c4b709f1 0x20b2448c2ab0566 0x209e44888270552 0xa2a448c41507b1) (w 0x20543e049118102 0x1cbe40a872e9227 0x1dea48ac8150ee1 0x1c2c3bc477b8e1a)) (q (w 0x1fea3bcc7370782 0x24663ba89178ffa 0xf6248dc2b30781 0x20543a9491d8a3e) (w 0x24861d4888e923f 0x2a491c5bd0d59 0x249e07a89258042 0x24a638788130dcd))) (q (q (w 0x1d9a495c8151025 0x1c243e24767902a 0x1fda496c5b10f8b 0x248c373892b9256) (w 0x1d4e48a8752925f 0x1512492c05d1249 0x113c4484931886e 0x24d640a87e09267)) (q (w 0x122c1ec49379026 0x1c3439c4487890e 0x1d143fa87d89273 0x1c52308c1ff0c22) (w 0x247c3f047158f6e 0x24f615483c09277 0x207a49fc81d0dcd 0x1ce639c86e70e1a)))) (q (q (q (w 0x25063ab87e70e69 0x14024a1c36310dd 0xe9c44d4945825a 0x25260be81d2928f) (w 0x2a4a5c23d0515 0x200c3ae494d85ca 0x7fc17087410ebb 0x25461b283ba929f)) (q (w 0x1b224a9c3090d4d 0x2556374868506d2 0x255e20684150a01 0x74a3e0c9350f81) (w 0xbfc17349599282 0x9ac13786d892b7 0x257e3b3877092bb 0x1d1e37f874703fd))) (q (q (w 0x163c2c884d11265 0x1e024b0c54b0a92 0x157c1e887b30fea 0x1bfc3c183d08abf) (w 0x23441c188c28dff 0x1ece19282068f07 0x58a4b1c32b056a 0x14a42c949658a56)) (q (w 0xe641c788b092cf 0x93c00547838f06 0x25ae246859292d3 0x77a4b6c12b03c5) (w 0x4ac450496f8256 0x2ac0f0497183be 0x25d6051800a92e7 0x25de44780ab113d))))) (q (q (q (q (w 0x56a4bac975111d 0xefa28fc12b0a3e 0x1f9c3cc4979874e 0x25f624b859292f7) (w 0x1d643cdc7b70f35 0x25fe1c982068eb3 0x2606404880b0ee5 0x62c4c1c18d0015)) (q (w 0x261e40a87a6930b 0x1da23b5c70b0ed5 0x262e39889899016 0x201a3b5c76b0f5d) (w 0x614005498d930e 0xe8a4c8c183131f 0x264e1e483cd04e2 0x1d2c1e887050f0d))) (q (q (w 0x265e24483d8932b 0x164c4ccc5730ade 0x158c4cb499b8b1e 0x163c4998590933b) (w 0x206640c86e6933f 0xf642b984850b21 0x26864cd85290a46 0x268e2b9856f07b1)) (q (w 0x1b744d2c2750795 0xcac3d949a7872e 0x15ac218854a9353 0x145628a891c9357) (w 0x24762c0858511c5 0x1d5a4d6c56512c1 0x1ddc14687578e12 0x26c6052800a935f)))) (q (q (q (w 0x234a4d9c48507b1 0x21fa4dac87d0b0e 0x26d64da85890b0a 0x22844dbc57f1145) (w 0x14a429189b29373 0x2a4ddc58f0b22 0x26fe0ca89bd8332 0x15124e0c9190d61)) (q (w 0x270e2b285911266 0x1ccc4e2c7fd0f45 0x1e7a4e4c4ed138f 0x116436b479f902a) (w 0x1d6a4e5c3d90d46 0x27143cb475b8e1a 0x11a44e7c4ed139b 0x274e15a83ca93a3))) (q (q (w 0x15ac1ec49d5872e 0x2766405880893af 0x81a385c70b0e6d 0xe0439bc37f056e) (w 0x226c39b888e93b7 0x1cde1e683c904e2 0x27760cb80a503c1 0x277e44f89a1115d)) (q (w 0x81a4f0c3811351 0x278444d49e3856a 0x227c4ee800a93c3 0x279e3bf83d093cb) (w 0x1c160ff87050e95 0x7823a5c4390a95 0x4940ef49e98146 0x1afa4f6c19313d7)))))) (q (q (q (q (q (w 0xadc4f149ef8d1a 0xf1c134835293c7 0x1d0c0ff49f18702 0x27ce1c283548e87) (w 0x27d61aa806106a5 0x27de0cb81930015 0x7924fcc19b03c9 0x19c24fdc1970146)) (q (w 0x6540ef49fd8d1a 0x28060ca800a93ff 0x268a501c8150f25 0x202c3d44a05892e) (w 0x14dc3d0c7a1140f 0x1bb437488ce9413 0xf64248858c9417 0x1b0434b85d31346))) (q (q (w 0xcbc4b24a0d8d7e 0x283e37488ac92cb 0x2846470848d1215 0x28164578a051151) (w 0x233a509c68d0d75 0x1cd250ac6ef0de6 0x28662348a1792f6 0xf2a50dc4510b21)) (q (w 0x287e1cb8a1d8582 0xc2c27081bd0221 0x27264e481d49443 0x21f2511c0eb1441) (w 0x151243fc87f13a2 0xd8c43a4a258872 0x24544094a2786ca 0xde4409c6e7077e)))) (q (q (q (w 0x21741bc8898922b 0xeac3bc81d490bb 0x13b423488d28ef3 0x1c1c38487a30f32) (w 0x21fc0ea87330e6a 0x13840db81108e67 0x1664442479981da 0x20763db881c8f47)) (q (w 0x1f9243fc73903a9 0x11643144a298e12 0xcd411583ca9457 0x1f3e40a87ce945b) (w 0x20561b7823d0689 0xcce19b82030665 0xcde10082050669 0xbaa517c2a70781))) (q (q (w 0x28c61a9835701f2 0x11023f7c7fd0fdd 0x28ce2a4854d08a2 0x2a166c22b0599) (w 0x26041de4a358152 0x28e625783d8946f 0xe8a4d8c0a91361 0x1fdc3594a3b860a)) (q (w 0x1b2c383880c947b 0x4bc00547078ff6 0xbfc18283548ff7 0x29064ec87f8947f) (w 0x27da521c6af0d8e 0x29160f181e10262 0x95a523c269040d 0x29261aa835b04d6))))) (q (q (q (q (w 0x1d04525c8030de9 0x8fc526c1ff0006 0x202c3f64a4f8476 0x294611e828e8fdb) (w 0xefa529c4dd0221 0xa3a9c28b0ea6 0x4da37ac6f70dea 0x96237bc0050012)) (q (w 0x19ec3314a5584d6 0x2966405875494af 0x257c1a247698ed2 0x1b943708365077a) (w 0x230411e889692bf 0x296e0cd8548912f 0x1db252ec0f30015 0x1d9c403470d8e1a))) (q (q (w 0x1db605481e28ecf 0x1e4a52fc5bd0d65 0x24d63268793926a 0x1c263f287090eed) (w 0x1f9633c835d0db5 0x782530c0a70015 0x275a531c06100ba 0x3dc0ef49d78ad2)) (q (w 0x299e26d86a294cb 0x1522534c53f06ad 0x1f9c3e94a6b833a 0x1b5c18686a294db) (w 0x8f42f34a6f8dba 0x29ce40587d094e3 0xbaa53ac30105cd 0x19543124a778606)))) (q (q (q (w 0x4a4092800a8cab 0x24ee49d828a94f3 0x1b723e8ca590fa1 0x19e43584a5989be) (w 0x1e36401878c94f7 0x267253ec67b11c1 0x163c2c9899d8ac2 0x2a06246858c94ff)) (q (w 0x362541c4370a99 0x1b8448d4a85883a 0xe1436d491b8dca 0x224c1538838950f) (w 0x297a449c27d0552 0x18043664a898dc2 0x2a3628883d89517 0x1402547c0fb0015))) (q (q (w 0x1b7a548c51707d6 0x12dc2a64a938612 0x2a5e300864a952b 0xf623e1c7fd0f85) (w 0x13641ec47fd8ac6 0x2a6e26d83d89533 0x144454ec51707b1 0x2a861fa8502953f)) (q (w 0xf62551c40d07b1 0xc041754aa58a4e 0xd6c554c357154f 0x17f431985a49557) (w 0x2abe26983d8955b 0x1aec36083090d49 0x2ace2b087fc9563 0xb4e16a820105a5))))))) (q (q (q (q (q (q (w 0xb5646485991195 0x1b0255ac6790d75 0xcc255bc3110b76 0x8cc2ed4ab985fe) (w 0x1b0255dc6bb0d7e 0x29b42f34abd845e 0x2b0613c8624957f 0x2b1636b8ac38db6)) (q (w 0x26fc0ec802908ed 0x15142b1854d132e 0x26ce24489b2958f 0x2b1e56385610a89) (w 0x77c05480a51401 0x11da500cac703c6 0x2692563c48f0142 0x2aba4d2ca2b04f2))) (q (q (w 0x163c515c489090a 0x13dc2798477155f 0x11be23784f889ef 0x26cc23b4ac98b26) (w 0x13dc56484f50a22 0x13de05281e100c6 0xf2a565c5811145 0xb44566c3cd060a)) (q (w 0x227a567c203040a 0x201c3664acb9596 0x13dc565470f8e1e 0x292c3bf44f78ff6) (w 0xb43bfc3d10006 0x52408080ff0062 0xf223fdc1f3028e 0x292e4ad82e70602)))) (q (q (q (w 0x2b4631d86370b45 0x1b4c569c30d0d4d 0x2b5e568867095ab 0x2b2c23a8a8f0a05) (w 0x13dc0f181df00b6 0xf24115833488eb 0x9c41e644f78796 0x2b6627b83a3066e)) (q (w 0x2b3c56dc49707b1 0xbac1ad8ad895bb 0x28c04a805d15ba 0xf6256ec1e10016) (w 0x158c56e8ab1082e 0x164c2c785670aca 0x26fc0ef812b09e6 0x11d425b84af0972))) (q (q (w 0x2b7604a81e0937f 0x15842c98aa309f1 0x26fc2b18a9f0ac6 0x10545464aa388ea) (w 0x15142c8858f089e 0x11d623a89bf1546 0x124456789cb15b1 0x12dc29f8591153e)) (q (w 0x13440ef819b0312 0x2b2c28b851b0a32 0x1404053809b0a06 0x4c40f180a9004a) (w 0x115c2c7447588ea 0xf5c29789bf8b26 0x15fc46949cb87a6 0x286a48ec91d11aa))))) (q (q (q (q (w 0x286e31a844308da 0x78a546c4751371 0xf62551c1e101e6 0x16144504ad98932) (w 0x15342398adf913e 0x6540ef81e101ee 0xd5a570ca8d08ea 0x161444f4ae38702)) (q (w 0x26564ca81fe95cb 0x2b9e1e682710791 0x2b9657284751141 0x2ba62c884150b1d) (w 0xb42575c4db0dad 0xf3435e8ae7045e 0x2bbe268854495db 0x26c657089b115c9))) (q (q (w 0x2b862a0853f1401 0x11b450084d11365 0x78457085910b1e 0x20ba4d8ca8d1362) (w 0x236a418c8310b0a 0x2b7a474c8e90b0a 0xf6223ac4751362 0x3dc09b403f807e)) (q (w 0xfe24d8c54d152a 0x2940f143f9881e 0x2a3625b84fc9403 0x19ba4a2c5151289) (w 0x159436d4ae189be 0x1aec11986be95cb 0x2bce040882895e3 0x136c3534af5911e)))) (q (q (q (w 0x1534228854895ef 0x3e41a581a095f3 0x161c08c81d095f7 0x2bfe405873095fb) (w 0x1ac2580c4930b21 0x19ec495c6e71256 0x2c1650388169607 0x522583c6e70a6a)) (q (w 0x1dfa584c02f063e 0x13f2585c4250852 0x18c2204b0d8a32 0xef2587c5490a8a) (w 0x1a8a588c6ed06f2 0xef2589c3030cd6 0x189a4e0c6f11382 0x66c1aa4b1588ba))) (q (q (w 0x14d438787a6962f 0x1e9e30085e28e1f 0x7e00f84130089 0x2c660be83af03a1) (w 0x1dfa3d4caff0f51 0xf6257fc4ab0942 0x2a9258dc5290a46 0x124456d4aa58a42)) (q (w 0x109c0b6853895b7 0x1f4c3f387ac963b 0x109c2f485350fa7 0xc0c1868352963f) (w 0xebc0b581d09643 0xf64257843e9647 0x20840f48840964b 0x35400d8044964f)))))) (q (q (q (q (q (w 0xac4324404581b2 0x271c0ea4b298b8a 0x167c2d64b2b89d6 0x2cb61cc83c88b3f) (w 0x2076373881d0f49 0xf22597c8170dcd 0x202c40b4b318706 0x1b1c404c6e71012)) (q (w 0x1e1e3c383d0902f 0x1b22599c2310799 0x1f042d64b35900e 0x1e9259bc6470f83) (w 0x1c3440f47a58f6e 0x2cee37383471673 0x2cf627c802909f9 0xf3259fc36f0685))) (q (q (w 0xfec27c4b418466 0x146455d4b43967a 0x2d1e28c858c968b 0x2d2622e84590b19) (w 0x27da49bc9370dcd 0x16f42d64b4b8136 0x1e063c083d0969b 0x1aea5a7c34905cd)) (q (w 0x135435d4b518b9a 0x2d5634686d696a7 0x176a5abc17d068d 0x158c2a24b59845e) (w 0x19e43654b5b8866 0x2d7e0be853896bb 0x19ba1e8c78507a1 0xc0c35347858b2e)))) (q (q (q (w 0x2d0a5b0c66f0cee 0x12845854b638a32 0x1edc3d74b658956 0x2d9e0cf854c8f5f) (w 0xb9a59ccb390dcd 0x2d0a5b4c255040a 0x3e40ef4b6b8a22 0x2ce659c834296db)) (q (w 0x1a4c5b7c56f0dad 0x2dce160820696e3 0x2c163738b050a6d 0x2dd62c884d90b25) (w 0xd525bbc5611261 0x3d40ef4b798706 0x2df64d186d696f7 0x2a5bfc3e308c9))) (q (q (w 0xfcc27c4b8181ea 0x77c02d81e287e7 0x2e1604181d29707 0x28660418a1903a5) (w 0x248a56ac4df15a9 0x160c58c49238dde 0x25461d389509633 0x245250cc5891431)) (q (w 0x26d439949158dda 0x1c0638080028e67 0xa381c7030005 0x1bec00146f98df2) (w 0xe37e80028df7 0x7fa37ec74103fd 0x1d240ff47418e8a 0x1d163c5840a83ff))))) (q (q (q (q (w 0x1b9a205c7890815 0x206c3734749903e 0x1cae405872a8dcf 0x1d12389c7e70e25) (w 0x1df438b47458f6e 0x1c9e3be87268e2f 0x1ee2396c77d0e59 0x200c3a6477d9006)) (q (w 0x1be640286f88e9b 0x1bea3a1c8050e85 0x1fd43a046fb8fea 0x1e063fa87808e83) (w 0x1f223c4c7df0f75 0x1f7c001478b8fbe 0x1c6e3da871a8007 0xf42380c7b50e01))) (q (q (w 0x1dbc39f43d18f6a 0x1c0e3b787028e7f 0x19523b7c4d51625 0x1bb44a8465588b2) (w 0x1ede1d688148f6b 0x2dfa3dcc4510b19 0x281c3ca47bb884e 0x1f7e0b98b3e8f93)) (q (w 0x26523f3c3630779 0x18412b4407880e 0xd5403081a28feb 0x2407d8a489007) (w 0x202e4948770900b 0x192a40ac9370c95 0xb1c103481b8e12 0x254621a854a903f)))) (q (q (q (w 0x71240fc2c1103d 0x2b824dac383030e 0x135433b4ae189a6 0x285c0e94b138ce2) (w 0x2dba5bfc46b167f 0xddc3824ac39586 0x1b344c6853896df 0x2e1e1b7855902e6)) (q (w 0x1dfa5a8c68f16a1 0x70a5c4c3e507ba 0x2e2e0c281e100a6 0x2c725c6c3950795) (w 0x127c3c24b8f8ab2 0x2e4607b84c08f0b 0x43a5c9c0fd0981 0x70c0e380eb0616))) (q (q (w 0x15d45804b9583be 0x2e6602e8256972f 0x7841aa835b0702 0x206e40d83be9737) (w 0x2e761e089190d65 0x2bfa5cfc49f0ce5 0x2cfc2334ba187ba 0x2e8e00381a4967f)) (q (w 0x2cfe0418481167d 0x2e1a5d2c16d15f9 0xe1436e4ba78c02 0x205630088149753) (w 0x2d425d5c44f0a89 0x1c2c0e84bad8a42 0xd741e54baf927e 0x11a25d9c29d1763)))))))) (q (q (q (q (q (q (q (w 0xef25dac07f07ce 0x263429b4bb78ef6 0x14dc3d084ea9773 0x1804213870e8f43) (w 0xc9c19682069777 0x2ee65dc86ca977b 0xf0a5dfc97b08d5 0x14da1e1c8110ef6)) (q (w 0x197636587df0cba 0x14023efc9a90791 0x2540054bc18226 0x1c1e38386b09787) (w 0xf945e2c3dd1615 0x2f2633c865e978f 0x142c08c81ed1655 0x2f3638187cc9797))) (q (q (w 0x183e30783d10fb5 0x3023edc09b03c5 0xc440a183cd053a 0x13f459e8a5c979f) (w 0x2f4e0f68afc97a3 0x2c2a5eac391040d 0x26525ebc3dd022e 0x19325ecc60d0c16)) (q (w 0xc4435583cd053a 0xf2413882d097b7 0x2f6c3594bdd879a 0x1fdc35687e10fee) (w 0x2f7e1ae83c897b7 0x2f8618e83651381 0x2f8e16083810795 0x2d4a5f2c9370c8d)))) (q (q (q (w 0xc141034b538ca2 0x2fa634b8ac497cf 0x19725f5c49f09f9 0x193232ec55902e6) (w 0x4ca5f6c3c10e12 0x156429b4bef81e6 0xa741e54bf182da 0x71c076810e97e7)) (q (w 0x1c9c3fd4bf58392 0x2fde01285028ff7 0x2c1a5fcc4270a69 0x8942e34b07884e) (w 0x2ff609584fc97f7 0x2ffe2bc857b07b1 0x30060b2807703b9 0x2baa3eec7050fb9))) (q (q (w 0x300e5378aeb89b2 0x13e2602c6010d8d 0x1312603c3db093e 0x302628084f901ee) (w 0x1402605c2cb0795 0x16845b04c0d8256 0x304634a8670981f 0x1ac2609c4530881)) (q (w 0x2a5fdc6ad17f6 0xb141034c1581ee 0x10ba60cc393182f 0x10be23484650096) (w 0x13e23e6c7050f99 0x89c1094c1b87de 0x30760c78a94844f 0x307e0cf843b0a95))))) (q (q (q (q (w 0xd5a610c30305cd 0xfdc2804c23870a 0x309e3b883c0984b 0x94c614c18d06ad) (w 0x4b4093800a9857 0x152c07d84c2985b 0x158c2198b5b185f 0x2b6c2c84c3187ae)) (q (w 0xac418d87b49867 0xd944058978986b 0x30e61f184e8986f 0x13b2402c0fd1009) (w 0xac41dd4c3b87c6 0x1a143418bd90636 0x58a61ec6cd0d96 0x288e1e481611446))) (q (q (w 0x30fe1c0824b06ad 0x310661985110b1d 0x310e1ea840d1811 0x31161ea83ef1811) (w 0x152a623c4230a95 0x2407d8c498882 0x442625cb0f0986 0x3ae0b0816301d6)) (q (w 0xef2626c38d040d 0x2a3f2c92b0fca 0xe246264c4f8262 0x30960988c24989b) (w 0xbaa628c61b0dad 0x144c1ec4c5381fa 0x14941ec45138a3a 0xcbc1e645258a5a)))) (q (q (q (w 0x315626f8ab08a5b 0x224626c84571121 0x315e1ea85d31561 0x1b02617cc2f0a89) (w 0xd941de4c59865e 0x25e61b2897898b7 0x16e401382290425 0x317e3608c5d8a02)) (q (w 0xe2436d4c6187de 0x105c5584c638d32 0x1fbc32f4c6587aa 0xc343524c679032) (w 0x176c10186a498d3 0x30e62548c3898d7 0x28dc365481d903a 0x31b625e8676946f))) (q (q (w 0xb0e30f82c30cb1 0x151230fc62d0b45 0x2d52637c45d08a6 0xe545ea4c718ad6) (w 0x12dc637851297ab 0x31d622b83d898e7 0x31de34882e30ce5 0x31c62898c7318e1)) (q (w 0x19c2639c61d0db1 0xf1a5c9c66f1726 0xdbc32e4c798702 0x31ee05081e08cbb) (w 0x24c649884d1185d 0x1afa63ec431185d 0x1a5c55d469b8d36 0x13541ec4c7f87aa)))))) (q (q (q (q (q (w 0x1a5e34b83d89903 0xf62641c6190db1 0x105c35d4be997d2 0x263e4c781e0990b) (w 0x321e1ec861714dd 0x32261ea83eb1811 0x3062645c67b0d95 0x30661e683c9057e)) (q (w 0x1c124bfc39712fd 0x81a156c2ad0562 0x114454c42b18d22 0x24fc3d78538991b) (w 0x2fae5f58536991f 0x13f2648c68f0cdd 0x3d44ad4c938976 0x325e172835a992b))) (q (q (w 0x1eca64cc75f05bd 0x1a5c35f47b3857e 0x326e25a85488d2f 0x29ba64ec4d10989) (w 0x2b0264fc3d70c36 0x2b0636d86d708b2 0x1892650c4bb05cd 0x12a42754ca387ae)) (q (w 0x145628a8c0c994b 0x2702606c4a909d1 0x25341aa49c18cf6 0x4642548b2a994f) (w 0x1dae3b583449657 0x2a9428c8563185d 0x321e4d18c869953 0x1af2655c6990d7d)))) (q (q (q (w 0xb1c5de82070d32 0x149c4d14cad8582 0x32c62c98591195f 0x1b62659c6950db5) (w 0x1e6c3ea4cb58d2a 0x32de38683448fab 0x1b0265cc4851549 0x9d436c4cbb865a)) (q (w 0x32fe18486d8997b 0xdfc1034cc1840e 0x1af426d86a49987 0xb1415f82068d4b) (w 0xf7c3df859e998b 0xffc5ec459f8e0a 0x1b8c33d8706998f 0x1a143418bd89993))) (q (q (w 0x171418f86b29997 0x5cc29b4ccd8dc6 0x33461c08bbc999f 0x21da60ac0271829) (w 0x22aa669c1eb03c2 0x12dc4554cd58cde 0x336633988aa99af 0x22b266dc601114d)) (q (w 0x9441ad4cdd863a 0x33861bc88ae99bf 0x2f62671c36f0d99 0xd6a672c5c30b8a) (w 0x1c2454b4ce784a6 0x33a621388a28e13 0x33ae14f82a30df9 0x1c02676c251111d))))) (q (q (q (q (w 0xf62677c17702f6 0xef2678c5750ae2 0x7fa679c35f0626 0x153267ac29f0546) (w 0xc041ad4cf78336 0x338442f4cf986ae 0x89a670c5750ae6 0x19ba113c0230526)) (q (w 0x1684149c4db09a2 0x33f626884c099f7 0x1b6a67fc2931155 0x12a45044d018602) (w 0xacc4144d03981a 0x10de21b89309a0b 0x22ba3fec4d90ff9 0xe6c36d49318dba))) (q (q (w 0x272608c89c88737 0x2e42683c18703c1 0x1b6c4574b9189a2 0x342e17183529a13) (w 0x34262a785591a11 0xd541ab80f51249 0x34360ef892583c2 0xf32687c48f0b21)) (q (w 0x344e1628d118656 0x1ece1e487b30795 0xe4468ac3250791 0x346617283549a2f) (w 0x7a68dc3910791 0x7e06880d5045a 0x2e7615485bd1739 0x36411a841f0089)))) (q (q (q (w 0x9c413a86dc9a3b 0x2c4a68c6c9a3f 0xb8c348867098db 0xb1c3278cc09a43) (w 0x2f8c1c283cb0792 0xd4c0cb82569983 0xb1c10382ff1736 0x2f8c31583cb0792)) (q (w 0x245c53d86709a47 0x14e466487ab1156 0x66c45184270ab2 0x18bc44f8b9b02ca) (w 0x18ac31685a3114e 0x217c1ae8cc1115e 0xb1c1e683110706 0x2f8c691837f040e))) (q (q (w 0x1ec430387fa94f7 0x19bc24f85350e1e 0x109c2ac87070cf2 0x17c41489b11146) (w 0xbac4a68047012a 0x77c08980f50042 0x211453d834b03c2 0xb1c1e683110656)) (q (w 0xe0c1bf885f040e 0x168c4578d2306ba 0x2f8c660889f114e 0x181e317862b0c5a) (w 0x109c38787850f4d 0x16f44528639113e 0x20343e789170d66 0x1b943008a8b100e))))))) (q (q (q (q (q (q (w 0x18342cf8cca8e1f 0x1fe448989d90d9a 0x227c2de86b30fee 0x229c3198635114a) (w 0xcd445482190e1e 0x227444d89e10c0e 0xec41d483ad10ee 0x22ac34286e504fa)) (q (w 0x167e18288ad0cf6 0x18c4453870f1151 0x22ac2cf888f0c6e 0x330a2cfc8ad0cf6) (w 0x3e41a946078702 0x1b5458a470f86ae 0x71413b80728f0b 0x18cc45347fb8386))) (q (q (w 0x22a424088289227 0x330631c889e94f7 0x330e0b6858303a5 0xdbc3db87671515) (w 0x348e1bc885a8ecf 0x2aea62acc550d75 0x192a635cab118d6 0x30542804d258bfe)) (q (w 0x1d6c1454c1589f2 0x2a5c11e893a9a4f 0xf6426c85489277 0x34ae18083a49a53) (w 0x32742804d2d84e2 0x152c2698c74993b 0x30843374c758a9a 0x18243644c218cee)))) (q (q (q (w 0x34be09789fe8c13 0x13f4698c40f07f5 0x12dc33b4d338a06 0x19bc18186769a6b) (w 0x97c5264d37896e 0x34dc17386769a73 0xabc0ff4d3b896e 0x34f61278aaa855f)) (q (w 0x25e2694caf91a51 0x246a384c2b30e12 0xdfc175497983f2 0xf2269fc35706b6) (w 0x179a6a0c2d10456 0x77a3e8c28b0fa2 0x6640f04d43825e 0x351e1f783d89a8b))) (q (q (w 0x3526106820b1499 0x198a6a5c23d114d 0x1d6c14346638fda 0x353e31c88a49a9b) (w 0x14026a8c62f1151 0x31a26a9c41b0822 0x946984c698da6 0x17f2698c50309fa)) (q (w 0x3556219854b08ba 0xd542f7876f0db1 0x3dc0f24d5786ae 0x15b42a54d59832a) (w 0x2904364456d8312 0x356e26984c29483 0x164c6aec5711365 0x3b40ef4d5f8b1e))))) (q (q (q (q (w 0x3586646859081db 0x16426b1c6210db9 0x359e2c78d659972 0x2a226b4c40f07f9) (w 0xc7428583c11232 0x2932544c6e50dc2 0x6c2034c06900d6 0x19820b7c16f01fe)) (q (w 0x2d3c2fe4d6b8b32 0x1b5c36c84510602 0xd242fe4b4f8c2e 0x35b636b86d90a7a) (w 0x152a534c6d514d1 0x17bc53486db0696 0x1af44ad8d6d0bda 0xf64289841b1726))) (q (q (w 0x19c433780fd169e 0x1b622f6c2930d1a 0xbfc1038619071a 0x17b435f8af112b6) (w 0x1a34338866f01fa 0x28662408a188bdb 0x29a604280931049 0x29a443e8081105d)) (q (w 0x2d3e1f1846894d3 0x152a6b6c4810c99 0x248444e4d6f8ac6 0x35ce1d888769ae3) (w 0x2e4a6bac09310fd 0x10cc6b74d778a32 0x35e63fe85909adf 0xa4c6bb8d7b8a4e)))) (q (q (q (w 0x221c0b5886e9afb 0xd3c5b44d7f917a 0x11642a585fd00c2 0x3f42c58aa51266) (w 0x18dc14986710cde 0x2da61498d771afa 0x191a6bbc6f31215 0x35cc4474d7d8dd6)) (q (w 0x2aec20b85929b03 0x2da435d862b0c66 0x90c380875096d3 0x27844e989a88487) (w 0x4a44ba4751875e 0x360e13e81df03c2 0x4a46c2c0a703c5 0x26f66c189bd1b0f))) (q (q (w 0x26f44f5c19513d5 0x223a4dec75110ee 0x85a6c1c9e1075a 0x119a10bc29b0c76) (w 0x1b9429c8d898f92 0x22a42138ba69b17 0x25dc31b8631114e 0x1b8c4f0885f115e)) (q (w 0x9f41cb83950dca 0xcac1358d87042e 0x21dc45183cb1b06 0xf2c6c18751137a) (w 0x1d461958325040e 0x223a4dec3af1135 0xeb44d48ba7856a 0x258e4b187509b07)))))) (q (q (q (q (q (w 0x228432683e30f81 0x19b445285030b7a 0x229c2fe86330b2e 0x1f063718423084e) (w 0x24c62a785591261 0x362c0f180250f81 0x1db444f8481010a 0x4a41a982eb1262)) (q (w 0x61c4fb88a310be 0x1c3c1ab81650336 0x2f8c15f88a91052 0x26a4456826904ea) (w 0x226c4b18d81111e 0x1d4414e83c51b06 0x21da3a8c32f064a 0xeac43b47c1937a))) (q (q (w 0x134c2624963913a 0x1e4c23349bd8a7e 0x360e2408427152e 0x7dc2ac83c31515) (w 0x137c35143c386f2 0x1aba6c6c6dd0db2 0x81a520c6e31482 0x1b8c6c14d8f848a)) (q (w 0x16f45204d838dca 0x1d444b14a418c02 0x1d463a8889c9b23 0xd4a530c0a314c1) (w 0xbac1a94d93860a 0x365e1c68a309b2b 0x1a8a6ccc4d30981 0x18c43124a5994b2)))) (q (q (q (w 0x1b6c36c825708ba 0x18dc453495d92ba 0x367614c835a9b37 0x7826cfc1df1b21) (w 0x367c094812512ea 0x367e3a883a91b22 0x227a6c9c2ff1b25 0x8a414d4da18c7a)) (q (w 0x361c4fb42298456 0xe9c6c889211136 0x1a823a8cd9f0ea2 0x2e0c00546a194b2) (w 0x251c44e49219b0a 0x2c0988920928f 0x81c15a829b048e 0x251c193832d14c2))) (q (q (w 0x18ec31e8d32848f 0x1c0f280fb1243 0x3ec0ef4a59825e 0x2964055863b1a62) (w 0x2c32123c247025e 0x296609781df01f6 0x298410b802703c5 0x81c15a824714b2)) (q (w 0xa5c4a38327065a 0xeb444d4247848e 0x24c2123c247111e 0x1f3c29c85e30bfe) (w 0x120432687e1130e 0x22ac21385990b7a 0x2b5c45388a5113e 0x20a431b863b0c7a))))) (q (q (q (q (w 0xaf415d83091152 0x228c19a829d078a 0x1840cc8229042e 0x26444ad800b10be) (w 0x784097813102ca 0x251c37286e303c6 0x223c12388ad0ea2 0x18ec6994247875a)) (q (w 0x2ac09781df01f6 0x223c12380a712ea 0xf441574247875a 0x1c143df859c855f) (w 0x1efe21384668b3b 0x72252cc1831a85 0x36162ba859108b6 0x784114806104b1))) (q (q (w 0x3646114821684b3 0x2914123c2471135 0x350e0c98d429b3f 0x91c6a18a611b3d) (w 0x2efe5df87ac9b3f 0x29166a18a611489 0x35c26d1c19b06ad 0xc9c1034da59b3e)) (q (w 0x36a65c081e49b4f 0x2da46d5c5b90c7d 0x1ae426283530cda 0x140c28084d10d6e) (w 0x1db40f18227004a 0x27dc6d18d430262 0x2f8c1e5826906ae 0x91c6cf8bbd0702)))) (q (q (q (w 0x19ec41d4dad9b4a 0x1741ab4daf907e 0xb426d8c19703c2 0x8ac13482570c56) (w 0x36cc6c983349b67 0x2c09881e30136 0xe141e5822b1b62 0x36b46d28d9f0ea2)) (q (w 0x28b26dac2471a86 0x36b46d287511b26 0x36cc1e54a2d848e 0x146d28d9f145a) (w 0x28b609881e30136 0x1c1a30fc62b0c3d 0x22b445785590b3e 0x1344451895310be))) (q (q (w 0x1b8c28185010a0a 0x61c516835d0622 0x78c0ef80250336 0x36d41238dad0262) (w 0x28b64df857c92a7 0x18ac4544d9f8b1e 0x13e42db8b429b67 0xf542698ae11b6f)) (q (w 0xe0c052858f1b3e 0x78402f89b11b62 0x350c005819703be 0x1c1c33c859e9b73) (w 0x217c45688af0ab2 0x167e1ae83110dc6 0x26c44518db90a0a 0x28fc1ad838305d6))))))))) (q (q (q (q (q (q (q (q (w 0x36b46d287511b62 0x78402e805f1b6a 0x254c005819703be 0x1e82383c2471a86) (w 0x19d445547a18dca 0x17dc24f84a90ceb 0x22b42858d090f42 0x228412b884510be)) (q (w 0x61c0b286f70226 0x28fc1a9819b1146 0x81417f8309064e 0x254e38387511ae2) (w 0xd460f0892706a1 0x1b62493c22b148d 0xf5455d4a478d1a 0x369635d8d9f0b66))) (q (q (w 0xf8c240808513a1 0x1a3c4d949d18dca 0x286c2d184770cde 0x22944e8889f0c6a) (w 0x227c0428d829437 0x36d63198639114e 0x286e3d0849f1435 0x367c1ea868f1575)) (q (w 0x22bc6da8a1b0a0a 0x44c1758931148e 0x22a46b883cb053a 0x76407981651146) (w 0x61c42f89f70052 0x368c414835106a6 0x2f8c1348275057e 0xf2c1158335040e)))) (q (q (q (w 0x22846b88953111e 0xd4638387510dee 0x22924a9c3e3113d 0x36e63198a1b87c6) (w 0x30429b803115fd 0x1e743ca8717140e 0x362c2348429084a 0x9d445489310902)) (q (w 0x7cc14e86e50582 0x11a4501840a9b77 0x1b9423f80310b7e 0x1b945df85388817) (w 0x2bfc50484e888ff 0x102c23f8429084a 0xc244568d090a16 0xf8c6dd8207177a))) (q (q (w 0x343a888450dca 0x291c457440b8456 0xb446da833704ea 0x223c3a8862d1152) (w 0x11fe414822b053a 0x2ef419382691b29 0x83c3a687c69413 0xa24359821d0b8e)) (q (w 0x1ec43d5875b122e 0x340c320853707ba 0x142c1688d090472 0x22b419b83091b26) (w 0x22ac2548a09066a 0x1b8c20588a508fe 0x22841888d710dca 0x223c3a888450e0e))))) (q (q (q (q (w 0x27dc006819302ca 0x66c451818710be 0x20a4115829d1b02 0x1db403b809b113e) (w 0x35c41a883cb03c6 0x1d210ecd8113ee 0xa2606780d708b6 0x2ef4456850b0b3d)) (q (w 0x228c10e83850702 0x22846b881870336 0x1d444228d810e0e 0xe141c1859e843b) (w 0xe045de88ad0a16 0x35c410e81df06a2 0x1c1c4508751108a 0x332433a440b9b02))) (q (q (w 0x2e6c2a78ad50bf6 0x228c535854d06b6 0x3dc456850b0816 0x4dc5c088af177a) (w 0x841ae83850702 0x77c0f086f706a2 0x22841888d71043a 0x1d444228d810e0e)) (q (w 0x2c02e8d3e843b 0x18ac31443519ae2 0x17c02e8d550bfa 0xd4402f8a948817) (w 0x7840108d430016 0x36aa23fcd8103be 0x288c33683f90816 0xd441ad854b16ce)))) (q (q (q (w 0x17402f80a50dee 0x8b41c080210012 0x8bc16381e1044e 0x11fc303821d079a) (w 0x77c4928d71070a 0x2a0c5cd42279b02 0x2c5c080ad01ee 0x181c1e682c5044e)) (q (w 0x77c0f08021124a 0x89e10e8d811ae2 0x2b21a8c6071ae1 0xd446b882c50c6a) (w 0x35c44928b9b079a 0x77c6c08b81043a 0xf945d043f99b02 0xfe40f08d808817))) (q (q (w 0x11fe0ef8d8087f3 0x360423f802103c1 0x19a428c8da488ff 0x17fc2de85fd115a) (w 0x2294371864b0c9a 0x1a1c3c3459f8c66 0xf9c1ef80690e06 0x1b2c3cd846900da)) (q (w 0x1cb44ec80bf02de 0x1fac3f487e30e2e 0x25c442281f30b3e 0x156437286e31142) (w 0x18cc452848110be 0x1dc4518d83114e 0x167e4548d8103c2 0x4dc2828a230b1d)))))) (q (q (q (q (q (w 0x22942cf84e513a2 0x229c1ad82eb0c66 0x223c414889f1b06 0xd7408980470012) (w 0x22a411682190706 0x29402f805d00ee 0xd4416382c503c2 0xa741bf8385115e)) (q (w 0x228c6b8821d079a 0x360423f83f9044e 0x77c10e8d710792 0x18cc69842279b02) (w 0x10a424f8aff1142 0x22b21fcc89f084a 0x19e4665847f95da 0x28a4403864b0d96))) (q (q (w 0xfe429b87ad130e 0x360c45386e50dc6 0x362c6b883cd053a 0x227c45488290902) (w 0xfe66c081e300ee 0xf7c2cfc6331149 0x19e42e1847e87bf 0x27643f086cb0c9a)) (q (w 0xf7c23487951406 0x360c24088a707f2 0x217c414889f0ab2 0xf3414e86e50dc6) (w 0x78c03b88a91ae2 0x101432643df9b02 0x1c5450187e908d2 0x1b8c01880c10e22)))) (q (q (q (w 0xf7a060c4810dca 0x344518d810eda 0x7cc41443df915e 0x1cb4585816f07f3) (w 0x14dc3d087b10a0e 0x362c214842515fe 0x1b9442f88450ab2 0x4a408988af001a)) (q (w 0x228c1ef81311142 0x8641e682c7058a 0xd746b8838506a2 0x8740b281870336) (w 0x89c0cb81930016 0x214414416f9b02 0xb140b7888f084b 0x8746b88351079a))) (q (q (w 0x20a416388a90902 0xd4410e83cd058a 0x7cc060416f9ae2 0x223c042885f108a) (w 0x4a4454829d02de 0xe1410c82c707be 0x5940c3819b06ba 0x89c0cb81930016)) (q (w 0xf3416288291b02 0x3066b88351043a 0x18d433b86390b45 0x1e8424f84a91156) (w 0x1564060889f0696 0x44c09888a110be 0x5941ae821907be 0x65c0c9800b058a))))) (q (q (q (q (w 0x22bc0c38351058e 0x35c41c2821d079a 0x3604113819b1146 0x163c26f86c28183) (w 0x141428588ad1b3e 0xf7c09888a10182 0x5941ae8219045e 0x64c005819b058a)) (q (w 0x89c6c08187032e 0xd4410e83cd058e 0x4a44228d71070a 0xf3416382c507be) (w 0x2c0c38165043a 0x36040cd81970326 0x89c6b8838506ba 0x562060c3510432))) (q (q (w 0x4a401b816114a6 0x87406083c8806f 0xdfc1e440c19ae2 0x5be1488d9282c3) (w 0x1ca10ec45d0c49 0x89e0e081c508be 0x3041a8ca6103c1 0x11fe33b88aa87bf)) (q (w 0x17ee23c85050b25 0x25ec4e2846509da 0x109c29c87ad0f56 0x18f4452889f07c6) (w 0x229c08986e50c76 0x66c45181e30c6e 0x3040b28a451142 0xf8c4e787ba8c53)))) (q (q (q (w 0x18f431d889f114a 0x163c2c8850508f2 0x18dc45386290a9e 0x228445181e30226) (w 0x304522819b0dca 0xf7e1ef80c114c2 0xdfc314cd930791 0x1a1e33c8b9e8cdb)) (q (w 0x1c561ef819303c1 0x1c541ef81931b39 0x299451947158182 0xf542be47958012) (w 0x2dec38a47a187a6 0x2ba21efc3df0326 0xcb41e647158f42 0x249617288aa8f57))) (q (q (w 0x87636c821d0db5 0x30413e83390e6d 0x3024e7c3df12c6 0x14142c749d182de) (w 0xf2c4e889ce9413 0x273e1ef896306fe 0x228a4e8c6311151 0x294e2a7855912c2)) (q (w 0x245c32385fb0d65 0x2a2c407880d1452 0x22ac56b834b14a6 0x16f430086790cf6) (w 0x18dc45288a71482 0xd7418886e30c76 0x1eac456838310be 0xf2c30386311152))))))) (q (q (q (q (q (q (w 0x1cdc1ef80c112c6 0x258c060827d0672 0xe141e545fb87be 0xf7c4b185fb115e) (w 0x258c06089cf13c6 0x2cf409940c187be 0x27414d43df89fa 0x2b6204ec2b90422)) (q (w 0x112420342118926 0x191c131821f05ee 0x1bac32486c90d8e 0x101e2de86488573) (w 0x1692164c2c9040d 0x273423244938cd2 0x38416f446589d2 0xe141e342f185e2))) (q (q (w 0x1cde4d186dc8bf7 0x109c49f879b08cd 0x18c0d0480d8b02 0x196431685dc8343) (w 0x1a641c486d8939f 0x294e19685fa9483 0x220256ccadb0b19 0x109c29c4aed884e)) (q (w 0x2e6e0c8854896f7 0x1314604800707f5 0x1bac3008be4973f 0x2f962898cfc977f) (w 0xb9a664c23d0bc9 0x16842f64d0381fa 0x34c62e783d89a13 0xe7e1cf82050741)))) (q (q (q (w 0xe862cc892d0dcd 0x24b61d68173191d 0x22b4647c50b1089 0x2f544e982069a7f) (w 0x1b046c1c32d064e 0x362e2b883d9082e 0x2e40f081650365 0x2a5c1f1846900ee)) (q (w 0x280c51488a7114a 0x203c31b863b0e5a 0x22bc3658811100e 0xad41e5835d0da6) (w 0xc9c33c88a1040e 0x1aec0f98dad065a 0x20a444f88a90d82 0x12642448497082e))) (q (q (w 0x153c23c86e50dc6 0x164c2c78d8b10be 0x18ec55d40b9937e 0xf6426f86bb0ca2) (w 0x26fc2c9858f0172 0x22743e085050173 0xce41d6888f074e 0x4bc29f8350901f)) (q (w 0x10344ab87a109f2 0x18f424e43518f82 0x2f54103839306a2 0xadc15e82710576) (w 0x164c2c783c9079a 0x34fc4508247137e 0x223c42287c1101e 0xe9c19c8505113a))))) (q (q (q (q (w 0xf5c24e4247875a 0x10445a1435187aa 0x1064021480f89f2 0xf3451182b70576) (w 0x361c4a385930b1e 0x14144478d8b8ea2 0x21dc12383ad0672 0x33943254247875e)) (q (w 0xf4c58d897c9b2b 0x123424d8a689b3b 0x36ae19783c89b4b 0x36b627c84110d81) (w 0x2c826dac32f1661 0x16403a4dbb84a2 0x36f62b3896080b3 0x16446dfc5111365))) (q (q (w 0x370e54f85929b83 0x371656d821105a1 0x227a6cacd950c99 0x109444f4dc78126) (w 0x372e28b87fc9b93 0x11842c28acb1142 0x195613a86549b9b 0x31a25c8c4f31721)) (q (w 0x3ec4de4c6989be 0xb0e24a82c2937b 0x2a5a24ac58316bd 0x1ba46454a978dd6) (w 0x2a2e3758a8a96bf 0x1f6a645c57f1949 0x29843e04ca58252 0x2c762c08b1c9b9f)))) (q (q (q (w 0x2fc23ddc5810f75 0x16245c24bf18b06 0x2e3e2c08b8e970b 0x2522621c4151885) (w 0x160461c49498b06 0x2e960f38ba49873 0x36b2679c3a719e5 0x160440e4dad8a3a)) (q (w 0x1d9e3758766903b 0xda384c6f30e11 0x6543ca40378406 0x24be377892e8f2b) (w 0x2c7a581c6e91605 0x162459f4b1f8b02 0x2f2e2c38bca967f 0x2caa51bc6ed146d))) (q (q (w 0xea43a94b2b8b06 0x30de1d38c368ea7 0xf0a4e4c5871391 0x161423243c38de6) (w 0x32a62908ca888cb 0x2f3a5cec3a91739 0x1bbc5ed4bcf8282 0x2bc00280b097b7)) (q (w 0x4d40038138815f 0x4d61d789488163 0x322209cc57f1819 0x2469e43af8a3a) (w 0xde00380369293 0x30da583c581160d 0xacc1e14c0d8dda 0x2e763798b9c8787)))))) (q (q (q (q (q (w 0x204a49dc6eb1275 0x9bc3124c3786c6 0x229461d889e9913 0x31e261dc63b0c7a) (w 0x15042214c79866e 0x1a9c3384d3d80c6 0x845fb4b139626 0x37461bc8a3697ef)) (q (w 0x13b4451811313fd 0x11a43cb89c50272 0x2f624ffc7c10dca 0x217c4578b5f0ab6) (w 0x18ec4524dd38726 0x27fc6ebc3e31bab 0x25dc03b824713ff 0x1f041d6888f1b9e))) (q (q (w 0x2e44224dd98672 0x376445085191b16 0x251c3e083ad111e 0x15645af4dd98672) (w 0x81c42f8393115e 0xad415b835d1322 0xf341e488a303be 0x34be3838d2f025e)) (q (w 0x22b469789ff1141 0x251c40382471bb2 0x29c6e7897700ee 0xeb444783390f82) (w 0x19dc0898b6c93ff 0x11944e2849f09da 0x228c23484270f2e 0x2294453879507c6)))) (q (q (q (w 0x1b9431d863715a2 0x223c19c87c1048e 0xf3438388a1075a 0x373c4ff88ab052a) (w 0x223c03b80ab12ee 0xce44a387c1075a 0xa745d886c88157 0x1a344578a970c02)) (q (w 0x19c433c8923115a 0x2b4452588a5114e 0x18c4454863b0c6e 0xeb444782470dc6) (w 0x3cc40387f70fc2 0x1f044a381e303c2 0x374a232c0ab0672 0x1e5e177835d0722))) (q (q (w 0x1ac436c867b115d 0x1e5c1e483110612 0x91c37185c30b8a 0x1e5e2ff8339128e) (w 0x9c31b8a550535 0x1d4438381370dee 0x78407983cd0796 0xa6e3e0894703c6)) (q (w 0xc9c35e8699115d 0x1e5c45388ad152e 0x22ac40387f70c6e 0xadc103864b08ca) (w 0xa7432685bb056a 0x2ac31888a90536 0xce44a383ad111e 0x223a055c7e10dc6))))) (q (q (q (q (w 0x11961d68295852a 0xe440838183044d 0x119455141078012 0x1272113c3390f82) (w 0x2ba42c889e7088a 0x6b4018854f0202 0x1c5c39680c30366 0x32fc1e441b383e6)) (q (w 0x17fc30688af0726 0xdac0d987eb0c96 0xa7437186fd00d2 0xaf445482bb1052) (w 0xad415b820705de 0x7840b28461128e 0xeb444782271b9e 0x1af20d9c3390f82))) (q (q (w 0x22b419383c9061a 0x20043268ccd0b76 0xa7412386e30fd6 0xadc10382bd1152) (w 0x251c1d6888f056a 0x146405c436b8672 0x1fa43a283dd1142 0x22b40808d6d13ce)) (q (w 0x2c240a2806d044a 0x1c5c39380c30292 0x1bd40d9802f06d6 0x22a414e82470dc6) (w 0x373c0f18113057a 0x1ec03f87c1044e 0x251c15d882903e6 0x1fe1d6888f0672)))) (q (q (q (w 0xbc1b587270289 0x251c15d8829048e 0xbe1d6888f0672 0x2dc1888bdf0359) (w 0x1c9c3968145028e 0x332c19140b983e6 0x1d0c2ad87650d96 0xe4c457860d17b2)) (q (w 0x1b8c18883c906ba 0xbbc15e88a9074e 0x223c15a82b7040e 0x40619c8947075a) (w 0xdbc1e48a93115d 0x6bc0d6854f06ba 0x4040a387230e56 0xadc1038031016e))) (q (q (w 0x2e440881f3056a 0xeb444782bb1052 0x17fc1238339128e 0x170c25283d08063) (w 0xc9c45088ad09d6 0x1f0412386e50e0e 0xadc10382bd1152 0x251c1d6888f056a)) (q (w 0x10143c340b78672 0x2a5c2ac855b085e 0xd741c981b1115e 0x1c143c680b70792) (w 0x1b403586fd03fe 0x1c8c389872b0186 0x193401881450e4a 0xbc05c87eb0c96)))))))) (q (q (q (q (q (q (q (w 0x1b8c0f9807f01fe 0x1e7c50182470dca 0xaec414829d0156 0x81c17782bd1152) (w 0x78c08982b5056e 0x373c0f08165128e 0x1f041d6888f044e 0x30ec450402f8672)) (q (w 0x91c37289910262 0x44c0f083ad111e 0xc619c87c103c6 0x78c08982471875) (w 0x89c3728dcf0f82 0xeb444780ab0f3e 0x109c6cd406b8672 0x4c400581991146))) (q (q (w 0x7840f1806b1142 0x217c01784670f82 0x280c3728dcf0062 0x2ac3cf8845044e) (w 0x368419c83ad111e 0x30ea017c3ad111e 0xc2c45081590226 0xf2428d85290086)) (q (w 0xbc3a88d8b1b0e 0xaec15a82b7040e 0x223c4a382470dca 0x1f04055879f075a) (w 0x375c234402f8672 0x2ac50186e500ee 0x1c1c450829b12ee 0x1f044a3802f079a)))) (q (q (q (w 0xbe1d6888f0672 0x223a018cdd5111d 0x18dc447406b8c76 0x1fe2cc85ae80db) (w 0x29ea055c0051745 0x227c14d82bb057a 0xeb444789470c7a 0x274205bc02f0672)) (q (w 0x25dc04f88290902 0x1f04447802f016e 0xc82017c3ad0672 0x243205bc7430eca) (w 0x1c0205cc8fd0b7a 0x1f342e440c38096 0x4061f08afe81ff 0x2d7a0a2c09f03c5))) (q (q (w 0x109c29d41af86de 0x89e21385e88367 0x2652123c0f306a9 0x1f4c2f4429b863e) (w 0xc8e30e86dc8617 0xdae30e86a118e5 0x2a7a1d3c5650db9 0x120c5ec43ad8aea)) (q (w 0x10be1be81fe87c3 0x1196485867b120d 0x22b2252c0c10f81 0xadc1e345c98cf6) (w 0x1c4e1038707865a 0x1c3c1ab80630345 0x1c8e69f88a08e2f 0x1aba392c6011b35))))) (q (q (q (q (w 0x18ec6c046af8b7a 0x1cae25b866e8e4f 0x305a396c4b71679 0x1d161e6838106fe) (w 0x1afa3a8c43b16cd 0x28a454b476596ba 0x140c2078a988f1b 0x142c645479789fa)) (q (w 0x363465186a28f3f 0x1f3618487c1843a 0x1f4e20b84150d81 0x15323f4c2ab1049) (w 0x20245af48018846 0x1a1c36548098dd2 0x24a43d788070a6e 0xf8c43e4687927e))) (q (q (w 0x163c1168a229023 0x14243564923879a 0x14263748bd919ca 0x1af46d3832d0d79) (w 0x26564d783ba928f 0x21a24d7c8050ce5 0x74c09a89ff82d6 0xf1c3298cac9407)) (q (w 0x1a3435e465392fe 0x29ee017889a94ab 0x1eaa4ffc17d13fd 0x194e3298a93858e) (w 0xd4a5b3c9a30b29 0xe1436c4ba3870a 0x194e5de86529763 0x194a639c631111d)))) (q (q (q (w 0x352c44d4653943e 0x71402a80729947 0x5f442d4cad8392 0x46445a4cbf82e6) (w 0x228245ac84710f2 0x21dc666c8450232 0x229c3df889e9a5f 0xa2c3ac84668f7f)) (q (w 0x352e6a687488eb3 0x12dc57c87970a91 0x103420a890e9a9b 0x2dfe2c48b7e9b03) (w 0x362e01786eb0dcd 0x13f259cc02f1671 0xb8c6084a5d94ba 0x366e15483be9823))) (q (q (w 0x32ea6d0c2f903fd 0x2043bc4da78ba2 0x31c0214dcf854e 0x109c47a40c78832) (w 0x374e234846707c6 0x209e44988271199 0x224e3da8d770775 0x2422167c22b059d)) (q (w 0x2c6a6ebc6f30de2 0xaec1e54dd98aea 0x377607a84fc9bb7 0xf2a6efc4db0a5d) (w 0x120440a4de1857e 0x1dac29c4de38dd6 0x2dbe1b98b6e8ed7 0xbe434482ad0fe5)))))) (q (q (q (q (q (w 0x19ec342859c85f3 0x3fe11280fe8b3b 0xa1c1458013041d 0x62e0c5800a8027) (w 0x1a2632486ab0d91 0x1792355c09f03c1 0x61456e45e594da 0x379e25e86729bcb)) (q (w 0x1afa6f4c1790de9 0x17946c54deb8a56 0x32dc3a44ded8c02 0x37be2478592996f) (w 0x37c62c785710421 0x2e5c58d8df38b26 0x2fe03480be9beb 0x76a6fbc2b31ad9))) (q (q (w 0x14e20c1c1250306 0x2ee20edc6cd0bc2 0x31f25dcc49f0cf2 0x75a63ec3d70ac6) (w 0x37e601783451316 0x37ee34883270d7d 0x4da6fec2110b25 0x9cc0e04dff814e)) (q (w 0x380e58d858e9c03 0x2c6a702c7a91639 0x13343454e0788b2 0x30cc290858e899b) (w 0x60c6c3898e8d17 0x263e26e81c88307 0x163c2c885230421 0x382e34686da9c13)))) (q (q (q (w 0x1aba706c6cf0d75 0x1ce45c24e0f8dde 0x16c420285ca8e73 0x5d46f44e118b5e) (w 0x384e19383c89bd3 0x164a70acaa512f9 0x15d44d98e17954a 0x15d45524e198ae2)) (q (w 0x166a70dc5910b26 0x13343324e1d8efa 0x21c38044cd8cc2 0x1a4c36d4e1f811a) (w 0x388e24d85909c43 0x16442c78e071805 0x268c2c74e078aca 0x37ae1978dea9c4b))) (q (q (w 0x16e2713c6b70b1d 0xa2a714c6330b4e 0x8f41a04e2b9282 0xc2418286d89c5b) (w 0x38c62cc86649c5f 0x27bc52a841b16b1 0x1f763ee861296b3 0x17a2719c42308ed)) (q (w 0x38d62cc8b2f14e6 0x24a2606c2a91819 0x109c5384e37805e 0x38e6552858e94e3) (w 0xd1271dc4991345 0x1da611e894b0ed2 0x21d23c6c78d0eed 0x30a2438c8710cf6))))) (q (q (q (q (w 0x25344554c29849e 0xd6c13583a49c7b 0x250414743a586aa 0x1754454494183aa) (w 0xa9c4144e3f840e 0x390e1ed84769c83 0x14d4722c427114d 0x22942e688a89c8f)) (q (w 0x392620f80428b9b 0x22aa725c4a917e1 0x371c43b4e4d85c6 0x337666e88449b8f) (w 0x464727c09303a9 0x394e15488129ca3 0x81a72ac68d1725 0x193272bc68d15e2))) (q (q (w 0x1be438e4e59926e 0x27d412b41238246 0x1414578471d86a6 0xa9c042875293eb) (w 0xc8e1c683228ea7 0x304a72dce41077d 0x20b22f9c0650be6 0x242a609c8c5010a)) (q (w 0x1f5a72ec86f06f2 0xfec27f4e5f8dea 0x39867028cc289ff 0x1bd2731c9391985) (w 0x118c29c853501ce 0x2eba048c0910116 0xb5c59c446382fa 0x23540b988649ccb)))) (q (q (q (w 0x39a63858cc29ccf 0x39ae00280070345 0x69e0028007034d 0x240a736c17d1135) (w 0xd8c4114897912e 0x1be03780d09cdf 0x1afa729c6f31ca5 0x56a194c3290d22)) (q (w 0xd52738c4d909c2 0x180446d4e7385c6 0x22440e14e7591b2 0x19c407e895a9cef) (w 0x6043804e798cde 0x1e0c431417f82fe 0x39f634886bc9cf7 0x1dfa2e5cbcd0b95))) (q (q (w 0x4042764e7f8946 0x8f45ab410189d6 0x8f4185849496af 0x12564c686c68617) (w 0x1ec21b5c39706d5 0x5b459f4e639cc6 0x1abc4814b3f884e 0x1eca357c8f511fe)) (q (w 0x8723d9cd1312fe 0x221a47ac2050726 0xc3433847e98fd2 0x22f411e88fe9d03) (w 0x3a161c98d149d07 0x29ea731ce63171d 0x2f8c1034a7b8182 0x3a261c08de09d0f))))))) (q (q (q (q (q (q (w 0x1eaa6f0c3971bc1 0x24c6614e8b858a 0x1b32746c87511c2 0x43a73ac8e11cea) (w 0x7060e081c709c2 0x2d820e3c20506d5 0x10fc2fe436b8526 0x1c6136807104f6)) (q (w 0x28f2136c3951c01 0x32f410e427b9252 0x320e1cb8c82947b 0x2c3a65ec5bd04f5) (w 0x1b74351862109aa 0x1a8464146218db6 0xb42350c3970c32 0x24dc6b64e0184ea))) (q (q (w 0x16f472c49378556 0x23fc2328d6a9cb3 0x2c644344e8f920e 0x180440b4e919646) (w 0x25664ac828a902f 0x351212aca6304a9 0xe5450e4a63812a 0x20f404288de943b)) (q (w 0x3a4e05281e49a8b 0x31a69ec4511a79 0x9f4413401b8036 0xd0e0178342818f) (w 0xd1a1a2c02f0689 0xbc1a04347805e 0x209e017894a8683 0x37da4a5c585169d)))) (q (q (q (w 0x194c0e34b4f8de6 0x1a8610286a0838f 0x41a123c0f5048d 0xcac4914107840a) (w 0x24f6379893c9247 0x1da2203c6ef080d 0xea45174769805e 0x2b0e2b78ac2945f)) (q (w 0x280a49dc02f1275 0xbc3b54a03805e 0x224e01788928ed7 0x39424d7c2e5135d) (w 0x7c46e74df78b0a 0x2cfe0f48b3e9b9f 0x265259dc02f1675 0x15fc6e949958752))) (q (q (w 0x35d62c48d749ba7 0x197265bc02f196d 0x80412c465d805e 0x30de0178c3684b3) (w 0x24239cc5890e71 0x15fc08040918b02 0x15fe3748d948203 0x19ba61ec6f31879)) (q (w 0xea449e4d958b42 0x16062c08b7a927b 0x2b0a5bdc02f1c59 0x10546324ac38d26) (w 0x37de1d88df698cb 0x20525abc02f16ad 0xec46ba48158dd6 0x242474788f69aeb))))) (q (q (q (q (w 0x134c1eb8c489c5b 0x3272624ca330986 0x168a64ecbf7004a 0x9a412b4e518bd6) (w 0x1a0c18f83e09d1f 0x1acc324864d0d0a 0x204444143e18d5a 0x20462b2858c8d67)) (q (w 0x3a562c98b750a5d 0x218274bc9cb093a 0x2b274cc8b70ab2 0x1c3c4c14e9b80b6) (w 0x263c2c7498395c6 0x7b4411498f8ae2 0x3a7e0f48cc29d3b 0x20fc47988750102))) (q (q (w 0x210a750cd73111a 0x24cc6174b27964e 0x79c5914ea38b22 0x3a9e58d85929d4b) (w 0x3a7659381e71d39 0x163c754c5231865 0x322c1f188ea9d57 0x3a6c0ef4ead89da)) (q (w 0x1c2c5014e9b83c6 0x1dc0f14eaf927e 0x3ace240894a9d63 0x20f447d8d4511be) (w 0x24ee240893a9d6b 0x1162c98a850089 0x2a1617984ab129d 0x3ade435817311d5)))) (q (q (q (w 0x326275cc5650b21 0x142c4284c998006 0xe544e948e591ca 0x2f061ed8bc093a7) (w 0x164a75dc5310859 0x3af628b87151b02 0x12dc5ad8a9f1685 0x77c5c181a49d7f)) (q (w 0x24ee155893a9707 0x2862760c4b70a89 0x306c1ec4ec382d6 0x6be2ac81ae9837) (w 0x83a762cae116c1 0x1d0c4a7874f0002 0x1d0e16b8b568003 0x2c9c42d81f31049))) (q (q (w 0xadc1e64b279d3a 0x3a760b9858096af 0x16441e586550db9 0x2e72763c5770732) (w 0x11e47214ec9863a 0x3b360c38d0c9d97 0x3b3e0cb818d10b5 0x3b46459846311a9)) (q (w 0x232c46381b31189 0x3b4e20683fa8367 0x28ba76ac3e311b9 0x38c2405c3a91016) (w 0x3b5447c4a2f8952 0xd12718cc8b09da 0x1dc43f242418482 0xc0c68047e59252)))))) (q (q (q (q (q (w 0x3e407d86769a03 0x3b5e21885469dab 0x2a92256c4ad1cfd 0xde44e04e7f8862) (w 0x226442e89c09db3 0x1c64e485d912a 0xf4c30b8b7c912b 0x3b6e0cc8e92993b)) (q (w 0x2d8276ec24f06b5 0x3b7e28c85111722 0x20aa770c68f1689 0x246e1de891b1cde) (w 0x189410282790c41 0x159458784af14de 0x39be21a85448c43 0x81413c8a6715c9))) (q (q (w 0x1892771c5651806 0x15946018ee3086e 0x65464d443798fa 0x326e0cc874a98fb) (w 0x3b961eb8453185d 0x235c46f8a891095 0x319424e4a898b0a 0x3ba626a8c6a9dcf)) (q (w 0x246e37286e11235 0x152a4a8c19912a1 0x29aa21ac435033e 0x39bc5874eeb8972) (w 0x2f863728be09cdf 0x3bb6587843b0a89 0x146454f84591805 0x26ca778c58f1ddf)))) (q (q (q (w 0x162444f4ef3895e 0x2eac587458990ee 0x29bc5a486209757 0x161c43b462195b6) (w 0x29742a445879142 0x1644236854494bb 0x16242c88ef30b12 0x160c4514ef38b0e)) (q (w 0x3bce779858390ee 0x12342428ac31365 0x158454e85929deb 0x162254ecef30ac6) (w 0x161c54e8ef3133a 0x16263708a428b0f 0x23f22c1c5870b05 0x161e47c886b1db2))) (q (q (w 0x270247cc0851275 0x21544858e5d03ea 0x66c6864907920e 0x289c1bc88c31277) (w 0x2082513c58306ba 0x4c43ed4a4383ee 0x21045f088608fb7 0x210254ec87510e2)) (q (w 0x227a5f0c82303f2 0x3b662c88dcd9b9a 0xacc4bc84810f19 0x2194411884110da) (w 0x1632779c86f10ea 0x163276ccab31db2 0x3b645654ef79566 0xf5c2598b0e9db3))))) (q (q (q (q (w 0x2a261598a889df3 0x3bee450858511c1 0x208a77ec50b1095 0x11da77fc1f503f2) (w 0x12ec2788a01146a 0x18e42d18edf16c2 0x114454f44f18b06 0x3b642c98b7509e2)) (q (w 0x280623a858289e3 0x268c2784a35913a 0xf0c47744f18b22 0x19ec6d784651202) (w 0x16f42c443c390e2 0x3974436886b0c02 0x1b941e18a3706f2 0x2b1c050801e8787))) (q (q (w 0x3bfc1e1401f8b06 0x153c2be845f003e 0x7d45ce401f908a 0x21d448588fd1132) (w 0x18f44228cdd003e 0x162623a889c803f 0x18bc6468cf1003e 0x1644282851b0c72)) (q (w 0x3b642c1859316ea 0x164200fc8ad09e2 0x324a00fc01f1346 0x21c62c184f1825e) (w 0x242c47685590785 0x21bc41c81f710de 0x23be52188409133 0x28de41c81f910a9)))) (q (q (q (w 0x208a438c8710015 0x1b946d7883f1ba2 0xfd409884fa9487 0x18d400f4ac78b06) (w 0x3b24483401f9db2 0x1b9454e858710ba 0x217677b801e8b0f 0x26e442e8d79003d)) (q (w 0x21765598590803f 0x4a43b6401f803e 0x7c28b8592920f 0x20f2646c9b9153b) (w 0x16144324a439486 0x9cc03a4c9390ce 0x36be49d85829af3 0x7c2c98dcd15d1))) (q (q (w 0x2a2a72ec6391b9b 0x2a2c4544ed986f2 0x10de21b88109def 0x26c2408c62f1b99) (w 0x14f40f081df0152 0x168c2b28b610a7e 0x160c31a896715d2 0x32346e6801f07aa)) (q (w 0x241c00549b19cba 0x7842a084769cbb 0x2ba46e68c8d0b06 0x150600f8593081e) (w 0x153440285871159 0x11cc0058eff032a 0x150405480a1014a 0x14142b3884519ba)))))))))) (q (q (q (q (q (w 0x11d42c98ae9113a 0x160c31c86350c7a 0x20446e68c8d003e 0x10dc64644739362) (w 0x26c44088a9d1b9a 0x10dc4b38472886f 0x351c487401f803e 0x212c2c2884c886f)) (q (w 0x2bc455c867088e7 0x1edc44d45418d7e 0x168a2c2c8a710be 0x2d3c45445878c6a) (w 0x230a3dbc89f1052 0x218445d88bd1db2 0x217c76c88a89023 0x1dcc4ec88af114e))) (q (q (w 0x164c28c89b88ee7 0x35ec2c9484d803e 0x374200fc84d003e 0x27a42c1484d8dca) (w 0xacc3c689789363 0x163a3c6c01f08f2 0x12c45b149798a36 0x26ca4dcc51916a2)) (q (w 0x18e42d1801f15c2 0x22644844a9d9596 0x7c565848f091a 0x1e341e189029133) (w 0x290c1598bed0172 0x1b8466e8eff1132 0x123c24684790dca 0x162409e801f1596)))) (q (q (q (w 0x160c54e863919e2 0x2b2c00f854f0912 0x21145158bfc8173 0x7c2c585830172) (w 0x7c2c5899b1596 0x2a7c2c740b99596 0x22666df801e8787 0xf0a54ec48d1151)) (q (w 0x2e4565801f090a 0x163a05cc9b71142 0x2a7c4cd43c399e2 0x137c1f98b449573) (w 0x2b2a5a8c51909a6 0x13542374c8d8c72 0x12342448c8d1576 0x2b2c05c85191366))) (q (q (w 0x4dc0f140b9803e 0x2e4450446f9546 0x2acc5d540b9936e 0x2e400f8d81096e) (w 0x125c5598c40991b 0x7dc4264d47803e 0x159c108886f1072 0x35ee00f854f0ac2)) (q (w 0x351e05c8d471151 0x215a6dfc40d09f1 0x20ee41d89010f1a 0x2a5c1b282b31055) (w 0x1ffc4ec8a290d92 0x1b8433d86b10ff2 0x1fe6300801f08f2 0x21343c6867b1205))))) (q (q (q (q (w 0x3bfc779883b1486 0x103428a884519ba 0x15842b38ab30422 0x7c2c1854f08ae) (w 0x32346a386410172 0x20ee012800a8fff 0x33723fcca090ff1 0x1fe4453485792f2)) (q (w 0x113c22047f990ae 0x24064b080b890af 0x230443981f70e11 0x6243fc8903107a) (w 0x84445589010336 0x160c3ff8bab095e 0x323405c801f08f2 0x22bc2c185891a8e))) (q (q (w 0xf2c19b8a3a8e13 0x3bbc31047f9879a 0x15945d584b7095e 0x188605c801f0e12) (w 0x2a384c99d003d 0x12bc64d8899158e 0x122424283d918fa 0x2e43108709003e)) (q (w 0x360463246218b06 0x1ffe00f85651566 0x2e431085190b1e 0x15844cb862195be) (w 0x226600f84570172 0x240600f8a9d0c41 0x229c414878d1089 0x123c500889d19ba)))) (q (q (q (w 0x1e36480801f0c42 0x380a480c12903c5 0x22643c6801f090a 0x163a3c6c8af0c42) (w 0x1e3456289b309b6 0x22643108485091a 0x1c246b3478d803e 0x2e63c680b90c42)) (q (w 0x2a22310cab31df1 0x20c477f88a10c66 0x2b6c1088d8111d2 0x211405c801f1566) (w 0x35ea384c5670ac2 0x2b6c484890b08ca 0x223a232c01f0ac2 0xb4c11b8209050e))) (q (q (w 0xc3c4d8824d040e 0xbb408682390016 0x14f425c8131155a 0x1b9427c89570a7e) (w 0xecc05c858b0b06 0x1064206841715b6 0x7c2b082111566 0x247c5148d250ace)) (q (w 0x290c3b887770566 0x8442328eff1236 0x153c00f84790dc2 0xe7c1998cdd108a) (w 0x158434f85670766 0x28d4565870915be 0x46f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458149229023189350547495),(1,220453289410566),(9,747804643539526401888490962984),(13,114910240563337),(15,1704031),(23,516155),(24,835630),(27,6789163014883785252999),(31,954875282531164297),(34,7674638260566769148044),(44,918845935957803149),(52,15717511525130361974661126),(53,1892398),(54,1925166),(55,7674552679528794251400),(56,581900130816645208529855160458),(63,13208386729564038815782),(72,963221926042033300959301853199),(78,788223404620783751),(85,981886983818403975),(87,927837191354318991),(88,117658348617879),(91,2361439975203838165016),(92,1917023),(95,370240508544743051130977787889309098033158),(96,1531967),(97,1823999081979174918),(99,1080969473349263407),(117,65289816507438526236926088),(118,87421241958547),(127,36271648864101102483046444),(128,6936839127603273488371326264623110),(131,7121258451406152687760),(145,3172948079714691530758),(154,10551947470165694996494),(156,12618090910408166268998),(162,96217938968721),(176,106115422945461),(183,842274847292006575),(191,1824007880823758854),(193,788217356501590158),(197,842259452384067718),(208,7490215850328657715346),(211,981886983952621703),(215,114852565094406981922807837),(217,7018293144695921616952871096942618),(224,56826155056903920744022156),(227,1139543762806513837),(237,517286689427102108695301729244003095109658),(255,222104838832168),(264,14228791441),(267,6494042137350315819142),(270,9335151511563211866284),(275,13355924648408021327914),(276,833262149740863630),(283,76171477216190977774125151),(288,11585037196439035527179),(289,17531121683048928624328710),(291,103366643605651),(298,837765199746654367),(300,70729023469513376347185294),(310,7121240444704224657556),(317,38690090808160015501213752),(324,53199082445646305766228104),(329,133605831155925),(330,11879440430),(333,299606879753503323454850826265),(342,1842034374364004401),(343,279799839124937236307484409873),(344,1121531013698519208),(348,63145794036037720617211347521329856569),(353,1085495067303846033),(356,1085466478122467473),(358,7084382987553988771984),(359,8855301948225745174700),(362,8634112159971199967296),(376,1378133375638200343),(380,297140974715081595626671513649),(389,264948790484262715057731133471),(401,1139543211641364653),(404,1121529912375025817),(411,136351858401432),(416,1414163272303001642),(417,1414163272303001626),(418,1414163272302936090),(419,1414162721943142426),(424,1080981022584717456),(437,9298276039463033053394),(461,1139544860908757149),(464,316947410622438425180156444710),(466,76169411027718040785748122),(467,139104060399804),(470,121510599254173),(471,9187568539678377894089),(481,14497153181),(488,222656742391880),(495,7969961829221736317074),(496,511845826933355506030479619962059104657425),(505,1040450275608510671),(508,79167052029977),(515,13577348635934797389872),(517,27506272503543844068450314),(530,79170139185167),(535,14905532195049333653533),(538,990912328303599755),(539,73450766923757856256327884),(561,316941063171404971189557518358),(567,963857741633405062),(569,963883580156272664),(570,12953313375),(575,124258908258418),(579,116562259992721),(585,134705611301043),(586,12802616916633994494044),(594,1294399),(598,34759827421229969580310534),(614,921139219441970303187357696050),(632,1094493471136538771),(635,1116998823077904536),(639,569517707998579937309006938246),(644,62476251402708055010567876863376916520),(649,136903762043084),(650,968386083359547545),(655,7933005262641651941512),(658,136903761952921),(662,136902151110809),(672,75264635376617605148704920),(687,3431499767861029175324),(694,1139531115805270173),(703,911161652310523858267926855728),(704,12765628834750780792858),(705,1294431),(706,94909310753730187271462938),(707,15436898511),(708,10671087680),(718,37783396502000237560561704),(719,1925222),(740,136347831410803),(741,297139463225581012236298698758),(742,136904834941030),(754,1914089222441812010),(758,1139547611231772898),(761,130305953980587),(765,1139516821147680944),(771,106115557187752),(772,114852675792886373519163437),(775,33853944816845430664527916),(776,37480722275684918531293224),(783,1974499),(784,8966171582546465898696),(788,869298094726357162),(809,139104932995265),(810,130307833077937),(814,63145348290971402350547985950191345693),(817,1878064824006098994),(822,106115422920874),(826,1099002567986659442),(835,40378910957826702094111176657683841050),(836,63145794043468081231188187460934246448),(837,16712081628),(843,9335174016365196017848),(845,1121515068766748853),(848,9335169527061300125869),(850,76171514204269013099806900),(853,96217939001489),(855,7626800101776696917023053826572344),(857,8486430102296889712670),(883,233105055793214),(890,213856219643910),(891,117657945956491),(892,216055242899462),(893,218254266155014),(894,213308745809960),(895,220457719136328),(896,222652312666118),(897,224851335921670),(898,224853617901608),(899,1121502422705234089),(901,3514655),(902,3547451),(903,103366643761299),(905,9187347846801613250732),(906,138553096478876),(907,65893947393870761792094364),(909,3318037),(910,8633923006042299809964),(913,136353804386393),(914,96215656964205),(915,15503441983),(917,1099011914909573335),(918,1094495120471548039),(919,3383583),(921,35561027454840503578290198560683245582),(923,139104060244156),(924,38688541092472550863355921),(927,3350817),(928,218256548134952),(929,94907281256061970101428255),(930,869298644482195601),(931,220455571390504),(932,237503102304318),(933,990912328437547147),(934,3186983),(936,1058466323049701515),(937,316936528740341710701602275345),(939,3481903),(940,1906744597028558015456429025345550),(941,3547439),(942,3186995),(946,940909693458982192140555878460),(947,309519165923766777377276010522),(948,32340979549718945017839630),(949,232760536037143348928926007322),(950,113810125013127),(951,136355885244595),(953,97025595264079704783290433),(956,2596381181641910286021285139103758),(957,3547457),(958,3187043),(959,3099395317538511470598),(960,218258695880776),(961,851266649557827642),(962,1067481769379864748),(963,224306009833544),(964,3285347),(965,3285353),(969,3023183),(970,1053962723153666195),(971,995413729243398294),(972,121508115734677),(973,3514703),(975,103367622207080622914215958),(976,1135028616763613340),(977,8633787858466026315806),(978,3514711),(979,13356005721448725102666),(980,2842911),(981,136902151110825),(983,3514715),(985,139101174177937),(986,11806479192865622130736),(987,13577884615420161097793),(988,118761216123083),(989,100949254004974105169363023),(991,100953939941841238550511630),(992,626472622208523650349258932396),(993,3449191),(994,3481959),(996,2842959),(998,5132063722038993922395282962063532),(999,3383659),(1000,267427389981714203185978359822),(1001,136903225057464),(1002,2974031),(1005,118208171483271),(1006,37480832969660159670714408),(1007,106115489955993),(1010,42041297813759991379561097946252902432),(1011,792320313167227029267520159773),(1012,8855148803289835233310),(1014,3416435),(1015,3449203),(1018,1053937981860438171),(1020,76171477090079192420417688),(1021,66498447057536491931697290),(1022,121510733488328),(1023,1121517817948725343),(1024,120410617364555),(1025,539798683541831705747122258066),(1026,1053958323832209555),(1028,37783396492988639789695036),(1029,38689094508318756245340177),(1030,38689574240771459292577806),(1031,8597218685024632193230),(1032,7707939643711617683618049972248634),(1033,38689094508322055652769824),(1034,37783101309054662612598832),(1035,316950433269073898224575283262),(1036,230906032537662),(1037,2596428236360241211622221278478368),(1038,316947410474810426097557692478),(1039,132504104632497),(1043,11142315338119512449038),(1053,109411206029450),(1062,309520072175409633879266689053),(1067,1053957225595887754),(1070,14698545352),(1080,8966090515549116219487),(1087,38689094494794762149871630),(1096,14832836817),(1097,792357796324009019919118565424),(1098,8929206034601757237383),(1099,9150639005139001606187),(1114,7896044219949998620695),(1138,8486466127797655748697),(1143,5756068777309939965976),(1146,9335151511563211907253),(1148,37783101309046414865981457),(1152,87421443227783),(1155,113810125037703),(1159,1094495120471548102),(1160,91276186993368266130579473),(1161,1892458),(1162,37782400143611082966302749),(1163,3449209),(1164,3088705),(1166,119861130412127),(1168,968389380350853254),(1169,118760209195161),(1170,102816350888050),(1171,101716906614955),(1172,227057741840446),(1173,38690090862203211029659704),(1174,316941063208429071974319644701),(1175,36574286196931022201487422),(1176,1062952872394317853),(1177,119311240405195),(1178,12359895052267089952816),(1179,316946806048807612779791245329),(1180,3547423),(1181,120409141239967),(1182,11806425149669892284448),(1183,235304079048766),(1184,1906700021514556485133593624100878),(1185,8855139778499468304443),(1186,968386083359498375),(1187,1121530463204679852),(1188,1089973925906169995),(1189,12322888959833724805134),(1190,1094477525801844870),(1191,4206091864026900660242),(1192,990912328303370379),(1193,113256610586695),(1194,14020088512500382261301),(1195,118211527385238),(1196,1906700021816972425492386522808334),(1197,102266997989522),(1198,9335151508261589835914),(1199,309513724207903388917081309210),(1200,14765744282),(1201,12886196287),(1202,1121502420356202632),(1203,13960290457),(1204,842269349062525062),(1205,16175005903),(1206,118208171548814),(1207,118208171557017),(1208,87421510426710),(1209,113811198828698),(1210,716152614698401838),(1211,87420771614766),(1212,14765711513),(1213,3481935),(1214,16175005897),(1215,139101174472872),(1216,3121473),(1217,58337607614445821954859142),(1218,102814874558598),(1219,3383643),(1220,3416379),(1221,2580767),(1222,3121499),(1223,117110606110860),(1224,87421711769734),(1225,9298028310144627409052),(1226,316932297315487604913977212942),(1228,139103053684943),(1229,16980312271),(1230,121510733422799),(1231,14765686987),(1232,16980238489),(1233,16980353224),(1234,1135039063399211201),(1235,139102986444973),(1236,106115288629401),(1237,1139531116141191322),(1238,16980336794),(1239,9003105611335123452051),(1241,14228791503),(1242,8117436689975294009492),(1243,14630510679),(1244,75264598474116210959696072),(1245,14765645977),(1246,133055739748507),(1247,1769677),(1248,2535600816705830098665558319235104),(1249,1139531116812337362),(1250,3449175),(1251,2810143),(1252,217903743633626957657296543758),(1253,136353804820632),(1254,2810191),(1255,74962293209714411527602344),(1256,1433712),(1257,106114617548957),(1258,139101174358189),(1259,139103053766856),(1260,3416445),(1261,869298644482138287),(1262,113812004135051),(1263,10268672078),(1264,869298644347723834),(1265,106114953126063),(1266,842260551291682894),(1267,213310893555784),(1268,96217939001483),(1269,120407194804371),(1270,102815008759955),(1271,1139547611231617208),(1272,869297544769192109),(1273,1139516821147631770),(1274,136905573605465),(1275,102815008776326),(1276,986391133402873998),(1277,842269348257251467),(1278,1139547611231699122),(1279,981870484633411611),(1281,708167594684214036332414230542),(1282,121510061637744),(1283,3416411),(1285,136352327803005),(1286,1139547611097399480),(1287,16644055165),(1288,1135022013384884302),(1289,1139547611231748312),(1290,136352327802993),(1291,2744607),(1292,279798327746256742143903350801),(1293,126449676312647),(1294,132504104575133),(1295,139104395731117),(1296,121508719665298),(1297,8154433764214355206280),(1298,990912328639307915),(1299,76170407012239695824789533),(1300,3481969),(1301,121510196551887),(1302,9298154428528527573148),(1303,111829881547431942942285874),(1304,1089974476467503274),(1305,8634062630277010899082),(1307,8855121781696299016225),(1308,986406530055766216),(1310,9335151511563211866289),(1311,102816753819802),(1312,1139547610761617589),(1314,118210050777247),(1315,1139547611231781052),(1316,8633918497494601515146),(1317,106115355795602),(1318,1918659564040838266886),(1319,32340684347767820887670790),(1320,91277847263391892178780174),(1321,9335174003719671251113),(1322,1139547611231748280),(1323,13651153631026661179442),(1324,118208171581587),(1325,990912328639144095),(1326,66499000725604620498452614),(1327,113643749955255696299327544),(1328,96217938935951),(1329,120407194738827),(1330,116009148301459),(1331,1117027414004408500),(1332,927828394320977935),(1333,990912328639144083),(1334,3481963),(1335,9335169527061367455956),(1336,109411771653779054783848495),(1337,3416427),(1338,103916332540050),(1339,134706416214162),(1340,87421443301514),(1341,63),(1342,9298086821201158496334),(1343,14698610895),(1344,132505916866767),(1345,1058466323049865370),(1346,282277835229570236623786180648),(1347,1139544860908855483),(1349,14020088508102268911676),(1350,1094495120471548054),(1351,116008879734918),(1352,118211393167510),(1353,136905372475561),(1354,1094495120404332698),(1355,13577366650333239574576),(1356,121510599164104),(1357,134704738697416),(1359,14564384972),(1360,968389382498336903),(1361,10671513742),(1362,16711885004),(1363,133053592002706),(1364,8929066403223441719442),(1365,1089973925570625682),(1366,1090000867967975594),(1367,118761417482447),(1368,9298280542513307254996),(1369,14832853192),(1370,136904768684149),(1371,136903694032953),(1372,139102651015372),(1373,9187577558973267247304),(1374,1121515066820534441),(1375,1914089222441615402),(1376,9335151511563212128465),(1377,9335147007963584700620),(1378,9335151511563212128460),(1380,118761685926095),(1381,14631419999),(1382,12953493680),(1383,1080970025589129360),(1384,1859759),(1385,1135043461982617789),(1386,136355885326525),(1387,134156727500975),(1388,132505916866772),(1389,16174973137),(1390,87421510361227),(1391,14362984543),(1392,133605831188693),(1393,869297544030929050),(1394,139104597270716),(1395,12953518253),(1396,1802441),(1397,139104060383445),(1398,8043492043707663343646),(1399,990912329109119178),(1400,136905573990569),(1401,79167991570447),(1402,95667175546895),(1403,1135043461982658740),(1404,120410617782426),(1405,6973675491067398676618),(1406,86441406115155582617075737),(1407,27506272503542194532073478),(1408,14765629585),(1409,37783396492988639521259576),(1410,38689094629935189986885658),(1411,38689574245281106435366974),(1412,693282995252667918627511648273),(1413,27506161805062804009533446),(1414,136903627784342),(1415,8634067138824709456076),(1416,96718677547956825762299933),(1417,9298276039463032750258),(1418,1135037413930541228),(1419,986391685037965471),(1420,10551947470165694996502),(1421,14564294809),(1422,104576031414278396255133725),(1423,32342381650910976496230442),(1424,134702725243050),(1425,86441664356061815668711446),(1426,64987548258139110620332170),(1427,711654513233231905),(1428,111225898316026438285271081),(1429,2332702436106670082195404007612430),(1430,139101174431901),(1431,228707009282110),(1432,106115422945437),(1433,106114684625033),(1434,15200693646216236204092),(1435,316946806196426614562297086022),(1436,4722789854223926706202),(1437,4722789853673566847002),(1438,118761685926023),(1439,279806791001833873330267201553),(1440,128106058088617),(1441,8486475169637500305608),(1442,9187577558973267239112),(1443,136903963369680),(1444,15906570445),(1445,842260551895752847),(1446,13208413754460270772294),(1447,13577312602188029632529),(1448,75264487703579776154984648),(1449,9187564034979104710865),(1450,1139547611231781084),(1451,106115221545129),(1452,76473745663680668939780273),(1453,129207314825421),(1454,14020628948305098539068),(1455,14020088512500852293692),(1456,9298276039463033012434),(1457,9187514494833246453960),(1458,27506272503543844001349638),(1459,139102718132424),(1460,1121530463943221474),(1461,8486470664938361307336),(1462,98416962224275),(1463,1842040971433844776),(1464,139104530301141),(1465,1085473625149415592),(1466,1745104),(1467,1058466323251216591),(1468,869297544366366874),(1469,11585037196439035723823),(1470,139104597409992),(1471,195616893917576365164294520846),(1472,98416425255046),(1473,8043618173089700036754),(1474,86441110967250403264249873),(1475,316950432973840415854866948125),(1476,26297235985448724523532298),(1477,990879339733221515),(1478,106114684657821),(1479,104576695564619044209549341),(1480,119861331779735),(1481,9003105606939157643476),(1482,66498742214450520209424524),(1483,13758603409),(1484,1053937981860438159),(1485,990912328639144093),(1486,299615645461891771489036132384),(1487,4908912642396202648349303235002568),(1488,225331384349031170608744972294),(1489,1139516821147631786),(1490,86441553801714655652192281),(1491,106114751766574),(1492,1139540462862344379),(1494,1121529914053157077),(1495,38689094494794762149904406),(1496,1139544861982597307),(1497,12952510513),(1498,100949106390483070995275783),(1499,130870942632534542473691168),(1500,4969712802281476021418593589100570),(1501,21270183513565901537836806884918157372),(1502,136902151184556),(1503,37783101309060161110409278),(1504,118761684787223),(1505,716152614832693382),(1506,225331384385924658206408327174),(1507,27506272508047443628711954),(1508,1666466560019808338),(1509,299607786669183913019509448718),(1510,198463056855046),(1511,673497714993779046120530518030),(1512,972895731106144394),(1513,86441406115155032525709329),(1514,106115557032093),(1515,1845914700889494800026897486110726),(1516,37783101318056363772248104),(1517,124526480408516941180502096),(1518,8855306451275415355536),(1519,12953518141),(1520,5756068777309939965980),(1521,132504104689837),(1522,9187460452737296728210),(1523,103916265373864),(1524,76473745650166570851860680),(1525,856719797112517883528062132250),(1526,2596428235151315392007591835336736),(1527,711653963477475462),(1528,12765709898993713274909),(1529,12953550897),(1530,66498742345067553988214924),(1531,118211594018951),(1532,104576031423286146071412815),(1533,7627077366491404415415201427030088),(1534,972895731106177177),(1535,139103053611165),(1536,87421240958991),(1537,9335169527061367455961),(1538,114852675792886373922201692),(1539,118761684885575),(1540,8929206035155875692742),(1541,132504104698001),(1542,37783101250491923128770592),(1543,76171477315286115515269330),(1544,1139544311555645621),(1545,7600923328665922953231),(1546,972895730300936330),(1547,869293696008683665),(1548,139101174431889),(1549,8523368657785053659340),(1550,8966104026352293486731),(1551,1058466873409495179),(1552,1094498968359354514),(1553,1139516821147566234),(1554,1040450275608092807),(1555,124524082079557739037982752),(1556,846779546028187787),(1557,1058449279075721355),(1558,118207768879242),(1559,8929215044004330766538),(1560,1090000317138518221),(1561,16175038676),(1562,96718677800186443045756969),(1563,38689094508320405579890717),(1564,103367400792108542938767439),(1565,12618361128035075940374),(1566,63144820480378256494233441151901745212),(1567,1058452027854921882),(1568,16175038679),(1569,1089990971021205705),(1570,8929264583050610270409),(1571,120960977158219),(1572,599233709255209296722970951818),(1573,599233709292125307270466224332),(1574,139100906021032),(1575,968361341193699466),(1576,1139544862318362829),(1577,133055068405939),(1578,9298280542513307295960),(1579,9298280542513911234761),(1580,1121523865061171353),(1581,792320315380849830561017430048),(1582,574474002033400409435051335854),(1583,616564265785070719723181228206),(1584,616564265785070719723181252782),(1585,1139547609687875765),(1586,1135044011537080521),(1587,38689906390261073732845630),(1588,134706416558269),(1589,623997044361407791259610415304),(1590,8966135553747701547142),(1591,130306826453197),(1592,9335174031209609765079),(1593,1974318),(1594,986403230916870298),(1595,1121529911972421813),(1596,9150454358104169881752),(1597,113810125045905),(1599,9335174029561080512725),(1600,134704336044232),(1601,1139544861915488429),(1602,1121530462131069129),(1603,9335169527061300281544),(1604,1080994218401956011),(1605,12618090910408166268950),(1607,83571004612695),(1608,1121529913046376658),(1609,963883580424708124),(1610,102266997989527),(1611,1094477525197996179),(1612,2140056527769685803014),(1614,139104597401805),(1615,9335169527061703000269),(1616,8966086009753687195827),(1617,128655343083563),(1618,87421443252359),(1619,8965964399367460831366),(1620,1121529362820833482),(1621,1139547609419415733),(1622,66498447197157976588845200),(1623,139104932831449),(1624,16980582608),(1625,1139544311153000629),(1626,1139544312226742453),(1627,4722789854223926640666),(1628,136903761993935),(1629,1121523865061171369),(1630,316949224232528776009641082936),(1631,711654509138894875),(1632,1892430),(1633,86441553689108172293513230),(1634,106114953126033),(1635,60753134630620230331039784),(1636,13355929156955920621615),(1637,37783396502006285545832488),(1638,117657944973335),(1639,104575551798932480008347677),(1640,1121502422772441273),(1641,693632412302975005),(1642,134155586912370),(1643,120410953375858),(1644,134154512908402),(1645,128651249983597),(1646,136349642924089),(1647,1058448728716075162),(1648,121509792718909),(1649,114852675792881974466011165),(1650,37783396483989687744757812),(1651,1058448728715903115),(1652,119853948723275),(1653,1747432393037717551),(1654,129205167022126),(1655,1824007878944710662),(1656,14832697501),(1657,96718788228419618550841369),(1658,1819489987075645487),(1659,986403780672577695),(1660,102816485294234),(1661,1094503917571219669),(1662,981904030141407378),(1663,124259378307186),(1664,139102986346675),(1665,116010960453811),(1666,79172421034033),(1667,102815008792718),(1668,1139547611231772903),(1669,1094478076094881962),(1670,103366643671194),(1671,14765645969),(1672,106114684625049),(1673,106114214731921),(1674,106115490029721),(1675,106115020071065),(1676,1094478076094660755),(1677,106115221594269),(1678,8597119583838369095820),(1679,139102986313901),(1680,1121529913046163637),(1681,5829873757557927419934),(1683,15975159617400802197518),(1684,986407629500252314),(1685,9298023808193931870364),(1686,9298023808193931911324),(1687,117658348617751),(1688,1121524415823773900),(1689,8486470663288824971398),(1690,1094498968963571890),(1691,1094498968963571893),(1692,18438037404183536125165574),(1693,8966135553749580988562),(1694,128657693171867),(1695,136349643120727),(1696,72542670466864250772357264),(1697,118210050646163),(1698,9150512881256066572303),(1700,31131758528153741401669642),(1701,38689094494803559316799526),(1702,1094495120403939478),(1703,1695846),(1704,1695856),(1705,128107534688406),(1706,8670987648569556943002),(1707,76473708734147778764562586),(1708,986404327542382734),(1709,1089992620221554834),(1710,121510062317725),(1711,14497210525),(1712,119310971920584),(1713,1139531665762648237),(1714,136903963386063),(1716,1035947225669755014),(1717,13651113095330943262770),(1718,111225898279992691517685777),(1719,129207314784410),(1720,12886327359),(1721,10603716655),(1722,4722722293080878473238),(1723,1135039056150757441),(1724,918831641232777354),(1726,13577366650333306880080),(1727,8855274911783164182555),(1728,1094495120404390089),(1729,1121502422503907485),(1730,112712559599764),(1731,96217938993287),(1732,12802463769505168965646),(1733,1909594969065898043),(1734,9335169527061367193780),(1735,842272098110234792),(1736,6826088037025628405894),(1737,102816753819818),(1738,1099011915513651410),(1739,9335142475223274987690),(1740,995415378779332754),(1741,792320314938127972792055226400),(1742,16174882969),(1743,1135026967362044060),(1744,1819518574713471016),(1745,986391685037899935),(1746,1085482419764977679),(1747,1121523315305357481),(1748,6604650535400697315462),(1749,136902151209113),(1750,1121514518809747640),(1751,120409141239903),(1752,103366643671179),(1753,1925232),(1754,1121502422637977753),(1755,8375794705195242995912),(1756,129198455382087),(1757,1103511113872875695),(1758,14698127514),(1759,972895731106586825),(1760,120960843440335),(1761,14430109900),(1762,7822360836893427728552),(1763,113260301246479),(1764,113259361722383),(1765,121510733488343),(1767,316941062212147251161759662097),(1769,827014676888993628745944915982),(1770,1433702),(1771,136355549028417),(1772,121510598779033),(1773,106115489980561),(1774,972895731106341011),(1775,9150688561780017922200),(1776,139101174341777),(1777,309519165923775795572653817873),(1778,87421711687819),(1779,1099011914439475347),(1780,1751932692720738310),(1781,136905573802137),(1782,37783101309056862575353898),(1783,14497210513),(1784,118761282838673),(1785,14496800913),(1786,10537345169),(1787,86441406191725022686732313),(1788,232750863449850680044907839502),(1789,1121529912375124149),(1790,14497251473),(1791,64683988425964372960100495),(1792,8855504605810728960144),(1793,14765621401),(1794,86744375574962615928217629),(1795,1139547061408719001),(1796,14765203601),(1797,1139547611231649980),(1798,9335174027911947329752),(1799,13872496542763753201720),(1800,891425031574052344718489354278),(1801,136902151209141),(1802,136905372565705),(1803,16711811276),(1804,136904030412957),(1805,16711811229),(1806,213862125977699),(1807,1823983689688825871),(1808,1139544311153205436),(1809,16175038609),(1810,16980312264),(1811,136905641132217),(1812,1089998668676251814),(1813,10588710347877613125646),(1814,7505115550093248009750285254524978),(1815,139104060121269),(1816,6937183316948720518830955654995990),(1817,936862535235256395),(1818,316947410622438425180424880170),(1819,227057741840443),(1820,16711909580),(1821,139103053684881),(1822,842271545871089778),(1823,1121524412400894064),(1824,79169199677487),(1825,936862535503691847),(1826,128648968003659),(1827,104580716896280868297523279),(1828,1049431081818857606),(1829,104576695600647841765384221),(1830,102816485367922),(1831,708130115142863273691581767702),(1832,15906685155),(1833,34155622684767196247613472),(1834,76473745663672971553325268),(1835,9335174031209408135340),(1836,316949224232528776009104212016),(1837,792325151194808753520040599584),(1838,932332544308953226),(1839,200662080110598),(1840,2170445636063934506370168323809294),(1841,2535566147130843135409465820684302),(1842,6604510890821396422682),(1843,8043708243427744768027),(1844,129660651740331165289259022),(1845,981871590655615111),(1846,102260688543771),(1847,8634067138824709456011),(1848,995412625906122888),(1849,1094478076094881946),(1850,7707939643711617773674649356976188),(1851,8006828266634064593036),(1852,1099011914909302969),(1853,7084400972808057208860),(1854,1121529913448792245),(1855,1121516718302814411),(1856,1094498966950027442),(1857,8855491099955487432747),(1858,139101174407321),(1859,1085473625619202216),(1860,106115422855313),(1861,136902151053457),(1862,47525012526609311545001972842673471519),(1863,1053939631262097546),(1864,708167594684214036332414230550),(1865,932332544376094859),(1866,1117010369292337304),(1867,74962256217145972794523792),(1868,8043618171438351753274),(1869,7600842272124739649670),(1870,104576031414278396255363101),(1871,86441553689107622403383310),(1872,708177872841365309530366246959),(1873,8929215044004532109524),(1874,86441664356061265778647062),(1875,13960315033),(1876,132505916874905),(1877,16175038617),(1878,6937153602757642903437406078885910),(1879,4421951569577415685875874931138574),(1880,10671538191),(1881,100949475365900790123339790),(1882,6774938895399978805198602399047727),(1883,8486484144393913065499),(1884,16980336848),(1885,12175837419852752576522),(1886,1135040711190192284),(1887,73450914547251691101208776),(1888,1094495670428688586),(1889,2292107900897335353240596280221713),(1890,9298276039463033086162),(1891,139103925969053),(1892,299615645461891771488432029721),(1893,932356183070220359),(1894,103366643671197),(1895,842258351797813276),(1896,36225641522069693489464406637807919126),(1897,1035942827086372998),(1898,133605830647955),(1899,8117553796213210980506),(1901,986402128519151755),(1902,842270998598467723),(1903,76171292771274837966119063),(1904,75264598469620857803808968),(1905,9335169527060226580653),(1906,8929291605748087439565),(1907,623997044361407779714067169424),(1908,5111783788315420822729688365031624),(1909,990912328974688403),(1910,8117553796213143863435),(1911,9335142493367700218065),(1912,1139543761397407953),(1914,1139544312092696783),(1915,14020606428656486285372),(1916,8966171583096624423118),(1917,1135024767666978911),(1918,7600743172038122463310),(1919,702640711069343769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227418886791099 0x160c23a87d30d76 0x2b7a126c01f082e 0x8de11b8acb0ffe) (w 0x10ec54f872d10e1 0x2b7c05c8ec10866 0x2702169c2371596 0x230443088bf144e)) (q (w 0x8e445786e512be 0x84422c8aad1dfe 0x14142888a9f1266 0x25842c781650312) (w 0x2b2c05c801f0b06 0x33741698adf046e 0xb4e42285830b12 0xb4c56f85190b1d))) (q (q (w 0x65c56e4237846e 0x360425b8b4285a7 0x25346f342ed803e 0x8417686f7026e) (w 0x77c0f0863315aa 0x66c00f858b1b5e 0x163a199c0b90b06 0x15242a584b31266)) (q (w 0x160c565819b0666 0x2a199c237003e 0x2e4553835b04a6 0x84412880ac873f) (w 0xe7c00480f506b6 0x36bc0ef81e10042 0x160c0cd801f0ac2 0xe7c6d144658172)))) (q (q (q (w 0x7c4ab85f90262 0xf6405c85830336 0x2e42c1819b1ade 0x152c2a484b9095e) (w 0x119456f85830336 0xcce11b83331596 0x8446498eff0499 0x153c2b085671566)) (q (w 0x160c23a889d003e 0xd6c3358b68849b 0x15242a585f90bea 0xbb42398efb049a) (w 0x2b2c0cd8d6f154a 0x160c11b83330c66 0x3ba45b1424d8172 0x1464632862b1576))) (q (q (w 0x2e4319801f123a 0x2b7c6328b2485db 0x35bc2a58c1f0a92 0x934176819b08ca) (w 0x7c2c182370666 0x18d405c42378172 0x2a40f24237846e 0xbb6098876c849b)) (q (w 0x255c25889bf07b1 0x4ac28d801f17fa 0x2a3a199c583123a 0xccc28d8bfd112a) (w 0x4ac0ef81e300b6 0xcce11b8583123a 0x13ea1cfc979046d 0x77c02d853f1076))))) (q (q (q (q (w 0x160c09589eb03c6 0x2b7c11b839f0a36 0x11c428043338666 0x7c28d812b12da) (w 0x22841998583046e 0x26dc4ce8e02873f 0x8dc1998485073e 0x3bc400f4237803e)) (q (w 0x360475f4333846e 0x2b7c05c8acb003e 0xcca00fc0b90c66 0x7c11b8acb0aca) (w 0x7e05c863515be 0x22a205cceff11dd 0x22bc453885f0ece 0x1bbc374890a846f))) (q (q (w 0xe7e228843c8667 0x10f601280210a01 0x114644f8b851051 0x119644f80831051) (w 0x11c637486eb1211 0x11ce0f881eb1045 0x20ca23acadb0b25 0x7c231887f0106)) (q (w 0x21f45838884890b 0x121476844fb9102 0x5f429b4485803e 0x2c643d48583803e) (w 0x1d6c21288268b13 0x7c21385350f62 0x316a34fc8a71146 0xe4470946e1805e)))) (q (q (q (w 0x1c265d98a8a8dcb 0x33c442581f510c9 0x1d9e462851b0a2e 0x1dde4c388071ded) (w 0x79c43d478d8b02 0x21023ffc8631092 0xdbc3b5483183de 0x20ee213801f02e6)) (q (w 0x179c2c0833f1515 0x24a453687af100e 0x1bac0178d8b127e 0x2a5a19fc01f0c02) (w 0x25f467847098e12 0xbc7328686909b 0x2b846cf4687803e 0x26e46cf48718c3e))) (q (q (w 0x21c642688709133 0x78c0c2843d0159 0x160245fc12b03be 0xc443b247a98f52) (w 0x1c07a84fe8ecb 0x137c33986bf12b6 0xd9473a44ff89a6 0x109c19f48e9918a)) (q (w 0x23be46688cb067f 0x246e437833f10d9 0x30f248ec01f1775 0x1a1a48fccf107fe) (w 0x229a4afc36f02e6 0x13e424f8979960e 0x164c108849d081a 0x15c40178471137e)))))) (q (q (q (q (q (w 0x153c44f895f1236 0x265e451887108e2 0x1dec4ec891f10c9 0x153c3a48b2f12be) (w 0x237c00f8365005e 0x247e23888db118a 0x217a4d8c8711151 0x11c42a789b792be)) (q (w 0x331c67849b990e2 0x1a0c44e8c351383 0x153c36686cb0d0a 0x2cbc4ec87490ef6) (w 0x2272500c01f005e 0x11c45008a0986ca 0x26c64dc89b110e2 0x36824dcc4990b25))) (q (q (w 0x2ed4449822502fe 0x20f41598481169e 0x18cc30688fb1372 0xd9434386cd0d96) (w 0x2424467887319e2 0x27643cd87e11362 0x24fc494895f0ef6 0xbc2a78749165e)) (q (w 0x21c44cb891f08e2 0x134c5164687803e 0x224e3d086331686 0x8644e048cf932e) (w 0x1b2c10386850d06 0x13dc1ae83950d9a 0x18dc1088acf117e 0x164c2b884710a9e)))) (q (q (q (w 0x127c2c18876917f 0x22fc678840d09f2 0x2cbc50389d91152 0xbc2a788cf0b26) (w 0x21c42388687132e 0x1a1e45188ad003e 0x15c42ba8d310d75 0xd943658679117f)) (q (w 0x276447488ef1236 0xbc2a78b2f12be 0x18cc00f868710e2 0x2d146428e1a919f) (w 0x2aec1b28b5c91d3 0x23be2a787a110c6 0x23a433c8a090d95 0x7c0178b2f13b2))) (q (q (w 0x246e20b8e1a9213 0x153c4af890911dd 0x7c0178b2f13b2 0x1a444b781c091df) (w 0x21c446788ee9213 0x3a0c41d48cf8d0e 0x23be19c88ff10de 0x173c1f7866718bd)) (q (w 0x15d445f8cf11836 0x18ec62e491f8ae2 0x173c1f786670d82 0x265e45f8cf11836) (w 0x1b2c40389871c8d 0x1e847708d9e9363 0x325433b49c190e2 0x2aea500c4fd1b5a))))) (q (q (q (q (w 0x1e8465f8b631772 0x1602504c01f0a9e 0x95224ac601092a 0x242631b890904d6) (w 0x2636545898d0b01 0x289e37586ed1199 0x1aea467c871119e 0x28b626f8ae10b66)) (q (w 0xfbc3e9866718b9 0xf6460d88bf0b9e 0x22fe31d8a2d0afa 0x13fe3d084ff1b3d) (w 0x17f405680571211 0x109c0f088a70c6e 0x14d444f81650846 0xce42a789870a6e))) (q (q (w 0x15e00f8667093e 0x9b2484cd830c7d 0x3714516c00b030a 0xd741e589090c6e) (w 0x43c02b88070d96 0xcb419784f90262 0x1f4c20689570cf2 0x1b9467888e90422)) (q (w 0x269445f84ff0ae2 0xce42a789bf0b26 0x1a1c46784f110e2 0x1aec2da866e80af) (w 0x1c343a1867089ff 0x160418587b10b2e 0x21dc453817d084e 0x1254454430b913e)))) (q (q (q (w 0x227c43b88a702fa 0x18ec447830b0cf2 0x15c43886330a9e 0x19c41938ca08617) (w 0x21b23a1c6bf0cde 0xdbc432886f092a 0x12562a78cbf1412 0x2e3245fc093111d)) (q (w 0x43c0d38bbd04da 0x255c19784bb0266 0x33c42c987d31402 0x1d0c33c8691092a) (w 0x233c19c85a315c2 0x21c418580570d0e 0x1aec48d87a0892b 0xdbc42f4909968a))) (q (q (w 0x1a1c18580571412 0xe540e0491b90e2 0x140d38bbd00e2 0x13e425d86670266) (w 0x1f4c2068957065e 0x1a4448d8cf10b26 0x21c419c84951212 0xc2c02b8687119e)) (q (w 0xcb455e87aa80af 0x69e31d891e80e3 0x223c0d3863311dd 0x236c343854f0c76) (w 0x69e43880570dd6 0xe540988a2d0795 0x221c0f685888383 0x127c25d810f0382))))))) (q (q (q (q (q (q (w 0x13e4089820710aa 0x255c196832f1072 0x164c3e98211081a 0x137c34889c119e2) (w 0x15c37581a71212 0x1a1c438854f119e 0x137c27f84f880af 0x15c451410f89a6)) (q (w 0xccc4864057915e 0x7060f58830834f 0x237c43286e912bd 0x20ec481430b91aa) (w 0x18c4315889710e6 0xce44db84710dd2 0x14641d688a30616 0x77a02bc0570a9e))) (q (q (w 0x2fe4442430b82ca 0x125615b87aa8667 0x14dc005849f17ed 0x18045384589803e) (w 0x20c61958b568d0f 0x22ba42ac4270f4d 0x127c583405780ae 0x21c648285a316c2)) (q (w 0xbc5838ccf10d9 0xbc5978a07003e 0x15bc23a4897803e 0xacc61b48cf80ae) (w 0x231443288db105e 0x31c34f48ef803e 0x20cc2de8b4e8d3f 0x23c446388eb11da)))) (q (q (q (w 0xbc49488970fc2 0x7d4477491b803e 0x23be46288651096 0x1a7c447863b1235) (w 0x13e424f88ef0d3f 0x23be2c98211081a 0x14564b3840d0a29 0x15cc2a788cf11de)) (q (w 0x15c2bb89a30ade 0x44c5038bea91df 0x399c43e8485165e 0x7c19c802f11aa) (w 0x13f40898e90890b 0x225c2c0849f110a 0x1c2c5978a07197e 0x225e00f802f127e))) (q (q (w 0x220441989ff1709 0xbc49f88970e16 0x20ba242c485003e 0x1a7c462887d03e2) (w 0x164c20684f9093e 0x23bc46789b9090a 0x15c2bb89a30a9e 0x28546eb88cc890b)) (q (w 0x225e1f889448d3f 0x268c242897d0d3d 0x3d433b448580ae 0x306c2d184fd1842) (w 0x7c2c18332919b 0x44c23188768667 0x24f44a183bc8b07 0x1dec44e802f19ba))))) (q (q (q (q (w 0x145400f802f0e92 0x18dc1ec888f0c56 0x15c24285730ade 0x246e315869e91df) (w 0x13f2477c48511de 0x281c29b849f0b06 0x7c65f802f165e 0x121448d88ef0a9e)) (q (w 0x160c2bb80568b07 0x2f8444e45839146 0x145449f87af199e 0xf5410883d3005e) (w 0x164c20684f9093e 0x32fc58248ef803e 0x13e424f88ef123f 0x153c4d18593081a))) (q (q (w 0x7c2c18057005e 0x20ca477c0570aee 0x164c434821103ee 0x23bc463856f0aee) (w 0x15c24285831236 0x268c20b8cb0890b 0x12142c1c68d0d76 0x268c02b448580ae)) (q (w 0x19cc09382e691df 0x8f458f412789fa 0x246e44f88a3114e 0x236e46f86ef11b5) (w 0x250e48186ef11fd 0x269647886ef11d9 0x2b5c2cb891b111d 0x13e4173849f0ce2)))) (q (q (q (w 0xce42788593081a 0x328433749b791ea 0x270631d85a315ae 0x19cc09380f50265) (w 0x246a093c4fd167a 0x12ec17386710b2e 0x27044478127093e 0x23bc4db88f50672)) (q (w 0x121402b854f119e 0x1b3c4be8736824f 0xb9e02b812715aa 0xce45c1812b09ed) (w 0x13c4093869515aa 0x247a278c057090a 0x1b3e451801f005e 0x233e44586ef110d))) (q (q (w 0x246e4ea8923040d 0x11e423388bf09ee 0x1eb44bd88cf0b26 0x250c4d28333084e) (w 0x233424f86cf11b6 0x23bc00f83d30672 0x12142a782e709e2 0x49c34a8ad50d26)) (q (w 0x49e02b857700ae 0x3962173c2c10cb1 0x21cc43788230556 0x1ebc29b8ccf1d6e) (w 0xcce00f802f127e 0x13c645486ef1159 0x13e424f88a30666 0x164c23c8211081a)))))) (q (q (q (q (q (w 0x153c3198637111e 0x49c31589a30ade 0x10342c9412780ae 0x15c2bb81268667) (w 0xf6426984f8824f 0x168c22e85cf0b6a 0x81c4bf8c83148e 0x1aec5788743064e)) (q (w 0x1214093868d13de 0x268a093c0570672 0x15c09384858a2e 0x49e66e83c080af) (w 0x217a173c61d05cd 0x1bc446845b582da 0x2272367ca0b121a 0x2c1c465474399c2))) (q (q (w 0x153c6b88ce1118a 0x134c3168b42917f 0x210a466c7a11b3e 0x70446dc85f03ea) (w 0x7041de47ff8ffe 0x77c44e84fb19ba 0x281c3bd853702ca 0x22fc6b88b2f0e92)) (q (w 0x2d8476f8631093e 0x146c2be862d0b46 0x1b3c2a788cd09b2 0x165c42a48bf803e) (w 0x201c24f87cf16c2 0x22f41bc8811123a 0x22ec46188611162 0xef2408c6cf1166)))) (q (q (q (w 0x1b3c44e8cdd0ee6 0x1d0e2a78d710e86 0x24144468e051d19 0x15f23b9c8e110ea) (w 0x1d0e45f863b0e86 0x7dc00582d31041 0x2b7477f42d383ea 0xb4c420800b1d9e)) (q (w 0x247442942d38396 0x26c77f8a3710b2 0x4c428181e3093e 0x236c6a182d307ee) (w 0x214e367889d0382 0x4c40f1809b0171 0x227442ccd4305a6 0x704691888c90eb))) (q (q (w 0x1d9c4298875113a 0x22fc4088d9f0e86 0x21b20e0c54f00ae 0x5b43a1c865160e) (w 0x13ec5978a070a6e 0x16223b3c01f12c6 0x77c0f18a0702ca 0x30476f8b2f13f6)) (q (w 0x7c5b084bb1b3e 0x127c3b3863f0b13 0x1b3c0e085a316c2 0x153c02b88bf1022) (w 0x77c21e89f68383 0x10f628d812b12da 0x227c457878d114d 0x227467088770b6a))))) (q (q (q (q (w 0x7042be843d0a9e 0x153c45f80571022 0x217c0f588768383 0x14446db443d913a) (w 0x1e840e084d315c2 0x1d9e02b889a8383 0xef23c6c4d316d5 0x204644e8ce119ba)) (q (w 0x2042429c48117d9 0x1b3c06087490ef6 0x702408c51b003e 0x1d9c40888939126) (w 0x704319878d0afa 0x146c43a48118f42 0x146c44948759b3e 0x1d9c40888750ffe))) (q (q (w 0x1e840e086330f1a 0xea46cd41c19146 0x281c5f887429023 0x13ee00f84fb165e) (w 0x14dc0b281df0ee6 0x1d0e00f8b2f140e 0x21d64e78b410cb1 0x2c841718d93061d)) (q (w 0x78c5cc820706fe 0x1d0c5078772861f 0xb1c165830f164e 0x146c5c8810d10ea) (w 0x12ec0608be31b3e 0x2d8422b845d093e 0x187c447878d0afa 0x1e842a786310c5a)))) (q (q (q (w 0x3b12086c1c10ece 0x134c28884f90b6e 0x2a2c1ae8db0861f 0x1f3c09888070016) (w 0x165c2db87a70a06 0x364a3a1cd4316c2 0x13dc1e485e70472 0x1eb43b9c35d14da)) (q (w 0x1d0c24f8535123a 0x22a444f8601084e 0x146c2a788af114e 0x1d0e00f830f1b3e) (w 0x1dda0d3c471034d 0x109c58e87ad0ee6 0x217c44f88770c02 0x1d0c45788a71152))) (q (q (w 0x153c1878d9f0a36 0x129427d430f834e 0x2d8424f8589115e 0xc3c2d1878d0c7e) (w 0x1e842a7810d034e 0x43645181c10ece 0x332c1e8842f0d99 0x170c2e286850d06)) (q (w 0x32f413d892b10d6 0xc3e00f8929100e 0x229441484811cb1 0x7c14e8207058a) (w 0xf341e48ae706fe 0x3042a7830f0622 0x22bc28288a9113e 0x69c2be8445115a)))))))) (q (q (q (q (q (q (q (w 0x704315889b1b3e 0x434319878d00ae 0x2fc443e410d8f42 0x1e8444c41c190ca) (w 0x2042187c10d0a32 0x336c45444719302 0x85a27dca270d8e 0x43c77045898402)) (q (w 0x1e841878d9f0a32 0x363a086c10d0a32 0x37741ef410f85c6 0x1d0e6148ca6861f) (w 0x43e1ab810f06a9 0x1dce00f87a903a5 0x25f23bbc94d1491 0x1ea60868cf1075a))) (q (q (w 0x3b323e7c18712dd 0x146423a48938706 0x1b1c594859c88eb 0x28a4536880710aa) (w 0x14d41bb87ad130e 0x7c3008427123a 0x15d41d68c1a8b3b 0x167424f86c78ae2)) (q (w 0x230c45888bd1182 0x16a42a788b31176 0x29b442a459d8d9e 0x109c29a88a90f5a) (w 0x227c45788a7003e 0x1b1c24f854f0b2e 0x8e472287588d8f 0x7c686835714d2)))) (q (q (q (w 0x227466e89949133 0xd24033816300ee 0x22641ae81bf037a 0x63410982031626) (w 0x31741048c15004e 0x105c20c80c70b72 0x1b3c2c984790422 0x18ec6b8888f113e)) (q (w 0xfbc28086c70ae2 0x1d0a013c3ad19e2 0x16720c5cc290316 0xe7c0868057004e) (w 0x14644cb40278f52 0x25321cfc5710aea 0x25322cec677167a 0x6361a98357031a))) (q (q (w 0x22344428855110d 0x11c62388a8a8d8f 0x228c086839f004d 0x28fc1248206804f) (w 0x8ac4c2877706ae 0x1b3e1c183cb0792 0x25142c983371b89 0x8ac2ba8571075a)) (q (w 0xf2c1e486cf07ee 0x43431d889b0706 0x4341cf8057004e 0x11e41d68592804f) (w 0x14d43d68a290c8e 0x22e421386010b7a 0x22ec46188bd1182 0x7c0d3854f1166))))) (q (q (q (q (w 0x3b344b189788c8f 0x191c0d3854f113e 0x168c5708b61093e 0x15c08687a9004e) (w 0x240c66588fe8d9f 0xffc10c86cd0d96 0x33c410389d9160e 0x304597889f10e2)) (q (w 0x153c1ae83870716 0x2b845b0849f034e 0x1b3c1c3c01f0b46 0x2b845b0849f0c8e) (w 0x15c3d480270b46 0x5bc4f1438b821a 0xe2c1e583c90c7e 0x2d8424f8647070e))) (q (q (w 0x1ea401385a315c2 0x5be4518057021a 0x14dc4c3880709f5 0x19e4335835502ca) (w 0x2cf44a2849f0a82 0x7c2d1818b07e2 0x19e424f89b08317 0x105c20686bb09f2)) (q (w 0x153c0c5835d1c36 0x7c28c8cf10aea 0x301c235418b915e 0xe1e00f8427160e) (w 0x226c44f818b0c7d 0x1ea4013816f00ae 0x35dc468418b821a 0x1ea40c5838b944e)))) (q (q (q (w 0xf2c4f1863e8317 0x226c690818b0706 0x5bc02b810d0f52 0xf2a013c0270b46) (w 0x9c451405793c6 0x1eda0b7c637004f 0x22946fa818b8b7a 0x24a43f08771024e)) (q (w 0x220a27dc01f0552 0x84472c883503e2 0xaa427d859308f2 0x22b400f81a71152) (w 0xd7406383ba89f7 0x1f3c76689b919ba 0x33c41d6857109f6 0x7c0d389290ee2))) (q (q (w 0x1d9c6b8888f113a 0x9c0b787a90c66 0x30b44ab44fb821a 0x164c567822b066a) (w 0x26e41e58c2b0792 0xeb467884fb0706 0x4340b78767004e 0x19ac1ad44fb8f52)) (q (w 0x103405684f904a6 0x386c4dc81df0042 0xe7c0c38d0711d2 0x20a229bc51919e2) (w 0x44c43b889d1b9e 0x8443e989570622 0x7c67885711c36 0x18ac29b838b111e)))))) (q (q (q (q (q (w 0x9c27d876702de 0x7c45c2438b821a 0x17f424983528a6f 0x371421f827504d2) (w 0x30ac1e58e1b1212 0xe2c1c1847500e2 0x15c4013876702de 0x1464086839f0aea)) (q (w 0x1c4103402789f6 0x59456e8828821b 0x16042ce808510ee 0x281c24f8387163a) (w 0x1b9c5978b0712f6 0x217c453889d0de2 0x168c24288a3115a 0x18c46b8888f0c5a))) (q (q (w 0x227c01387670a9e 0xb4c093416f803e 0x393a169c515184a 0x24e4169887703d6) (w 0x44c29a87b10ef6 0x306c280849f0976 0x268c24282a907de 0x229c44e88a9084e)) (q (w 0x35c444788a310be 0x15cc3b3854f0c76 0x1a7c44f80270ade 0x19da169c01f02de) (w 0x26e43db4387861e 0x16f4373838b9452 0x22b4452889d1152 0x1a7c01389a3090a)))) (q (q (q (w 0x30400f82d302de 0x214c414416f8ece 0xb4e28a89b919ba 0x24c661838b0e69) (w 0x16f415482d310ee 0x227445489a3090a 0x228c456885f114a 0x223c44f869f0ae6)) (q (w 0x5bc319862b0c6e 0x145442c42d3804e 0x216c0fb88248717 0x844239838b073f) (w 0x15cc4d184850b26 0xb4c44e80270ade 0x5bc31b8d710ece 0x2a0b7c0270aee))) (q (q (w 0x2e8c1aa824f1cd6 0xb4e1c284bb0cd6 0xe145688c1100ad 0x87451e8c7880af) (w 0x7c494438b870a 0xe2c34a84f6887f 0x9a23ac62d070a 0x2b3c27b44939346)) (q (w 0x15061e9851509f7 0x4cc3358e6b06a9 0x16e22cec3850716 0x84c51e84170cce) (w 0x225c49183cb0b26 0x140425d85410b3a 0xfbc31d862d1836 0xf4c54f89b907aa))))) (q (q (q (q (w 0x145427b4213870a 0x200c5d1451587a6 0x2a7c4be459d870a 0xb4c1c345b987a6) (w 0x16e431f891b0716 0x84c2d18c110a2a 0xe1424983d3153e 0x84e013816f0ece)) (q (w 0x17ac5d186691761 0x7c58242d38bee 0x22a450c88288927 0x4cc28083db10ee) (w 0x12ec6ab81651cd6 0xe14593889f070e 0x17f21c3c2d30c56 0xb44700824b0e2e))) (q (q (w 0x15041c389230796 0xe144d184851372 0x84c169862b0c6e 0x84e013876702de) (w 0x6321c3c38509ed 0x225c1e589a904d2 0x2ffc2bd84751662 0x30441c3418d870a)) (q (w 0x5bc109818d0b46 0x260a0c6c767004e 0x225c1e589a904d2 0x13da1c3c3851662) (w 0xe1c0c682d31822 0xe14109857b17fe 0x5be013876702de 0x5ba0c6caed1109)))) (q (q (q (w 0x160a0b7c7670182 0x8ac5ac42138a32 0x9c109816e85a7 0x109c6c48534804f) (w 0x11cc1cf416f803e 0x2d0c3c68b9e8427 0xeb46224387804e 0x7c0e8439f99e2)) (q (w 0x75600f81d483a3 0x74a239c01f09d1 0x7c0eb41d3803e 0x11d600f853883af) (w 0x13b2274c01f0a69 0x7c27744ed803e 0x13ae00f84ea89df 0x119a28ac01f0a75))) (q (q (w 0x7c2344467803e 0x11ae00f846a88d3 0x1de229ac01f10fd 0x7c48a4539803e) (w 0x150600f8b028a77 0x24aa2bdc01f1645 0x7c3a44583803e 0x17de00f88188b73)) (q (w 0x24fa2fec01f165d 0x7c3734647803e 0x19a600f8b3a8ccf 0x197234fc01f175d) (w 0x7c5c3465d803e 0x1b9e00f8e368d9f 0x333a38bc01f1259 0x7c5df4743803e))))))) (q (q (q (q (q (q (w 0xe8600f83a08e93 0x30ea3b3c01f18cd 0x7c61b4779803e 0x1ea600f892e8f1b) (w 0x1d623d8c01f0f7d 0x7c5014759803e 0x1f3e00f88088f7f 0x1daa401c01f1671)) (q (w 0x7c6f1476b803e 0x206600f8d8a9013 0x76a429c01f1bd9 0x7c40a41db803e) (w 0x216600f8c0c902b 0x37e2409c01f1025 0x7c71a4871803e 0x225e00f8d4a90ff))) (q (q (w 0x394a44cc01f196d 0x7c4ac48b1803e 0x22fe00f8cbc9173 0x24da40bc01f102d) (w 0x7c4a048cd803e 0x23a600f8eae91b7 0x3a92477c01f1d59 0x7c13d4903803e)) (q (w 0x202e00f880a84f7 0x38c20d9c01f0365 0x7c72c4905803e 0x118e00f84629213) (w 0x1f92486c01f1c9d 0x39a4323401f803e 0xe1e55983868fcb 0x1a6a48ac5d51975)))) (q (q (q (w 0x1a9448a469b864e 0x194c10185d5065a 0x227437688ae8bab 0x246e3d284ec8d4b) (w 0x1632158c2b11725 0x1aea48ecc330a42 0x1484347891d0ca2 0xb22328c8ab1866)) (q (w 0x2c5432c42c38586 0x13ba164c2010456 0x187c5c9491d87c6 0x247e346856f0aca) (w 0x146435d85d31345 0x218248fc68d123e 0x22dc45988bb1cc2 0xac450e8d9e9253))) (q (q (w 0x187c5708ab3004e 0x1a9448a897d0c5e 0xac64558651123e 0x1a4435b8ae7040d) (w 0x1a9430f8a931726 0x146429088ab123e 0x1ff248ac6510562 0x1ff448a492b8a4e)) (q (w 0xac632882b10a4e 0x238446a84a90381 0x374c47341c191a6 0x252c4714651884e) (w 0x1946233865111d6 0x17ec1c283271461 0x239e37588a88ffb 0x1ff41228bbd0bf5))))) (q (q (q (q (w 0x245604181d48ffb 0x2252496c08103a9 0x2f0423448958042 0x24de2b28c42925f) (w 0xcc21cfc567073d 0x8f43ac493f8612 0x2d444d94759884e 0x174c64049418912)) (q (w 0x11a24a2c6c10d7e 0x354c2ed49578126 0x25be0b581d292b3 0x2044bcce2b03a9) (w 0x132c073877e9303 0x5c10d8d3881cf 0xa3414580df009a 0x24e43ad81d503a6))) (q (q (w 0x1dec1e083bf05ee 0x51c06e81d0802f 0x224406c40dd822a 0x32c0e4411582b6) (w 0x132e49c85b88197 0x1dfe2c7879902b5 0x26e23ccc19719cd 0x116455649838a52)) (q (w 0x1dec4038c3c930b 0xbc1b285b9087e 0x26403749878dda 0x22c61d488b080df) (w 0x2442334c23d0cd1 0x24460e58d730556 0x119a3e4c7c908cd 0x273461c47938f26)))) (q (q (q (w 0x18d469e49959296 0x34b42c4499788ee 0x12a424945899a56 0x5f40b68e7a934b) (w 0x26de25485149363 0x2706138827701b1 0x273644e86f31151 0x184a4e7c6f11159)) (q (w 0x24e40e949fb9cbe 0x2d4c2c6479d8f3a 0x18b45a1838715b2 0x273c44e4a018c5e) (w 0x9ae1358206939f 0x13aa501cd931461 0x1ebc2c049c7938e 0x273c2488aa49413))) (q (q (w 0x99c13083449417 0x285666e889c941f 0x327a50cc5651895 0x16644534a278ae6) (w 0x282c6584a2d914a 0x273e4e689cf0d4a 0x163a505c2110b21 0x26e47124a358aee)) (q (w 0x28ee088815a946f 0x3892407c80f0d75 0x18ac5874a4392fa 0x1a944e78a429513) (w 0x2e7c25f46a5939a 0x1e763ce8466897f 0x119a4e6ce0d0cb1 0x153c4bd858d08f2)))))) (q (q (q (q (q (w 0x109c0e987730e6a 0x2a3e21f8c26939f 0xd1254ec08103a5 0x12a42774aad9316) (w 0x2b2e0fc880a958f 0x1afa56fc62f113d 0x2fb2576c6991b26 0x28a43334b038552)) (q (w 0x142c08c84ea960b 0x2c4e159864a960f 0x2bf24afc55912bd 0x1e942774b1583de) (w 0x198e33185fc963b 0x16e258fc3831bb5 0x2afc3334b23976e 0x36746788eaa957f))) (q (q (w 0x2ca60628e76964b 0x28ea088c4e10221 0xd5a51dc3d5082a 0xc9c73e4b2f8706) (w 0x1aec49f86c09673 0x2cee19383c6927f 0x2cd25a0ca6d0ccd 0x2cd630086eb087e)) (q (w 0x268a5a7c19b1359 0x280a5a8ce091306 0x2d4e1348275148e 0x2c0477c8ae907b1) (w 0x1a6410e4b579a1e 0x2c8436c4699840a 0x1e6c3234b598712 0x28fc30a87f496bb)))) (q (q (q (w 0x2afa30ace2f1b26 0x3ec26047f5884e 0x1c72260c4d30a7e 0x814315861f1d02) (w 0x1edc44e4abf85c6 0x12a421385148f6f 0x228c44f88a716c7 0x22145b1888896d7)) (q (w 0x163a444c87d1102 0x297c4524b639566 0x1eea52fc8ad0dde 0x11ec3c347bb96ba) (w 0x249c1e44b8388fa 0x246c32349278796 0x29325c3c3e31237 0x884007826305f6))) (q (q (w 0x5241e080dd028e 0x125c559400f83aa 0x15140d0854881bb 0xdec1be86fc8343) (w 0x2d1c28c83868443 0x3e00783bc84c7 0x93c114805b06b5 0x1a944b185fc85f7)) (q (w 0x14ee0f5853a8783 0x228a2a2cb410bd1 0x94c5544a4d8272 0x9e43c247998f32) (w 0x2aa637586468f0b 0x35c06c805300e9 0x1e4e3c9864a9683 0x240ce88051465))))) (q (q (q (q (w 0x2cb451f8926971b 0x2e460c3838f06ae 0x164245cc0811171 0x35041e54b998aee) (w 0x2a625cfc56f0422 0x2a660ac815d083a 0x2eae2918529190d 0x234a5d7c09308d5)) (q (w 0x237446c88d7145e 0xaa454b48d391aa 0x33c45cb8e3891b3 0x2b1e1f18ac691bb) (w 0x32c202cc45500b1 0x31fa22ac99b1972 0x358a5d9c9b31972 0x26121c6c573071a))) (q (q (w 0xea444e4985889e 0x2ede3528647176b 0x234648582a911a1 0x752485c3791045) (w 0x132c09a4bb98232 0x132e4e8888e826b 0x11a25ddc62d1151 0x26cc70d4bbf8902)) (q (w 0x109c4894bc1913e 0x102620480fe97c3 0x22aa5f5c2bb0799 0x13d46b44bed992e) (w 0x2fe631e888e89eb 0x2ee25fec68d1479 0x208c42088670102 0x75445a896f10b6)))) (q (q (q (w 0x21060b588b89047 0x365a42dc6e911bd 0x32243128867840a 0x136c7778ea28c4b) (w 0x79245ac58f1d72 0x173c4eb4247848e 0x2ee601b800a9173 0x20b25ffc49f161d)) (q (w 0x84c431887b03d2 0x301e346866e8427 0x2b0a55fc631157d 0xec44864ac387ae) (w 0x25462b18950921b 0x2042370c6ed0dc1 0x2ef435246ed8de6 0x2c561d58b149023))) (q (q (w 0x3b924b7c02f12dd 0x28947374bbd88ba 0x28965128eec981b 0x1f9a41dc5591075) (w 0xec446d47e7805e 0x30461ea8ee091b7 0x11c2231c02f08c5 0x8cc16444718dd6)) (q (w 0xb2601787588467 0x25e23acc3b11301 0xeac29d43b18762 0x185610286148a77) (w 0x2d4a4bcc4191475 0x14ac5d5498184e2 0x188e31286229477 0x2422312c6eb102d))))))))) (q (q (q (q (q (q (q (q (w 0xea472d48178dde 0x1e6600487989213 0x5a379c6f31605 0x1bc400f40178756) (w 0xeae37783e0803f 0x18e401484f51bdd 0x123c050847703c6 0xecc35283be87c3)) (q (w 0x13d601484f4877f 0x1a92378c811034d 0x1bbc45f48118c0e 0x1abe4a186ae917f) (w 0x1bca4a1c58b1ddd 0xbc47443a98752 0x17462e885a28de7 0x119a474c19f1db9))) (q (q (w 0x249a581c165188e 0xcdc4f84b539a2e 0x18261b6860893e3 0x23025d5c19b12c1) (w 0x35fc377887302d6 0x1bbc41c4c158396 0x13445444c1b907a 0x2a2675c8c330922)) (q (w 0x23ce47886e911e5 0x307e2ab855307a1 0x309641f86e91079 0x21d2613c3931965) (w 0x9e450f8a1d0e2a 0x230a160c2c10796 0x11d250ec8c10dd2 0x12a452b47c98f92)))) (q (q (q (w 0x30ae440888b1853 0x20cc4768eb311d5 0x1a8c51e48e391c6 0x269c1cb856f0796) (w 0x21cc377886e91d7 0x22f437788c0985b 0x22f65ae8eb28ddf 0x21e227fc68f09fd)) (q (w 0x2ab43df48799252 0xb9433b47bf93fe 0x73423346778976 0x24a638581d2839b) (w 0x2ab6705827916a9 0x20923eac7d508cd 0x21ec61ac8870566 0x30e624f8bf0986f))) (q (q (w 0xe6a61dcddb111d 0xb946f3439b8d2a 0x312e1f1847285cb 0x316e2a58d5b0a99) (w 0x37ba217c2f7085d 0x1c5424783e11ac2 0x143c18b829a98bb 0x104075429b8a1a)) (q (w 0x3ae2928c588083 0x3072286cc4b1149 0x1a445b4450f8876 0x2cf421d8a5c8d23) (w 0x229252ecec1096e 0x22b24a9c47312a6 0x2da645488a5080e 0xe3e1c2838f0ffd))))) (q (q (q (q (w 0x58a60ec1911b79 0x126446e4c5989c2 0x260c42e4c5f9c36 0x28d45748a9a90bb) (w 0x2a7c6f84a9b8aee 0x204a633cb971b86 0x25ac1c34c35986a 0x24d44a54c798a32)) (q (w 0x268459349358b7a 0x36404b807498fb 0x81c108823101ae 0xaec5f589d50726) (w 0x15cc2b785771bb6 0x32045a887fe9903 0x3a141034c818aee 0x84c646c9d51062))) (q (q (w 0x32062bb8c81164e 0x81c1c98325079d 0xf3e1098b2705a2 0xcac58d80411345) (w 0x15cc2b785770406 0x9c35088ea8083 0x21ca350c2050aca 0x21bc4358c2d126a)) (q (w 0x233c49a888a90d7 0x21ac0f48883110e 0x21940f4887c90d7 0x2196534882910d6) (w 0x2192435c4790b25 0x1a84450886b17e6 0xe5c58d8bdd065e 0x84c4478041079e)))) (q (q (q (w 0x15cc2bb8b2718fa 0x1c8c52f42139902 0x1a8618889a9079f 0x176a36fce270dbd) (w 0x229a32bc4170cae 0x22a442f8829167e 0x15cc2b78d3090cb 0x164a437cd1f10d7)) (q (w 0x21be100886f0cae 0x9d4439ca471155 0x18cc3d848eb84e2 0x20a42408085167f) (w 0x12a43a187ad12f6 0x2f7645188a9111e 0x22a441480851d65 0x1d0c3d6897b114a))) (q (q (w 0x227c5ee88a30952 0x153c447885f08aa 0x194c68f85650aee 0x1eb647582b5057e) (w 0xc441dd843f0ee1 0xbc437829d0d82 0x217c352889d06c6 0x1eb63d68d1f0aee)) (q (w 0x9d4523826910cd 0x22843d6889b04e2 0x302419989a284d3 0x9c413a8a4704d2) (w 0x9a668f85650ade 0x15bc13486a30db1 0x81413a82711a3e 0x9d455c802684eb)))))) (q (q (q (q (q (w 0x9d668f85650ae6 0x35f2199c42708cd 0x32fc43046a38c02 0x287c60d47ad82da) (w 0x1eb445b486f9bc2 0x7a443647ad93fe 0x9a427b486d906e 0x23ae10283970796)) (q (w 0xfe162803f1681 0x58a4ffc68d15e1 0x1c2c2284a1f8832 0x8f444c44518c8e) (w 0x2d0666288289573 0x13da5eec3991139 0x39b44514bf38732 0x1a9461a887a98fb))) (q (q (w 0x1bb4454496392c6 0x2c4e2408b12986b 0x9a640c2a90c95 0xd8c44c4a95952a) (w 0x196c62b4c9382e6 0xd5c171892698af 0xc9c0b04c9786aa 0x27bc4ff8be682c3)) (q (w 0x15e47104be79c16 0x326e73c86be8af3 0x11aa650ccf10b21 0x12dc5fb4ca78f36) (w 0x2fde4a68cde896f 0x2f9a659c9831565 0xdfc7394aad955a 0x32de1bf8d0a97cf)))) (q (q (q (w 0x32dc10382d314a5 0x8d611a8e4894a7 0x227441481f110ed 0x32ee582864c996f) (w 0x32f61538081002d 0x20cc41e8c29107d 0x20d451788369853 0x22045178884997f)) (q (w 0x32f42dc4a2f9106 0xfb401c8420997b 0x3dc0798a828073 0x382422f8b1a87db) (w 0x82c66544218b26 0x2d8e4c18b629507 0x11d20e6c1cd08e9 0xaa45474cc78f5e))) (q (q (w 0xdae1b58b3c999f 0x7725adcb5b153d 0x232a66dc185012a 0x164a66fc8370566) (w 0x36fc5a14ce78a32 0xf6427f84f89a17 0x166c3b344ff8a26 0x1c0458587bd0cfe)) (q (w 0x1b0a214c429084e 0x2c142bf4235846a 0xabe2e182ae8cff 0x1f6c6f28a590015) (w 0x163c5808aa48d87 0x296670989268fb7 0x189a3acc2ab0eb1 0x175c313c6590c56))))) (q (q (q (q (w 0x14ac4914b05858e 0x9dc68e86589a2f 0x2acc7554d1d84f2 0x38545594d1f9b3a) (w 0x343a691c68b0ac6 0x9340054d258aca 0x112e2258610849b 0x219a308c18513d1)) (q (w 0x10d40054d2b848a 0x142c00f4d2d9dd6 0x7b448a431d863a 0x34e62b2854a9a63) (w 0x250bca170665 0x209c14782f3054a 0x1cd44c48757068e 0x8f40eb88710e62))) (q (q (w 0x5e40ba86f88003 0xa8410780010e9e 0x8f41d888db054a 0xb6c25386648003) (w 0x1f5c3ec86f50f02 0x88c32286130fba 0x1014025801504ca 0x1d6c03f828f112e)) (q (w 0x1fb433387c50b72 0x16642a284470bfa 0x153c1108b5e82eb 0x5424f85490dea) (w 0x2c1c0b2816902ce 0x1e9418f81d103aa 0x15040f388071272 0x10fc2dc86471236)))) (q (q (q (w 0x129428288a310be 0x59e1b787ce802b 0x1b720b4c67b1669 0x268c64f41798696) (w 0x2b642588d0a841f 0x284a110ca810b1a 0x2aca150caad10d6 0x1d9437042a59b02)) (q (w 0x166442a42db86ca 0x23ac5768206863f 0x1c61c28a5900e2 0x2452152c2a5004d) (w 0x1272253c083125e 0x12c622b8ee7126e 0x395c64d8c830b45 0x184e6fd82a10d1a))) (q (q (w 0x22aa370c6f719b5 0x34d445546f98bda 0x1d963e6821c8e9f 0xaf41c286370439) (w 0x1e041488b208f03 0x1d923c0c2b7040e 0x1ff450182510c62 0x15c1c28781078e)) (q (w 0x198202bc0571a56 0x1d644194251945a 0x219a3acc88111da 0x1d961028385124e) (w 0xf241e5898109ed 0x1dfa3c0c205070a 0x3a9c4d18b1b0832 0x15943878e6b0276))))))) (q (q (q (q (q (q (w 0x325c4d389270aee 0xe343b28205070a 0x4a44bc47cd8f02 0x3a9c0c9894d1346) (w 0x325c493878106a6 0x1f345c889a71b62 0x1d941028385071a 0x17b42f88a528327)) (q (w 0x1a34523821d1a12 0x1d963298193070a 0xe143b289271461 0x1d9417f83c88ecb) (w 0x29641a94765870a 0x21da3b2c3850eca 0xe1427d43b18762 0x13da3e6c76500ae))) (q (q (w 0xe143e683c90c2a 0x87202bc76500ae 0xc247178d930bde 0x15c60583c909ee) (w 0x15e3b28193070a 0x87230ac635113d 0x1d9638e87c10606 0x12a4427850b11e1)) (q (w 0x15a277c4ed09de 0x15e1c281930fbe 0x64e2b88adb1c35 0x1f3652184851881) (w 0x15943178a891485 0x1bdc01080ac8faf 0x4da3ecc1df03c2 0x1f640558e9b01e6)))) (q (q (q (w 0xb2c36a86588157 0x146c13a47df9816 0x8ac103878104eb 0xf241e58a0305c6) (w 0x328c1c280571746 0x18a2171c2390d4a 0x21d416382071022 0x2a7c56d8c4108ba)) (q (w 0x145c28881a717c6 0xb8c11c86a50a32 0x19b633686a48c53 0x81c16382330799) (w 0x1a940d38be30cda 0x207c352466d8b16 0x1ff647388ae8f03 0x1a941e687818f02))) (q (q (w 0xb8c3c0481185c6 0x1e1432c86f08f03 0x1ae43c083cb0702 0x19b42c586a51022) (w 0x19b40b0823905c6 0x19b617182390d4a 0x1ae645686e9115d 0x1a941bf83c9064e)) (q (w 0x23f404289948de3 0x23ea3c0c4791422 0x1ba446f8d45132a 0x2c3c45588f30f02) (w 0x126c2688293184a 0x164461989cb08f2 0x18b419585a30c5e 0x69c3208be3040e))))) (q (q (q (q (w 0x69e35288a10a0a 0xcb43fe8e870d49 0x18a433686f1034e 0x1ff2149c2e30d4a) (w 0xf3417186f1103e 0x2382149c6a50526 0x2140b7462990b6 0x2b8445584a90c52)) (q (w 0x2b6c2a78c2511e6 0x163c23c849b01ba 0x2a4c31685a30b26 0x81a06ec96b0d4a) (w 0x3743528be30de2 0x37614982e3114e 0x25f40b7c62d070d 0x25ac06e88a10b1e))) (q (q (w 0x1bac41c40dd8526 0x3743fe4293907e 0x221a06ecca305c6 0x207a171c88d0dd6) (w 0x1a941e486a505fe 0x32545b6895a870f 0x19b61c387fc8c53 0x1a945fe8e1305d1)) (q (w 0x30b40f488408dd7 0x3bc103826d10de 0x292c17f822b01f2 0x1bac37788cf0792) (w 0xa7406e86a50dc6 0x26a2136c66d070e 0x15c1e484f704ea 0x314c18742758d4a)))) (q (q (q (w 0x13c45fe8dab0a32 0x9b402b8a3d0606 0x9b633683870d4a 0x15c6d5851900e1) (w 0xf2417f862904ea 0x1c633686a504da 0x1c4136c3cb0d49 0x9d61ed8e3280e3)) (q (w 0x37f4108852b0089 0x16442b9803e808b 0x1efa1c3c6a50422 0x1744603466d83d2) (w 0x262c54e45d194aa 0x305460d8b270682 0x1eac1c388cf0dde 0x2b0c0ef82071a22))) (q (q (w 0x29d417480f501f2 0x1ff41c28399072e 0xb5c06e86a50dc6 0xd06038830106ba) (w 0x1bbc60d8b271081 0x17440ac88cf185a 0x77c10382c5045a 0x3d407c80fd01de)) (q (w 0xe141cc8a7505d2 0xa7418080dd0dc6 0xd0413886a5078a 0x181a1a0c7fd00e2) (w 0xac432d82e91526 0xd0403883010d4a 0xe1e59388228563 0x1522158c2b10d71)))))) (q (q (q (q (q (w 0x77c43b45d18aca 0xe1453a80f901ea 0x1bae15886a500e2 0x22dc459897b0665) (w 0xe1c3df87351176 0x138c2918a9f164e 0x1b8c56d89a30d26 0x1234248847901ba)) (q (w 0x16421c3c49b092e 0x168c33784e38da6 0x3bc1ae83870c5a 0x3d40ef86eb0ba2) (w 0x29d407e839901f2 0xac41a0838505d2 0xe1e03883010d4a 0x168c3378da509c5))) (q (q (w 0x3f40ef83870c5a 0x29d417480f501f2 0x1a941a082b1070a 0x1ae2038c0710602) (w 0x2b7a158c6a50a5a 0x217c45182e99076 0x229c4578bd51a46 0x1a9406e86b9065a)) (q (w 0x21405588788683 0x1a2c38a88b318f2 0x218474c81f30c5e 0xcb46918207072a) (w 0x2874461882b108e 0x1a9437183050682 0xf3415885a904fa 0x33441e642b18d4a)))) (q (q (q (w 0xac635c86a50562 0xac6158862d1149 0xf341d983410f05 0x69c2ca43058d4a) (w 0x80411983a31882 0xcd468f82c0834f 0x80635281a7040e 0x14b45498d1d040d)) (q (w 0x2b341e683050402 0x806158849b0d4a 0x1772119cacd0d49 0x196420f862d0a5a) (w 0x81c13c8d1d1382 0xac4119849b0d4a 0xf3454981a684f3 0xac4119849b0d4a))) (q (q (w 0xd0446041a784f2 0x80437483cd1526 0x1a940d3838304f2 0xba442f41a784da) (w 0xf241bf83911136 0x22bc69183271146 0x3740d388a7103e 0x1c720d3c6b90d4a)) (q (w 0x71c38e4201870a 0x9e63ea85e68467 0x1a9465a8b7304d9 0x2c9c69783b08563) (w 0x130475387d914d2 0x2b942bb80270ce6 0x19541038695184e 0x1c413e829d0596))))) (q (q (q (q (w 0xac430d861d0d4a 0x69c06e8adf08c2 0x29c445142b184da 0xa2c3aa8a73114e) (w 0x118406e86e314d2 0x2aa160c5ff15be 0xb045cc8d150f9a 0x1c74103865508c2)) (q (w 0x187414e827d00e2 0x69c56f826d0596 0x1a7450c42c18d4a 0x1594572858d153e) (w 0x109c04287d085d3 0xb0445d88b71056 0x195438e820705d2 0x186c136829d0596))) (q (q (w 0x1a9437185ff0c3a 0x69c03880dd04fa 0x1c61588adf08c2 0x1b6410383090791) (w 0x1c40d386a505ce 0x268c20d8a4284db 0x1c413681a70dba 0x9b424b873684db)) (q (w 0x69c4bf81a700e2 0x175c32c40718d4a 0x15bc3c289a315b6 0x1a940d38071058e) (w 0x344462080aa84db 0x2ae35282c71c46 0xac6442886d0f7d 0x634419866d10d1)))) (q (q (q (w 0x126c1588279084e 0x164213cc59108f2 0x2ac44d82791b4a 0x2b7c23080dd04fa) (w 0xe641c2835d00e2 0x9b436b85ff0d4a 0x9b461940ab834e 0x3745758a4281bb)) (q (w 0x1f5c0d380ab0da2 0xb1c1e540ab834e 0x1c605586a500e2 0x22aa055c6211155) (w 0x1c427840dd97fa 0x9b622a82e2834f 0x9b404084550525 0xe4c34c408194d2))) (q (q (w 0x1b7c657826884db 0x9a61158e0105a2 0x9e66588e3b0fb5 0x9f41e582690791) (w 0xa4e352807104f2 0x1da445181651359 0x227c23c80850592 0x20a415584551962)) (q (w 0x229c454889b04f2 0xa4c1c2835d00e2 0x23d20d3c1a70d4a 0x6940f042938d2a) (w 0x69c3fe41a59546 0x16842ed407180e2 0x2ce46fd86910a4e 0x395a0d3c6a50406)))))))) (q (q (q (q (q (q (q (w 0x320c36b8cb10b16 0x17b434681a70bd6 0x2cac35941a78d4a 0x20459387590e66) (w 0xe6411c82551a5e 0x228402b8737130a 0x141428c8527154a 0x22ac319827d0dc6)) (q (w 0x1a9413c8071034e 0x1ff4658847908aa 0x1ff413c8acf021a 0x2e7a040c6a504fa) (w 0x185c552858f0daa 0x1c413e86a50102 0xf2a040c7fd1962 0x2041cb8ae704d2))) (q (q (w 0x1a943fe827904fa 0xd444998ca88103 0x3ae413c84550b1e 0x2043fe81a70aca) (w 0x2114038862b00e2 0xd9c16c83428103 0x1c431584f0821b 0x3442040c08100e3)) (q (w 0x28840ae41a7858e 0x10640218007003a 0x163c2c98a23019a 0x14ac6d5852d1246) (w 0x1a940408071065e 0x223c31884f080e3 0xc2436d408180e2 0x9a60388c7284ab)))) (q (q (q (w 0x81a158c6530d31 0x194c15a87070d32 0x1a94038888f0102 0x223a040c6a50796) (w 0x1c4c44742c193aa 0xb8e2898caa85a3 0x1c444786370101 0xb9e0418eb28103)) (q (w 0xadc13487ab09e1 0xe5c038888f040e 0x1c635280810726 0x1c603882690ff9) (w 0x2c5c38a863d1d2d 0xf24103832705fe 0xadc15a82bb13b6 0x22b433f88a88103))) (q (q (w 0x11e46e284c7115e 0xbfc58b87151d2a 0xbbc1bf83c9064e 0x20414e8203040a) (w 0x9a603880c1027a 0x22f44528be10f91 0x2d04174c0710902 0x22a444f88a30ab2)) (q (w 0x1092182c165115e 0xc141a0c89f198a 0x20444788a106ae 0x9a41e2813d0182) (w 0xcd41e28a590352 0x8ac09e81a904d2 0x1f62182c3c51276 0x1f621a1c19b198a))))) (q (q (q (q (w 0xba21b3c381182e 0x331441483410ab2 0x22bc454889f1146 0xd9c0b2888f1142) (w 0x20413483c90686 0x3040d48305027a 0x30649486468103 0x37bc5b180271c11)) (q (w 0x109c0e642698a36 0x19341dc827a839b 0x10fc3f085c308fa 0x2f64344430580e2) (w 0x1c41dd83150636 0x302156c787055a 0x223a060c0710126 0x20c50b4097812e))) (q (q (w 0x1c465d43439a62 0x9cc1388bf486cf 0x20940f78820870f 0x7e40f888428747) (w 0x31f422841f18746 0x2d744a543a380e2 0x22423343b180e2 0xf941ee8b6515fe)) (q (w 0xf165e384668773 0x1a8220fc09312ae 0x8141a04425866e 0x146434d8dfc892f) (w 0x15c30b82e289c7 0x9b6193826d1482 0x169a171c6711155 0x1c41dd44f18cb6)))) (q (q (q (w 0xbae32d82ea8777 0x22aa262c65b0989 0x1c4358456f8d1a 0x165603886ac8b17) (w 0x130a259c4b31155 0x12f445544c38cb6 0x12ee25d88aa897b 0x192a2d0c66b1155)) (q (w 0x1c436645a780e2 0x177603886488baf 0x1b2a2f3c0710d91 0x1a3c45545eb80e2) (w 0xef603883bc8bdb 0x14d230dc0710c99 0x1c429c453580e2 0x169632d85a48a73))) (q (q (w 0x2ac230ec65b14cd 0x2d8445546218cb6 0x192e5aa88aa8c93 0x2cda326c65b14dd) (w 0x2dc4455465580e2 0x19b656188aa8cd7 0x3022337cc0f1155 0x2eb445546718cb6)) (q (w 0x10fe038843e8ce7 0x2fea2c1c0710b05 0x1c42dc468d80e2 0x17de03885f68b73) (w 0x191a2fec0710bf9 0x1c4333464780e2 0x1a3e57088aa8ccf 0x1972348c0710d3d)))))) (q (q (q (q (q (w 0x1c4367465d80e2 0x1a5632d8c448d27 0x22aa34dc90f1155 0x196c617469d98e2) (w 0x1a9632d8c648d3f 0x22aa356c65b1885 0x196c61846b19726 0x1b26038881c8d73)) (q (w 0x300a365c65b190d 0x1c437346cd8cb6 0x1b4632d8ca88d9f 0x22aa1d7c65b075d) (w 0x1c467946d399f6 0x1b7e69d88aa8dab 0x31aa371cd371155 0x348445546e78cb6))) (q (q (w 0x1bae32d89488dd3 0x3152377cc6d1155 0x196c63446f18cb6 0x1c4e32d89bc8e0f) (w 0x203238bc0710e2d 0x1c41d0471d80e2 0x1cce68c88aa8743 0x35b239bc0710ecd)) (q (w 0x27f4455475980e2 0x1e0656b88aa8ecf 0x22aa3c1c0710f19 0x1cac455472d8e5a) (w 0x1e1632d8d8c8e57 0x22aa3c6c65b0f81 0x308445547bf98ee 0x1f4603888028f83)))) (q (q (q (w 0x22aa3eacd811155 0x26bc45547fd9a9a 0x203632d8e069007 0x204a0edc07103b5) (w 0x382c455481180e2 0x20764f788aa9027 0x1ce2411cd091155 0x1c443f473980e2)) (q (w 0x20ae0388896904b 0x2262420c0711ae9 0x1c43a9484380e2 0x211e32d8a308ea7) (w 0x1bca42dc0711199 0x365445546f380e2 0x219e75f88aa90c3 0x71a434cebd1155))) (q (q (w 0x196c71641c78cb6 0x9ee038827a90d7 0x202a436c07119c5 0x196c482480b80e2) (w 0x21c660888aa90df 0x2ef2231c07108c5 0x196c44a48758cb6 0x21fe32d894290f3)) (q (w 0x22aa44ac65b1dc5 0x9c45548979daa 0x49e0388126804f 0x22aa44ccef91155) (w 0x43c45548b39d82 0x22de32d8aa6821f 0x124a21bc4371155 0x1c44af449380e2))))) (q (q (q (q (w 0x1ddc45548bb9156 0xb4e16988aa8eef 0x289a2eac65b0ba9 0x1c400b48c18cb6) (w 0x230e03889a4802f 0x3122466c65b1c51 0x196c50c48cf8cb6 0x239e0388a8e91b7)) (q (w 0x22aa25fc65b097d 0x301c45548ed9caa 0x241650988aa91e7 0x2b2a487c91f1155) (w 0x196c53b491f80e2 0x24be5ab88aa9253 0x24223f3c0710fcd 0x1c4007490980e2))) (q (q (w 0x24de0388b86801f 0x1f923c9c0710f25 0x2ce445547e580e2 0x151603885449287) (w 0x22aa3fac0710fe9 0x196c4444949957e 0x1e6632d87989113 0x188a3ddc0710f75)) (q (w 0x1c448d46238cb6 0x234e32d88d29237 0x22d24a6c65b1555 0x196c51d48b58cb6) (w 0x198e038866292af 0x182245ec0711179 0x3244455460980e2 0x257e32d8c5a92b7)))) (q (q (q (w 0x22aa228c07108a1 0x2974455497d9cae 0x261654a88aa9303 0x22aa4c4cc271155) (w 0x1c4649439b8736 0x26560388b229317 0x206a49ac0711269 0x1c4589481b80e2)) (q (w 0x19a60388668934b 0x4d24d6c0711809 0x27fc455413580e2 0x143e28788aa935f) (w 0x22aa33bc6771155 0x15e445542e585ca 0x26f60388cbc8af3 0x2ae24e0cbe71155))) (q (q (w 0x1c466749db80e2 0x13fe27f88aa93df 0x22aa33fc0710cfd 0x2fdc45549fd955a) (w 0x280e54688aa93ff 0x10a2508c0711901 0x196c629442980e2 0xdae1b588aa9427)) (q (w 0x22aa50bcef51155 0x196c69544b7896e 0xe7e32d839e9433 0x520bac07102e9) (w 0x196c107401580e2 0x88611088aa841f 0x22aa344c0710d11 0x1c416d42a18542))))))) (q (q (q (q (q (q (w 0xa9615288aa80e3 0x22aa16dc65b0961 0x196c3b244b18c26 0x8ce32d82328c27) (w 0x22aa149c2931155 0xca4455426984d2 0x196e6598e088653 0xd5a3b2c599044d)) (q (w 0x191a455c73312d2 0x282653d85591412 0x15641b781db0689 0x337447341db82e6) (w 0x199c2cc85e4943b 0x229c3fa889e8bcb 0x289e4ec85d69443 0xb645bd82fd0cc5))) (q (q (w 0x1fa17ec5b90e1a 0x10242ee4a318b7a 0x18ac45344098b4e 0xc445ef8a149477) (w 0x22b445785410f9e 0x265c31c84f4947b 0x5cc46141d983b2 0x59c24288ae89eb)) (q (w 0x217c53d854f115a 0x2272523c5191136 0xc441ae83790792 0x121445785410f9e) (w 0x14142a78519115a 0x17946ea4a5390be 0x2c846dd8239114e 0x2a1c5d4861d0bfe)))) (q (q (q (w 0x156c1e8842e94ab 0x26b40b485c30aba 0x22bc45389d1044a 0x1fdc40385950c6e) (w 0x22bc2e48541087e 0x294c42f850514aa 0x33724e8c8ad14f6 0x29ec28285410a36)) (q (w 0x337400f4a55915a 0x7ac52a88af0a36 0x141445689d1113a 0x21dc53d8a5310be) (w 0x20a200fc519148a 0x229a4e8c1f31602 0x2c4f287990e3a 0x350c03b88a308f2))) (q (q (w 0x27dc0f08bab0b22 0x1f9469688a28e3b 0x2c0438e887715ea 0x244411c894c8e3b) (w 0x304454875b02ca 0x18e444f862d0b72 0x78a52cc829111e 0x2eac52ec13110f2)) (q (w 0x1c740038a5910ee 0x146c42289d11602 0x29ec529885f153e 0x83c457471d803e) (w 0x14147648a551152 0x1464456801f111e 0x274428b871d114a 0x294c54f851b108a))))) (q (q (q (q (w 0x184a107c85f14f6 0x1b2c1c683851182 0x1ea461988a88c27 0x227430988af0b92) (w 0x2a7c28b8511041e 0x29ec00f8a530a0a 0x1c744528519115a 0x3392107ca47003f)) (q (w 0x179c2ca855b062e 0xdbc2e481670a82 0x22b453d885f0a0a 0x226c36788070fee) (w 0x184c43f88ae8c27 0x144461985911152 0x7c28c851b108a 0x18f457a401f841e))) (q (q (w 0x1b2e14e83cc841f 0x1a7a38ecaef0d3d 0x15ae1eb84330ad6 0x277c68783f91089) (w 0x1c0c3c383dd113e 0xd144db82dd00a2 0x155c2a981ab0fa2 0x226c27a81730a9e)) (q (w 0x191c3d786c500ae 0x14645085b90e1a 0x21140d5cb511051 0x14444e81f503ee) (w 0x2da44d28cc080a3 0x1b3445485ff0566 0x2d444d188291182 0x1f8429585291636)))) (q (q (q (w 0x132a1fcca7b087e 0x1dc409382b3054e 0x19e439b44cb887e 0x18b43158c51145a) (w 0x209445345578ae6 0x185c11c804b0812 0x1b7442387010bfe 0xdd403481ff017a)) (q (w 0x2044189814306ba 0x155c45482b311ce 0xe3463182070432 0x132c3548aa50ae6) (w 0x10fc3f087110952 0x217c09c801900a2 0x322c1fc8845022e 0x228c53d86470f4a))) (q (q (w 0x12e00f88a10a0a 0xc6409f80690359 0xd8c0b987e70daa 0x1ca43b8804b1136) (w 0x4e400c8051087e 0xfe4422811710be 0x29ec32387a51916 0x7c45085051146)) (q (w 0x22c471188a88097 0x2f627a83630a9e 0x226c0f18b4b03bd 0x20a40a2888f017a) (w 0x44c1fc8d2f0096 0x4e4645801900a2 0x228428286470f4a 0x217c53d801f1146)))))) (q (q (w 0x21145eb889e8097 0x2f600c8e091a1e 0x9ec15585c5017d 0x115431788ad1152) (w 0x2f3c5e2889f12ee 0x78c2c8807708f2 0x14144228d2f022e 0x64089843f0e22)) (w 0x2f645080bd1052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1271296301726587186178241918699722844452012038),(1,220453289410566),(7,3568508561317422121716039446288125228463865866),(9,747804643539526401888490962984),(10,295391349904656758128430140495994357489686),(11,130868618266211813188427790),(13,114910240563337),(15,119311441297523),(19,995415378846400626),(23,516155),(24,835630),(27,6789163014883785252999),(28,70125667467950870095929479),(31,524949448326762068645235622033),(32,1139532214713000089),(34,9187433408596657971340),(37,9335034405323281424449),(40,5131979502820661701147975930322950),(43,139102583791803),(44,111611974221965),(52,15717511525130361974661126),(53,1892398),(54,1925166),(55,7674777866107433869448),(56,7708108006276379231926934898696224),(63,13208386729564038815782),(64,41875550175430330012510063698116845593),(72,963221926042033300959301853199),(75,79724190720046),(78,788223404620783751),(85,8634062631926278717554),(87,927837191354318991),(88,117658348617879),(91,2361439975203838165016),(92,702645114417717281),(94,1551050130724710876323211700140967645702416286039606009879),(96,2914864812663677116442),(97,1823999081979174918),(99,1080969473349263407),(101,66498631664601462463430801),(110,76473745650166568704155762),(115,28110587807869520008265734),(117,1121523864255864985),(118,87421241958547),(127,36271648864101102483046444),(128,6936839127603273488371326264623110),(131,7121258451406152687760),(134,11585073224685896048666),(135,6936818041063652671602),(136,995394484165582994),(138,547222695745580433061920735368),(145,3172948079714691530758),(147,96723215838813775563456544),(154,3357586677029776121870),(156,12618090910408166268998),(162,96217938968721),(176,136902151200949),(179,37783396492987538264776733),(180,37783396492999086156791868),(183,8892326057807338651848),(186,20605366681673887102344423472401563686),(188,9335115471767922434203),(191,1824007880823758854),(193,788217356501590158),(197,911196412063923903318952042561),(198,8634058098081557733406),(201,136905372704925),(208,66499000698567076326113426),(210,8043618173089699971210),(211,132504104542361),(213,16979795984),(215,114852565094406981922807837),(217,856725237389638869256136818714),(224,7018337710537631101633530939990094),(227,1139543209829310579),(230,7018540699151880886181826398527519),(232,10551816850933027127318),(233,10551816850933027127310),(234,10551816850933027094542),(235,10551816850382935736334),(236,66801158357498784466034839),(237,940939013525403961419945697309),(248,711652313672458273),(255,222104838832168),(256,76473192036149335736828076),(263,113809117405199),(264,14228791441),(265,76473413563730096819404833),(267,6494042137350315819142),(270,9335151511563211866284),(272,8892366592403075424370),(275,13355924648408021327914),(276,833262149740863630),(281,5132046387552089907998960790126707),(282,75264635254997320633229446),(283,623994323982787374919075618842),(288,11585037196439035527179),(289,17531121683048928624328710),(291,6936818032266620067982),(294,7637668203528969142410),(296,13651644583309495656498),(298,1139531664621772981),(300,70729023469513376347185294),(305,9187514494833112236232),(308,118207768830066),(309,103915929821352),(310,9335174029558597247157),(314,936862531476611143),(316,16980582545),(317,544992735422562360),(324,53199082445646305766228104),(329,9335133493863415980146),(330,11879440430),(333,4464512927989814886425),(336,1139547610426310770),(338,995413729176305778),(342,34714767659307675242682291773784567054398277517364),(343,2454451368228132777430305919533073),(344,9335174026260062372021),(348,63145794036037720617211347521329856569),(352,139101174341678),(353,8892375591353576726673),(356,264946674421302480245042307086),(358,7084382987553988771984),(359,8855301948225745174700),(360,9187347846801613226030),(361,76473745650164368942637170),(362,8634112159971199967296),(365,616566683267725524062543413363),(369,134155586650226),(370,1098998718152204402),(371,100949475365900790123454481),(372,2292140093686139753396717188423694),(373,98968060182643),(374,118211392823431),(376,1378133375638200343),(380,297140974715081595626671513649),(381,6899915547366716153995),(382,34760565286481620881547311),(386,299615644908448921279753863201),(389,10671538203),(391,7969961829223145652376),(398,626464155262985138447147335705),(399,896306371617738378730550288463),(401,1139543211641364653),(404,1121515066619011186),(409,12322906976431257542670),(411,136351858401432),(415,37783101309053563839307835),(416,7600927852064342925327),(417,2170443156859309931668838136594449),(418,1414163272302936090),(419,1414162721943142426),(424,1080981022584717456),(435,508963937866727472),(437,76171477238713925323776114),(451,66498742309037108775592088),(453,626472622282310626644432740504),(455,9334903784441547784225),(461,1139531664151781490),(463,1040453024387145843),(464,4243233078742872473638),(465,65894058065304358045876255),(466,76169411027718040785748122),(467,139104060399804),(468,34155991687204313848209440),(469,62481180038146773838015939080303616017),(470,121510599254173),(471,9187460451637516640371),(472,3800421136337516085262),(476,6774550139004006957274239905357855),(477,11806208975238779568176),(478,11806208975238779568160),(479,11806208975238779502624),(480,27918860446),(481,14497153181),(482,6774550139004043850762386988482574),(487,113648177664781274600841272),(488,222656742391880),(495,7969961829221736317074),(496,113813010768017),(502,1058466322848080019),(505,1040450275608510671),(515,13577348635934797389872),(517,27506272503543844068450314),(527,6774550139004043850762385377976338),(528,114359478132877),(530,931005871429888224074912694385),(532,170160293181939749342874843868129730379782),(535,14905532195049669197853),(538,990912328303599755),(539,69823546729544850863652978),(542,105563720744993),(543,3383358),(549,37480722275687667310362664),(552,7600707110801684815898),(554,16980582607),(561,409860003831472150),(562,113259361591311),(563,1504246261309063182),(564,1504246261309030414),(565,1504245711217672206),(567,963857741633405062),(568,309519165923766780676683456544),(569,1540279456911474758),(570,1558296054712582170),(575,124258908258418),(578,139103053750487),(579,116562259992721),(585,414381199000584218),(586,136902151102633),(587,7600927850414807048207),(594,1294399),(595,55501070128021961757398629006233034769),(598,34759827421229969580310534),(600,9335174016364457705586),(601,120410819158130),(603,986406525491798130),(605,118211661160562),(606,120410684416114),(607,569518312498392242719450267763),(608,121510397894811),(609,963886882650996851),(610,981901281160478835),(613,9150269643441586831377),(614,921139219441970303187357696050),(625,1121514517668733073),(628,1558296054712647754),(629,1540279456911474710),(630,1540279456911376406),(631,846825948315481241548315213846),(632,15705333875),(634,34760011924705550338056221),(635,1116998823077904536),(637,74962256122560483270262928),(639,75264155635162102235725938),(644,62476251402708055010567876863376916520),(646,12618608822715979284559),(647,8670956121169920614514),(649,136903762043084),(650,1558295504352788506),(655,7933005262641651941512),(658,136903761952921),(662,136902151110809),(666,279240771163570190),(667,86441110980777694820778001),(668,19647110820264355939139598),(669,562985690770694173),(672,4612231017210124419128),(674,481939041164967978),(687,3431499767861029175324),(693,9335110967620351402099),(694,1139531115805270173),(695,139104933027954),(700,1139527816330846322),(701,10551803340134145040406),(703,911161652310523858267926855728),(704,12765628834750780792858),(705,544999332492329016),(706,94909310753730187271462938),(707,15436898511),(708,5111642646223656232253288860467334),(709,1693419988130136120),(714,1693419988130267224),(718,626463553456856899838322901138),(719,1925222),(720,134704335839346),(722,15436898419),(723,1657386792527724592),(730,85768014127131),(732,3539006),(740,136347831410803),(741,297139463225581012236298698758),(742,136904834941030),(744,139102919475354),(746,1121528811319795827),(747,1711436585126035516),(750,1657386792527921200),(754,4243237584543737692202),(755,1711436585663037500),(757,1711436585662906428),(758,136905641074802),(761,130305953980587),(763,3440702),(765,1139516821147680944),(766,3407934),(771,106115557187752),(772,14020088509751536082989),(775,33853944816845430664527916),(776,96217939026059),(777,614083850574154135671711604761),(778,1925198),(781,1657386792259289136),(782,1117027412326383731),(783,1974499),(784,9298280537014675341427),(785,8855504637148823773299),(786,4612208498113751253054),(787,76171219011314642461261996),(788,102266997989535),(803,3506238),(804,9298276030116244635762),(805,1139547610761887858),(806,9335169523761758765171),(808,827014676889565655717609332750),(809,139104932995265),(810,34156139369264188121284678),(811,1049465171041722536),(813,14698094737),(814,940939013525403965817992208413),(817,522480784197009458),(819,3473470),(820,481917599077490714),(821,139104060350578),(822,1139542662825287794),(823,76171477279255118197964914),(824,8043753311868605218931),(825,1121528813870293106),(826,1099002567986659442),(827,1017931725836279922),(831,309521583996730918268999991344),(835,896306371543924372040243961903),(836,7708226811039945284971416212938800),(837,16712081628),(838,931039717331005828323848421448),(839,124259646742642),(840,279240771163602966),(841,4612172457219889520669),(842,8523377665534265466995),(843,9335174016365196017848),(844,9335174029561348718773),(845,986407080079966322),(846,9335174018015335997554),(848,931005871429888224074912858225),(849,13577366650333239771216),(850,1135044009322422387),(853,96217939001489),(854,981902930294153331),(855,931005871798913197877985361976),(856,9003029041347177382002),(857,8486430102296889712670),(860,1058466323318284403),(865,118208171581585),(867,7342856270845887489854323978526750),(868,34760417753075723381891134),(869,12953518129),(870,9335169523761758806131),(871,3383355),(872,1121516718302773363),(873,1058472920589443186),(879,8338914727845094899826),(880,7895922622210304516235),(881,1017933926738862194),(882,136902151151773),(883,623997044287575771271648575603),(884,1121520564580032626),(885,842269347921617011),(886,11806425149670160719904),(887,8338914712448710787186),(888,9298280537015010918515),(889,8043483010116975058958),(890,213856219643910),(891,117657945956491),(892,1139547610694828146),(893,218254266155014),(894,213308745809960),(895,220457719136328),(896,222652312666118),(897,224851335921670),(898,224853617901608),(899,134705007009907),(900,940945658153299779342303985744),(901,3514655),(902,3547451),(903,103366643761299),(905,121510196109427),(906,138553096478876),(907,3394610777814538248221),(909,3318037),(910,8117553800061971415155),(913,136353804386393),(914,96215656964205),(915,15503441983),(917,1099002568590942322),(918,986407080079450226),(919,3383583),(921,846779544618819698),(923,522480785270915134),(924,2914864804417272758289),(927,3350817),(928,218256548134952),(929,12765561280206010277917),(930,869298644482195601),(931,220455571390504),(932,4612194984016132833342),(933,990912328437547147),(934,3186983),(935,1017933926738837618),(936,1058466323049701515),(937,23878683284360327426474001),(939,3481903),(940,13577312602188029493265),(941,3547439),(942,3186995),(946,109412029908202684592807978),(947,1139547610090455154),(948,32340979549718945017839630),(949,27808651491857247890653210),(950,113810125013127),(951,136355885244595),(953,2170445636063934506370168323784718),(955,70729060313450380912541810),(956,1540327285734432790),(957,3547457),(958,3187043),(959,7969804172997873025160),(960,134152365400178),(961,292766414593589277),(962,9335169523759611019379),(963,224306009833544),(964,3285347),(965,3285353),(966,626472622134709627167352127603),(969,34156139261164601313984526),(970,1053962723153666195),(971,995413729243398294),(972,8670811975195317854323),(973,3514703),(974,198094285300995596590237564942),(975,103367622207080622914215958),(976,1135028616763613340),(977,8633787858466026315806),(978,3514711),(979,13356005721448725102666),(980,4464634545523806371902),(981,136902151110825),(982,8043618172539943247899),(983,3514715),(984,12323478996806590398478),(985,139101174177937),(986,11806479192865622130736),(987,13577884615423382650984),(988,118761216123083),(989,32342566113845914806902846),(991,1121511768487010418),(992,1017928976990093426),(993,3449191),(994,3481959),(996,27808651518889292021841934),(998,16980517079),(999,4612231017210392854588),(1000,32989308665882),(1001,136903225057464),(1002,986406529921523826),(1003,16980517083),(1004,64685132191654785854931088),(1005,16711909521),(1006,37480832969660159670714408),(1007,76473450466225446849093777),(1010,3357586662186302021646),(1011,11806208973589243494429),(1012,8855148803289835233310),(1014,3416435),(1015,3449203),(1018,3984978655114472964138),(1020,76171477090079192420417688),(1021,66498447057536491931697290),(1022,986406526230118514),(1023,864778000343957537),(1024,120410617364555),(1025,9003065053099081228402),(1026,1053958323832209555),(1028,37783101309046415067316241),(1029,292764765259038737),(1030,1139547059864674419),(1031,75264635318065312367788238),(1032,292768064666468384),(1033,1139547609687883890),(1034,4612194984014522073136),(1035,4464621029225822404656),(1036,233104854622267),(1037,279807092827397356973113868320),(1038,1139547609419415666),(1039,132504104632497),(1041,1139547610694869106),(1043,11142315338119512449038),(1045,279249568330498086),(1048,106114617516185),(1053,37782879876059936313393181),(1056,355810211233259542),(1057,32989308600346),(1059,846779546363838579),(1062,132505983975581),(1065,4612194984015730008106),(1066,109412398870107956041179215),(1067,1053957225595887754),(1068,4612194960923368480800),(1069,4169432578454475628561),(1070,120410483138705),(1072,1099007517198532722),(1074,594281946773462707135102566431),(1075,71032878391039900127920242),(1076,1135025317087510642),(1077,7505115550093174195750185911320626),(1078,14020088505352482938909),(1079,846820507706404471567714803734),(1080,9187559539076192968818),(1081,1139547610761625714),(1082,1067473522573025395),(1084,981902925864427635),(1087,1139530017166467187),(1092,7018293144695921463842028973703194),(1096,14832836817),(1097,106115422740637),(1098,9335169514415708282995),(1099,124255217016946),(1100,8634067138824910782578),(1109,6936818041062712983666),(1112,508942496047685664),(1113,990912328974811250),(1114,1139545410664882291),(1115,103915862507635),(1116,9335174025712856965339),(1117,563012631691485213),(1118,34155954825249060804501518),(1119,4464621029226359275576),(1121,4243165518152533000218),(1126,1044962120431878259),(1127,579422134970316159343226077299),(1128,9298239982621621100591),(1129,7505070978810781986970028349177906),(1132,111225787599529898595065903),(1133,626468390119487666072776704115),(1134,136902620717201),(1137,6774919088359793276237139554197518),(1138,8486466127797655748697),(1139,292768064398032928),(1140,986391134678147211),(1141,1139529465933963416),(1142,76473745587107379573063794),(1143,846820508149126327687409426454),(1145,1139547610090717298),(1146,9335151511563211907253),(1148,37783101309046414865981457),(1152,87421443227783),(1153,10551803339584254976022),(1154,1139547610493419634),(1155,113810125037703),(1156,11806564761258609205280),(1157,5756032738067560767504),(1158,10551893420373096783894),(1159,1139547611097440370),(1160,11142342353119804121105),(1161,1892458),(1162,86441110967250403264217105),(1163,3449209),(1164,3088705),(1165,396364600662540310),(1166,12618036865013211848726),(1167,292764765258981393),(1168,968389380350853254),(1169,118760209195161),(1170,102816350888050),(1171,106115490021547),(1172,134702188085363),(1173,136904030511321),(1174,86440483710397902728904721),(1175,1053963273781780594),(1176,1062952872394317853),(1177,119311240405195),(1178,299615645461887276137289482254),(1179,3800425643785434152982),(1180,3547423),(1181,120409141239967),(1182,11806425149669892284448),(1183,9187523502581048737944),(1184,9187559534128390611151),(1185,1121523863517569138),(1186,9187564034978970435768),(1187,1121530463204679852),(1188,132503701987442),(1189,12322888959833724805134),(1190,842266599142604915),(1191,4206091864026900660242),(1192,120410281861259),(1193,12618608887587232473170),(1194,14020088512500382261301),(1195,1139539912904876147),(1196,8855486620552029077654),(1197,1121520566325100658),(1198,9335151508261589835914),(1199,8080637785666051260531),(1200,14765744282),(1201,72542633438249964938723358),(1202,1121502420356202632),(1203,13960290457),(1204,842269349062525062),(1205,16175005903),(1206,118208171548814),(1207,10551803340134145040398),(1208,87421510426710),(1209,113811198828698),(1210,716152614698401838),(1211,87420771614766),(1212,63173790476715710720688274),(1213,3481935),(1214,9335174016363585175666),(1215,139101174472872),(1216,8670960626972531286130),(1217,13490135185),(1218,8154429267762761384050),(1219,37783396483980339681173563),(1220,1139531664957284466),(1221,409863304178384925),(1222,309519165923766794971609792538),(1223,117110606110860),(1224,87421711769734),(1225,9298028310144627409052),(1226,292768064666533920),(1227,8154397743114857177230),(1228,139103053684943),(1229,16980312271),(1230,121510733422799),(1231,14765686987),(1232,16980238489),(1233,16980353224),(1234,13577312604387052888081),(1235,139102986444973),(1236,106115288629401),(1237,1139531116141191322),(1238,14020088509751939129436),(1239,1139547609419292786),(1240,58035412769258448464633883),(1241,14228791503),(1242,8117436689975294009492),(1243,12765664862997775466522),(1244,14497161361),(1245,14765645977),(1246,2398355978599809671185),(1247,1769677),(1248,869297544567668850),(1249,1139531116812337362),(1250,3449175),(1251,1292581477406097430),(1252,217903743633626957657296543758),(1253,136353804820632),(1254,626472924403049029917168238768),(1255,4381265421063145143988665687687182),(1256,990904620178186265),(1257,106114617548957),(1258,139101174358189),(1259,139103053766856),(1260,3416445),(1261,481918149437284378),(1262,113812004135051),(1263,10268672078),(1264,869298644347723834),(1265,106114953126063),(1266,842260551291682894),(1267,213310893555784),(1268,96217939001483),(1269,120407194804371),(1270,102815008759955),(1271,4169256928722756689952),(1272,9150454358104304099480),(1273,1139516821147631770),(1274,136905573605465),(1275,102815008776326),(1276,986391133402873998),(1277,307042983687456023622700843014),(1278,1139547609688113266),(1279,71031291772857637833588850),(1280,1121528812863676616),(1281,986407080079573106),(1282,121510061637744),(1283,3416411),(1284,4612167953620597448730),(1285,14765686929),(1286,1139547611097399480),(1287,1414190210337841178),(1288,13577312604387119996975),(1289,116010557792371),(1290,136352327991353),(1291,1139539362612633714),(1292,1139513521807401075),(1293,126449676312647),(1294,9150269643441586962464),(1295,7969934802677914607764),(1296,8634004027399043792938),(1297,8154433764214355206280),(1298,990912328639283339),(1299,1878069771338743868),(1300,3481969),(1301,121510196551887),(1302,128658296430691),(1303,7505070978810781734718419558088734),(1304,108203325485551235583762470),(1305,8634062630277010899082),(1306,16980312221),(1307,16980312209),(1308,986406530055766216),(1309,1974378),(1310,76171476905392569397739582),(1311,102816753819802),(1312,1139547610761617589),(1313,16980517080),(1314,118210050777247),(1316,8633918497494601515146),(1317,106115355795602),(1318,12618554794363924963398),(1319,32340684347767820887670790),(1320,91277847263391892178780174),(1323,13651153631026661179442),(1325,990912328639144095),(1326,981902926938169459),(1327,13873068562588591915064),(1328,96217938935951),(1329,120407194738827),(1330,116009148301459),(1332,927828394320977935),(1333,990912328639144083),(1334,3481963),(1337,3416427),(1340,87421443301514),(1341,63),(1342,9298086821201158496334),(1343,14698610895),(1345,2535600817311215543857482782072871),(1346,282277835229570236623786180648),(1347,1139544860908855483),(1349,14020088508102268911676),(1352,118211393167510),(1355,13577366650333239574576),(1356,8154379716068944035988),(1357,139104664256669),(1359,14564384972),(1360,968389382498336903),(1362,16711885004),(1364,235303877877822),(1367,118761417482447),(1369,14832853192),(1370,136904768684149),(1371,136903694032953),(1373,9187577558973267247304),(1374,1121515066820534441),(1376,9335151511563212128465),(1378,9335151511563212128460),(1379,103367400792108542871592982),(1380,118761685926095),(1382,12953493680),(1384,1859759),(1385,1135043461982617789),(1386,136355885326525),(1388,132505916866772),(1389,16174973137),(1390,87421510361227),(1391,1974350),(1393,869297544030929050),(1394,139104597270716),(1396,1802441),(1400,136905573990569),(1401,79167991570447),(1402,95667175546895),(1403,1135043461982658740),(1404,120410617782426),(1405,6973675491067398676618),(1406,86441406115155582617075737),(1408,14765629585),(1409,100953423491546272451747854),(1410,623994625255227819457963720873),(1411,12618117929806504124441),(1412,693282995252667918627511648273),(1413,27506161805062804009533446),(1414,136903627784342),(1415,8634067138824709456076),(1416,96718677547956825762299933),(1418,10551929459065653248025),(1420,10551947470165694996502),(1421,14564294809),(1422,1932092074401251350),(1423,869297544165040273),(1426,16174522521),(1427,711654513233231905),(1428,65591937160266257146192015),(1430,139101174431901),(1431,869297543829495962),(1432,106115422945437),(1433,106114684625033),(1434,4612208498113751007292),(1437,1121502422705283248),(1438,118761685926023),(1439,12323465486007708286990),(1440,106114953125904),(1441,8486475169637500305608),(1442,9187577558973267239112),(1443,136903963369680),(1444,15906570445),(1446,13208413754460270772294),(1447,139102919286943),(1448,16979796113),(1449,869298093652418713),(1452,1139540460647653546),(1453,1058466323519693010),(1455,14020088512500852293692),(1457,120411020009617),(1458,27506272503543844001349638),(1459,139102718132424),(1460,13577920662914649129008),(1461,104580717454789895864901658),(1463,1842040971433844776),(1466,1745104),(1467,1058466323251216591),(1468,869297544366366874),(1470,139104597409992),(1471,195616893917576365164294520846),(1472,98416425255046),(1473,1837530776011939919),(1474,86441110967250403264249873),(1476,26297235985448724523532298),(1477,990879339733221515),(1478,8634062628076712738963),(1479,104576695564619044209549341),(1482,66498742214450520209424524),(1483,13758603409),(1484,16980246685),(1485,990912328639144093),(1486,299615645461891771489036132384),(1488,225331384349031170608744972294),(1489,1139516821147631786),(1490,86441553801714655652192281),(1491,106114751766574),(1492,1139540462862344379),(1493,120960977428639),(1495,12322780866295170981919),(1496,1139544861982597307),(1497,9335174029561080455375),(1498,12885418031),(1499,28724166703),(1500,55616823417927968792658058),(1501,1892464),(1503,12322933991431280402446),(1504,136903426023502),(1505,716152614832693382),(1506,225331384385924658206408327174),(1508,1666466560019808338),(1509,299607786669183913019509448718),(1510,198463056855046),(1511,673497714993779046120530518030),(1512,972895731106144394),(1513,86441406115155032525709329),(1514,106115557032093),(1517,124526480408516941180502096),(1518,139100905775168),(1521,132504104689837),(1522,9187460452737296728210),(1524,76473745650166570851860680),(1525,106115221545105),(1526,842266599142613106),(1527,711653963477475462),(1528,12765709898993713274909),(1529,9335169500119573962904),(1532,1695790),(1535,8634067138824441004115),(1536,87421240958991),(1542,1053963273782313099),(1545,7600923328665922953231),(1548,139101174431889),(1550,14698373277),(1551,1824008982483238941),(1553,1139516821147566234),(1556,7505115550092362133623752429551632),(1557,7505105637502890508614596360028190),(1561,16175038676),(1562,11806997106822836772896),(1563,8855301933380122583070),(1564,12766097227253968789533),(1565,106115489734702),(1566,63144820480378256494233441151901745212),(1567,1058452027854921882),(1568,16175038679),(1571,120960977158219),(1573,12618036865563303231567),(1574,139100906021032),(1575,968361341193699466),(1576,1139544862318362829),(1579,9298280541962477576307),(1580,8154433775209471484040),(1582,9298140911678505844881),(1583,16711393425),(1584,616564265785070719723181252782),(1587,14429692049),(1591,130306826453197),(1593,1974318),(1594,986403230916870298),(1597,113810125045905),(1598,119859249930267),(1599,9335174029561080512725),(1602,1121530462131069129),(1604,1080994218401956011),(1605,12618090910408166268950),(1606,139101174358169),(1607,83571004612695),(1612,2140056527769685803014),(1614,139104597401805),(1616,13960282269),(1617,128655343083563),(1618,87421443252359),(1619,1932087675817869326),(1622,66498447197157976588845200),(1624,16980582608),(1627,105563720646689),(1628,136903761993935),(1631,7505070978808051422927532427984912),(1633,86441553689108172293513230),(1634,106114953126033),(1635,1932094823784333338),(1636,13355929156955920621615),(1637,37783396502006285545832488),(1638,117657944973335),(1641,693632412302975005),(1642,134155586912370),(1643,120410953375858),(1644,134154512908402),(1646,136349642924089),(1647,8633940996796946661425),(1648,121509792718909),(1650,37783396483989687744757812),(1651,16711868624),(1652,119853948723275),(1653,1747432393037717551),(1654,129205167022126),(1655,1824007878944710662),(1656,14832697501),(1658,1819489987075645487),(1659,986403780672577695),(1660,102816485294234),(1662,981904030141407378),(1663,124259378307186),(1664,139102986346675),(1665,116010960453811),(1666,79172421034033),(1667,102815008792718),(1669,8486475169637500330190),(1670,103366643671194),(1671,14765645969),(1672,106114684625049),(1673,106114214731921),(1674,106115490029721),(1675,136902151053465),(1677,106115221594269),(1679,16175030425),(1681,16712081627),(1682,139102919450769),(1683,15975159617400802197518),(1684,986407629500252314),(1687,117658348617751),(1688,86441110967249853105750033),(1689,8486470663288824971398),(1692,139102919409818),(1695,136349643120727),(1697,118210050646163),(1700,31131758528153741401669642),(1703,1695846),(1704,1695856),(1706,8670987648569556943002),(1708,986404327542382734),(1710,121510062317725),(1711,14497210525),(1714,136903963386063),(1717,13651113095330943262770),(1719,129207314784410),(1724,918831641232777354),(1730,112712559599764),(1731,96217938993287),(1736,6826088037025628405894),(1740,995415378779332754),(1742,16174882969),(1743,1135026967362044060),(1745,986391685037899935),(1747,1121523315305357481),(1748,6604650535400697315462),(1750,1121514518809747640),(1753,1925232),(1754,1121502422637977753),(1756,129198455382087),(1758,14698127514),(1760,120960843440335),(1761,14430109900),(1762,7822360836893427728552),(1763,113260301246479),(1764,113259361722383),(1765,121510733488343),(1772,121510598779033),(1775,9150688561780017922200),(1776,139101174341777),(1780,1751932692720738310),(1781,136905573802137),(1783,14497210513),(1785,14496800913),(1786,10537345169),(1787,86441406191725022686732313),(1791,64683988425964372960100495),(1793,14765621401),(1796,14765203601),(1799,13872496542763753201720),(1800,891425031574052344718489354278),(1803,16711811276),(1804,136904030412957),(1805,16711811229),(1806,213862125977699),(1807,1823983689688825871),(1809,16175038609),(1817,936862535235256395),(1822,842271545871089778),(1823,1121524412400894064),(1824,79169199677487),(1825,936862535503691847),(1829,104576695600647841765384221),(1830,102816485367922),(1832,15906685155),(1838,932332544308953226),(1841,2535566147130843135409465820684302),(1845,981871590655615111),(1848,995412625906122888),(1855,1121516718302814411),(1858,139101174407321),(1860,106115422855313),(1861,136902151053457),(1863,1053939631262097546),(1865,932332544376094859),(1866,1117010369292337304),(1867,74962256217145972794523792),(1869,7600842272124739649670),(1870,104576031414278396255363101),(1871,86441553689107622403383310),(1872,708177872841365309530366246959),(1875,13960315033),(1876,132505916874905),(1877,16175038617),(1880,10671538191),(1881,100949475365900790123339790),(1882,6774938895399978805198602399047727),(1884,16980336848),(1885,12175837419852752576522),(1889,2292107900897335353240596280221713),(1891,139103925969053),(1892,299615645461891771488432029721),(1893,932356183070220359),(1894,103366643671197),(1897,1035942827086372998),(1899,8117553796213210980506),(1901,986402128519151755),(1918,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f44d0895716d5 0x153c2a9810d136e 0x15c44d84f502e6 0x64028804b113a) (w 0x1ebc3868c8b0272 0x228c32385b90f4a 0x228453d885f0a0a 0x2c6c422404b803e)) (q (w 0x22b4366831d10ea 0x159400f88a114f6 0x150c4b040518096 0x7c02585650e3a) (w 0x2f429089c2817b 0x7d402840bf8096 0x21d458d884510be 0x12c00f85650d9a))) (q (q (w 0x1db404d8e9680a3 0x2c0f18ae90fae 0x21d458d8d2f032a 0x152403180bf0d9a) (w 0x12c2b2871d017a 0x33a05ec113003e 0x26c14e8207006a 0x2ddc1a885a70726)) (q (w 0x11e45728ac51152 0x3ae445a87d71386 0x240c43b81950016 0x127c44d8549144a) (w 0x1e9444e84eb00ae 0x191c02887e10e16 0x21d458d8845087e 0x225436680590bfe)))) (q (q (q (w 0x228453d885f0a0a 0x7c02585650e3a 0x22c1474051817a 0x18ec104888f047e) (w 0xf7427588cd095a 0x1e943ad83db07ca 0x191c2dc891b114a 0x1b5c45389370d6a)) (q (w 0x111443a856b113e 0x2f40288aa51cfe 0x141402585650e3a 0x12e00f88a114f6) (w 0x158c38e844f0b21 0x1e9464588a3154a 0x22842828a7b0c8e 0x29c4474051803e))) (q (q (w 0x6542c2800b00b3 0x77c5d5805b02ca 0x158c045c6b903c6 0x230a05ec5b90e1a) (w 0x2f445185590616 0x44c552852b1a5e 0x12c457885f00a2 0x14653d801f1142)) (q (w 0x1644414849b1151 0x153c2ad80690a12 0xd740d881ad0bce 0x4fc0ef83c902ca) (w 0x45c08d8141062e 0xc444568845142a 0x22c45140698226 0xd745af854f0ab2))))) (q (q (q (q (w 0x22a2045c85f0792 0x153c2ad8c330a12 0xde418a8b5f0bce 0x2c6c291808b113a) (w 0x201c394885f00d2 0x89418885b90e1a 0x172421f87f70b2a 0x22b42a0801f1142)) (q (w 0x29ec02588af00a2 0x1962034c1130a0a 0x19142ff88a90922 0xde429d85e7053a) (w 0x5a4454408b8b76 0x228c35c8d1f114e 0x2da05ecb5f0ab2 0x22c05e837b06fa))) (q (q (w 0x21dc69781191636 0x894403885f00d2 0x172421f87f70b2a 0x22b42a0801f1142) (w 0x29ec02588af00a2 0x24ec44d40698a0a 0x2c6a045c35d06de 0x22c21f8807017a)) (q (w 0x1e940348c8b1146 0x217c00f88a10c8e 0x29ec02588af115a 0x39a05fc0510a0a) (w 0x171c50783e902e2 0x211418b86130e0a 0xf4444d87cb017e 0x153c2ae8a5b0f0e)))) (q (q (q (w 0x217c0458b5f0bce 0x8942dc870d100e 0x101464588a30a82 0x1fdc45685951236) (w 0x127c02885c9087e 0x1e9403484eb0946 0x29ec02588af0c8e 0x2fe00f88a10a0a)) (q (w 0x14445680151089 0x191c3d280691916 0x141453d804b115e 0x2fc43b801f1142) (w 0xf4421780bc802b 0x128c00a8b1b088a 0x1a448d84eb080a 0x17242a08595044a))) (q (q (w 0x201c3d28051115a 0x22bc21f86470fee 0x29ec00f88a10096 0x75a00ac50510be) (w 0x279c2568de90112 0x13ac20283e50946 0x191c3d2870b1236 0x20a42328bbe803f)) (q (w 0x293468f8b971152 0x227c3d2879b10ee 0x1d8c3048e1c80a3 0x1cdc16c8321016e) (w 0x14427383e314ae 0x2cc444f889b003e 0x191c43b83b31376 0x17dc3f788070622)))))) (q (q (q (q (q (w 0x10fc3fb8595044a 0x141425285410cf6 0x33c428d88a1027a 0x2c6c22280150a52) (w 0x37a4120859a803f 0x1a32028c77d0dea 0x1443e386fd0c1a 0x5a2028c3650bce)) (q (w 0x1d1c2cd868d06ee 0xb7c3af87890f16 0x295c39b85ab00a2 0x1fbc40384e7080a) (w 0x8942dc870d0bee 0x19ec21f87f70b2a 0x47c2828541062a 0xd9459a4051823a))) (q (q (w 0x2e6c45388a91136 0x11cc35c849f164a 0x1a645084a5149a 0x1e1c2af8b6f0f9d) (w 0x14464584eb0946 0x7c44e8069080a 0x2c6c4508cf1088a 0x540d4851b0a52)) (q (w 0x89432387a510ee 0x19ec21f87f70b2a 0x7e28284a50a82 0x190c0f68bcf03a9) (w 0xadc454882915ea 0x179c1e6881f198a 0xf241ae839117aa 0x165400f8845142a)))) (q (q (q (w 0x1c443fb88070e16 0x150421f86470622 0x5428286a90cf6 0x227a00fc4a510ee) (w 0x2f4c69881651dae 0x228c24f88dd1052 0x1c2c3d28c8b09d6 0x33342ba88450c8e)) (q (w 0x2a94293852b1142 0x129400f88ad0a32 0x7e43b80150a0a 0x21dc29a820f08c9) (w 0x129400a852711ba 0x2374666882903da 0x5443b85190a4e 0xe645724051908a))) (q (q (w 0x59458a889d116a 0x322c24f88a30a92 0x191c38587a5160e 0x14144508ccd094a) (w 0x22b4422857710ee 0x5400f88af00a2 0x15dc43f859080a3 0x5400f88af00a2)) (q (w 0x1e6c19988a280a3 0x2034453846508f2 0x26ec5cc864713be 0x14ac53d895716a2) (w 0x7c457857700a2 0x1b3200fc01510ee 0x2c6c65084590a56 0x14600a852919e2))))) (q (q (q (q (w 0x1c7c27485510dfd 0x6407081210852 0x12a4645813914ae 0x146c450813d0396) (w 0x1ebc3d28b1b088a 0x227c2fb87ef0c8e 0x1ea42948cf11376 0x22bc2e485950b86)) (q (w 0x29ec21f87f700a2 0x5459288a90a0a 0x14629588ad003e 0x151c0e180f10985) (w 0x116c02888a30312 0x148c6788ca1089e 0x7c28d85291636 0x116c5ca4051802a))) (q (q (w 0x2ca43fd406987b2 0xf5c28884dd0dee 0x16440f081df00d2 0x2f60c4856715d2) (w 0x9dc02980c500e5 0x14e0e181c503ba 0x26dc5e2876d113d 0x45c02981651322)) (q (w 0x11cc27580190226 0x191c25487a50f5e 0x131c28884dd1142 0x211453d850507ae) (w 0x164402880bd1146 0x17da029c01f002a 0x2fe6458073938a 0x31608981311142)))) (q (q (q (w 0xd9c45285bb1199 0xaac43c88a10d92 0x29c0118025111e 0x282c414847903c6) (w 0x26cc44f8c331152 0x2644062859100a6 0x29ec02880bd1146 0x1a4282801f002a)) (q (w 0x7c574859100a6 0x28f200fc051002a 0x153c44885771c36 0x29ec2828051003e) (w 0x1c94447401f802a 0x9631a8dc68047 0xa945a886950425 0x15944d189990f9a))) (q (q (w 0x103428040519122 0x25b2029c12b1122 0x39c40ae82310036 0x4ac02983d909c2) (w 0x14622b889100a2 0xf2431987f70849 0x22a41c98293087e 0x106c01f87df040e)) (q (w 0x26e4108804b090a 0x227441482791bc2 0x15dc42f81f503e6 0x21144d183d307aa) (w 0x125c17440a794f6 0xe5c4ea83cb111e 0x228c454820702e6 0x277c6ce80411d0a))))))) (q (q (q (q (q (q (w 0x20a42b289a31342 0x29ec02b889b0f66 0x2284053854f0d8a 0x3160fb81aa8083) (w 0x10402885731b85 0x10605380c5113a 0x217a028c8bf1149 0x19d2020c0410aee)) (q (w 0x195431480a78b2e 0x33141f185bd079a 0x17fc4308989114a 0x19ac33688a100ae) (w 0x12c54f84db09a2 0x227c45488ad08f2 0x164451b8b011416 0x21dc6878e2304f2))) (q (q (w 0x217c0fa81e7113a 0x12e5a888450082 0x2cb41e582551989 0x218402840c58732) (w 0x2854268866d1152 0x2a6c282801f115a 0x28d462f8a0b1c46 0x10453d80c5172e)) (q (w 0x1b6a025c04b16a2 0x3612028c3991536 0x163c1e48b1b02aa 0x32dc0f68399108a) (w 0x12c414804110ee 0xc240aa8bf2818b 0x163c36d8d850d6e 0x14459680410732)))) (q (q (q (w 0x2143d840518082 0x18ec319888f01e3 0x191c2de879b114a 0x15b415988a306ce) (w 0x11e449988a9115a 0x277c592852b0a46 0x21142c88a351342 0x314028889d03f2)) (q (w 0x20a402086c514f6 0xb2445340518096 0x254445288a30c66 0x3a6c1a08a79126a) (w 0x20c401b829d111e 0x226c4d48207079a 0x228402b88ad134e 0x146c2958e851152))) (q (q (w 0x163c75584791636 0x22744dd89df0b22 0x7a40fb884510ee 0x20a4028885f03e6) (w 0xde36280410096 0x1d2415585bd0061 0xdc4578a7b102a 0x229431988a70063)) (q (w 0x22b421f8bdb0b7a 0x211423c88a90a56 0x164461988290a0a 0x29ec50589bf13a2) (w 0x175a020c85f07ae 0x9ec342880719ca 0x228c2ac8583087e 0xf2c1888a5b06ba))))) (q (q (q (q (w 0x22bc53d83cd0ff2 0x22a426884c7006e 0x282c45685051c46 0x217c70487db0b1e) (w 0x3314177867e8097 0x11e4456804b053a 0x16443ed84c71152 0x22bc53d8a0b1c46)) (q (w 0x380c422404b806e 0x217c025882903e6 0x382441440418082 0x21dc0f381e9108a) (w 0x2592020c85f0082 0x58a025c52d019a 0x14615f80cd1352 0x1d0c34280e905c1))) (q (q (w 0x17ac3e781730fa2 0xf341e5835d13c2 0x1ebc02588ad00a2 0x138421f8647100e) (w 0x29ec7538b1b07b2 0x196c45189830a9e 0x1cec3ae8037115e 0x72c05a813d03fa)) (q (w 0x55c06c404b8766 0x2e0c33f40c5879a 0x34541ae85eb0d06 0xb2c66288a905de) (w 0x22b440380c5053a 0x117c4df852b087e 0x1cfc44f804b08ae 0x4f432d81fd18ba)))) (q (q (q (w 0xecc01b88af14f6 0x72c42f80410a9e 0x18cc11b404b816a 0x223c44d85db02e6) (w 0x331415d80811286 0x21142a782cb058a 0x9c4e588a307a6 0x158c62e89bf003e)) (q (w 0x217c02580370082 0x3143d58044818b 0x317400f80271396 0xf5c2b1845f137e) (w 0x1160258041006e 0x229c062c6331575 0x226c4518173131a 0x2acc26f889f1152))) (q (q (w 0x844247849b0c0e 0x385c55287ab0932 0x1042a78037115e 0x217c1e5835d008a) (w 0x170c66585d6821b 0x10fc5ed8583100e 0x22a43e782a50e46 0x15f45ba84790936)) (q (w 0x153c01b88af14f6 0xd7418880450082 0xcd410c88ad0796 0xf340258acd021a) (w 0x158424c803e822f 0x317408b403f9566 0x43419b8335007e 0x10401b83cd159a)))))) (q (q (q (q (q (w 0x19fa01fc0450096 0x15f42638b7508f2 0x10401b88af14f6 0xb2c454829d008a) (w 0x22b401f8cc505de 0x17ac54188a4821b 0x201c337828d10da 0x206421f87950eae)) (q (w 0x12f414e80811136 0x22a4456808b0f9e 0x28453d8037115e 0x34403b809b0016) (w 0x12646bc841d0a2e 0x158453183ff1372 0x1042a7810d1566 0x114025884510be))) (q (q (w 0xfc15d888f0596 0x2acc00281a48103 0x58424c80c908de 0x33140408e1709c6) (w 0x1040258045007e 0x10c00d8900807f 0xcbc2c98a230832 0x8da022cd170a56)) (q (w 0x22a444788170b3e 0x29ec14e881f056a 0x12e020854f006e 0xdc24e8635046d) (w 0x2060cb889b02ca 0x25ac44f8a091475 0x12c6c8888f0102 0x10c51183251352)))) (q (q (q (w 0x11e444884571246 0x4a402288ad0a9e 0x226c03088af02ca 0x6643d088a3032e) (w 0x7cc42281e314f2 0xdc0f0803f1052 0x2292021c85f0082 0x24dc504804b9226)) (q (w 0x164c0ec8505113e 0x5940cc88a30086 0x784450811314f2 0x22bc53d896d03c6) (w 0x20a40f98845006e 0x10e42f8041007e 0x44c275840b09d9 0x2940518e9b113e))) (q (q (w 0x22a2040c005008e 0x18cc452862b117a 0x22e2a78581114e 0x241c4fb86350b09) (w 0x594045889f12ee 0x1c340408a7903be 0x191c2dc87a50f5e 0x141428d88a31142)) (q (w 0x3a9c2c984450ac6 0x211401b88af14f6 0x10401f882903e6 0x206021807710be) (w 0x11a422383dd0c1d 0x1c3443681db0e2e 0x226c403879b0f5e 0x2f8c21f86470b72))))) (q (q (q (q (w 0x25d444f83510c82 0x29e40928129014a 0x14c46cf84c71ce2 0x153c01b88af14f6) (w 0x26a412d847900ee 0x10c491801b1446 0x211445080811122 0x10401f882903e6)) (q (w 0x24d4025408b90be 0x4a44ba82ab0062 0x27ac44f88a912f2 0x228c559899d1a3e) (w 0x11445688a10116 0x288c192847900ee 0x224402189230036 0x7cc42280410102))) (q (q (w 0xc642f803f1052 0x1394095877f12e1 0x6c51183250062 0x10c04088911246) (w 0xfc41481f3108a 0x226a018c85f0082 0x26a44568e8902ce 0x138402883cd065e)) (q (w 0x146c13485930422 0x153c01b88af14f6 0x1e6c20f806c807f 0x282432384ab114e) (w 0x227c451816d0926 0x8442478b63098e 0x22bc53d84791122 0xfc450854f006e)))) (q (q (q (w 0x79c42281e91052 0x217c0208593007f 0x226a021c03110ee 0x146457885f1176) (w 0x10c00f83c90e8a 0x10401f885d1146 0x79c42281e91052 0xdc42f803110ee)) (q (w 0x55c6628114807f 0xfc192815302aa 0x20a40218b1b08be 0x21dc0f381e9108a) (w 0xc642f80410062 0x4543b8829d0775 0x5540ab8421087e 0x382453d889102a6))) (q (q (w 0x10fc3b8403f8622 0xc4453d829d0776 0x227401b88af06f2 0x2b72020c85f0062) (w 0x29e404a80cf00aa 0xfc6cf8e091ce2 0xde40fa88450cb6 0x7ac43b8037115e)) (q (w 0xc444e81f71052 0x78a020c04110be 0x10401e801b029e 0x22bc1bc803f0b26) (w 0x7ac43b81f5108a 0x22740fb8829006e 0x2a6201fc85f0062 0x22b2020c3d709c2)))))))) (q (q (q (q (q (q (q (w 0x18cc06288a5102e 0x263444788a70552 0x334c0308165042e 0x33400d8a791152) (w 0x2dd402084790936 0xde453d84d909be 0x228c704854f1306 0x196c62e889f115e)) (q (w 0xfc01b81eb10ee 0x7dc4148033007a 0xc444e81f5108a 0x27dc028401b90be) (w 0x367c00f815103be 0x196c45180330036 0x7d442281f71052 0xc444e81eb10ee))) (q (q (w 0x56200dc03710be 0x26c53c800b01da 0x20a40fa8845012a 0x22740f5887703ee) (w 0x6c01f885f0062 0x224462c8210807b 0x10421080d08083 0x382401f801b007a)) (q (w 0x7d40fb88451052 0x6e42f8031113a 0x29e40ac40319bea 0xf66888b8b045a) (w 0x24d401fc8f90095 0x11e415588a1115a 0x22a428d852b113e 0x2c942c789bb0b22)))) (q (q (q (w 0x223c01e887715ea 0xf2444d8bd51062 0x6c01b88af1662 0xf2a01ec0311052) (w 0x26a41ca81c904e6 0x167a01ec01b007a 0x20541b388a70b7a 0x14ac23c82b3115a)) (q (w 0x2c942c785911152 0x22bc53d803d113a 0xc4414801b006e 0x18042138792807b) (w 0x10e45289130083 0x223c0428051917a 0x227c4508a790c22 0x228c159815b08f2))) (q (q (w 0x259c24484190a3e 0x33c42b388a90a52 0x29ec44e8cb7164a 0x20a400d8037115e) (w 0x10a030c03d0062 0x223c04282ab102e 0x25944d488ad13a6 0x159c20c88a302c6)) (q (w 0x22bc53d88a9093a 0x20a4030801b006e 0x115c44884790062 0x6c592889f007a) (w 0x10e01e801b1aba 0xfa030c5751d4d 0xb1c454803f917a 0x10c03040819136))))) (q (q (q (q (w 0x163a01ec01b007a 0x6dc0da83c902aa 0x6c53c81df007a 0x22b449a88a48087) (w 0x14ac23c86331142 0x164445388a90a36 0xd943b48b250b1e 0x226c021889d054e)) (q (w 0x77c0b281b7030e 0x21453c8037115e 0xc44148d87111e 0xf4082800b113e) (w 0x14445140438036 0x164c454856708f2 0x29ec1538b250b1e 0x20a40428037115e))) (q (q (w 0x25c4308888f0062 0x61401e81df029a 0x2045ea40518036 0x22741e48b31079a) (w 0x77c4b8814b00a2 0x18440c2888f010a 0xdc4578a7b0086 0xf401888290036)) (q (w 0x108c3e44043913e 0x2bc44d806702fa 0x2d4c45189d306ae 0x6ec0db8567040e) (w 0x163c491854f037a 0x32dc232803d0212 0x21dc59288a90902 0x20a444f801b0086)))) (q (q (q (w 0x202402540518062 0x22841e6829d117a 0x144033c51b02aa 0xf401b88af14f6) (w 0x2c944548cb708ca 0xc4414804310ee 0x852028c89f0036 0xaac01580411226)) (q (w 0xcac4e9888f015e 0x106445189a90296 0x33c42b383c9081a 0x22bc2c78593037a) (w 0x120465b8465006e 0x10c43b8b251152 0x2c0188829113e 0x6c01e810500a2))) (q (q (w 0x119459288a900ce 0x227c0218877196e 0x20a401b88af14f6 0xc600d803d0062) (w 0xf408589b30b21 0x26cc03080310036 0xc400d803d0216 0x332c508806a8063)) (q (w 0x160c3f085c5114a 0xc1421f827b117e 0x22bc53d889d142a 0x11e42828031006e) (w 0x126c454848f113e 0xf600d8c5f115a 0x18ec4538687111d 0x228c44d86a10c66)))))) (q (q (q (q (q (w 0x2f44da83cd072a 0xc401b88af0796 0x123c44f821109ba 0x1fdc01e849b1152) (w 0x29ec3338a6d087e 0xf600d8c6718be 0x228c0e685550771 0x229443088a7125e)) (q (w 0x34bc583893709da 0x1e943d7803d10ee 0x22bc53d86470f36 0x14140188845006e) (w 0x134426d8479003e 0x22b4247889f0422 0x6c63388a118be 0x341c1ce403d8b22))) (q (q (w 0x137406580c904e2 0x7bc43b8a0b0b22 0xdc01e8cc5113a 0xf601888450036) (w 0xeec44d835d1d99 0xdc4578a7b0f6a 0x21140f788770036 0x17fc32c40438062)) (q (w 0xedc61e85d71152 0x227450a8043053a 0xc401b88af14f6 0x6fc27b4051915a) (w 0x201c0288cc501b2 0x149c20e843f0ee2 0x33c444883ff0836 0x6c53d803d0a9e)))) (q (q (q (w 0x201c2eb403d8062 0x22a421f85831996 0x15d444883ff160a 0x22bc53d854f19e2) (w 0x864282801b006e 0x244c52f4051915a 0x1f8401b88af0e12 0x3362030c8070fee)) (q (w 0x1844548c3309a2 0xdc45785eb0cf2 0x164423c801f0a0a 0x21844524067900e) (w 0x223c0428ca31296 0x1fec0b283450c62 0x16e45c5879b0e1a 0x227c26e84d10c8e))) (q (q (w 0x18bc61988a11bbe 0x7c53d8c410922 0x11e457483831136 0xc443d580510b22) (w 0xd745ea8395079a 0x7e444e801b0796 0x211441481ed10ee 0x255415740818062)) (q (w 0x229c30086a3152e 0x15542a88a5f0c66 0x1f843fb880700ce 0x228c0fc889d0a0a) (w 0xdc457801b017a 0x164423c88ad0432 0xc442281ed10ee 0x14404088a9087e))))) (q (q (q (q (w 0xc443d5889b0c52 0xd745ea83950706 0x227453d83cb079a 0x20a40f6887703f2) (w 0x14600d8031108a 0x22b453d88171a9d 0x153c513875480cf 0x11e405d8591104e)) (q (w 0x180447c889f00ce 0x1772033c037115e 0x10fc24187e11996 0x22943d488170b7a) (w 0x223c03388a70c66 0xe0c10c82b71136 0x22b427b835d17aa 0x22bc00d850514f6))) (q (q (w 0x207c454829d006e 0x20a40fc889d00a2 0x19e0188845007a 0x226c4478341007d) (w 0x2f041038187056e 0x33c4450838700d2 0x386c28c85211972 0x207c45480670a4e)) (q (w 0x7e443b889d00a2 0x29ec01e882903da 0x211400d8037115e 0x8ac55e403d8062) (w 0x14635283c2807f 0x125c45e40678b26 0x2f044e988a1111e 0x20a42b38e19004e)))) (q (q (q (w 0x317c2c7898f127e 0x18cc45285930cae 0x9c40188a7b00ce 0xf401f820704e6) (w 0x2ad201fc0370036 0x33c44ec89ad082e 0x2a5c2c787e30a9e 0x2d0444e406788f2)) (q (w 0xc442281ef03da 0xfc03388a680d3 0xdc2c9829d115e 0x22a201fc03d0036) (w 0x6c2c7803f0326 0x9c3ec403f807a 0x2f540dc87cf056e 0x122444e84f706ba))) (q (q (w 0x153c678856703f2 0x163c2c988ad1052 0x1a443b803f1be6 0x6c01b88af14f6) (w 0xfe01e8031108a 0x9c391843f00c1 0xd741e687cf0622 0x20a40fc889d0796)) (q (w 0x159c23c84890932 0x163c2c9854f19e2 0x6c01b88af14f6 0xf44568031108a) (w 0x126c2c94061807e 0x206426858e80d3 0x1eac5ea408b8036 0x20a40fc889d0796))))))) (q (q (q (q (q (q (w 0xc4422801b1be6 0xfc04588a900c2 0x127c66a403d807a 0x1861c883ca807f) (w 0x7e4414801f1be5 0x22e01888450036 0x159c35687230a81 0x29ec2c7859319e2)) (q (w 0xc440188037115e 0xe441e48327115a 0xf4045889d0036 0x8ec453408b803e) (w 0x1d6c00986330e82 0x16e43a688a50b8a 0x1cec39e88bf04f6 0x7ec44788a90e46))) (q (q (w 0x2d415d82cb0d86 0xbbc01881a914f6 0x22b41d9829d0396 0xf468d83110dca) (w 0x22c3c040138036 0x6c68d830905fe 0x366466c4095807a 0x15c404a8dc51b86)) (q (w 0x36140098107195a 0x346c17f8309060e 0x814101801b0722 0x10a009c08b007a) (w 0x317c50a843f0ee2 0x4c44e81f91052 0x211400d8a7b053a 0x126c31340138062)))) (q (q (q (w 0xab42aa8c3c812b 0xedc04a88a90b86 0x1f8440386830086 0x10fc2c185bb0ee2) (w 0x1c8c4568a1504f6 0x20a46338c5f172e 0x6c53d889d03f2 0xbbc1028031108a)) (q (w 0xdc45788a3007a 0x6c00980610026 0x6246de4013807a 0x4e00d80130087) (w 0x1e94583849f19b1 0x29ec63388a10c8e 0x22b418482ff0116 0x7b441483c9064e))) (q (q (w 0x21dc0f7889d0722 0xf401888450026 0x285400740138036 0x5ec44d8b1f113a) (w 0x37dc57e8b19111e 0x4c09e81190a16 0x61c594400f915a 0x1c2c00788771a0e)) (q (w 0x10fc32387710e42 0x211453d8b9b1146 0x317c6fa88911142 0x84426884dd18ce) (w 0x6e247889f1be6 0x297c2de8bdb1429 0x10fc3fb88ad114a 0x1a1c035403d94f6))))) (q (q (q (q (w 0x18405588a280c3 0x29b401e8633114e 0x22a400f88af1032 0x297a030c89b113e) (w 0x227450a83bd1232 0x19b41ae83990da6 0x22a400d80610af2 0x105424d8211091e)) (q (w 0x1c8c53d801308f2 0x7c6338c5f1bea 0x300423a401b9be6 0x44c08d8b0b08d6) (w 0x24dc43b84a10956 0x2114007850d07c6 0x1c2c21f87210ee2 0x191c3d787a50f36))) (q (q (w 0x14d2030c8a514f6 0x1dc43b808b9a5e 0x18cc0308614812b 0x118a050c8a10e46) (w 0x28e00988771a5e 0x227c030833f1775 0x28c370844307c2 0x28445388a10e46)) (q (w 0x159c4518577115e 0x16442a78e9507fe 0x319c62f8b970036 0x26c3bb40a39bea) (w 0x18ec0b286e11a0e 0x3c030858110ee 0x1dc44508723108a 0x1ebc385843f0e42)))) (q (q (q (w 0x2844538a7b0c8e 0x3a541ff85671146 0x317c00d85910a9e 0x28c44d8df518ce) (w 0x11da007cdf3003e 0x1bc22183e1012a 0x228c050800f113e 0x159c1ff840f083a)) (q (w 0x6c2c88e950a9e 0x319c62f8b971be6 0x3e0098a7b1bea 0x29ec009820f0a69) (w 0x6e00788771a5e 0xd741c189091139 0x10fc05f87330ee2 0x2a40ef89e50226))) (q (q (w 0x4c683818712ee 0xef2030c46114f6 0x4c44e8a1506ca 0xb840c087d080df) (w 0x40c38c875d0dea 0x5240a38685005a 0x10fc39080130b06 0xeac3218688805b)) (q (w 0xa7440f88a90afe 0xc4418b83cd1a36 0x1fdc3f081a9005a 0x51a016c43f100e) (w 0x7fc188871b0206 0xd741b4836d0792 0x13ac25084ab005a 0x6a400980bf1612)))))) (q (q (q (q (q (w 0x191c3d2843f0e42 0x77c3b68990805b 0x22b4037802d0226 0x1dc439188a1108a) (w 0x2f72037ca7b087e 0x7c4d985790996 0x1bc4578a351732 0x4c00d80611136)) (q (w 0x228453d800f1052 0x594348401b8e46 0x21dc6978dbd00c3 0x29ec009858f017a) (w 0x6e00d88a30ace 0x370a037cdc10b1d 0x1bc67885750912 0xd741de401b8036))) (q (q (w 0x205a037c89d142a 0x11e44548a7b0556 0x18dc44785911882 0x3c41483d70a5e) (w 0x11aa04ac8a5115a 0x78c625807716ca 0x34bc08d879b0f4a 0xf8c49b86470226)) (q (w 0xeb453d83ff1142 0x228c282884519e2 0x21dc25289c88143 0x3a5a051c8a10026) (w 0x25454f800f0c56 0x18cc45280a115d2 0x1b204ac01b113e 0x36e405140a1810a)))) (q (q (q (w 0x22ca051c5051142 0x7c0518a9f0866 0x74c49c85b88147 0x2a7c66b8af902ca) (w 0x2ffa055c01f0026 0x22842978bcb07a6 0x211405188990156 0x7c2b3889f115a)) (q (w 0x2282051ca7b10ee 0x22a41d6862d1436 0x11ac23c84810b22 0x109c323879b0f62) (w 0x228c04a8a7b114e 0x6c44f800f1052 0x25405e80a2812b 0x25600d800f1052))) (q (q (w 0x191c45087a50ef1 0x29ec08989910262 0x223c43b81e303c2 0x25403b80850106) (w 0x227c00788290a0a 0x261c44e40958036 0x4c44508723005a 0x78c0f081131322)) (q (w 0x29ec03b8d071136 0x153c456800f1052 0x22bc2b388a307fe 0x15c456d88a9146a) (w 0x21142c9858f19e2 0x1c8c319803c805b 0xf43568026807b 0x29ec323879b0f62))))) (q (q (q (q (w 0x22a42b388a308f2 0x33c4244857115b6 0xb601685930b1e 0xf63d888bd0b3d) (w 0x60c44740a3913e 0x28c055c077010a 0xb43cd80531142 0x228c454889f0c8e)) (q (w 0x15c423c8adb0912 0x163c2c98cf10ace 0xb6007882914f6 0x1e6c029cb3f1149) (w 0x10c4518647117a 0x26ec23c889f0156 0x15d465088a91142 0x2c6c2948b250a36))) (q (q (w 0x20a453d802d012a 0x2e84276402d801e 0x1ec0f1811309d6 0x1e6c3d2803d00ee) (w 0x26440068a7b0c8e 0x2f044548b951142 0x32e4222849108b6 0x146455285211122)) (q (w 0x3c41485050a56 0x228c0168e1b08f2 0xaac035400d8086 0x20a431988a700ce) (w 0x22a451a88af001e 0x3470d858f0326 0x2844534067805a 0x229203dc7bb117a)))) (q (q (q (w 0x9c450807b00ce 0x15c45e088a91c32 0x228c006858f0326 0xb470d84790086) (w 0x3653d800f1052 0x3400f8a3500a1 0x19c2006c02d1c36 0x120423488a107b6)) (q (w 0x38645e0846505ce 0x163c41485670ae2 0x7c0068877001e 0x1b2c3db402d9152) (w 0x2d445484610eb2 0x1446af889e80a3 0x383c18885bd0fc2 0x22a453d843f0fee))) (q (q (w 0x144007882880a3 0x7c01688ad0b92 0x22a453d8aa90f36 0x7c51a88af114a) (w 0x163423c84a6805b 0x7c040802c80a3 0x34bc1cf8050805b 0x3c4148915164a)) (q (w 0xb400f88770026 0x191c3cd870b113e 0x3262028c00d14f6 0x166c32f866505ea) (w 0x642998cef0f7a 0xccc23380df02f6 0x24545c28bbf026a 0x227c009882908ca))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc323879b0e16 0x227c41484810bee 0x228c02888a9001e 0x16a40068a7b10ee) (w 0x7c2c64051805a 0x2e12033c0510ace 0x4c41484651606 0x227c0068a7b10ee)) (q (w 0x3c3cd870b0ace 0x11e40288a7b0c8e 0x18e4016405180ce 0x44061402d80a2) (w 0x386c65c8d5e80a3 0x223c00088a680cf 0x2294009863b0c66 0x1cd44bd8bbf07ca))) (q (q (w 0x228469788bd122a 0x4c2c7852b0a32 0x1194414802d14f6 0x227c0068877001e) (w 0x159c09a88a28003 0x22a403384650002 0x3453d88770026 0x22a000c00f1136)) (q (w 0x453d8013164a 0x3443b800f08ca 0x1ee2b3802680cf 0x1ec56c86730441) (w 0x401680670a32 0x357a000c0010c5e 0x6e00d89bb1bb2 0x5946de40678002)))) (q (q (q (w 0x3c41487390746 0x3453d88770026 0x2c6a033c067113e 0x3b1c27b86dd0c2e) (w 0x2862bb83990b1e 0x164445484790079 0x146c4508829164a 0x14ac00d8465113e)) (q (w 0x228c333897b10ee 0x3453d8067183a 0x3fa01ec00f0b1e 0xd9c47382f706ee) (w 0xacc45088bd1022 0x2274232807b0902 0x1aa46da8e191782 0x3453d88770026))) (q (q (w 0x15c44148067005a 0x15dc4578cf107fe 0x25ec02940a39152 0x120445086670762) (w 0x6c44f846500f6 0xf459288a90146 0x20a40068a7b10ee 0x19c60e88a3001e)) (q (w 0x1ec045403d805a 0x6c04a84650b1e 0x3453d88770026 0x6e01e802d001e) (w 0x34bc45e83430095 0x119403d84811142 0x21dc2b88e191782 0x2114414800d14f6))))) (q (q (q (q (w 0x167a025c02d1152 0xd0c4bd88a71d66 0x245404184810e6a 0x14844508d2f1782) (w 0x6c025858f0a32 0x29ec43b80131152 0x228c0078829001a 0xf44228067183a)) (q (w 0x3e0c9868a801b 0x254040401b801a 0x3601e800d0036 0x30200dc7710fcd) (w 0x15a01ec1eb02da 0xcc0b1404b948a 0x18d401340339352 0x19e4e381d480a7))) (q (q (w 0x1d3c44b80f50ff9 0x1922040c6df00f7 0xf643ea85651c2e 0x5e457c408395f2) (w 0x2a7c324856318de 0x33fc3a78cd70a32 0x22e0cf86ef0e5a 0x1a3c04140958102)) (q (w 0x1522041c09519ae 0x335c04080830116 0x22e3d38bba8107 0x22bc5d4806f0db9) (w 0x1cbc53987710116 0x1c9c00981d10e62 0x140c089812d0a32 0x10cc45385a307ee)))) (q (q (q (w 0x108c041859718de 0x1cb42a481651166 0x2a7c66b8a5b10ee 0x219c2d1406f8e5a) (w 0x140c55083f107ee 0x682045c08319ae 0x1bc0458131001a 0xfea037ccd7000e)) (q (w 0x136c1ec84310b6e 0x140c5018cd9081e 0x1bc00580f301f2 0x335c459854900c6) (w 0x1be6e580638106 0x20c66b83f30b0d 0x2efc414408b80de 0x15ec39a897b0cb6))) (q (q (w 0x217c43b83df1b8e 0x1d4428781991136 0x17d44c280f30016 0x16dc454888f0b46) (w 0x22c44f861f15a2 0x1a6c50183db0226 0x20c031806f0e5a 0x2102031c01319ae)) (q (w 0x3b0c414406f8026 0x4c006865b10be 0xf8c0378d2f005e 0x229444f88a9111e) (w 0x18cc31a862b0c6e 0x18c0e5889b1142 0x1be35b861c805f 0x27a2041c1970dd5)))))) (q (q (q (q (q (w 0xbfc1e3408b832e 0x28e2548662812b 0x2ae1e4830d1325 0x2be54589d90bf9) (w 0x179205ac47917b5 0x1cc27540bb8c02 0x264243847680e7 0x2f658e86468133)) (q (w 0x30e442892d106d 0xce0b18033059d 0xe6103822f0071 0xe2018c0310161) (w 0x35e413983d90212 0x11dc06880d70862 0x1426b814d090e 0xe6010801d0052))) (q (q (w 0x34406b82730065 0x31d403088768067 0x18653d846d0916 0x184019850500e5) (w 0x127c0898a7b0072 0x8400e80b11142 0x18bc31e80f70276 0x2bd429a40338062)) (q (w 0xcc43b863d14f6 0x163a018c1130062 0x3dc0188d9919fa 0xce15588288063) (w 0xe623b87b90885 0x1864dd8a2b0b25 0x1ce2798aaf0b25 0x13442c740318062)))) (q (q (q (w 0x33f2062c9b309a6 0x259c2c985911566 0xe2064c0f7026e 0xe623b858d0a7a) (w 0x33f4268853d133d 0x2a401484770072 0x3dc03980c9000a 0xa631a80c50062)) (q (w 0x349a018c4c5004d 0x276a01cc5b91b92 0x1a22039c35d02ca 0xf341e4829d06ba) (w 0x133c17c40a98622 0x2cd405789951022 0x3261e28468818b 0x22b2065c56917d1))) (q (q (w 0x5ec0e940cd8b16 0x8445a340898112 0x235c29b8834819f 0x3b668082ea81af) (w 0x212441681ed10f5 0xa8c3ee40ff83e2 0x2a7a081c2650552 0x2d6c4c041059602)) (q (w 0x1dc461a410799ae 0x5a084cbb5087e 0xf62085c5b90126 0x131c4c18e0919c2) (w 0x16f45c187b7021b 0x97c4528705102e 0xa34145821b115a 0xbdc33387571452))))) (q (q (q (q (w 0x285444f82a90212 0xf4208ac3b313de 0x7fc23d847d021a 0x2294133831b102e) (w 0x199c5148b69115a 0xecc50a82f70552 0x27bc08a80851052 0x22a41d9889f0212)) (q (w 0x16b42018594821b 0x17cc32641158b7e 0x217c4b7889a822f 0x46e53d85b88233) (w 0x164208fc59911fd 0x1272090cdc30ae6 0x1f4c2f682111366 0xcbc6f58593137e))) (q (q (w 0x29ec14641258a56 0x4b653d828a8257 0xa3a098ca7b050d 0x29ec1df413594f6) (w 0x4ee53d81d28273 0x14d209eca7b0779 0x29ec57e413f94f6 0x50e53d8b108283)) (q (w 0x160a0a3ca7b087d 0x29ec2fb414994f6 0x53653d85fc8297 0x199a0a7ca7b0c8d) (w 0x29ec348415194f6 0x55653d8ba482a7 0x1d220abca7b1985 0x29ec1d0415994f6)))) (q (q (q (w 0x57653d87a882b7 0x2dfa0b1ca7b0f9d 0x29ec404417194f6 0x5ee53d881482f3) (w 0x20aa0beca7b1021 0x29ec45f418194f6 0x61653d86248307 0x205a0c4ca7b10b5)) (q (w 0x29ec093419394f6 0x68653d8492824f 0x230a0d2ca7b0ee5 0x29ec47341a994f6) (w 0x6b653d89ce8357 0x1f920d8ca7b126d 0x29ec2a241b594f6 0x6e653d87f4836f))) (q (q (w 0x1eea0ddca7b1551 0x29ec3ce41bd94f6 0x70e53d891a837f 0x22f20e2ca7b1cc5) (w 0x29ec43241c994f6 0x74653d8450839b 0x206a0e9ca7b1329 0x29ec74f41d594f6)) (q (w 0x76653d89bc83af 0xc720eeca7b13dd 0x29ec0ba41e794f6 0x30653d80c082eb) (w 0x28720b4ca7b02d1 0x29ec01c41e994f6 0x2ee53d80ba8073 0x2f20b3ca7b02cd))))))) (q (q (q (q (q (q (w 0x29ec05f40bd94f6 0x2be53d80ae817f 0x29420f5ca7b0bc9 0x29ec51041ed94f6) (w 0x30e53d80c283df 0xf20f8ca7b05f9 0x29ec033403d94f6 0x31653d80c480cf)) (q (w 0x35a044ca7b0111 0x29ec08540d794f6 0x43653d810c8217 0x1ba051ca7b0145) (w 0x72c3d6406f8612 0x7d61c982b083e7 0x2502018c0311b31 0x12345d941f7891a))) (q (q (w 0x7ee1c2823283f3 0x2aca0fec2dd0cd1 0x105427c42039522 0x1c4c4eb83eb132e) (w 0x83e682817c8413 0x2f2109c0af115d 0x3a9c45083db1a5e 0x26742b1820308ee)) (q (w 0x152c24f80291db6 0x199210ac4390a9a 0x19c43b4217945a 0x228428285291a5e) (w 0x4c03b8593093e 0x2943a5899d1566 0x19e21c854d042a 0x19c2a680290405)))) (q (q (q (w 0x4ea033c4390e96 0x5940a7870b15ea 0x342052c63d00ce 0x121c04c83fd0826) (w 0x1404087c10966 0x15402d84390012 0x67c31a85a3014a 0x180c216405580ce)) (q (w 0x1c0c66481b70f22 0x229c4548ca31136 0x534539811d145a 0xd7410486dc8133) (w 0x33241a288af0bfe 0x229c65185851136 0x16c0c78165145a 0x534539811b0e1a))) (q (q (w 0x223c31a8067033e 0x4404c88a10c7a 0x53c0a9870b0276 0x11c298846100aa) (w 0x18bc31e888f02ca 0x4c033819f0c6a 0x11e033819910ee 0x226c457836f1085)) (q (w 0x1564478ca310be 0x1522023c639008d 0x984121405b99ae 0x19e21382270bc6) (w 0x26615380850259 0x1fe03f87c502a1 0x256201fc679007d 0x7aa052c905135e))))) (q (q (q (q (w 0x329c0a740d182ea 0xbcc09e411d87c6 0x11aa0bac2df0626 0x223a047c08f07ce) (w 0x1214082418f97d6 0x5bc16d4203946e 0x4142c7416f8d4a 0xa940308ac8820b)) (q (w 0x18628d85930b1e 0x22720b4c169115d 0x1dec08d40b98172 0x3ee07d84c48413) (w 0x227210ac6170c95 0x5c08d42198212 0x5dc0a942218552 0x13402781b682ef))) (q (q (w 0x87c10d8130809b 0x86e122888e8263 0x8964fe88b91209 0x3445185b502a5) (w 0x8ae259895a844f 0x23520e1c6b30385 0xf2a116c0bf11de 0x217a06ec39701ba)) (q (w 0x8be00688a31c96 0x312119c00d10bd 0x226c45388a906ca 0x387c3b040c5913a) (w 0x382466e424185c2 0x22a41b1820f03a6 0x956016824590be 0x882130c35d13b5)))) (q (q (q (w 0x2b0475c42658126 0x9a62b287d7116a 0x6da138ca171d71 0xcec0a9813b00a2) (w 0x1fcc26682dd067a 0xd7c1b0870503fe 0x52c3f7814f0e16 0x186c133844a80a3)) (q (w 0xc5418d83b5080e 0x2ba474a42678b7a 0x15dc5a88c670422 0x9de2298ac484e7) (w 0x41a13dcb511429 0x2b1c47842878aca 0x144c4fe428b91f6 0x14746304215842a))) (q (q (w 0x89634e8224851b 0xf4c1ea851d086d 0x15bc34e880e851f 0x2adc2d642a599ae) (w 0xabe24f8bc8855b 0x268a158cb431576 0xad62c788af1372 0x26e455942bf88ca)) (q (w 0x25bc23282c78b1e 0x217c0b580c08593 0x223c44f889b001a 0x12ec09942cf8c76) (w 0x311a099c50109f2 0xf6c1f78baf13ae 0xb3e31c82ce85bb 0x26ec53f85291565)))))) (q (q (q (q (q (w 0xb8677e88de85bf 0xb9e53f8ab31ac9 0xba6163892b0fb5 0x22ba167c013059d) (w 0x229c4548ca310a6 0x30430a42f5945a 0xbf63178dc685f3 0x38417982410275)) (q (w 0x19a44ed81530e16 0x37bc57a4241829e 0xbfe00f802d0de6 0x7c01682c910bd) (w 0x197415f42c99136 0xb4451885f0de6 0x1ebc38682c9003e 0x53c08d88070e16))) (q (q (w 0xb631a889b0d9e 0x227c31b80c1111d 0x18d4016802f18fa 0x15dc1cd80a0805b) (w 0xb6009802c805f 0x152050c9111051 0x24440b588291a4a 0x226c4548ca310be)) (q (w 0xb408d875b001a 0x297a02ac63d111e 0xba45f585050622 0x217c4b78465058e) (w 0x1c2c006889b1152 0x18fc0a387f7029e 0x4c167802d00aa 0x1fe20b5c62f00ab)))) (q (q (q (w 0xaf43fc42bf8596 0x223c5348118857b 0x348c3eb82bf057a 0x1c2c02a8d1f0396) (w 0x466006816b029e 0x2c9c69187d7057d 0x15468f800d0232 0xbfc12040558396)) (q (w 0x226c31e888f114e 0x3402a81f3005a 0x41469741198026 0x22bc2c08b510a9e) (w 0x89c0a78a090f5e 0x229c451889f10be 0x7cc08c802d0396 0x227a0b5c055001a))) (q (q (w 0x5ac45181cb839a 0x3408c8055005a 0x30444f402d8026 0xb4318862f111e) (w 0x4c02a800d03e6 0x6541f681de805b 0x23cc07e8a4a80ab 0x1cc1e541198ece)) (q (w 0x60403b829d03c2 0x8f408d875b03da 0x7c4299834680e7 0x5ae08d870d05b2) (w 0x7fc6a4817f03f9 0x17a4302842b02d6 0x5345398a2d03d6 0x5ae452820d0416))))) (q (q (q (q (w 0x5fe42f8173046d 0x240cc843b12bd 0x237c53e8d6a832b 0xb4c3d541cd91ae) (w 0x464728887312fe 0x16cc06e894683db 0x37608c856f03da 0x23ca08cc8f91051)) (q (w 0x6da0f6c7671a06 0x1fbc332849f1002 0x8f463941f18296 0x7f6134827083e7) (w 0x2ba42978c8d0c7d 0x168c2b280810b1e 0xb6c25841ff8cda 0x339c28c82030b1e))) (q (q (w 0x14ac022858e846f 0x219c2b38868808b 0xaec4474107820e 0x26fc24e8592847b) (w 0x1464013858e8483 0x29fc29382e684e3 0x77c6ff81e08577 0x2ac35b858f0982)) (q (w 0x1e5452587c105c6 0x2062d180810c7e 0x2b215ec8f900d5 0x9f412b40ad84fa) (w 0x93e127888e84af 0x223a15bc2b7111d 0xa64447409f813e 0x2ce13e80b28533)))) (q (q (q (w 0x223a164c27d0c7d 0xa444474297852e 0xb2e13e82cc8523 0x2012166cad1111d) (w 0x1bac44742cf84fa 0xb664f1888e85a7 0x223a16dcd87111d 0x96444742e39242)) (q (w 0xb9e6c8888e84b3 0x223a04ec09d111d 0x1e0444742298452 0xc16530888e85ff) (w 0x200a0a2c145111d 0x27a4447430784fa 0x43e087888e8613 0x1dda185c27d1491))) (q (q (w 0x1624447430d84fa 0xc5e4b9888e8627 0x223a18cc27d1719 0x9f474742fb85f6) (w 0xc76474888e8637 0x223a190c9ff111d 0x9f427d43258d56 0xcae50c888e864f)) (q (w 0x1f620fdc27d03f5 0x9f4100433384fa 0xcde4b4888e8403 0x223a19dc8ab111d) (w 0x22c447433d948a 0x20e041888e8117 0xa32025c04b111d 0x1254447427d84fa)))))))) (q (q (q (q (w 0x8a40948334851b 0x27c0c782e703c6 0x2b3412c826b047a 0x8f404f8c3b031e) (w 0x14942e78696831f 0x3102075c32f01d6 0x14ac4df4229804e 0x153c2c840eb81d6)) (q (w 0x1b451b803284d7 0x11e40b3861b115e 0x163c2c987e10a9e 0x3442f80150d9e) (w 0x80c2128c188067 0x6243fb882916a2 0x1b431a889f028e 0x22b445488a50b7a))) (q (q (w 0x127c18080a6865f 0x33141e480ab169a 0x1fe421283e30a1a 0xb1c32d88a10a0a) (w 0x20643e2800d020e 0x1fdc45781bb0f4a 0x1b40c48829028e 0x227c197889b0066)) (q (w 0x22b445485bd0c6a 0x22ec45140a7914a 0xcbc45780a70157 0x226c45485bd0066) (w 0x22b4452800d10be 0x3a7444f40338c56 0x22bc134899b1146 0x542c7854f02ce)))) (q (q (q (w 0x29e453800d10be 0x1ec41e6807704b1 0x81c24088a3056e 0xb04414889f03fe) (w 0x22a43cd818f17f2 0x53c3d780a70526 0x226c0168877115a 0x5cc13041678066)) (q (w 0x7f44d088a309ee 0xb24453800d10be 0x1ebc053829302ce 0x22b444d8033029e) (w 0x2a2c23c826a82cf 0x59c457836f02b2 0x217c44d88a90b7a 0x229c45688a5001a))) (w 0x5660198147100e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711631005),(1,220453289410566),(6,157),(7,16712081565),(9,33),(10,14563901555),(11,130868618266211813188427790),(13,15200409883151800991773),(15,1777779),(17,68727060930606),(18,129203219849231),(19,995415378846400626),(20,14161666199),(22,12953534495),(23,1139547058119876722),(24,8154442781860782784658),(25,1117021915640766650),(27,2072609),(28,927820691297132586),(30,3357663241522982936605),(31,124252666609747),(32,309519165923762285324668370958),(33,14698143901),(34,1121502420758896784),(35,14698537099),(37,1139516821147476014),(38,58830448975883),(40,168799994745464304825357464564836117774367),(41,1058467423098429554),(42,1058466322848145555),(43,139102583791803),(44,87420772081710),(45,990912328974418034),(48,14429659250),(49,14698602610),(51,60149737269758787654810196241998233606),(52,16175005841),(53,1892398),(54,1925166),(55,134704738541683),(56,7708108006276379231926934898696224),(57,7121159343620470726694),(61,1017933926738583666),(63,517972787999858726),(64,23021427557448894852763279870220646962679447224434),(65,842260550821765166),(68,10551947481160811274251),(69,102815008645166),(71,12322888955435275247623),(72,963221926042033300959301853199),(74,869298094323687600),(75,79724190720046),(76,11142189240628413808657),(78,765704855117422638),(79,87420906364974),(80,11142482000992471957535),(81,522480784801194034),(82,626472924366146531821647741042),(83,1558374122051756091),(84,940945658153299783740753281081),(85,981853445894397981),(86,7600707155339020124207),(87,563012083009683516),(88,117658348617879),(89,7600770205733803311151),(90,124527071028590871707451480),(91,2361439975203838165016),(92,864776900563828769),(93,4612203994514123972650),(94,47834259308566),(95,517963990832963606),(96,355810211233259546),(97,708172430461504676964849680406),(98,594281948101817450320989405216),(99,1080969473349263407),(100,826971452515142071626267508750),(101,626472924366164547869290889416),(102,1693489807118499896),(103,1121517267924451473),(104,307043890308155370335036063782),(107,708171223306572491213976625178),(110,76473745650166569039773810),(115,28110587807869520008265734),(117,1139547610426122393),(118,1139531664017473651),(120,827014676003549909359528370193),(125,981901281160552563),(127,864778000075456545),(128,6936839127603273488371326264623110),(129,37480722140570882396266543),(130,14765711505),(131,76170997641384606744297586),(132,8855301882247194730528),(133,2914878324013321682975),(134,74962256289203557771894816),(135,6936818037214422122542),(136,995394484165582994),(138,113652235457531251960594505),(139,626472621396740794924316057715),(140,43525941701110664744362031),(141,432),(142,463918595677175822),(143,8855491060922825105507),(144,16980304080),(145,3172948079714691530758),(146,1121528261563850866),(147,11807033183448947097632),(149,1360113478899384334),(150,1360113478899417102),(152,1360118426701742121),(153,65289927250941268380926066),(154,1360112928808026126),(156,1441187618913386528),(157,1288047087694594062),(158,1441187618913452064),(159,17594266599438),(160,10551929440923711389721),(161,11806479192865420607517),(162,87421241925678),(163,413),(164,66528238829624),(165,420),(166,416),(167,428),(168,424),(169,17594266632214),(170,10551947485558790660121),(171,10551947455322220896270),(172,1117024664419836090),(173,517972787932479526),(174,544999334170386520),(176,136902151200949),(177,563016481593065532),(180,9297704011934028619836),(181,38884584115677994304688532660662124583),(183,5111783781060906561748544192118899),(184,23879015370781403396653070),(186,792374110366181861467627921426),(187,409845160357314579),(188,4612194984014454849553),(189,563012083009585200),(190,35738154827808),(191,623994323982787374921223200815),(192,26391433527334),(193,544997684231733304),(194,563013732679901276),(197,911196412063923903318952042561),(198,8634058098081557733406),(201,544997684231667760),(202,8670956120620299018355),(208,50583642456090),(210,264946977058585738679398121486),(211,132504104542361),(212,517964540790104090),(213,35737886392352),(214,534822439094622193466812350478),(215,114852565094406981922807837),(216,463919145969901590),(217,856725237389638869256136818714),(218,409845160357371918),(219,58830449360938),(220,486447589735653418),(222,3948067152569081397327),(223,24181431311140196295327758),(224,7018337710537631101633530939990094),(225,69520835398016671355748374),(226,309517351944682983435171766286),(227,1139543209829310579),(228,4169428079254035374094),(229,72544183180931541362237471),(230,7505115550092805134704699698167858),(232,927820690223259674),(233,35738154893344),(234,34156139261156903793066016),(235,10551947454772330766350),(236,292759816450072593),(237,940939013525403961419945697309),(238,508942495779250208),(243,76472675203001115532853273),(244,1116976274834063392),(245,517973337956999210),(246,9335174021861546033266),(247,1053955569750859818),(248,66194370739048437453832234),(249,132498332278827),(250,1139547610627449013),(251,1121517817680240847),(252,1139547610359144655),(253,626470506292979724547169083439),(256,76473192036149335736811567),(257,16980304017),(260,321),(263,648580473110888480),(264,14228791441),(265,1134969235685736508),(266,9335174026811630346354),(267,13651644583309428277298),(268,1080969467712102432),(269,102815948431406),(270,9335151511563211866284),(272,4169256920474808737806),(274,9335174024612539981938),(275,119848915165206),(276,1085487371393810546),(277,1121520566727778418),(278,846820508149536170096974290966),(279,12766128752452971454495),(281,28),(282,75264635254997320633229446),(283,76473745650156124551782586),(286,106114751537198),(288,1080982671650783376),(289,17531121683048928624328710),(290,74962256244140073707593760),(291,6936818032266620067982),(294,7637668203528969142410),(295,102815813951534),(296,13651644583309495656498),(298,74962256244117533719224352),(299,1053936882281431087),(305,9187514494833112236232),(306,4169319980766203215903),(307,7464233779847732975262144062267449),(308,139103926182003),(310,9335174029558597247157),(312,1121516168412774514),(313,1139547059394945169),(314,936862531476611143),(315,76473561182727483963441355),(316,16980582545),(317,1139547058052669497),(318,75264192600716640523984943),(323,1139539913039601778),(324,53199082445646305766228104),(325,6937198172229634782358807857717270),(326,136902151053358),(327,9187519000632232583282),(328,11879669806),(329,9335133493863415980146),(330,11879440430),(331,11476983854),(332,11476787246),(333,4464512927989814886425),(336,1139547610426310770),(338,76473745605122327905419378),(342,108208048306892169431007289),(343,1666466566462398562),(344,61481845719324408449308839558192717922),(346,14496702588),(347,106114751733806),(348,63145794036037720617211347521329856569),(349,16711901391),(350,69820078277728849294221329),(351,623996742092847706079128387729),(353,8892375591353576726673),(355,14698610833),(356,1080992568866095151),(357,7084382987553854324783),(358,1859630),(359,1053958323831988271),(360,9187347846801613226030),(361,842257802042695726),(362,8634112159971199967296),(364,106114953125934),(365,87421443170350),(366,55500400845644456337817044060641550367),(367,14698537113),(368,9150512885652033036366),(369,968389378673000494),(370,1098998718152204402),(371,6826088034274970222638),(372,16711901329),(373,98968060182643),(374,118211392823431),(376,1378133375638200343),(378,623994323983120692972305735727),(380,1058371753103056922),(381,6899915547366313254958),(382,132501754732559),(383,134152364900398),(386,87420973473838),(387,9003065053097269018671),(388,87421510311982),(389,8633918497493259206703),(390,70729060223369592003510319),(391,7969961829223145652376),(393,5111642646223656209727593202630702),(395,113810125045806),(396,8634062628076712517679),(397,1053939631060500527),(398,986391134677852206),(399,896306371617738378730550288463),(400,71031291678273249297186862),(401,1139543211641364653),(402,87421510361134),(403,74962256122560481793802287),(404,1121515066619011186),(405,1139513521672708142),(409,64685132124098042531020847),(411,842267148361449518),(413,6936818029516498550830),(414,118210050646062),(424,1080981022584717456),(437,76171477238713925323776114),(453,626472622282310626644432740504),(455,9334903784441547784225),(466,76169411027718040785748122),(467,139104060399804),(468,34155991687204313848209440),(471,9187460451637516640371),(480,27918860446),(487,113648177664781274600841272),(495,7969961829221736317074),(538,990912328303599755),(542,105563720744993),(554,16980582607),(563,1504246261309063182),(564,1504246261309030414),(567,963857741633405062),(568,309519165923766780676683456544),(575,124258908258418),(601,120410819158130),(603,986406525491798130),(606,120410684416114),(607,569518312498392242719450267763),(608,121510397894811),(610,981901281160478835),(614,921139219441970303187357696050),(628,1558296054712647754),(629,1540279456911474710),(630,1540279456911376406),(631,846825948315481241548315213846),(632,15705333875),(635,1116998823077904536),(639,75264155635162102235725938),(649,136903762043084),(650,1558295504352788506),(658,136903761952921),(668,19647110820264355939139598),(694,1139531115805270173),(695,139104933027954),(700,1139527816330846322),(706,94909310753730187271462938),(718,626463553456856899838322901138),(720,134704335839346),(722,15436898419),(723,1657386792527724592),(740,136347831410803),(741,297139463225581012236298698758),(742,136904834941030),(744,139102919475354),(746,1121528811319795827),(755,1711436585663037500),(761,130305953980587),(765,1139516821147680944),(771,106115557187752),(778,1925198),(783,1974499),(784,9298280537014675341427),(785,8855504637148823773299),(804,9298276030116244635762),(806,9335169523761758765171),(808,827014676889565655717609332750),(809,139104932995265),(813,14698094737),(814,940939013525403965817992208413),(820,481917599077490714),(822,1139542662825287794),(824,8043753311868605218931),(827,1017931725836279922),(839,124259646742642),(841,4612172457219889520669),(844,9335174029561348718773),(850,1135044009322422387),(854,981902930294153331),(855,931005871798913197877985361976),(856,9003029041347177382002),(857,8486430102296889712670),(867,7342856270845887489854323978526750),(871,3383355),(872,1121516718302773363),(881,1017933926738862194),(883,623997044287575771271648575603),(884,1121520564580032626),(886,11806425149670160719904),(888,9298280537015010918515),(891,117657945956491),(892,1139547610694828146),(893,218254266155014),(896,222652312666118),(899,134705007009907),(901,3514655),(902,3547451),(903,103366643761299),(906,138553096478876),(907,3394610777814538248221),(913,136353804386393),(917,1099002568590942322),(918,986407080079450226),(919,3383583),(935,1017933926738837618),(936,1058466323049701515),(937,23878683284360327426474001),(939,3481903),(941,3547439),(946,109412029908202684592807978),(947,1139547610090455154),(949,27808651491857247890653210),(951,136355885244595),(957,3547457),(961,292766414593589277),(962,9335169523759611019379),(966,626472622134709627167352127603),(970,1053962723153666195),(971,995413729243398294),(972,8670811975195317854323),(973,3514703),(975,103367622207080622914215958),(977,8633787858466026315806),(978,3514711),(979,13356005721448725102666),(981,136902151110825),(983,3514715),(987,13577884615423382650984),(991,1121511768487010418),(993,3449191),(994,3481959),(998,16980517079),(1000,32989308665882),(1003,16980517083),(1011,11806208973589243494429),(1012,8855148803289835233310),(1014,3416435),(1015,3449203),(1022,986406526230118514),(1023,864778000343957537),(1029,292764765259038737),(1033,1139547609687883890),(1038,1139547609419415666),(1041,1139547610694869106),(1053,37782879876059936313393181),(1056,355810211233259542),(1059,846779546363838579),(1066,109412398870107956041179215),(1067,1053957225595887754),(1068,4612194960923368480800),(1075,71032878391039900127920242),(1077,7505115550093174195750185911320626),(1079,846820507706404471567714803734),(1080,9187559539076192968818),(1081,1139547610761625714),(1084,981902925864427635),(1092,7018293144695921463842028973703194),(1096,14832836817),(1097,106115422740637),(1112,508942496047685664),(1113,990912328974811250),(1115,103915862507635),(1127,579422134970316159343226077299),(1128,9298239982621621100591),(1129,7505070978810781986970028349177906),(1132,111225787599529898595065903),(1133,626468390119487666072776704115),(1137,6774919088359793276237139554197518),(1138,8486466127797655748697),(1141,1139529465933963416),(1142,76473745587107379573063794),(1143,846820508149126327687409426454),(1145,1139547610090717298),(1146,9335151511563211907253),(1157,5756032738067560767504),(1158,10551893420373096783894),(1159,1139547611097440370),(1161,1892458),(1163,3449209),(1166,12618036865013211848726),(1167,292764765258981393),(1170,102816350888050),(1171,106115490021547),(1172,134702188085363),(1175,1053963273781780594),(1176,1062952872394317853),(1178,299615645461887276137289482254),(1180,3547423),(1181,120409141239967),(1182,11806425149669892284448),(1186,9187564034978970435768),(1188,132503701987442),(1190,842266599142604915),(1191,4206091864026900660242),(1193,12618608887587232473170),(1198,9335151508261589835914),(1199,8080637785666051260531),(1200,14765744282),(1201,72542633438249964938723358),(1213,3481935),(1214,9335174016363585175666),(1216,8670960626972531286130),(1218,8154429267762761384050),(1221,409863304178384925),(1222,309519165923766794971609792538),(1232,16980238489),(1233,16980353224),(1234,13577312604387052888081),(1235,139102986444973),(1236,106115288629401),(1237,1139531116141191322),(1239,1139547609419292786),(1240,58035412769258448464633883),(1248,869297544567668850),(1250,3449175),(1253,136353804820632),(1254,626472924403049029917168238768),(1261,481918149437284378),(1262,113812004135051),(1263,10268672078),(1266,842260551291682894),(1270,102815008759955),(1272,9150454358104304099480),(1273,1139516821147631770),(1274,136905573605465),(1275,102815008776326),(1276,986391133402873998),(1277,307042983687456023622700843014),(1278,1139547609688113266),(1280,1121528812863676616),(1281,986407080079573106),(1282,121510061637744),(1283,3416411),(1284,4612167953620597448730),(1285,14765686929),(1286,1139547611097399480),(1287,1414190210337841178),(1289,116010557792371),(1290,136352327991353),(1293,126449676312647),(1295,7969934802677914607764),(1302,128658296430691),(1303,7505070978810781734718419558088734),(1304,108203325485551235583762470),(1305,8634062630277010899082),(1306,16980312221),(1307,16980312209),(1308,986406530055766216),(1309,1974378),(1311,102816753819802),(1312,1139547610761617589),(1313,16980517080),(1319,32340684347767820887670790),(1323,13651153631026661179442),(1326,981902926938169459),(1327,13873068562588591915064),(1330,116009148301459),(1332,927828394320977935),(1333,990912328639144083),(1334,3481963),(1337,3416427),(1346,282277835229570236623786180648),(1347,1139544860908855483),(1349,14020088508102268911676),(1352,118211393167510),(1359,14564384972),(1362,16711885004),(1369,14832853192),(1378,9335151511563212128460),(1379,103367400792108542871592982),(1385,1135043461982617789),(1386,136355885326525),(1388,132505916866772),(1391,1974350),(1393,869297544030929050),(1396,1802441),(1400,136905573990569),(1401,79167991570447),(1403,1135043461982658740),(1404,120410617782426),(1405,6973675491067398676618),(1414,136903627784342),(1415,8634067138824709456076),(1421,14564294809),(1427,711654513233231905),(1431,869297543829495962),(1433,106114684625033),(1437,1121502422705283248),(1438,118761685926023),(1441,8486475169637500305608),(1442,9187577558973267239112),(1443,136903963369680),(1444,15906570445),(1446,13208413754460270772294),(1447,139102919286943),(1448,16979796113),(1452,1139540460647653546),(1455,14020088512500852293692),(1459,139102718132424),(1461,104580717454789895864901658),(1468,869297544366366874),(1470,139104597409992),(1472,98416425255046),(1476,26297235985448724523532298),(1479,104576695564619044209549341),(1483,13758603409),(1486,299615645461891771489036132384),(1489,1139516821147631786),(1491,106114751766574),(1492,1139540462862344379),(1493,120960977428639),(1495,12322780866295170981919),(1496,1139544861982597307),(1499,28724166703),(1500,55616823417927968792658058),(1503,12322933991431280402446),(1505,716152614832693382),(1506,225331384385924658206408327174),(1510,198463056855046),(1512,972895731106144394),(1521,132504104689837),(1522,9187460452737296728210),(1526,842266599142613106),(1527,711653963477475462),(1528,12765709898993713274909),(1532,1695790),(1542,1053963273782313099),(1545,7600923328665922953231),(1551,1824008982483238941),(1553,1139516821147566234),(1556,7505115550092362133623752429551632),(1557,7505105637502890508614596360028190),(1563,8855301933380122583070),(1564,12766097227253968789533),(1567,1058452027854921882),(1573,12618036865563303231567),(1574,139100906021032),(1575,968361341193699466),(1576,1139544862318362829),(1579,9298280541962477576307),(1593,1974318),(1597,113810125045905),(1599,9335174029561080512725),(1602,1121530462131069129),(1604,1080994218401956011),(1607,83571004612695),(1612,2140056527769685803014),(1614,139104597401805),(1617,128655343083563),(1618,87421443252359),(1624,16980582608),(1631,7505070978808051422927532427984912),(1635,1932094823784333338),(1638,117657944973335),(1642,134155586912370),(1643,120410953375858),(1646,136349642924089),(1647,8633940996796946661425),(1651,16711868624),(1652,119853948723275),(1653,1747432393037717551),(1654,129205167022126),(1658,1819489987075645487),(1659,986403780672577695),(1660,102816485294234),(1662,981904030141407378),(1664,139102986346675),(1667,102815008792718),(1669,8486475169637500330190),(1670,103366643671194),(1672,106114684625049),(1673,106114214731921),(1674,106115490029721),(1679,16175030425),(1681,16712081627),(1684,986407629500252314),(1687,117658348617751),(1689,8486470663288824971398),(1692,139102919409818),(1695,136349643120727),(1697,118210050646163),(1700,31131758528153741401669642),(1704,1695856),(1706,8670987648569556943002),(1708,986404327542382734),(1719,129207314784410),(1740,995415378779332754),(1742,16174882969),(1745,986391685037899935),(1747,1121523315305357481),(1748,6604650535400697315462),(1750,1121514518809747640),(1753,1925232),(1763,113260301246479),(1765,121510733488343),(1799,13872496542763753201720),(1800,891425031574052344718489354278),(1803,16711811276),(1807,1823983689688825871),(1809,16175038609),(1817,936862535235256395),(1822,842271545871089778),(1823,1121524412400894064),(1824,79169199677487),(1825,936862535503691847),(1830,102816485367922),(1838,932332544308953226),(1845,981871590655615111),(1860,106115422855313),(1861,136902151053457),(1865,932332544376094859),(1866,1117010369292337304),(1867,74962256217145972794523792),(1872,708177872841365309530366246959),(1875,13960315033),(1876,132505916874905),(1880,10671538191),(1882,6774938895399978805198602399047727),(1885,12175837419852752576522),(1891,139103925969053),(1892,299615645461891771488432029721),(1893,932356183070220359),(1894,103366643671197),(1897,1035942827086372998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a44ed8a0f1509 0x82c0b981ef1896 0x228c2828ca300e6 0x1f5c5218c731142) (w 0x3442f889b0f9a 0x1e94453802d10ee 0x227c08d870d029e 0x18c15f833280e7)) (q (w 0x161445181651a3e 0x1cc4578c7303b6 0x1c3405381590c5e 0x53c08d88070f5e) (w 0x22b401988a7028e 0x21dc006885f1136 0x722019c8a5005a 0x1ce41488a1010a))) (q (q (w 0x9e4036889f046e 0x22a401988a508aa 0x227c0b7807282b3 0x228c31a82e900da) (w 0x201c3d7870d0cba 0x163c2c9814f0236 0x217c44d80150d9e 0x22a401988a5001a)) (q (w 0x1ca0b3c159115e 0x227c45282e9020e 0x59c03686350156 0x226c4548159115e) (w 0x18ac019800d10be 0x22840de88a280e7 0x227c11b826908f2 0x229422a80dd1962)))) (q (q (q (w 0x2ae03988a70066 0x542c7854f015d 0x15644c64107801a 0x2040acc8a302e6) (w 0xdbc0838125113e 0x22bc006885f1136 0x1cc45388a90156 0x206019802d10ee)) (q (w 0x2fe4451855902fd 0x2ac45780810576 0xcc006885f1136 0x20ec451408180e6) (w 0x348c44f88af03e6 0x229c040862f0ca6 0x217c44d803300e6 0x1ce3198033801a))) (q (q (w 0x20605387af029d 0x81c0cc89a91771 0x282c4d389611d2e 0x15943ca806315d2) (w 0x29e3368293001a 0x276c2ff835d1261 0x109c0b981ef0e2e 0x29c451889f114e)) (q (w 0x217c03586391946 0x1cc0408033001a 0x226c0168877115a 0x29e31c8032805b) (w 0x2bc414854f125d 0x217c1b788a7057a 0x29c44f8159001a 0x20401688af06de))))) (q (q (q (q (w 0x3442f889b1152 0x1cc45388ad0066 0x81a016c0330c5a 0x369c07581f511d6) (w 0x22bc1b780ae8103 0x542c7854f0102 0x18b4454800d10be 0x4640354015914e)) (q (w 0x109c349408185d2 0x29c44f80811146 0x5406e88af0c02 0x18b44548073114e) (w 0x3442f8033005a 0x28d421e40159136 0x8541528026805b 0x3fc5cb87fe8067))) (q (q (w 0xb6016852b154a 0x23da039c3d50195 0x120465f4081823e 0x20fa053c65111c6) (w 0x2ae47e88e10392 0x1d9c0f683010d31 0x12042f08466815f 0x26604c89a5010a)) (q (w 0x7b2065c5191419 0x12cc2a440dd9a02 0x1ce1eb807281d7 0x14641d781f916cd) (w 0x51c3f08266820f 0x285208cc10903ba 0x21640ee88af1342 0x227444d80131152)))) (q (q (q (w 0x9d208fcbf9002a 0x18bc08f415988f2 0x1443ad8130823f 0x28b408d88b103ba) (w 0x168c05788a70026 0x5444e811f0d52 0x2fe465188a91136 0x18d442c8639115e)) (q (w 0x21dc009889b113a 0x18bc5fc88a9002a 0x32643f884cc80a3 0x23604680871c3e) (w 0x59e67e8d9913f9 0x1ac40148a911689 0x15bc33685a311e6 0x108c2b688a282df))) (q (q (w 0x6040db885f02d6 0x328c45382a90f06 0x22744548a2d05ea 0x18d45fc8051002a) (w 0x2bc45740519136 0x227444d88a910b2 0x14408f8bf9002a 0x18bc31c86350b46)) (q (w 0xaa43c1885e80a3 0x227444d88a9001a 0x4c02840af802a 0x47e2e7827c80a3) (w 0xd8c3db8b5f0569 0x16f43f088070a9e 0x22b4367825510be 0x22a4006801f114a)))))) (q (q (q (q (q (w 0x54028889d1136 0x2354170886e82d7 0xa2c47288ee82ff 0x606277817f07c6) (w 0x1a9468582af1589 0x146415883d30b1a 0x22ba0c4c14b0fde 0x201c2a7856500e2)) (q (w 0x28b436781890ee2 0x1464036889d1136 0x1c60b58051002a 0x1b43f38a2d0559) (w 0x7c44f885f07c6 0x14400a889d001a 0x46c3bd81510f8a 0x5ac03888a11136))) (q (q (w 0x28dc4144071914a 0x19740be88af0566 0x7c451885f06c6 0x5444e889b001a) (w 0x46c3868147100e 0x22a4038814f0f5e 0x21c401380ce80e3 0x5ae33688ec819f)) (q (w 0xd8c2a785650425 0x1b442f8245114e 0x5444e889b001a 0x159406e418f9152) (w 0x5406288af0ece 0x63c03682cd0d52 0x153c66340dd80e2 0x9140a7842702e6)))) (q (q (q (w 0x1b445188a710be 0x227444d800d113e 0x63e06e8051002a 0x1f4445782d70ecd) (w 0x217c1b186a9018a 0x226c00a889d001a 0x228c42f85a302e6 0x1c444d800d00da)) (q (w 0x1ac057818f01ba 0xd8c3a94071815e 0x227c414885f1946 0x5444e889b001a) (w 0x4c03840af80a2 0x40a062cc7300e3 0x6c42f40dd862a 0x226c0068a150d9e))) (q (q (w 0x1c468f8015113a 0x6bc50285928037 0x1b3c42f858f100e 0x34456801f1146) (w 0x6c03886411136 0xf8c47241038026 0x5fe0bf84ef11de 0x212c4278ac710a1)) (q (w 0x53c3d2822c831f 0x600081028333 0x5f415380691051 0x4c00f885f06c6) (w 0x1c400a889d1136 0x2282000c0c50002 0x8a407080e9123a 0x97410f8315129e))))) (q (q (q (q (w 0x5f40e987d10f4a 0x228c4c58173029e 0x3442f83630036 0x226c44f88ad114a) (w 0x1c40288015113a 0x4c038862d0002 0x6e31580708003 0x31cc41482a702f9)) (q (w 0x217c1b1801305d2 0x22740388001001e 0x1632034c89b002a 0x153c3b54103804e) (w 0x3140578ca31c46 0x5cc00d88a7084e 0x217c1b180691146 0x226c009889f001e))) (q (q (w 0x1c40288015113a 0x5619c80018002 0x87200dc37902f9 0x2ec45240519252) (w 0xe141684069915e 0x28ca038c00104da 0x33e41ad82d31426 0x1a445440af8002)) (q (w 0x2ee726800080d3 0x2062c37f0001 0x92c00041738712 0x6ee1298000835f) (w 0x20edcced0001 0x67c00041ed9c7a 0x6760ce8000833f 0x20c8c1910001)))) (q (q (q (w 0x65c000419b8336 0x7ce1a78000832f 0x20fac34b0001 0xe0c0004187830e) (w 0x7f61a9800083f3 0x20ffc3570001 0xd54000420b86b2 0x8561ad80008427)) (q (w 0x210dc21b0001 0xe14000421f849e 0x8de1c08000845b 0x2122c9250001) (w 0x924000424b8692 0x93e1a680008493 0x2129c9ed0001 0x27dc000425593ca))) (q (q (w 0x97651f800084b3 0x2130cae30001 0xb3c000426797c6 0x9ae61f800084d3) (w 0x2136cd070001 0x2fb4000427594d6 0x9f6387800084f3 0x2145cba90001)) (q (w 0x1ba400042938c0e 0xab61698000854b 0x90a157cc230001 0x368c0004243802a) (w 0xace2fd80008563 0xbc215acd0d0001 0x290400042bd802a 0xb066a18000857f))))))) (q (q (q (q (q (q (w 0x2167c7510001 0x1efc00042d19762 0xbc65d1800085a7 0x217ac3070001) (w 0x3a240004301989a 0xcbe21a8000860f 0x219ac38b0001 0x3b3400043398b3a)) (q (w 0x43e0878000867f 0x21a0c3a50001 0xc2c00043439126 0xc3618680008617) (w 0x21a2c8470001 0x24ec0004347950e 0xd2e5ac80008693 0x21a6cb2f0001))) (q (q (w 0x2d3c000434f96f2 0xc6618c800086a7 0x21aac9490001 0x1e6400042fb85f6) (w 0xd66311800086af 0x21adccf70001 0x27c4000431d863a 0x91e123800086bf)) (q (w 0x21b0c94d0001 0xe3c00043639756 0xd9e33b800086cb 0x2172c2e50001) (w 0x27cc00043699382 0xc86190800086db 0x21b7c0151931 0x15c00043238646)))) (q (q (q (w 0xcae195800080af 0x20fdc1fb0001 0x33e4000416182c2 0x806100800086eb) (w 0x219bc3370001 0xcf4000433b8676 0x22e0458000867b 0x2041c0830001)) (q (w 0x12c000437793ba 0x64fc80008097 0x5d2033c01500cd 0x540464175802a) (w 0x227410788a8802b 0x3840718216811b 0x7b425e847e81c3 0x92c10e40e3866e))) (q (q (w 0x81a10bc56f0ece 0xdac005421d851a 0x152a03dccd700f6 0x14fc409427784ee) (w 0x1a3c606436b83ea 0x1cac66b807b0d4e 0x172432f407b8dc6 0x53a1bdca2d115e)) (q (w 0x5a4454437d8f4a 0x1a603488a682d3 0xbfa1bfc35d03fd 0x227a17fc24b15a6) (w 0xe0645288a30eca 0x14613e805103f9 0x3ee27e8c7f01f5 0x109c2cc808f00cd))))) (q (q (q (q (w 0x1e5418240678112 0x23e14c8d588113 0x85e639821b042d 0x2220afc23502bd) (w 0x66c18b81e100da 0xcdc25c8a328113 0x1b4057423583b6 0x8d6156823504fb)) (q (w 0x159446d8b490c99 0x1fbc4a9850506f6 0x52c24f84b50f4a 0x76c19b8a33029e) (w 0x2fe411a88a1055a 0x152a11acbf904fa 0x1fbc1bd8565022e 0x233c0a5849f095e))) (q (q (w 0x1c1b081db1466 0x45e1568bf9046a 0xc82075c56101d5 0x2cf432485a3059e) (w 0x335c02d85d11b96 0x87c071405b81d6 0x1dbc6398ac481c7 0x8d62b285d1065e)) (q (w 0x53c3d2872312a5 0x9f61038d111142 0x2fe418bc26105b2 0x38c24f837500b6) (w 0xc8608b806d0b46 0x8d4190800d0625 0x38c10a82790016 0x45c19d806d0b46)))) (q (q (q (w 0x234130827c8643 0x31cc1908295012e 0xd745fc805b093e 0x9e400583750676) (w 0x45c03685a301c6 0x2c11a8ad319aa 0xcec0718279042a 0x45c03685a301d6)) (q (w 0x14143d28952812f 0x1104227858d029e 0x28cc24f85650a96 0x152c42b858c81c7) (w 0x22940c5889c846b 0x62e0a387e11152 0x8c401583db0179 0x34441e380b11a5e))) (q (q (w 0x62c456402b9142 0x2c410880d28163 0x158c55980750076 0x254c28282350ace) (w 0x2284075814f0f4a 0xac0028a33093e 0xa641488297021e 0x86c0718c7305fe)) (q (w 0x127c02d88a101d6 0x1b404b80051466 0x1b5a015c11717f2 0x1594639803b84ee) (w 0x38e1ba831681a7 0x1e9432d8c8f12a5 0x31cc450814f0162 0x127c01588ad01c6)))))) (q (q (q (q (q (w 0x1b404b80051466 0xae08b8bf900b6 0x228a02dc27b0279 0x31468a4097836a) (w 0x38e1c088a68163 0x544536810f8472 0x45e015806d17f2 0x25645b809505d5)) (q (w 0xd0204bc09710bd 0xb9c1e6418b801a 0xadc1ba8206836b 0x25a0dac1b5174e) (w 0x25e0da8077069a 0x25e04b800706c1 0x6d6015811710ee 0x51c3b8805b041d))) (q (q (w 0x21ec03388ca80b7 0x16c46288c71192 0x7fc06d88a906ba 0x1e6c385811706c2) (w 0x1b40a88a6d029e 0x19e5fc81b50056 0x2294451831f115d 0x82c16b886b039a)) (q (w 0x19c453816906ba 0x52c53687ef17f2 0x22b4015806d02a2 0x23c2033cc73022e) (w 0x17fc28281b90292 0x1b74357889f167a 0xcec18886790b42 0xacc19a8bf9004e)))) (q (q (q (w 0x8e402b822d06da 0x34440ed81470fee 0x86c1b48207056e 0x5266978226822f) (w 0x22bc454802303dd 0x45c5fc80239146 0x76c11c80670056 0x2361ae808c822f)) (q (w 0x6d6454805b1139 0x6e6451800d0395 0x231c24f89b10365 0xd74125805b08fe) (w 0x72e0a787af0d8a 0x1b7464484590241 0x168c01388a90396 0x6e45a881488243))) (q (q (w 0x76c08b8bf90242 0x19e43b80670056 0x217c45783790271 0x8a08bc89d001a) (w 0x19c5fc81db0472 0x5b411940238056 0x53c385813b1146 0x8e639802280cf)) (q (w 0x4861ae82af0369 0x217c4578b8f113d 0x526451800d114e 0x21dc0a787af17f2) (w 0x7fc015806d0242 0x2d22011cc730046 0x159436e8359003e 0x8e4639802b80d2))))) (q (q (q (q (w 0x38c0ed8023049e 0x76c5fc815114da 0x31cc0da41218472 0x3b417881fd06ba) (w 0x8c090819d0aca 0x22b40b488a681db 0x5a20dcc35d02d3 0xac024824304be)) (q (w 0x54c07080110372 0x53c38581650276 0x3b4036814b0fde 0xae63988770046) (w 0x1441ae822d0369 0x12603681210656 0x1b40a787af0291 0x21dc024802b17f2))) (q (q (w 0x340d1402b98e6 0x3b60068e6a8093 0x2c3a090c209022d 0x159436e88b308a6) (w 0x335c3a7807b15f6 0x34ba0b4c19f0322 0x6460e881530cb6 0x168c0b481a382ca)) (q (w 0x8c0158bf900da 0xd9c024416990ee 0x2d440a44049843e 0x1ebc0e881531a5e) (w 0x72e43b81b5829e 0x5a401585a30092 0x8c0b28bf900da 0x39ac2d082e28093)))) (q (q (q (w 0x7367638339068e 0xd7424f805b0365 0x53c3d781fd08fe 0x168407682e280b7) (w 0x73402d81f50db6 0x31cc4548367004e 0x5240b281530226 0x124011814f0f5e)) (q (w 0x1b42d18bf902d2 0x72a015c8770056 0x8c0b28bf902d2 0x8e009802b00da) (w 0x872015c65300e1 0x1a2024c21b02c2 0x8e410d802b18e6 0x16e036802b8046))) (q (q (w 0x1b402d8bf9015d 0x22043d186c680e3 0x2fe404b888310fa 0xabc639815114da) (w 0xae03680710056 0x12602482610439 0xae011802b06d2 0x58414682930689)) (q (w 0x23ca02dc05b0046 0x642038c76706d6 0x1464501409780c6 0x1cb2076c1131a5e) (w 0x25c43b41698a32 0x16c0158bf902ca 0x6d406781d0812f 0x7d416c83ca819f)))))))) (q (q (q (q (q (q (q (w 0x63428a849f08fe 0x1ebc067887d1102 0x31cc5fc8165029e 0x25c01582cd054a) (w 0xae011805b00da 0x141428c89531141 0x8e42b2806880b7 0x127c02d8235015e)) (q (w 0xab40a787a51466 0x31cc0118bf900da 0x17cc3688b48812f 0xe9c034418d86b2) (w 0x1b411c824f031a 0x636011809717f2 0x35c09c859919bd 0x624108808105aa))) (q (q (w 0x1c2c0b281a3168e 0x1cc08d877b029e 0xcac028835d0aca 0xac04b8bf900da) (w 0x2a039c18d0046 0x1cc1038963013a 0xcac028835d02e6 0x25c036819f033a)) (q (w 0x1b9a028c18d0056 0x14fc2578b470d4a 0x54c28c811309fa 0x14443b81650322) (w 0x31cc04b802317f2 0x1ab425f8d0a80a3 0x2065a4835880e7 0x1b41e08a73021d)))) (q (q (q (w 0x25e5fc80510056 0x6d403381cf044d 0x2c344508a2f013b 0x85416b80f501fa) (w 0x1fb4011809706c2 0x144015806d0782 0x13545a2409797f2 0x14643568d0b00e6)) (q (w 0x1bc4208867080e7 0x1cc1318b4707aa 0xbec5e840d78a32 0x13141758dad040e) (w 0x31fc0798263057e 0x146407d80730102 0x6d444440738656 0x2fe403980819142))) (q (q (w 0x1b41e08a070046 0x25c0b280510056 0x2fe406b808080e7 0x281c04b816500e6) (w 0xac011806d0782 0x34a028cc7300a2 0xb34036856f00e2 0x12742d08c8480e7)) (q (w 0x152c11a844f063a 0x1b45fc8c730a92 0x17c189833a8103 0x15345198005043e) (w 0xd0420b86bb0b42 0x84404085671566 0x8ac152806d17f2 0xac2c98073059a))))) (q (q (q (q (w 0x16a040c02300a2 0x2a9457c849f06fa 0x16e0118bf90102 0x221c4468c3702f5) (w 0x11e410881d1110a 0x5a40c840818b1a 0x20429f847f03da 0x1b4115807302ca)) (q (w 0xb340158c7317f2 0x8c028805b033e 0x221c0c2888c812f 0x335433c8097110a) (w 0xac040854f0a7e 0x8ac0368bf918e6 0x8c0288073059a 0x70a039c05b02ca))) (q (q (w 0x14ac45080ed0322 0x59403985050a32 0x8c0288bf900b6 0x27f413c803080b7) (w 0x31cc10b88f30cda 0xc6166806d17f2 0x62a039cc851689 0x2d1c68580730b42)) (q (w 0x31cc015809d004e 0x1b416682a517f2 0x8c028805b0062 0x89c359402b90ee) (w 0x34bc0a787a509da 0x141428c852b1142 0x21dc0b280ce8063 0x1b402d80310056)))) (q (q (q (w 0x8c0288c7317f2 0x23c46740238026 0xcf45fc80af1466 0x8c03680830336) (w 0x5fc129800a8057 0x78408988ad00b2 0xc619e830903be 0x2282028c14310bd)) (q (w 0x53c3d28bf90062 0xc6011802b067a 0x2284018816516d5 0x1b45fc814f0f5e) (w 0xae011833d0056 0x22a2018c1e91139 0x224011405b879e 0x94c19b821480e7))) (q (q (w 0x1c5402c8e9703da 0x12c04581e10686 0x78202cc325067a 0x20e1298081860a) (w 0x20c044ca1500b5 0x16419e81470fee 0x2fe4039802b0046 0xb6c12c402b98e6)) (q (w 0x7423740598046 0x514183823d0512 0x12c38a8e97013e 0x1fdc02c8089067a) (w 0x2fe4039833d028e 0x8c0158197030e 0x584024401d98e6 0x29b408783608057)))))) (q (q (q (q (q (w 0x1b45fc807302a2 0x12e04682468093 0x544536810f0429 0xb5c05388d280b3) (w 0x22a4025807700b2 0x1e6c192802b0092 0x1cc0a587ef029e 0x22845fc801d00da)) (q (w 0x8a024c023067a 0xa64136404b8102 0x12c12282790682 0x124152816b0056) (w 0x168c0398023067a 0xae639801d00da 0x1ebc0b28b6b1141 0xac0cd8bf9029e))) (q (q (w 0x126011833d00da 0x217c44f8a09115d 0x31cc0b588a3114e 0x66c0c38bf90092) (w 0x8c19e802b02ca 0x4c03685a3003a 0x4ec0088152803b 0x72008c14f0e16)) (q (w 0x2acc2a4401d80d6 0x217c0b68a088047 0x229c457889f1146 0x2a015c00d10ee) (w 0x2844544049832e 0x5443ab80390fd2 0x257403782b28097 0x13f469986350636)))) (q (q (q (w 0x284c07a80070012 0xdb402b822d05d6 0x7e44934059803a 0x1b6599828880d7) (w 0xb1c6b78a9f12bd 0x34bc3d2818080df 0x1bc43c814f1142 0x2c1a780350512)) (q (w 0xb142fc81bb05d6 0x8e431a804b1a26 0xd60d78207003a 0x1c03580b300d9) (w 0x81c02582c5006a 0x740dd81af0c6a 0x16411c80690472 0x18d4745804a806b))) (q (q (w 0x8e400e81af040e 0x8e402c8069006a 0x8c20a80d4806b 0x6046aa8075058e) (w 0x9ac2d2814f0f4a 0x344c1628d2f069a 0x228400e80090166 0x1c10a80f51a66)) (q (w 0x2aa025c63506c2 0x9d475a854f02c6 0x30aa02cca691152 0x30a475088e303ae) (w 0x1ebc3f780590382 0x53c0a5870b0f36 0x22840258a6910be 0xb5c50980f51a66))))) (q (q (q (q (w 0x18d4103835d000e 0xd141a68361042a 0xd4157801d04d6 0x22bc2e482508097) (w 0xabc0dc820b05ae 0x12c0a587ef006a 0x2bc42ec8d288097 0x16613a87070d7a)) (q (w 0x12a433c89f512a5 0x1ebc0e088e30146 0x1640a7879b0f4a 0x34cc4508e8b14d2) (w 0xb5c50980f5065a 0x85431a8207000e 0x9ac1a2834d06c2 0x2a2c4574059855e))) (q (q (w 0x14940af406b9152 0x1ac69780c280db 0x1c1c3cb806d164e 0x1c2c13a8af90a9e) (w 0x740a38807029e 0x28ba035c00706ba 0x1ebc58688a1045e 0x3a840a587ef029e)) (q (w 0x3d41968e8b00d6 0x81c13482d701de 0x9841a28361042a 0x53c38582af069a) (w 0x7401a804b00b2 0x74086889c806b 0x22b408c88a48097 0xd42ef86c5113a)))) (q (q (q (w 0x16600988a9003a 0x1e32035c35d0431 0x1ac036c78504de 0xd400e8059006e) (w 0x18d4009804a806f 0xdc11c8069006a 0x12e01a889c806f 0x7444e837f0211)) (q (w 0xde0098037006a 0x185202cc23903fd 0x7402582a90216 0x3940f8406b90ee) (w 0x7fc0a988a30472 0x229c00a80e102ee 0xdc3548017145a 0xf043f6811b0d8a))) (q (q (w 0x77417b835d006a 0x7402582a91162 0x56454887700d6 0x9644e80250441) (w 0x5646e3403790ee 0x1e9c142815b00ee 0x1a4453822111b2 0x2294457889d145a)) (q (w 0x51c3f083c114e6 0x54454803710ee 0x560098035003a 0xbac315800904ad) (w 0xd6157836d038e 0x4f201bc62b0029 0x1e141ae817d01ba 0x7ac0db85ff088e))))))) (q (q (q (q (q (q (w 0x12e0a387710d8a 0x1ae142827f002d 0x19f43af81750cc1 0xf8c52780030246) (w 0x4fc44f80e10032 0x51c3b882810c5e 0x229c11f814b0fde 0x1ac2d785c10b62)) (q (w 0x5443e28a2d0236 0x42c56f406f914a 0x22b4453804b00de 0x21dc00e88a5145a) (w 0x5401a8037113a 0x111c4fd404b803a 0x4d40f581b7041a 0x2f32037c1510eae))) (q (q (w 0x9fc0ad8e1107ce 0x134151829f00de 0x2104049810b01be 0x28b44538adf0182) (w 0x1aa43628641114a 0x227443b81510f8a 0x7401a804b0c56 0x11340734035802a)) (q (w 0xdbc17981630bce 0x640ad404b81d2 0x4ec026804b041a 0x201c0a7870b027e) (w 0x4540a587ef0cc2 0x51c3fb81510f8a 0x172445382fd0097 0xdec4578a2d115a)))) (q (q (q (w 0x52c3f788a510ee 0xd400a801d006e 0x227411b8212806f 0xb5c15e82f3027a) (w 0x96c6a486810cc2 0x52c3f781470ee2 0xe10680030ebe 0x6420282230b95)) (q (w 0x1be0ad807f0256 0x5c67a837303a5 0x1754360889d0622 0xc38082071c7e) (w 0x384026806f041a 0x1aa4320813f0276 0x1c2c08d801f115e 0x1fbc0a88757029e))) (q (q (w 0x229c51688a50296 0xdc43b862b05fa 0x4c00a801d006a 0x562f782d08007) (w 0x182c306829b016d 0x57409884c90572 0x17242de8a571c1e 0x5445786bf115a)) (q (w 0x84c11c82d70606 0xecc062837504ba 0x201c3fb87e105de 0x1fbc0a88757028e) (w 0x94454801f0296 0xc45288771152 0xc0c47a4015803a 0x1a200bc2050402))))) (q (q (q (q (w 0x96062801700b2 0xf6c23c8e33036d 0x28c45a68193050a 0xd603b81510f8a) (w 0x11e42118e4302b5 0x1a446c87a700d6 0xd44568699115e 0xaa41ae80771b8e)) (q (w 0x9444e88b10442 0x21dc4548a2d114e 0x1f845368015114a 0x740a381510236) (w 0x1d5c09640158006 0x31459d402582a2 0x31412e83c6806f 0x1ae315801480b3))) (q (q (w 0x8fc11d80e11a91 0x1d5c012812b027e 0x1ce0a587ef02a2 0x1bc44e829f1a91) (w 0x190417786a9006e 0x17240254037853a 0x13401b88ad06f6 0x4fc09d807301c2)) (q (w 0x1c2c17788af05fa 0x1fbc0a88757029e 0x28b443b88a50296 0xbf40394037914e) (w 0x229c43b88a505de 0x352400c85b08097 0x4ec070804d0e02 0x1f140a7870b027e)))) (q (q (q (w 0x660a587ef02a2 0xa0c14080d10b61 0x227414f8cf50032 0x1b14025829d00b2) (w 0x21dc51688a7006e 0x1ac0a887c5114a 0xc177801d002a 0xc1c10340038026)) (q (w 0x59417c40159d16 0x6643b801d0006 0xbac04a864f0695 0xde0fd80f903e6) (w 0xaf417b80350999 0x1dc449e88b10552 0x35440a587ef028e 0x229c4528a2d113a))) (q (q (w 0x1fc43b080c1113e 0x1fbc0a980e11c3e 0xc0b2813b0296 0x6400e811b1272) (w 0x3aea01ac6c510ee 0x6dc0f580fb088e 0x5c1a2823900da 0xd402b8037045a)) (q (w 0x229c452801f145a 0x1bec3c781130182 0x52c3f7815301c2 0x46c49c813b010e) (w 0x59400e88770022 0x16c2008c0190006 0xa042d384231d96 0x1a430087a7050a)))))) (q (q (q (q (q (w 0x1f0c0a387e11152 0x28b40a68a730296 0x22bc03b88a7114a 0x4ec44f80110c5e) (w 0x46c49c88770182 0x74001801902ca 0xb746748bae8007 0x4600e850107b6)) (q (w 0x15a00cc62d0005 0x44c44e81650022 0x4fc11080c10f36 0x7c44f801d029e) (w 0x6431c88a9114e 0x371a008c8770006 0xc00e80110c72 0x20a2008c0030c66))) (q (q (w 0x5e200cc89d03b2 0x7416388290556 0x229c454889f003e 0x228c0e28232806b) (w 0x229c44f88af006a 0x746e3862d0c66 0x18e400888770006 0xdc409e40038006)) (q (w 0xcbc51c4011862a 0x1a6201acab3181a 0x4c001403782e6 0x32422484e88007) (w 0x12e1f28b89178a 0x782026c0c50791 0x1a612c80599786 0x1ae00e80ad1b51)))) (q (q (q (w 0x91c11c80770049 0x11c2036c35d03fe 0x81412b406f86f2 0x1ce185836105d6) (w 0x5f203fc09b03c1 0xd5c005406d80da 0x20e0ee88a88103 0x4b41ae82390561)) (q (w 0x21e3bd875b0dda 0x1b2040c0810005 0x11c44e80731c82 0xc2a044c01d0006) (w 0x1741b0408b81ea 0x204160800280bb 0x81c4d4804c811b 0x17602e8072809b))) (q (q (w 0x77c5c085f90429 0x6540408a6506b6 0x28da047c003011a 0x15644634095803e) (w 0x22a446882a910c6 0x12a04bc54f1c46 0x6a427480bd009e 0x63c44f85070952)) (q (w 0x25c31981991146 0x53c3cd87a50f5e 0x44c45080db004a 0x1dc10a8239012a) (w 0x740ef81e11702 0xd5c040808f011a 0x18ac063404b8006 0x8e401cc01d0072))))) (q (q (q (q (w 0xd5c025806b042a 0x2272025c00d0006 0x12a027c0c700da 0xd743a9404b8c6a) (w 0x84c44e889f1052 0x8e400e803705d6 0x273456c403786c2 0xf5435685d30596)) (q (w 0x146401b8a010196 0x9201bc203003a 0x38a035c1e91826 0x29cc03580c70c5a) (w 0x19469c8037029a 0x80c1b082390492 0xde00e804b0016 0xd202cc0590005))) (q (q (w 0x7403982c9023e 0xd445a3403589e2 0x19628c86f10c42 0x1734035c55900dd) (w 0x217c45188a7115e 0x35c2d48065113a 0x20fa01ac01d006a 0x19640581d31216)) (q (w 0x12444a2889d0622 0x18b462b82631686 0x740258519006a 0x227201ac03700b2) (w 0x16401a8a1500ca 0xd60068037003a 0x45a01bc0c7022d 0x1dec44e8829054e)))) (q (q (q (w 0x1740f240598236 0x12c0018035026e 0x22c0ef4035803a 0xd400e80030012) (w 0x41c01840098096 0x18e463d862f018e 0x46c3bd80368063 0x740018c7b0c5e)) (q (w 0x7404480310012 0xc0048c7b0096 0x4dc749800a8063 0x2e00180090062) (w 0x7463d862f009d 0x2600580030012 0xd8411c807f0071 0x18d40018009000e))) (q (q (w 0x1c002801d00e6 0x20402e40058012 0x94c0ef8129000f 0x1400e800303c2) (w 0x2604c88a8800b 0x228c05f80c905c1 0x8c263814f0f36 0x36423c84990422)) (q (w 0xf344e5823100ea 0x44c63d82c51d16 0x36c1a1835700ee 0xad4062820701ee) (w 0x20416088a104d6 0xc0ef81e10042 0x1eac14e80248017 0x1e7c41e4023803a))))))))) (q (q (q (q (q (q (q (w 0x53c15587a51042 0x123445488a3004a 0x15438a80231d2a 0x81c11c800b0666) (w 0x31411688a1042a 0xd0c15a82c101ea 0x44c00e826b0102 0x77c0f0802100ee)) (q (w 0x4bc02e400b8006 0xc00e81e103be 0x1bdc04540238016 0x740058023026e) (w 0xc0ef81e10042 0x2c12980068017 0x740ef81e10042 0x4c00240078006))) (q (q (w 0x244144005800e 0x2edc3cd88a7113e 0x51c3f0811b0eb6 0x81a004c89d000f) (w 0x7c2c7400b84ce 0x228445181a90a9e 0xc002819b02ca 0x140cd825914ba)) (q (w 0x130410540038006 0x1b6405d82d30be2 0x26bc4fe83010662 0x1637c856f103a) (w 0x160028c9d1549 0xc2b788230066 0x16347698132803f 0x18cc2828a5e8047)))) (q (q (q (w 0x4c49e8775122e 0xa1c013858f003a 0x7c50a889d0006 0x371c29c40259b66) (w 0x222a018c8a90552 0xc44438883173a 0xc650a889d1a7e 0x3fc1b2857904e5)) (q (w 0xc201ac003087a 0x228469780350c56 0x7c00e8633004a 0x7413288a8803f) (w 0x9644e8877113e 0x21dc018c8410039 0x14201bcd2f113e 0xe63b888af001a))) (q (q (w 0x228a025c90d0e5e 0x18c01ec85f007a 0x740258ccd001a 0x227400f889f0006) (w 0xaa46d9404b90ee 0x24343978771022e 0x3401e404f803a 0xc00e804f01da)) (q (w 0x12c44f801f19ba 0x7e0098877113a 0xc66978031113d 0x33d201ec0030449) (w 0x307c45681270022 0x1cbc20085190ee2 0x6fc0b881ad034a 0x217c213816d02ae))))) (q (q (q (q (w 0x229c031800d1146 0x227c00e80030126 0xaa00fc01f113a 0x7c018402b80c6) (w 0x27f200fc8770026 0x15bc4878c51154a 0x335c2e840318006 0xb3c627404b8336)) (q (w 0x66c66b82c10ffa 0xc2b78004809f 0xc0198120800b 0x1409040518026) (w 0x4c45482a900a2 0x227400e86330c56 0x1fc09b81de800b 0x1c8c5ce8db280a3))) (q (q (w 0x22b4009801d009e 0x13e0018633114a 0x141439184790205 0x742de8ec90752) (w 0x22b442280130006 0x18cc452804f1b66 0x227400f8005142a 0x15bc2b2803a800b)) (q (w 0x2364457403b8006 0x21c240803b0fd6 0xa9c453819b1152 0x227c1748829010a) (w 0x6c457403b803a 0x20a4153803b0062 0x2274174804310be 0x7c00e80050026)))) (q (q (q (w 0x227402880068037 0x66c00e80050632 0x1e0018063003e 0x110437b805f0001) (w 0x34e456c852f07a6 0x66c075804b0aca 0x14403240018006 0x10c2d1800100f6)) (q (w 0x6c50a80070c5a 0xc0cd83190026 0x74002889d003e 0x20a424081d48003) (w 0x204c50585ff06ba 0xa8429389a316fa 0x4c001856f0cda 0x1e00e88a90552))) (q (q (w 0x228c003806b115d 0x229c006885f1152 0x22741648013113e 0x1e000801d000a) (w 0x117435a82c30cb1 0x1a3c70b85930d62 0x187c711849b0452 0x16200dc00306aa)) (q (w 0x3c018801b0172 0x1e000801d000e 0x285444e80830039 0x6e0098007001f) (w 0x2114101891f1051 0x1c50a801d113a 0x153c0488cea8077 0x79c008811d037a)))))) (q (q (q (q (q (w 0x217c45188a5084e 0x227c4538845115a 0x1dc43d7835d067e 0x51c0a781ab03a6) (w 0x1444e803b1142 0x18b450a8001003a 0x6003801f0036 0x227400081470071)) (q (w 0x60098007142a 0x245c02d40058c6a 0x285444e893d0eea 0x18e400040079152) (w 0x15bc395816e8023 0x1400885a30002 0x77444e401b8006 0x22a400d8a15003a))) (q (q (w 0x2b1200dc0010c5e 0x59c03889ab0aca 0x15bc3b388f3048a 0x400880050b46) (w 0x44003801b0006 0x2003c01b003a 0xd2003c0070c5e 0x22ca003c007005a)) (q (w 0x12dc21884771122 0xf7c0f6851307ea 0xc66b83670e9e 0xaa4090401b808e) (w 0x7444e801f9152 0x4c000862f000e 0x66c023824c800f 0x23cc17a802902de)))) (q (q (q (w 0x18bc2d1801d0ade 0x7c00e402d8006 0x4444e802d0c5e 0x3c0028001000e) (w 0x600980010c5e 0x2a7c1578e6b0045 0x9c14586170bde 0x18cc019802f050e)) (q (w 0x16001800100ae 0x4001806300ad 0x204c01e8026800f 0x5c27b400f8006) (w 0x15c116800f003a 0x3e00280010c5a 0xc3c18885050199 0x19e410082b30b42))) (q (q (w 0xd1c19187f70c9e 0x1c01381470516 0x7400782c90ca6 0x14000800300ae) (w 0x26142fa8366800b 0x1cb44c083df17de 0x145c0018cd71406 0x302003c00310ce)) (q (w 0x34451885f02da 0x740038877113e 0x3332003c0370c66 0x1400188410056) (w 0x21dc44f801d000e 0x292003c639000b 0x23cc22e802917ca 0x8b440988730036))))) (q (q (q (q (w 0x18d42d183670c5e 0x3e001800100ae 0x400e835f0401 0x22940ae88ac8023) (w 0x442d083df0a0a 0xd9c00783350cf2 0x18d431788a90b46 0x14000800300ae)) (q (w 0x30e4451400f800e 0xd9c00d851907be 0x3442f88770006 0x228c1748af28023) (w 0x22846978155027e 0x1c2c006885f0022 0x740a6814f140e 0x211443b80070b46))) (q (q (w 0x3c0028635115e 0x2fc401f81848023 0x18bc45188a90ab2 0x3ac324401780c6) (w 0x55424f81651146 0x34bc39184eb0282 0x168c45380171142 0x1c2c006885f0c6a)) (q (w 0x5340a789c5140e 0x21dc42288af0296 0x14003800f0022 0x2be427f40058006) (w 0x1e001828f19ae 0xccc56a82e500a1 0x66c1b186350692 0x1a006c003003a)))) (q (q (q (w 0xc31c82710336 0x1bdc010830c800f 0xc00e81df03c2 0x8b402088ae801f) (w 0xc9c23c82ab010a 0x9c08285911052 0x7403180071146 0x18cc453862d1152)) (q (w 0x140018639113e 0x282445140078002 0x3c45781650336 0x229c44f800700ae) (w 0xd0c42f86330c72 0x163a003c001000a 0x1464673827103ee 0x141405a40118006))) (q (q (w 0x163c2c881470b7a 0x229411480271152 0xc0318011115a 0x952008c001000e) (w 0xb04008846105da 0x28ec4544011800a 0x47445181c9084e 0x20a419980850336)) (q (w 0x1400e8161002a 0x444508007114a 0x11a200ac001113e 0x11e44bd81131d62) (w 0x1c5474a81510362 0x1c8c45083e300ae 0x66c006800e802f 0xd0c44f8015002e))))))) (q (q (q (q (q (w 0x400888a5000a 0xfc0d0400d800e 0x22a40b28559030a 0x229c2d1800f1146) (w 0x217c31a82bb0c5e 0x1c00280030686 0x40088057115e 0x18d40064005801a)) (q (w 0x18040548182801f 0x51c45487e1100e 0x1c8c00788a70c5e 0x22bc0068005115a) (w 0x1c452801100ae 0x21ca000c0130002 0x26bc4be83010c32 0x1600080030652))) (q (q (w 0x1e31586350049 0x12006c4811269 0x1a002c0010a56 0x14ac15040078026) (w 0x72007c0010006 0x21dc0008b510032 0x7468f801e8023 0x5644e80110002)) (q (w 0x4840a482a91aa1 0x1c00e83c1140e 0x1e44e80150022 0x21da008caf300cd) (w 0x1a2003c013000e 0x560008253194a 0xb2200bc3771cb9 0x740078031000a)))) (q (q (q (w 0x146c029858e800b 0x122007c0010006 0x94c0f181e10252 0x3445240198002) (w 0x20a44ef88a9115a 0x745a886c5018e 0x1dc4508633000a 0x26841a9800f0032)) (q (w 0x3631580070002 0x3400e862d0011 0x2600089a116a2 0x367452189a31d51) (w 0x14004889d021a 0x16000801d1342 0x162004ca1b177d 0x14003801d002a))) (q (q (w 0xc1c02640058026 0x1e00080051a26 0x229424082ab1269 0x227c41488a9115a) (w 0x228468f8125003a 0x4001865b00c2 0xb7c000400d800a 0xaac0bc8912801f)) (q (w 0x20a445488af001a 0x18402b801d113e 0x140008d1f0cb6 0x3c534800f0006) (w 0x36000801d0cb6 0x42005c1a70015 0x4c003801d001a 0x2c6c50f400d90ee))))) (q (q (q (w 0x44411b89a91d4e 0xd8c1a485631566 0x94c00283430162 0x20da007c001001a) (w 0x20fc417883310aa 0x18cc0a68a731072 0x2c457b8cd50b2e 0x1c541208cfd008a)) (q (w 0x94c007834300ae 0x140038061001a 0x3c2008c0010006 0x227c45488a30902) (w 0x740a7879b001e 0x20a2008c0110c66 0x44c0804013800e 0x1f403c81e311ae))) (q (q (w 0x1e944508077010a 0x2c6c2228505029e 0xd0c02b87150482 0x18400780111146) (w 0x400680070006 0x1e009801d000a 0x1c44f80091151 0x1e6c45080110026)) (w 0x40018061029e 0x1400080b10016 0x40068253002e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R u34 Z1800 34),Z2755⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,Z1132,Z2021,Z2972⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3325⟩,⟨Z638,Z1528,(R u63 Z2396 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),Z1850,Z2799⟩,⟨⟨Z335,(R (R Z4039 u27 27) u91 91),Z335,Z335⟩,Z1186,Z2065,(R Z3013 u114 114)⟩,⟨(R Z533 u27 27),(R Z1415 u27 27),(R u112 Z2261 112),Z3432⟩,⟨Z665,Z1550,Z2525,Z3718⟩⟩,⟨⟨⟨Z187,Z3918,Z187,Z187⟩,Z1043,(R Z1901 u97 97),Z2859⟩,⟨⟨Z378,Z4063,Z378,Z378⟩,Z1223,(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z571,(R Z1469 u61 61),Z2311,Z3488⟩,⟨(R Z718 u80 80),Z1631,Z2656,Z3784⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z1958,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4113,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1259 u17 17) u27 27),(R u98 Z2161 98),(R u63 Z3235 63)⟩,⟨(R Z616 u80 80),Z1502,(R u112 Z2356 112),Z3560⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1754,Z2710,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u34 Z1811 34),Z2762⟩,⟨⟨Z315,Z3978,Z315,Z315⟩,(R Z1152 u55 55),(R u112 Z2042 112),(R Z2989 u50 50)⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R u82 Z1329 82),Z2231,Z3335⟩,⟨Z648,Z1533,(R u63 Z2402 63),Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3901 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1867,(R Z2805 u114 114)⟩,⟨⟨Z344,(R (R Z4046 u27 27) u91 91),Z344,Z344⟩,Z1191,Z2076,Z3071⟩,⟨Z543,Z1436,(R u112 Z2267 112),Z3451⟩,⟨Z671,(R u63 Z1562 63),Z2594,Z3735⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3925,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u34 Z1916 34),(R Z2881 u55 55)⟩,⟨⟨Z389,Z4073,Z389,Z389⟩,Z1227,(R u34 Z2119 34),(R Z3199 u61 61)⟩,⟨Z590,Z1478,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨(R Z723 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2671 u50 50),Z3797⟩⟩,⟨⟨⟨Z249,Z3951,Z249,Z249⟩,(R u82 Z1103 82),(R Z1983 u55 55),Z2947⟩,⟨⟨(R u1 Z426 1),Z4120,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1283 u81 81) u91 91),(R Z2191 u59 59),(R u63 Z3265 63)⟩,⟨Z620,Z1507,Z2361,Z3591⟩,⟨Z779,Z1766,(R (R Z2726 u55 55) u61 61),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,(R u98 Z1828 98),(R Z2778 u50 50)⟩,⟨⟨Z319,Z4019,Z319,Z319⟩,(R u119 Z1159 119),(R u112 Z2051 112),Z2995⟩,⟨(R Z510 u66 66),Z1394,(R u112 Z2250 112),Z3392⟩,⟨Z654,Z1538,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3670⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R u82 Z1010 82),Z1880,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z351,Z4050,Z351,Z351⟩,Z1200,Z2093,(R Z3094 u59 59)⟩,⟨Z556,(R Z1441 u91 91),Z2276,Z3462⟩,⟨Z694,(R u63 Z1573 63),(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,(R u98 Z1936 98),(R u119 Z2891 119)⟩,⟨⟨(R Z401 u80 80),Z4078,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1231,(R u98 Z2145 98),Z3221⟩,⟨Z600,(R Z1494 u95 95),Z2335,Z3524⟩,⟨Z747,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3803⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,(R u82 Z1113 82),Z1991,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2198,(R u63 Z3271 63)⟩,⟨Z626,Z1512,(R u112 Z2368 112),Z3614⟩,⟨Z785,Z1781,Z2733,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u98 Z1838 98),Z2788⟩,⟨⟨Z330,Z4033,Z330,Z330⟩,(R u119 Z1171 119),(R u112 Z2055 112),Z3004⟩,⟨Z519,Z1411,(R u112 Z2255 112),Z3412⟩,⟨Z659,Z1542,Z2499,Z3684⟩⟩,⟨⟨⟨Z176,Z3914,Z176,Z176⟩,Z1023,Z1893,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z356,Z4059,Z356,Z356⟩,Z1214,Z2103,Z3117⟩,⟨(R Z563 u91 91),Z1447,(R Z2300 u61 61),Z3467⟩,⟨Z707,Z1623,(R Z2644 u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3939,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1074 u81 81),(R u98 Z1943 98),(R Z2911 u128 128)⟩,⟨⟨(R Z405 u80 80),Z4109,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1242,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z612 u80 80),(R Z1498 u125 125),Z2339,Z3542⟩,⟨Z761,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3813⟩⟩,⟨⟨⟨Z303,Z3965,Z303,Z303⟩,(R u82 Z1120 82),Z2011,Z2965⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨Z632,Z1516,Z2374,Z3618⟩,⟨Z794,(R Z1794 u97 97),(R u119 Z2742 119),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3866,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z907 82),(R u34 Z1801 34),Z2756⟩,⟨⟨Z309,Z3975,Z309,Z309⟩,Z1135,Z2030,Z2977⟩,⟨⟨(R Z484 u2 2),Z4160,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3327⟩,⟨Z645,Z1529,(R u63 Z2398 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z1852,(R Z2800 u114 114)⟩,⟨⟨Z340,(R (R Z4040 u27 27) u91 91),Z340,Z340⟩,Z1187,Z2067,(R Z3015 u114 114)⟩,⟨(R Z536 u27 27),(R Z1416 u27 27),(R u112 Z2262 112),Z3433⟩,⟨Z666,Z1551,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3919,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1044 u17 17),(R Z1903 u97 97),Z2871⟩,⟨⟨Z379,Z4064,Z379,Z379⟩,Z1224,(R Z2114 u97 97),(R Z3123 u128 128)⟩,⟨Z573,(R Z1470 u61 61),Z2320,Z3489⟩,⟨(R Z719 u80 80),Z1632,Z2664,Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3946,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z1962,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2166,(R u63 Z3236 63)⟩,⟨(R Z617 u80 80),Z1503,(R u112 Z2357 112),Z3581⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1763,(R (R Z2721 u55 55) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3875,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z924,Z1824,Z2767⟩,⟨⟨Z316,Z3979,Z316,Z316⟩,(R Z1153 u55 55),Z2044,(R Z2991 u50 50)⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,(R u82 Z1331 82),Z2233,Z3337⟩,⟨Z650,Z1534,(R u112 Z2472 112),Z3658⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,(R u82 Z1007 82),Z1872,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z346,(R (R Z4047 u27 27) u91 91),Z346,Z346⟩,Z1192,Z2077,Z3086⟩,⟨Z545,Z1437,(R u112 Z2268 112),Z3452⟩,⟨Z687,(R u63 Z1563 63),Z2597,Z3737⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3928,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u34 Z1917 34),(R Z2883 u55 55)⟩,⟨⟨Z395,Z4074,Z395,Z395⟩,Z1228,(R u34 Z2122 34),(R Z3200 u61 61)⟩,⟨Z594,Z1479,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨Z724,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2673 u50 50),Z3799⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,(R u82 Z1107 82),(R Z1984 u55 55),Z2948⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1285 u81 81) u91 91),(R Z2193 u59 59),(R u63 Z3266 63)⟩,⟨Z621,Z1508,Z2363,Z3595⟩,⟨Z780,Z1777,(R u119 Z2727 119),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1829 98),(R Z2779 u50 50)⟩,⟨⟨Z320,Z4030,Z320,Z320⟩,Z1161,(R u112 Z2052 112),Z2997⟩,⟨Z512,Z1406,Z2252,Z3395⟩,⟨Z656,Z1539,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3680⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,(R u82 Z1011 82),Z1886,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z352,Z4053,Z352,Z352⟩,Z1202,Z2096,(R Z3096 u59 59)⟩,⟨(R Z559 u91 91),(R Z1443 u91 91),Z2294,Z3463⟩,⟨Z695,Z1606,(R u119 Z2621 119),Z3745⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3935,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u98 Z1937 98),(R u119 Z2892 119)⟩,⟨⟨Z402,Z4103,Z402,Z402⟩,Z1232,(R u98 Z2148 98),Z3222⟩,⟨Z601,(R (R Z1495 u95 95) u125 125),Z2336,Z3536⟩,⟨Z748,(R u98 Z1735 98),Z2690,Z3806⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3959,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),(R u119 Z2000 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2200,(R u63 Z3273 63)⟩,⟨Z628,Z1513,(R u112 Z2369 112),Z3615⟩,⟨Z788,Z1789,Z2736,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2793⟩,⟨⟨Z331,(R (R Z4034 u27 27) u91 91),Z331,Z331⟩,(R Z1176 u95 95),(R u112 Z2057 112),Z3007⟩,⟨Z521,Z1412,(R u112 Z2256 112),Z3418⟩,⟨Z660,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3686⟩⟩,⟨⟨⟨Z177,Z3915,Z177,Z177⟩,Z1027,Z1898,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z362,Z4060,Z362,Z362⟩,Z1216,Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z564 u91 91),Z1452,(R Z2302 u61 61),Z3469⟩,⟨Z715,Z1628,Z2647,Z3771⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3940,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u98 Z1944 98),Z2912⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,Z1245,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z613 u80 80),(R (R Z1499 u95 95) u125 125),Z2348,Z3543⟩,⟨(R (R Z771 u80 80) u95 95),Z1746,(R Z2696 u114 114),Z3816⟩⟩,⟨⟨⟨Z304,Z3966,Z304,Z304⟩,(R u82 Z1121 82),Z2014,Z2966⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),(R Z2218 u111 111),Z3321⟩,⟨Z633,Z1519,Z2375,Z3619⟩,⟨(R Z801 u48 48),(R Z1795 u97 97),Z2745,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u34 Z1802 34),Z2757⟩,⟨⟨Z310,Z3976,Z310,Z310⟩,Z1141,(R u112 Z2039 112),Z2978⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R u82 Z1325 82),Z2223,Z3328⟩,⟨Z646,Z1530,(R u63 Z2399 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1854,(R Z2802 u114 114)⟩,⟨⟨Z341,(R (R Z4044 u27 27) u91 91),Z341,Z341⟩,Z1189,Z2068,(R Z3016 u114 114)⟩,⟨Z539,Z1432,Z2265,Z3436⟩,⟨Z669,Z1552,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3923 u27 27) u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z1905,Z2872⟩,⟨⟨Z383,Z4067,Z383,Z383⟩,Z1225,(R Z2115 u97 97),Z3177⟩,⟨Z587,(R Z1471 u61 61),(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨(R Z720 u80 80),Z1643,Z2665,Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3949,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4118,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,Z2170,(R u63 Z3246 63)⟩,⟨Z618,Z1504,(R u112 Z2358 112),Z3582⟩,⟨(R (R Z776 u95 95) u111 111),Z1764,(R (R Z2722 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z936,(R u98 Z1826 98),Z2768⟩,⟨⟨Z317,Z3980,Z317,Z317⟩,(R Z1154 u55 55),(R u112 Z2045 112),Z2992⟩,⟨⟨(R Z507 u66 66),Z4167,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1332 82),Z2239,Z3339⟩,⟨Z652,Z1535,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3661⟩⟩,⟨⟨⟨Z146,Z3903,Z146,Z146⟩,(R u82 Z1008 82),(R Z1874 u33 33),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z349,(R (R Z4048 u27 27) u91 91),Z349,Z349⟩,Z1197,Z2080,(R Z3092 u59 59)⟩,⟨Z547,Z1438,Z2269,Z3458⟩,⟨Z692,(R u63 Z1568 63),(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3929,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u34 Z1922 34),(R Z2884 u55 55)⟩,⟨⟨Z398,Z4075,Z398,Z398⟩,Z1229,(R u34 Z2125 34),(R Z3201 u61 61)⟩,⟨Z595,Z1481,(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z726,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2678,Z3800⟩⟩,⟨⟨⟨Z262,Z3956,Z262,Z262⟩,(R u82 Z1108 82),(R u119 Z1987 119),Z2958⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1287 u81 81) u91 91),(R Z2195 u59 59),(R u63 Z3268 63)⟩,⟨Z622,Z1509,Z2365,Z3596⟩,⟨Z782,Z1779,(R u119 Z2729 119),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z965 u81 81) u91 91),(R u98 Z1836 98),Z2781⟩,⟨⟨Z328,Z4031,Z328,Z328⟩,(R u119 Z1165 119),Z2053,Z2998⟩,⟨Z513,Z1407,Z2253,Z3397⟩,⟨Z657,Z1540,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3682⟩⟩,⟨⟨⟨Z173,Z3912,Z173,Z173⟩,(R u82 Z1012 82),Z1887,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z353,Z4054,Z353,Z353⟩,Z1210,Z2097,Z3111⟩,⟨(R Z561 u91 91),(R Z1444 u91 91),(R Z2297 u61 61),Z3464⟩,⟨Z703,Z1617,Z2623,Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3936,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1070 u81 81),(R u98 Z1938 98),Z2901⟩,⟨⟨(R Z403 u80 80),Z4104,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1233,(R u98 Z2151 98),Z3223⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),Z2337,Z3538⟩,⟨Z749,(R u98 Z1736 98),Z2691,Z3808⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3960,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R u119 Z2003 119),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2205,Z3317⟩,⟨Z630,Z1514,(R u112 Z2370 112),Z3616⟩,⟨Z789,Z1790,(R u119 Z2738 119),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),(R u98 Z1840 98),Z2794⟩,⟨⟨Z332,(R (R Z4035 u27 27) u91 91),Z332,Z332⟩,Z1182,Z2060,Z3010⟩,⟨Z525,Z1413,Z2257,Z3424⟩,⟨Z663,Z1548,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3688⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,Z1038,(R Z1899 u97 97),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z374,Z4061,Z374,Z374⟩,Z1217,Z2109,(R (R Z3119 u123 123) u128 128)⟩,⟨Z565,Z1453,Z2307,Z3471⟩,⟨Z716,Z1629,Z2652,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3943,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2922⟩,⟨⟨(R u1 Z411 1),Z4111,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z614 u80 80),Z1500,Z2349,Z3553⟩,⟨(R (R Z772 u80 80) u111 111),Z1751,(R Z2697 u114 114),Z3817⟩⟩,⟨⟨⟨Z306,Z3969,Z306,Z306⟩,Z1129,Z2017,Z2969⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3323⟩,⟨Z634,Z1520,Z2380,Z3620⟩,⟨(R Z802 u48 48),(R Z1796 u97 97),(R Z2751 u125 125),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),Z2761⟩,⟨⟨Z314,Z3977,Z314,Z314⟩,(R Z1151 u55 55),Z2041,Z2984⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,(R u82 Z1328 82),Z2227,Z3333⟩,⟨Z647,Z1532,(R u63 Z2401 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1866,(R Z2804 u114 114)⟩,⟨⟨Z343,(R (R Z4045 u27 27) u91 91),Z343,Z343⟩,Z1190,Z2074,(R Z3017 u114 114)⟩,⟨Z542,Z1433,(R u112 Z2266 112),Z3439⟩,⟨Z670,(R u63 Z1557 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,Z1052,(R u34 Z1911 34),(R Z2880 u55 55)⟩,⟨⟨Z386,Z4069,Z386,Z386⟩,Z1226,Z2117,(R Z3198 u61 61)⟩,⟨Z588,(R Z1473 u61 61),(R Z2324 u111 111),Z3493⟩,⟨(R Z721 u80 80),(R (R Z1654 u95 95) u128 128),(R Z2670 u50 50),Z3793⟩⟩,⟨⟨⟨Z244,Z3950,Z244,Z244⟩,(R u18 Z1094 18),(R Z1982 u55 55),Z2946⟩,⟨⟨(R u1 Z424 1),Z4119,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1282 u81 81) u91 91),Z2185,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z619,Z1506,(R u112 Z2359 112),Z3589⟩,⟨Z778,Z1765,(R (R Z2724 u55 55) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3877,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1827 98),(R Z2776 u50 50)⟩,⟨⟨Z318,(R (R Z4017 u27 27) u91 91),Z318,Z318⟩,(R Z1155 u55 55),(R u112 Z2046 112),Z2994⟩,⟨(R Z509 u66 66),Z1337,Z2243,Z3341⟩,⟨Z653,Z1536,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3665⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,(R u82 Z1009 82),(R Z1877 u33 33),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z350,(R (R Z4049 u27 27) u91 91),Z350,Z350⟩,Z1198,Z2091,(R Z3093 u59 59)⟩,⟨Z551,Z1439,Z2273,Z3460⟩,⟨Z693,(R u63 Z1569 63),(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u98 Z1932 98),(R u119 Z2889 119)⟩,⟨⟨(R Z400 u80 80),Z4077,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1230,(R u34 Z2134 34),Z3220⟩,⟨Z599,Z1490,Z2329,Z3500⟩,⟨Z735,(R (R Z1658 u80 80) u128 128),Z2681,Z3801⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,(R u82 Z1109 82),(R u119 Z1990 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R Z2196 u59 59),(R u63 Z3269 63)⟩,⟨Z625,Z1510,(R u112 Z2367 112),Z3613⟩,⟨Z783,Z1780,(R u119 Z2730 119),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z967 u81 81) u91 91),(R u98 Z1837 98),Z2787⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,(R u119 Z1168 119),(R u112 Z2054 112),Z3003⟩,⟨Z516,Z1410,(R u112 Z2254 112),Z3399⟩,⟨Z658,Z1541,Z2488,Z3683⟩⟩,⟨⟨⟨Z175,Z3913,Z175,Z175⟩,Z1021,Z1892,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z354,Z4055,Z354,Z354⟩,Z1213,Z2102,Z3113⟩,⟨(R Z562 u91 91),(R Z1445 u91 91),(R Z2299 u61 61),Z3465⟩,⟨Z704,Z1620,(R u119 Z2632 119),Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3937,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1072 u81 81),(R u98 Z1942 98),Z2904⟩,⟨⟨(R Z404 u80 80),Z4108,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1235,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z611,(R (R Z1497 u95 95) u125 125),Z2338,Z3540⟩,⟨Z750,(R u98 Z1739 98),Z2692,Z3810⟩⟩,⟨⟨⟨Z300,(R (R Z3964 u27 27) u91 91),Z300,Z300⟩,(R u82 Z1119 82),(R Z2006 u111 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),Z2211,Z3318⟩,⟨Z631,Z1515,(R u112 Z2371 112),Z3617⟩,⟨Z791,Z1792,(R u119 Z2739 119),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R u98 Z1841 98),Z2795⟩,⟨⟨Z334,(R (R Z4038 u27 27) u91 91),Z334,Z334⟩,Z1184,Z2064,(R Z3012 u114 114)⟩,⟨Z530,Z1414,Z2258,Z3427⟩,⟨Z664,Z1549,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3716⟩⟩,⟨⟨⟨Z186,Z3917,Z186,Z186⟩,Z1039,(R Z1900 u97 97),(R u119 Z2855 119)⟩,⟨⟨Z377,Z4062,Z377,Z377⟩,Z1222,(R Z2111 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨Z568,Z1455,Z2309,Z3475⟩,⟨Z717,Z1630,Z2655,Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3944 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1256 u17 17) u27 27),(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨Z615,Z1501,(R Z2351 u48 48),Z3559⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1752,Z2700,Z3823⟩⟩,⟨⟨⟨Z307,Z3970,Z307,Z307⟩,Z1130,Z2018,Z2971⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3324⟩,⟨Z637,Z1527,(R u63 Z2394 63),Z3632⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,Z2753,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
