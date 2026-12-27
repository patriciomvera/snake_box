import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16980123835) (lf 3359007) (lf 141838208024582)) (node (lf 100615582834823) (lf 5436399631) (lf 3449251) (lf 100615582834823)) (node (lf 3825541159) (lf 193520221159456) (lf 133056611369066) (lf 3825541159)) (node (lf 133602945179827) (lf 7718199347) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 11208417415) (lf 1581121) (lf 3359031) (lf 11208417415)) (node (lf 3959660571) (lf 16309199059) (lf 1917034) (lf 3959660571)) (node (lf 129205167038635) (lf 13282160193960348811304) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443187381) (lf 139104664576213) (lf 16443187381) (lf 16443187381))) (node (node (lf 1171471) (lf 13423403142) (lf 3162443) (lf 1171471)) (node (lf 157232310468630) (lf 188022394503190) (lf 105563585773596) (lf 157232310468630)) (node (lf 1433647) (lf 130307900334283) (lf 1433647) (lf 1433647)) (node (lf 66524816023607) (lf 136905574121656) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 12013756563) (lf 1486246156249423882) (lf 3473761) (lf 12013756563)) (node (lf 1482921) (lf 1728715) (lf 128655343566906) (lf 1482921)) (node (lf 106114751783085) (lf 139104396091597) (lf 106114751783085) (lf 106114751783085)) (node (lf 136901614280857) (lf 3162371) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 9799024774) (lf 16980074669) (lf 3490079) (lf 9799024774)) (node (lf 84628054252200188107210772) (lf 183623408467982) (lf 3219847) (lf 84628054252200188107210772)) (node (lf 12416524455) (lf 15705358563) (lf 136355548954736) (lf 12416524455)) (node (lf 133602945163411) (lf 133605898215603) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812062219) (lf 12953460897) (lf 3178809) (lf 1812062219)) (node (lf 102814874558603) (lf 7852499029) (lf 2064508) (lf 102814874558603)) (node (lf 129205167022219) (lf 136904835915977) (lf 129205167022219) (lf 129205167022219)) (node (lf 1396146674501730326) (lf 139104664330421) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 9597698182) (lf 5973286983) (lf 3490127) (lf 9597698182)) (node (lf 2214830105) (lf 729161) (lf 138548935098396) (lf 2214830105)) (node (lf 1360113478899384334) (lf 129758144512170) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 94300641436780481642561560) (lf 1024115) (lf 94300641436780481642561560) (lf 94300641436780481642561560))) (node (node (lf 86321931657363) (lf 128656552321162) (lf 3424615) (lf 86321931657363)) (node (lf 56628540203047) (lf 1810525) (lf 138550948364346) (lf 56628540203047)) (node (lf 132504104607919) (lf 62129722499121) (lf 132504104607919) (lf 132504104607919)) (node (lf 136901614182553) (lf 3293443) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1543626759) (lf 12953428125) (lf 3326245) (lf 1543626759)) (node (lf 119307817394327) (lf 925777) (lf 3383707) (lf 119307817394327)) (node (lf 11879653513) (lf 128108608643239) (lf 11879653513) (lf 11879653513)) (node (lf 1482805) (lf 133605831098546) (lf 1482805) (lf 1482805))) (node (node (lf 9597722763) (lf 1679561) (lf 3473729) (lf 9597722763)) (node (lf 12550627467) (lf 16443416787) (lf 105563317338136) (lf 12550627467)) (node (lf 7315267629) (lf 136905372803241) (lf 7315267629) (lf 7315267629)) (node (lf 100617327796375) (lf 2039929) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 3422724115) (lf 14564270279) (lf 3424599) (lf 3422724115)) (node (lf 270361) (lf 8120901705) (lf 126456051843126) (lf 270361)) (node (lf 96768768688294) (lf 1941613) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115288719529) (lf 942139) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1677910035) (lf 14027432139) (lf 3285391) (lf 1677910035)) (node (lf 100616656707719) (lf 6241755165) (lf 136352327729216) (lf 100616656707719)) (node (lf 1080961229026328744) (lf 132506990739664) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 3959840795) (lf 3482023) (lf 3959840795) (lf 3959840795)))) (node (node (node (lf 11208302727) (lf 16979959965) (lf 3522863) (lf 11208302727)) (node (lf 7969822190145161576584) (lf 16107839688) (lf 1490998) (lf 7969822190145161576584)) (node (lf 1400875) (lf 127558852591782) (lf 1400875) (lf 1400875)) (node (lf 1482931) (lf 13724936101522781667380) (lf 1482931) (lf 1482931))) (node (node (lf 11476885643) (lf 1630279) (lf 3178821) (lf 11476885643)) (node (lf 10537361557) (lf 16443482325) (lf 136349643374616) (lf 10537361557)) (node (lf 1450157) (lf 1080992019110232232) (lf 1450157) (lf 1450157)) (node (lf 100617260679318) (lf 1693419987324829752) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013707411) (lf 15638143177) (lf 3293533) (lf 12013707411)) (node (lf 10805805208) (lf 136354006204616) (lf 136351656640566) (lf 10805805208)) (node (lf 1450033) (lf 132507057873101) (lf 1450033) (lf 1450033)) (node (lf 136901614297257) (lf 1711436585663037532) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 188435) (lf 15906513101) (lf 3342709) (lf 188435)) (node (lf 127005338427527) (lf 16980353229) (lf 133056342933606) (lf 127005338427527)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419)) (node (lf 102816283967642) (lf 3490073) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1138823) (lf 12550840477) (lf 3408159) (lf 1138823)) (node (lf 83573018345606) (lf 183623811153990) (lf 3506553) (lf 83573018345606)) (node (lf 3825606697) (lf 193519952724000) (lf 136355146301546) (lf 3825606697)) (node (lf 133603213615283) (lf 134706483716307) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 13355901063) (lf 175926222979104) (lf 3424567) (lf 13355901063)) (node (lf 3959644171) (lf 16309182611) (lf 1966192) (lf 3959644171)) (node (lf 102816082649227) (lf 136905372803303) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007221) (lf 139104664576181) (lf 2007221) (lf 2007221))) (node (node (lf 122891) (lf 15436669062) (lf 3342667) (lf 122891)) (node (lf 157232310468622) (lf 188021991850006) (lf 126454307012636) (lf 157232310468622)) (node (lf 26941189316623) (lf 130307900334251) (lf 26941189316623) (lf 26941189316623)) (node (lf 66524279136281) (lf 136905573990584) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161436819) (lf 15772262603) (lf 3490145) (lf 14161436819)) (node (lf 1482925) (lf 1728667) (lf 131953878499386) (lf 1482925)) (node (lf 132503030849709) (lf 139104396091565) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115288604825) (lf 3187075) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1006706695) (lf 16980074653) (lf 3522847) (lf 1006706695)) (node (lf 84628054252200188107210760) (lf 1712209) (lf 3375485) (lf 84628054252200188107210760)) (node (lf 11342766217) (lf 16242229475) (lf 138554572243056) (lf 11342766217)) (node (lf 837769598330101906) (lf 134156727894226) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 5033287691) (lf 106115221553312) (lf 3350935) (lf 5033287691)) (node (lf 10537361547) (lf 6241820693) (lf 85772107743256) (lf 10537361547)) (node (lf 837765199746654346) (lf 136904835915945) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1396146124410372118) (lf 1117027414004367540) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11678113930) (lf 5436416009) (lf 3539279) (lf 11678113930)) (node (lf 4362346525) (lf 991321) (lf 133052584837166) (lf 4362346525)) (node (lf 1360112928808026126) (lf 129758144315562) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 106115288719541) (lf 1024107) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 99516339658901) (lf 6241755211) (lf 3211625) (lf 99516339658901)) (node (lf 100617059377319) (lf 8389369941) (lf 126456722931776) (lf 100617059377319)) (node (lf 132504104607917) (lf 1657386792527921232) (lf 132504104607917) (lf 132504104607917)) (node (lf 7084382990303170461848) (lf 3326211) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 2617368583) (lf 16980123821) (lf 3359023) (lf 2617368583)) (node (lf 6789122479188201341064) (lf 7583965261) (lf 1245208) (lf 6789122479188201341064)) (node (lf 15637815465) (lf 127558852821190) (lf 15637815465) (lf 15637815465)) (node (lf 7852171315) (lf 2007157) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403045515) (lf 1745097) (lf 3506497) (lf 10403045515)) (node (lf 1286173) (lf 14832836821) (lf 128653061865496) (lf 1286173)) (node (lf 11879686315) (lf 132506789159081) (lf 11879686315) (lf 11879686315)) (node (lf 101167352135846) (lf 1693419988130267224) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 5570224147) (lf 15638012103) (lf 3490135) (lf 5570224147)) (node (lf 532513) (lf 8120901657) (lf 128655075131446) (lf 532513)) (node (lf 96768768688270) (lf 68727060930667) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288719513) (lf 876603) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 3691192343) (lf 14832738507) (lf 3457393) (lf 3691192343)) (node (lf 127005875314855) (lf 8389369885) (lf 138551351017536) (lf 127005875314855)) (node (lf 1080969475564880044) (lf 132506990739632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 3959775259) (lf 3514795) (lf 3959775259) (lf 3959775259)))) (node (node (node (lf 10134610055) (lf 864793395117523100) (lf 3277107) (lf 10134610055)) (node (lf 1269787) (lf 1728595) (lf 1523770) (lf 1269787)) (node (lf 102816082665643) (lf 127008761233574) (lf 102816082665643) (lf 102816082665643)) (node (lf 12148170901) (lf 139104933028083) (lf 12148170901) (lf 12148170901))) (node (node (lf 13624500363) (lf 598087) (lf 3227973) (lf 13624500363)) (node (lf 14832378013) (lf 14832803989) (lf 138548666662936) (lf 14832378013)) (node (lf 15906250925) (lf 1117020816129196200) (lf 15906250925) (lf 15906250925)) (node (lf 1515577) (lf 136905641238745) (lf 1515577) (lf 1515577))) (node (node (lf 10403111059) (lf 14564270217) (lf 3318163) (lf 10403111059)) (node (lf 12886220956) (lf 119311240331416) (lf 138550679928886) (lf 12886220956)) (node (lf 35737416622125) (lf 132507057873069) (lf 35737416622125) (lf 35737416622125)) (node (lf 136901614297241) (lf 16980549869) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 188423) (lf 15906611405) (lf 3252619) (lf 188423)) (node (lf 127005875298439) (lf 16980353181) (lf 136354877866086) (lf 127005875298439)) (node (lf 11289920815357093109778) (lf 7852679251) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12953542837) (lf 3522841) (lf 12953542837) (lf 12953542837))))) (node (node (node (node (lf 1204359) (lf 16980074677) (lf 3440927) (lf 1204359)) (node (lf 100065692762246) (lf 183623811153934) (lf 3539321) (lf 100065692762246)) (node (lf 7046897705) (lf 1859683) (lf 138554169589866) (lf 7046897705)) (node (lf 102816619585683) (lf 134706483716275) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13356032135) (lf 175926222913568) (lf 3506487) (lf 13356032135)) (node (lf 10404224881745549475850) (lf 6241820755) (lf 1982578) (lf 10404224881745549475850)) (node (lf 129205167055019) (lf 132506789404873) (lf 129205167055019) (lf 129205167055019)) (node (lf 1499191) (lf 139104933028053) (lf 1499191) (lf 1499191))) (node (node (lf 122887) (lf 1646665) (lf 3359055) (lf 122887)) (node (lf 157232310435854) (lf 1777753) (lf 131951865233436) (lf 157232310435854)) (node (lf 1360113478899417126) (lf 129207851638955) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 66524816023605) (lf 1121530463204868280) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 29139004497941) (lf 129206375243915) (lf 3514795) (lf 29139004497941)) (node (lf 12081004712) (lf 1663131) (lf 133053390143546) (lf 12081004712)) (node (lf 106114751783081) (lf 1135037413930401964) (lf 106114751783081) (lf 106114751783081)) (node (lf 136902151184553) (lf 3227907) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 2617319431) (lf 12953493661) (lf 3195173) (lf 2617319431)) (node (lf 119307280507029) (lf 663629) (lf 3391869) (lf 119307280507029)) (node (lf 15637749927) (lf 16242262243) (lf 138554706460786) (lf 15637749927)) (node (lf 1089971177462849682) (lf 134156727894194) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 2885902347) (lf 696397) (lf 3375425) (lf 2885902347)) (node (lf 12550643867) (lf 7852433429) (lf 100065759117336) (lf 12550643867)) (node (lf 1053937981860438154) (lf 128108608430249) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 101717107957911) (lf 1135041812513849524) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11678113926) (lf 7047028745) (lf 3342675) (lf 11678113926)) (node (lf 270365) (lf 729113) (lf 102266795671606) (lf 270365)) (node (lf 97318524477583) (lf 1062978719843958954) (lf 97318524477583) (lf 97318524477583)) (node (lf 101717107974297) (lf 1024059) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 954862087519248530) (lf 6241787981) (lf 3309929) (lf 954862087519248530)) (node (lf 96218610196615) (lf 6241820701) (lf 128655746220096) (lf 96218610196615)) (node (lf 132504104607913) (lf 1657386792527724592) (lf 132504104607913) (lf 132504104607913)) (node (lf 9150449853405299277976) (lf 3350935) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 4764852231) (lf 16980123805) (lf 3457327) (lf 4764852231)) (node (lf 7969822190145161576596) (lf 14027423944) (lf 1277980) (lf 7969822190145161576596)) (node (lf 15637881001) (lf 127558852821158) (lf 15637881001) (lf 15637881001)) (node (lf 7852171285) (lf 68727597867123) (lf 7852171285) (lf 7852171285))) (node (node (lf 11476787339) (lf 1745101) (lf 3522881) (lf 11476787339)) (node (lf 51129237069845) (lf 16443449557) (lf 131951596797976) (lf 51129237069845)) (node (lf 1417387) (lf 136904835670185) (lf 1417387) (lf 1417387)) (node (lf 101167352135830) (lf 1693419988130267192) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 3422773267) (lf 14564335817) (lf 3539287) (lf 3422773267)) (node (lf 4362346521) (lf 136903762026649) (lf 131953610063926) (lf 4362346521)) (node (lf 96768768655502) (lf 13429734148749316948012) (lf 96768768655502) (lf 96768768655502)) (node (lf 136902151184567) (lf 2072701) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 204823) (lf 15906480331) (lf 3482023) (lf 204823)) (node (lf 100617059360903) (lf 12839492372788570325020) (lf 128658296356966) (lf 100617059360903)) (node (lf 1080969475564880040) (lf 132506990543024) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12550824107) (lf 3547567) (lf 12550824107) (lf 12550824107)))) (node (node (node (lf 11208351879) (lf 1135009372759752860) (lf 3309875) (lf 11208351879)) (node (lf 1946378259) (lf 5704933395) (lf 1572928) (lf 1946378259)) (node (lf 129204361732267) (lf 1908841) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154611) (lf 136905641320661) (lf 16443154611) (lf 16443154611))) (node (node (lf 7453250302387237781643) (lf 843847) (lf 3293509) (lf 7453250302387237781643)) (node (lf 8117288054694580748428) (lf 188022394601542) (lf 100066027552796) (lf 8117288054694580748428)) (node (lf 1417357) (lf 1117024664621220008) (lf 1417357) (lf 1417357)) (node (lf 35737953558581) (lf 136904835801273) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 12013723795) (lf 8560262142083443769480) (lf 3375457) (lf 12013723795)) (node (lf 160532187676712) (lf 1810643) (lf 105565599039546) (lf 160532187676712)) (node (lf 35737416622121) (lf 139104127639757) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115288703129) (lf 16980549853) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 450583) (lf 15906480269) (lf 3375481) (lf 450583)) (node (lf 1035923583082487942) (lf 139103053652125) (lf 138553901154406) (lf 1035923583082487942)) (node (lf 102816619602099) (lf 7852679219) (lf 102816619602099) (lf 102816619602099)) (node (lf 12953542829) (lf 3244315) (lf 12953542829) (lf 12953542829))))) (node (node (node (node (lf 1204363) (lf 12550774941) (lf 3473695) (lf 1204363)) (node (lf 1253401) (lf 183623811121166) (lf 3187075) (lf 1253401)) (node (lf 11879653543) (lf 133606435250403) (lf 133057014022256) (lf 11879653543)) (node (lf 133603213631667) (lf 134706483585203) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1138699) (lf 1441187618644951072) (lf 3522871) (lf 1138699)) (node (lf 10537361555) (lf 6241853525) (lf 2031736) (lf 10537361555)) (node (lf 129204361715851) (lf 132506789404841) (lf 129204361715851) (lf 129204361715851)) (node (lf 1396146674501828630) (lf 139104933028021) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 385039) (lf 5436416071) (lf 3457359) (lf 385039)) (node (lf 1318945) (lf 729173) (lf 133051376877596) (lf 1318945)) (node (lf 1360113478899417102) (lf 129758144512202) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 66524816023577) (lf 136904768684216) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 46731190542357) (lf 15772246155) (lf 3539297) (lf 46731190542357)) (node (lf 1368103) (lf 120960373571738) (lf 136351925076026) (lf 1368103)) (node (lf 132503030849705) (lf 1135039063399170220) (lf 132503030849705) (lf 132503030849705)) (node (lf 136902151184537) (lf 3260675) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 4764803079) (lf 16980123829) (lf 3309861) (lf 4764803079)) (node (lf 88520954929289) (lf 663625) (lf 3416479) (lf 88520954929289)) (node (lf 12416589993) (lf 1612345298024710182) (lf 138555109113976) (lf 12416589993)) (node (lf 1089973376486105234) (lf 134156727763122) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 5033517067) (lf 178126521466952) (lf 3440961) (lf 5033517067)) (node (lf 12550627475) (lf 14564368595) (lf 102264782405656) (lf 12550627475)) (node (lf 1053944578930204810) (lf 136905372803273) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 101717107859607) (lf 1135043461982617780) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1812111379) (lf 14027399367) (lf 3359063) (lf 1812111379)) (node (lf 4362346521) (lf 8120901657) (lf 105565330604086) (lf 4362346521)) (node (lf 792729753094504590) (lf 129207784521898) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136901614297269) (lf 942187) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1237015) (lf 7315529805) (lf 3309933) (lf 1237015)) (node (lf 127005338443943) (lf 8389369933) (lf 131954281152576) (lf 127005338443943)) (node (lf 864788446912544936) (lf 1657386792259289136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963)))) (node (node (node (lf 10134560903) (lf 16980025501) (lf 3506479) (lf 10134560903)) (node (lf 7969822186296669536392) (lf 16107839692) (lf 1425454) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 1044962122311188646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416622771) (lf 68727597867061) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624270987) (lf 14228750536) (lf 3547567) (lf 13624270987)) (node (lf 10805813403) (lf 14564368533) (lf 133051108442136) (lf 10805813403)) (node (lf 15906218155) (lf 1117024664621465800) (lf 15906218155) (lf 15906218155)) (node (lf 101167352037526) (lf 1693419988130136120) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5570256915) (lf 15638077641) (lf 3244381) (lf 5570256915)) (node (lf 106113677893785) (lf 136903761928345) (lf 133053121708086) (lf 106113677893785)) (node (lf 96218677297294) (lf 139104396091627) (lf 96218677297294) (lf 96218677297294)) (node (lf 101717107875993) (lf 8389566557) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3691192343) (lf 14832771277) (lf 3309941) (lf 3691192343)) (node (lf 127005875364007) (lf 16980353237) (lf 131956831289446) (lf 127005875364007)) (node (lf 1080969475564863656) (lf 132506722107568) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12550758555) (lf 3424537) (lf 12550758555) (lf 12550758555)))) (node (node (node (lf 13355835527) (lf 1135012671294636188) (lf 3326259) (lf 13355835527)) (node (lf 1946378251) (lf 1522279351851835410) (lf 1884262) (lf 1946378251)) (node (lf 102815948431499) (lf 66528037642313) (lf 102815948431499) (lf 102815948431499)) (node (lf 1515701) (lf 136905641320629) (lf 1515701) (lf 1515701))) (node (node (lf 112710479093899) (lf 127007083520135) (lf 3342661) (lf 112710479093899)) (node (lf 1812127759) (lf 188022394601494) (lf 102265050841116) (lf 1812127759)) (node (lf 1941677) (lf 1925227) (lf 1941677) (lf 1941677)) (node (lf 35737953558553) (lf 136905574121688) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 14161207443) (lf 1663051) (lf 3440993) (lf 14161207443)) (node (lf 1417385) (lf 1810635) (lf 126456320278586) (lf 1417385)) (node (lf 62126769446959) (lf 139104127639725) (lf 62126769446959) (lf 62126769446959)) (node (lf 136902151184565) (lf 139104597410012) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 100615582834835) (lf 8707854109071898132620) (lf 3424633) (lf 100615582834835)) (node (lf 1035927981128999046) (lf 193520221224992) (lf 131957099724906) (lf 1035927981128999046)) (node (lf 100617462112403) (lf 64329148424243) (lf 100617462112403) (lf 100617462112403)) (node (lf 12953542813) (lf 3326235) (lf 12953542813) (lf 12953542813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144624b815f0939 0x1002289c255046d 0x145621684018922 0x10d228bc4910859) (w 0xfcc219443587ea 0x11fa28cc409044e 0x1476217851b8902 0x117a28fc4910825)) (q (w 0xc0c23fc47f0902 0x34c1814521876e 0x1496200845c8a47 0x124423e4527818a) (w 0x14ae248845c8a53 0x1082209c5170825 0xfcc24145178a52 0x102e1fa840a8907))) (q (q (w 0x6d2294c12502ad 0x3d40db452d830e 0xe0c1a3452f8102 0x14ce0af82268a63) (w 0x14d620a8475080d 0x14de27b80f309a9 0xdc229cc1970315 0xe6c1c7453b86ae)) (q (w 0x145628a80c48a7b 0x774072453f844a 0x118e23284628a83 0x11d422345438866) (w 0x105c2328448888f 0x11d610780e48893 0x8ac2a2c13902da 0xfbe1f784228a8f)))) (q (q (q (w 0x29e05380ab0011 0x542055c1e30a81 0xfc420a442381ee 0x15062488420882b) (w 0xeda241c483076d 0x150421645498a3a 0x15361f984248a97 0x1014228c48108a1)) (q (w 0x113a2a8c2c10a9f 0x154e23e844f8922 0x10622aac3ef0809 0x120c22943f587ea) (w 0x120e07b81b88833 0x13622abc2f9046d 0x113c22e45598596 0x1236247848c8ab7))) (q (q (w 0x3921f9c3f30811 0x7f40554409821a 0x5860b080e48157 0x392247c439045d) (w 0xfb4208455d83c6 0xe6c1e143ed81ba 0x5860b281608823 0xf0c1e3839f0811)) (q (w 0x150e2a182248abf 0x5422b0c1230011 0x4941a54563824a 0x159e1cd838c8acb) (w 0x1174222c4910889 0x3122b4c2870923 0x3dc18c456b8aa2 0x15be07b81568adb))))) (q (q (q (q (w 0x1b228cc5190189 0x14d406245718336 0x95c19d45738292 0x6d22bac37506e6) (w 0xdda2bbc07f030a 0x11ca2bcc25504b2 0x4fc1a5457b87e2 0x9e41b2457d826a)) (q (w 0xdda13cc37706e6 0x4cc072457f8676 0x46c08780e48b03 0x4b22c1c15502ae) (w 0xf822c2c1f9026a 0xc741da4587890e 0x51c2098224876b 0xf8c1f080008b13))) (q (q (w 0x6a428b83b887c3 0x145e099812e87c7 0x5522c5c16701c9 0x12e228bc1570a2e) (w 0x6322c6c1bf0382 0x70c1db418d8332 0xd401b834e8b1f 0x164e1ab83488b23)) (q (w 0x3921f8c3f10861 0xfc42394595840a 0x11ce1ab83de87e3 0x69a2abc2f70aad) (w 0x54a2a5c2230a96 0xeaa2cbc1350272 0xdc21d5c3df0346 0x121c2204599864a)))) (q (q (q (w 0x121e10980e48883 0x128a2cdc15f0945 0xebc1c6459d8a22 0x16860e184f08b3f) (w 0x11a21a9c35306d9 0x44c19d44698902 0xeda19dc37106ea 0x37c0b945a3859e)) (q (w 0x5e40fc417382ea 0xf0c08a833882eb 0x42407e45a5877e 0x161c21c45a7836a) (w 0xeba21cc22f0002 0x6e21d7c3dd0346 0x61c0fc4587830e 0x16ae15a83de8b53))) (q (q (w 0xbfa2d6c2510481 0x42407245af8a86 0xcc00e80088b63 0xefc08a83c28067) (w 0x3042a782be8b67 0x16d603a80c08a9f 0x6d22dbc1870721 0x93c18c417f82fe)) (q (w 0xc1c1c545b984ae 0x16f609f83de8b77 0x16fe0d385550189 0x88a2e0c13f01c9) (w 0xc8c1bb45498a92 0xb042ad83028b87 0x56418e83768b8b 0x171e0e382270772)))))) (q (q (q (q (q (w 0xc0a2e4c03b04d1 0x172e06185258a4a 0x15422e6c0a10181 0x173e2da8075059a) (w 0x114a2e8c35d068d 0x69a2a6c1a70a9a 0x79407245558aaa 0x175629280c08ba7)) (q (w 0x1f42a8c5510181 0x176614783028baf 0x176e07881d7036d 0x39221fc43f045d) (w 0xc141a745dd83a2 0x10862958420860b 0x88a229c46508a5 0x177e233852b886a))) (q (q (w 0x3f2213c437084d 0x17860d981b50042 0x11da2f1c07d0181 0x8bc1cc843d08b6) (w 0xc5408483c688ef 0x65c07245e58656 0x10ee21d822e8bcf 0xc4c18a80250481)) (q (w 0x17a60fa818a804b 0xf7a2f5c323077d 0x6041c745ed8736 0xac13045ef873e) (w 0x8be21e822e8be3 0x39221ec47f0765 0x15a418145f38662 0x17de03e81a68beb)))) (q (q (q (w 0xbfa17bc2f707bd 0x17400445f98bbe 0x17f619183708bf7 0x15222ffc09b03f1) (w 0x8e41434601838e 0x6d401081b28c07 0x181e0ea83c28c0b 0x16722b8c0590ae1)) (q (w 0xae41d7459d8442 0x176e04085da875f 0x21f4c3e90001 0xf9400043eb87d6) (w 0x61f3800087cb 0x3721f3c40d01b9 0x12041fb40dd881e 0xfe623283f887ef))) (q (q (w 0xf9a1fdc43707f5 0x11ec1f243e78912 0x103623d843a87cb 0x1162000c4710001) (w 0x116c1f4440f88b6 0x8be22d822e87d3 0x107a1ffc42b07fd 0x10ac1f5441f8856)) (q (w 0x10ae06885ce87d7 0xd9409d80df0afd 0x10de09c80e486cb 0xfc611283f106d9) (w 0x107221dc16d01c9 0x154c15f441d87d2 0x109c0d34459876e 0xe34158839088b7))))) (q (q (q (q (w 0x1ec03c83ea8563 0x14741dc4465818a 0xdc40ac831d044e 0x1dc22c447186ea) (w 0x77e0ef85d288b3 0x116223dc077057d 0x14ac22a44598386 0xd54117846e8903)) (q (w 0x146c21685c686ab 0x392237c4050802 0x4e40b84489841a 0x67c072451d8456) (w 0x15fe1d283de8aa7 0x8aa082c1050641 0xacc2d543218aba 0xc9619283128abb))) (q (q (w 0xdc22d5c1d701c9 0xdca1b8c253049e 0xe322e3c37504ae 0x441f545cf8746) (w 0x4614382830056 0xb04029829f089a 0x4141db402b857a 0x17c00440538766)) (q (w 0x174e10b80e4820b 0x1036206845705e9 0x115e1ac8263068d 0xa0e14385f10505) (w 0xb9a2f8c19d01c9 0xa12304c0b104ce 0x94c18a460b84be 0xf741c742538636)))) (q (q (q (w 0xd5c29884728c1b 0x6360c681f88a63 0x183e12a82590a75 0x6ca2d8c19f0b61) (w 0x8240724611830e 0x17262e481f88c27 0x123a30ac2050c25 0x65c0c744418882)) (q (w 0x92247c1b9036e 0x8da30bc31304a2 0x8aa16ac2d705aa 0x9dc289461983ce) (w 0x7a407242778566 0x186e0f383c68a27 0x222e8c2630ba1 0x1d42e2461d815e))) (q (q (w 0x6140dc461f81a2 0x188e0e783c28c43 0xeb2312c20301c9 0xcd407246278346) (w 0x18ae10c80e48c53 0x392316c1850011 0xa2c1bb462f82fa 0x18ce01185ac8c63)) (q (w 0x17b2311c39f0c45 0x84424446358aae 0x18de13482e68913 0xe3a31cc4630605) (w 0x178231dc39f0306 0xd6411b463d830e 0x8cc1d285a486b3 0xcc419180fc8b4b))))))) (q (q (q (q (q (q (w 0xe961d282368c7f 0x8da23dc2cd08f5 0x11922bfc5570afe 0xb62232c0c3013e) (w 0xb661ab860f0aba 0xbfa320c0d90455 0x84c23a447f88fe 0xdfe1bf81a68c87)) (q (w 0x22322c07d0189 0x157411b46478162 0xd922aec3570c1e 0xc0a19dc33b04ea) (w 0x6840724365887a 0x8d41b083aa887b 0xcac0f483c68757 0xe561ca85488c1f))) (q (q (w 0x392324c0730b7d 0xad41d6464b83f6 0x412327c3c10c9b 0x71c26c41058042) (w 0x194e09281f88ca3 0x17e616981c70bf1 0x3760ad815d01b9 0xe2a32ac19903f1)) (q (w 0xc6232bc2b5055e 0xc1c32b465981de 0x156e2ad85228cb7 0xc5232ec0750ad5) (w 0x1244142465f81de 0x198612c82368923 0x196e183865b0c2e 0x192a331c0ef02a1)))) (q (q (q (w 0x39c0a4466583fa 0xc7407383e28ccf 0x15d21f1c3130636 0xa522bac0df02c6) (w 0x3dc0db427184e2 0x19ae13d83668cd3 0x5d60d5811902e9 0x189a0a2c4130289)) (q (w 0x88c24e43dd87ba 0x7400f831a8827 0xd662bc83588c4f 0x9cc0cc85e90699) (w 0xd3a139c35d07be 0xf0429c82e103ea 0x18c139823704b2 0x195c1cd838d0716))) (q (q (w 0x14e40cb861284e7 0x18c13983c30b66 0x9ce1cd838d0716 0x9d61a48275069d) (w 0xb8614884910605 0xafa1a6c23d0cb9 0x284262449180fa 0xbcc17f44c589c6)) (q (w 0x146603985188bd3 0x8da336c35b0691 0x34c24e466f8542 0xdae148836a8ce3) (w 0xce0a9803302a1 0x392339c1fd01c9 0x2040dc46758236 0x11fc1db41b981ea))))) (q (q (q (q (w 0x19de09a81f888ff 0xc6a33cc2530481 0x8f4275467b860e 0x19f6183831489d7) (w 0x19fe087810902a1 0x145e0ab811d0a2d 0xd222bac3630ae9 0x1a0608e835f86be)) (q (w 0x392341c59701c9 0x392342c1d7039a 0xd5c1b946878396 0x1a2e10380e48d13) (w 0xd3a343c1d10d0d 0x49433f468d824a 0x1a460f2822a8d1f 0x1a4e00d802102a9))) (q (q (w 0x6dc0d986958bf6 0x1a660b180e48d2f 0x8c414c469b82ce 0xd40974297852e) (w 0x42406f867f02aa 0x68c239412f821e 0x1a7619183728533 0xc5206cc0d90d21)) (q (w 0x99c004469f8656 0x112622481488d43 0xf1a22cc2cf08b1 0xb3425c46a383aa) (w 0x18c0c744b98596 0x12ca031c19d070e 0xb3425b4387859a 0xcc42e083748d4b)))) (q (q (q (w 0xd601a81508d4f 0x6dc0d9805d031d 0x1aa607580e480bb 0xd6201ac03502a9) (w 0xf1c13c83c1056a 0x44c086815484f3 0x986220826086b3 0x1642b881ff0315)) (q (w 0x1106148830280b3 0x1aae118823505b5 0xbda15cc2b907b9 0x66c02c42f78742) (w 0x66e166861e80b3 0x12e02580030099 0x1322026c0d50bf1 0xac42cf40d5819a))) (q (q (w 0xf761ac80e48563 0xcf227ec23d09f9 0x4aa129c31504a6 0xcf61a483470076) (w 0xd9a1a3c1a30781 0xc6a13ac34904ea 0x4740a8431b8cf2 0x17e61a183728b3f)) (q (w 0x187e31e81070c21 0x39231ec1fd0d0d 0x2741f546798346 0x81c317409d813e) (w 0x6d21f5c1f9013f 0x1a1e0c386110042 0x84078862f0369 0x95c12a83c68043)))))) (q (q (q (q (q (w 0x61c0be83ac84ab 0xeb607a815684af 0xd222c8c5910a51 0x6ca356c2750276) (w 0x3cc18d46af81ee 0x193e32786a28d63 0xaa019c0af0065 0x19341e3402b847a)) (q (w 0x3ac0db46b38782 0xd8414a46b583ae 0x139235bc37306ee 0x1ae625083d3079e) (w 0x1ae235dc39b0781 0xcc435d86890402 0x126a35cc64302da 0x77c35c46bd87a6))) (q (q (w 0x1d425741df8426 0x1f403a84ac8d7f 0x136407484fa8d83 0x8f4023828889f7) (w 0x1b0e03e81a88513 0xd7a362c1830b9d 0x9f41b3435f8242 0x1b1e023857284fb)) (q (w 0x13ba20fc41f08f1 0x144a23cc59b0a22 0x61c1c7451183c2 0x1b2611e82868b37) (w 0x10fa365c2eb045d 0xd3a366c2ef05d6 0xb442ec46cf84ce 0xbbe17786ca85a3)))) (q (q (q (w 0x176607d8081036d 0x94a365c37900b9 0xc6a368c31506b2 0xc8c1e046d38c4e) (w 0x1a7e077869e8dab 0x55236bc0e70355 0xe4c1da46d98082 0x1b7620080c28db7)) (q (w 0x1b7e20081f10181 0xd8419882d5078d 0x1a2409746e183d2 0x9ec11b46e3822a) (w 0x18d213dc3750af2 0x1b9616b82d506ba 0x1662373c30704e5 0xd5c1ba45998b72))) (q (q (w 0x9ee159827a8b73 0x1bc28f8667036d 0x147e112853f085a 0x19a40d980350d29) (w 0x59c371466781ee 0x1a5e01a86968d2b 0x15fa2bac57501c9 0xc741e3457f88ae)) (q (w 0x6042e746e3858a 0x67c0d945cf860e 0x3ac02e46e98332 0x9e613c83728dd7) (w 0x5ea376c1c10445 0x150c181441d883a 0x149e29383028a87 0xfaa377c0f50d2d))))) (q (q (q (q (w 0x48c054803501d6 0x14fa378c6ef0012 0x1ad40ab806f0082 0x48c05483eb020e) (w 0x5bc09983ea8153 0x5be21682228267 0x15040b746f38802 0x15241cb817a82df)) (q (w 0x154000841b072a 0x1b0c0d380290026 0x5bc03e86450bc6 0x7bc24c81c10de6) (w 0xb2c24e84a9018e 0x1bc29684a48003 0x119c20580c50792 0xe561e484a482df))) (q (q (w 0x4dc31243978c22 0xddc1cb810d07d6 0xa2c14884a306ea 0x2b4023816f0606) (w 0x2209bc6f1092e 0x5642bb852f0152 0x4cc08383968153 0x36c09b80a9015a)) (q (w 0x2a62bb849d018e 0x2099c1870729 0x12a425382cb0152 0x600084a68153) (w 0x734072820701b5 0x6054800103ae 0x2a60fc8135043d 0xe5e1f283fd0149)))) (q (q (q (w 0x46406285350295 0x7e4073806f07cb 0x15a21f5c1b3036a 0xb4611d82d1051e) (w 0x125a1fec3cf0a09 0xffc226441b87ba 0x29602b829f014a 0x125a14fc055072d)) (q (w 0x541cb43ff824a 0x1244160802900ae 0x126403e86450bc6 0x7bc17f845d089e) (w 0x50c0aa8496889b 0x50e0ac804101ce 0xc0202ac0550839 0x89421984630502))) (q (q (w 0x6f402a81ab0286 0xa0600a802903de 0x54140829f034d 0x1f42a0844f0586) (w 0x560f78029014a 0xda41a883750945 0xc041ec81590516 0x10b422e848b044a)) (q (w 0x126432285e3002a 0xb1416383c30726 0x15200ac3c9089a 0x50c0de81ab008a) (w 0x10d421382250446 0xa403e849108aa 0xf1c023841a8287 0xa40528143058a)))))))) (q (q (q (q (q (q (q (w 0xbac32285e30082 0x12641e481ef002a 0x50e1ff84a0802b 0xc0c12382ef01ba) (w 0x6f403e82ff0582 0xd52123c2250446 0xc04098836904de 0x56c0a1413187b2)) (q (w 0xe4c09886cd07da 0xb1416482c70786 0x88c08181bd048e 0x1144216845d044a) (w 0x100c2028401091a 0x81c1e58499002a 0x40e05981f90406 0x16740dec33106ed))) (q (q (w 0xc0c123828b02a2 0x91e11281590796 0x16740a881250941 0x91c16283c70662) (w 0x6ac11280e702b2 0xfbc228842d08ba 0x1f41e584050802 0x81c0bc80e5002a)) (q (w 0x5608184990166 0x52081c0470285 0x91e06381438406 0x2137c07d0931) (w 0x178a123c0ad048e 0x7a434542818aaa 0x4123829f83c2 0x43404f42478952)))) (q (q (q (w 0xf0c1e08091036e 0x11c29f409f83b6 0x1bc0a884970b3a 0x4340898331036e) (w 0xf1c10381f50c5e 0x61c0be809f0c9a 0xf1a04fc1db018e 0x80c10380910812)) (q (w 0x76c04f81b50366 0x178a000c2470002 0xf24280409f8816 0xcc413c42478796) (w 0xf0c1c981308587 0xbfc16282c9058e 0x1234216845d044a 0xf0a098c4030802))) (q (q (w 0x406d42c785aa 0xbae34184968003 0x8ec164828f0b89 0x39c016814a8477) (w 0x6000849c8593 0x16b2177c3ef0dad 0x178c24c4355803e 0xbbe177840486d3)) (q (w 0x19121ecc22902a5 0x15c15f43ff8082 0xf0c21482c507c2 0x5840c8819d0392) (w 0x39c080801302aa 0x6ac0d380410052 0x88403e86450bc6 0x129a02bc3b102f2))))) (q (q (q (q (w 0x64617f81018596 0x67624a82f30951 0x5b416141918322 0xb0e0ac82788393) (w 0x127a1f0c2910945 0xb1430d83e10646 0x1252201c30105fe 0x3a4201840985e6)) (q (w 0x10041f7845d0356 0x126403e8645080a 0x186a201c179008e 0xf8416281990be6) (w 0x126220dc30105fe 0x102c213844f00ae 0x106a02bc46708ba 0x125c0fe80570812))) (q (q (w 0x12a40f380870806 0xf0c198867880af 0xbfc1f082c50c36 0x1914200845d0602) (w 0x7f4023849903ce 0x186c0fd86a6810f 0xa2c1f082c502d2 0x17fa0f3c30105fe)) (q (w 0x126432285e30206 0x125c0f384670816 0x67425483cb010e 0x35c063805780ae) (w 0x40c1ec8496810f 0x31c3228041008e 0x102c25483cb0932 0x21c063819108ce)))) (q (q (q (w 0x43433c408781ae 0x7f4048861b0c0e 0x12a2081c1b50366 0x404381338266) (w 0x404381d30206 0x125c2b081f88207 0x31406080470136 0x1bc0c884670816)) (q (w 0x4cc0da8081036a 0x15dc06b80c70206 0x6000808703a6 0xc3c12f81190609) (w 0x3a411e82890296 0x40e1958318810f 0x12920f3c3cb0941 0x10840d342898306))) (q (q (w 0xc3e1e584da860b 0x152a09bc101026d 0xb6a1ecc1bf00ee 0xf0c1e082b304b2) (w 0xb8617084fe8567 0x100e2c686510959 0x10262c685a10961 0x31220dc2cd0925)) (q (w 0x108603a841d808e 0x10a61d381e10785 0x6d202ac19300a9 0x82c06d444d8d0a) (w 0xc7428883c08917 0x894218857b06d6 0xf3c283436b82be 0x144c163448d89fe)))))) (q (q (q (q (q (w 0xf6c1b5848d06c2 0x8241a88497040a 0xdae2458000858f 0x129c245c1c10931) (w 0x99e133834a891b 0x118c1b786e30605 0x89421884330af6 0xdca218c15f0522)) (q (w 0x73430944ad8dc2 0x11c1f5450583ae 0x13e41e784f487d7 0xbc4176843e8a23) (w 0x10fe317844c85e3 0x126c226c3cd0951 0x21c373849e8a27 0x105422384a1094a))) (q (q (w 0x101c1e983d108d2 0x12640238645080a 0x144c06380878936 0x1b22234c36b092e) (w 0x129a224c0e90892 0x1914200842d0dda 0x31c24c80470a5b 0x11a624e8469092e)) (q (w 0xbc229ac36b0935 0x119429182ff051e 0x18aa232c3f308c6 0x76c1e384290662) (w 0x1586023851e8aab 0xcc41dd85bd0ba5 0x16742aa82d70d6e 0x36c17d856102b2)))) (q (q (q (w 0x113424b81db018e 0x158216bc4690a6a 0x7cc36e444d83b6 0x11a61128589085a) (w 0xd9229ac047018e 0x16e41c9831d0516 0xf4c25084730d12 0xb2c1e684a905f6)) (q (w 0x14d40ac859d094e 0xb5c24d80c701b6 0xf1a06dc36b092e 0x6cc30280910c7e) (w 0x104216bc1db036a 0x36c24e436b8dca 0x16e42e3827081b7 0xf1a29ac3570696))) (q (q (w 0x34c28f45558646 0x15861eb85488a3f 0x48609f81210691 0x26404982b70ae1) (w 0x15c6101868a8ad3 0x542c6c07d09b5 0x11c06984790a7e 0x50c2c64015892e)) (q (w 0xcc413c81590a7e 0x2b424b8047002a 0x80c2b880d301be 0x19140e086f2802b) (w 0x11c25380d30932 0x5624b80150287 0x82c00a829f0285 0xcc427b4015892e))))) (q (q (q (q (w 0x39c07481170656 0x3a40ba814a81d3 0x10b4112815902be 0x101c20083ef082a) (w 0x34c03e8645080a 0x30c016839681d3 0x1ec03c842d0802 0x34c2c4853f044a)) (q (w 0xb419882c2805b 0x81c218862f0946 0xfac059804703de 0x34c24b80ad03b6) (w 0x11c28f402d8416 0x2cc0ac81368167 0x15c40eb85770952 0xb4105849701a6))) (q (q (w 0xbcc0984015802a 0xb61e580d3092a 0x1262098c6150951 0x11c069802d0c8a) (w 0x4c624b8131005b 0x14d435d82c706e5 0x8940ac859d0662 0x1004254842d03ee)) (q (w 0x11c069809b0186 0x96c35b4137892e 0x12a419880e9078e 0x3a60ac859d0932) (w 0x4dc074826f0a7d 0x125c023802d0262 0x1004322402d81a6 0x6ec111842d0932)))) (q (q (q (w 0x125c02380d3005a 0x34c296402d802a 0x3a624c8497008e 0x642b4402d805a) (w 0x4c60408605036e 0x4de2e3827106e9 0x4e409e859d007a 0x87c0fa80b3027e)) (q (w 0xfac0be804b0012 0x4f606984970c8e 0x5642ce83310959 0x4f4104862f0166) (w 0x125c069864707d6 0xb40ed81310aee 0x64209ec0db002a 0x220a1c40108ba))) (q (q (w 0x5d605780b10262 0x10b40ba81bb0445 0x36c04d80c30802 0x5d624b804701a6) (w 0x34c0c8816f0951 0xb409e8497008e 0x4cc054413d802a 0xb40ba813d039a)) (q (w 0x14d425040a9802a 0x12940ac859d079e 0xfac0c381f50166 0x2a428280d3092e) (w 0x56016801502ea 0x34c043402d8a26 0xb600a8497005a 0xe92035c06b0125))))))) (q (q (q (q (q (q (w 0x10a41e383c30c52 0x172043c1db05aa 0x2a61e38411021a 0x43435d40b381ca) (w 0x2340da81b7031e 0x176c004803f017a 0xbf40ed80b301ca 0x6dc0858092807f)) (q (w 0xfc034807f01ca 0x39400c806a807f 0x6604085db036e 0x29c10b81db007d) (w 0x76c10c80870032 0x5406d802d0a26 0x18d407e805c8033 0x37c1b185c70d3a))) (q (q (w 0x68c10d403f81c6 0x21c17c836107be 0x5642ce81db007e 0x144c0698497089a) (w 0x6401681db0262 0xfa200cc01501b6 0x1ec03c81b70592 0x102c06180c500de)) (q (w 0x11c234402d87ea 0x103201fc0d3092e 0x14a034c28d0552 0xa9415482bd047a) (w 0xbfc14682f105ea 0x115423384850a46 0xfb4207802d08d6 0x6ec0e280dd07ce)))) (q (q (q (w 0x5740ad815f0596 0xb6069804705a2 0x1194291806905fd 0x88c2a4843308c6) (w 0x11c16882cb005a 0x129c01f83cd01a6 0x5400c80e90936 0xc1c3584015892e)) (q (w 0xb612b83c28033 0xfe0f0839f0785 0xae222844f0055 0x1a628583cb09fd) (w 0x1ae1a481350679 0xb9a00ac0150939 0x33426040798536 0x21e1e884dc80f7))) (q (q (w 0x1432046c3c907f9 0x23604685010796 0x1282053c0a10185 0x2ac11540b3879e) (w 0x78c0ee8486817b 0x128206ec54701b7 0x41c18a40e98d7a 0x3f60f1822b0226)) (q (w 0x4c627383d30a05 0x30a09ec0cd0929 0x576233815b8816 0x5be00a820101d1) (w 0x5d60cc81a30719 0x12a41e583cd09c1 0xf2c274418f82de 0x10ec19041c587a6))))) (q (q (q (q (w 0x400a81fd03f6 0x15a0edc18f02de 0x134a02bc1ff027a 0x15ec32284a906a6) (w 0x119c23080690816 0xf84023813d0322 0x15c05e815903fe 0x125c0b7818f03b6)) (q (w 0x5bc0c78001002a 0x63e000822a80af 0x5b432541dd83a6 0x18e420b416b82d6) (w 0x41c09981b28407 0x7740e981fd02e2 0x15c07481db02de 0x3742894057802a))) (q (q (w 0x112426140dd802a 0xc1c2634133897a 0x11c09983d101fa 0x13ea07ec22b02b2) (w 0xb1416583190c36 0x52414383030472 0x100420a844708ba 0x11c0538133880e)) (q (w 0x4f41f0815901fa 0x8ac0838113042a 0x13340998644814f 0x4f41f08159014e) (w 0x41c0898047042a 0x37402b851d0456 0x29e2898015092e 0xeac01c838305cd)))) (q (q (q (w 0x155c14a812b08e6 0x16e42e38345026a 0xd5c03581df0a6a 0x15f2035c2290073) (w 0x144a06ec35b026e 0x5402b80a700d6 0x3f61b584a480d7 0x1174095c1010605)) (q (w 0x125405080c30802 0x126c1f083d101fa 0x11c06b80c700ae 0x54053806b092e) (w 0x374072406b8a26 0xf441e6850c814f 0x13a41e484e481bb 0x28424a40fd81ba))) (q (q (w 0x5406d806a826f 0x8040c7406b8a26 0x54035816b0156 0x1ac33280148157) (w 0x26415b805881b7 0x26c03781f90126 0x80a02cc0c3018a 0x46404c8147058a)) (q (w 0x564062805900de 0x44c08381330456 0x78c11581590222 0x7fc09e800107c2) (w 0x2ac24b8201008e 0x600a80db00d6 0x1660cc8437014d 0x11c035c1430189)))))) (q (q (q (q (q (w 0x8ac06380d705ae 0x6d40378643092e 0x15c00081d300b2 0x122409e4093802a) (w 0x24c0ac80470ae6 0x6d40d9806f01ce 0x424b81d300b2 0x12fa02cc01500ae)) (q (w 0x1b1c06a80cd079a 0x6d40378159092e 0x834374819901ce 0x40e9847501ca) (w 0x1aa049c139002a 0x6d403780910c0e 0x31c0e981a30332 0x1ae24b804701ae))) (q (q (w 0xa1204cc1370935 0x264023815b0896 0x1ac072857d04be 0x35c063805907c2) (w 0x190c24b80930456 0x5402b800103a6 0x144a02cc0150cca 0x19bc1c7406b842a)) (q (w 0xd2c18583db06ba 0x97435083e5069e 0x39c08680f30486 0x1bc03f8091011e) (w 0x31c2ed81b50366 0xa1413582608127 0xa9c053c3e1008e 0x111c22e83010606)))) (q (q (q (w 0x9c06284070802 0x45c19b82450bf6 0x24404780190152 0xcfc0db805d00de) (w 0x31c02385db01c2 0x924053401987c2 0xa9c1f08047050e 0xa1401783010606)) (q (w 0x101c22584150296 0x264061815b02ba 0x39c1f08047067e 0x87402380930032) (w 0xa5c06380e101be 0x8740e9822b0072 0x15c000849700d6 0x16407080df002a))) (q (q (w 0xd441b684a28033 0x10540a381190696 0xf8406284070af6 0x1fc3508047027a) (w 0x5b408381b700de 0x15c035801902b2 0x125c02c85db03a6 0x63a00cc0150002)) (q (w 0x9e10081d302da 0x4a4133827d0079 0x80401380090162 0x74c2bb86a101be) (w 0x16402580190bb6 0x600a80570002 0x5606980d10961 0x17200cc0d10925))))) (q (q (q (q (w 0x9e079832b0d76 0xbe06880cd0955 0xe621082910a49 0x138a01ec3d3095d) (w 0xf401c804b87a6 0xf60a080010972 0x141c29b867b09ed 0x10ac1e88239047a)) (q (w 0xe427f84e3098a 0xa4405085ca80af 0x12ac25a84af008e 0x69401e805680b3) (w 0x50400084b900b2 0x15e0b68640807b 0x8040a08001007a 0xf6109820f01ca))) (q (q (w 0x1974035c23d09ed 0x402c80470072 0x2a401382c50282 0x1ae4100820f0c86) (w 0x7443214027807a 0x504000802f004e 0x12ea013c49d042a 0x1084257403d8842)) (q (w 0x119c205803d079a 0x64402cc1410002 0x2461f08302811f 0x30a049c2cd0975) (w 0xcf41344099808e 0x1c02d836705ce 0x20c1598235055e 0xc4436a832905b6)))) (q (q (q (w 0x178430286070782 0x6640d186e9036a 0x432040a781c6 0x39409c82110282) (w 0x29e0a08001014e 0x37427482f3097d 0xbfc041805f071e 0x1640a080010972)) (q (w 0x6640d181b50c0a 0x4e43204059841a 0x29c02c80e50422 0x16633281410002) (w 0x7543398489011d 0xba02cc0590396 0x50400080590912 0xa2c0b681bc805f))) (q (q (w 0xb8202cc3030122 0x97c3508579038a 0x62405d82e705b6 0x193c34882b500c6) (w 0x3c408386a30782 0x1bc0db81b5021a 0x404c80c50136 0x7fc0e880e10282)) (q (w 0x164233840b008e 0x182c1734059805e 0x312047c3e1088e 0x1bc031808f080e) (w 0x6dc0d980bb016e 0x44c08683310d22 0x16416286070d46 0xbc02381ff03a2))))))))) (q (q (q (q (q (q (q (q (w 0xecc1e684e680b3 0xcec1a0838b0726 0x114415f829b05ce 0x1bc06284050a36) (w 0x6dc02e80470952 0x4341938333016e 0xdd41bb822b063a 0xbc0e880e102da)) (q (w 0xba4181828b03fe 0x402c84b905fe 0x16425c80910282 0x52a02cc1410002) (w 0x1afc0db80e703e6 0x102c06280c300de 0x402c846707ea 0x74402381ff0282))) (q (q (w 0x18443274059805e 0x74407081070226 0x8740a0800101b2 0xbc06f80e100b2) (w 0x17402c819080bb 0x1640e8805680c7 0x15e0a08001005e 0x61c2838039096d)) (q (w 0x26c02b83c907d6 0x119c2058099007a 0x50400084b900c6 0x38402c821d03a2) (w 0x6402e802f01be 0x9c24e81410002 0x195c19a82da804f 0x9a017c6bb0822)))) (q (q (q (w 0x12c27f40398442 0x12e00d8586807b 0x13d202bc0470699 0x12a202cc4df07a6) (w 0xf24283405d8792 0xa4429340638a16 0x1fc0bf408f808e 0x26611e849e8123)) (q (w 0x722053c14108f1 0xf4425240a983be 0x8f426f40ab8936 0x30e0f384a88177) (w 0x1732066c3d10935 0x3ac2b140d580ea 0x3661e884e681af 0x1baa06dc1650cc9))) (q (q (w 0xe424b40dd81c2 0x61c2d385868223 0x4de1eb85ae8267 0x19d20a1c3cd09b9) (w 0x8920a3c1f9040a 0x49c3674145828a 0x4940c281f88293 0x17c35486208297)) (q (w 0xf3c25b415b8b6e 0x34c03d415d8966 0x52e0a5800880f7 0x59c0b5c0eb02a1) (w 0x5be05984a482db 0x2ea0b8c3cf0949 0x7e205dc4fd079a 0x1024267417f8246))))) (q (q (q (q (w 0x63e06984ec8313 0x64626080c90961 0xf8a0d2c0cf0955 0x32c0d241c58386) (w 0x6961ab85c68197 0x116a0e4c1510001 0x119c22e81cb8dbe 0x32e065819083a7)) (q (w 0x1072081c0ef0205 0x44c0a8419180e6 0x76e377800883ab 0x6d20eec3f7085d) (w 0x77e072862f033e 0x77c075867f036d 0x2400d815683bf 0xeb20f1c1850362))) (q (q (w 0x11c32e41f38036 0x3fe00e80fe8407 0x57c02380750a7d 0x83608780dc840b) (w 0x84600180070105 0x876155804f0871 0x77629981dd0111 0x4ee2fe813b0b85)) (q (w 0x30210fc35b0d39 0x13e0388089009e 0xaa40ca829308ed 0xc0c17f831f026e) (w 0x146c23183b9076e 0x14cc0ee842f0866 0xf7a038c15f038e 0xa442fa41378752)))) (q (q (q (w 0xa440af8542832b 0xe6420f817a83bb 0x6cc0f181b682f7 0x160a0f1c12501d6) (w 0x166a0d0c59b0342 0x16c0fc42218536 0x6140da805b830a 0x8861c9822083f3)) (q (w 0x16a40da81350b61 0x6d2114c1870b0e 0x67c1e1422b839a 0xf02122c3a70487) (w 0x100c0c4424984b2 0x96e1ab857e8313 0x76412ec0eb0d2d 0x94127831284bf))) (q (q (w 0xb3c03a82be804b 0x1b4c1ac831484c3 0x33c295425384a6 0x6dc31983c684d3) (w 0x9f628a822284d7 0x1b2142c32706ed 0x67c1a3406d8576 0x7e00f8240850f)) (q (w 0xc62149c00105b5 0x55c08980410c06 0x54214ac0ef0cc6 0x159207fc15301fe) (w 0x7a131c35d04c6 0xa140aa8317049e 0x155200fc32701de 0x110a127c6d50c9a)))))) (q (q (q (q (q (w 0x8b414e82830022 0x1114227802b057a 0x8f4181845d07a6 0x1a5c0fe85dc8023) (w 0x5de0bb80348057 0xaa116c1670cc5 0x7f432580e101d6 0x7ec0fe80e502ca)) (q (w 0xd601a81da8057 0x55c02080d30a7d 0x6dc037849d0246 0x6cc0c2803502b2) (w 0x78c059403581d6 0x3ac30884a5006a 0x1a4c2c38170806b 0x33c13e41718942))) (q (q (w 0x5c4004862100de 0x124c09181250082 0x75c33f810f0b06 0xac01a849d0376) (w 0x14ea015c0eb01c2 0x146201ac5b90226 0x41c2944171837e 0x1922083c12502a6)) (q (w 0xafa0edc1bf019e 0xe0422c41e386f6 0x113c23d427d86fa 0xa7602381948507) (w 0x91a13bc27704f5 0x91e359811301ae 0x12a213dc17d0ce5 0x9ec0888201048e)))) (q (q (q (w 0x91e0d6817d030e 0x61c18585910119 0x8d41b3427b8362 0x18cc1e2834b04ae) (w 0x1a7c081832b061a 0x61c06f816d04f6 0x5b601b8123035a 0x199c127813902ed)) (q (w 0x8cc12c802c82ef 0x5f40c386b30672 0x54211ac1ad005b 0x5b40bb82350d32) (w 0x6c40d6817d030e 0x16020b6c2470246 0x5f437781f30056 0x1972015c1ad0c5a))) (q (q (w 0x5de023823d01a2 0x8d624b851102ba 0x8d429d803902e5 0xb1412a8117092e) (w 0xc64359861304b2 0x5c0d8818704b2 0x2040d6802b0046 0x65200bc17d0c5a)) (q (w 0xf3c11e84ff070e 0x125c02384a50a22 0x394185835f0032 0x95c19a832f0652) (w 0x61c00b83c3078e 0x20411981ad0056 0x5da00bc17d0c5a 0x13e425b84cb0d4a))))) (q (q (q (q (w 0x12d402b84f68073 0x8dc2d282c503ba 0x13f414e41178ba2 0x9c08b850b0126) (w 0x12ec27e8202822f 0x96c08b40938126 0xe1c02b40938126 0xf3c049851102ba)) (q (w 0xac01c84970792 0xc2c0408019002e 0x12ea00bc1870c5a 0x9c0318395040a) (w 0x39419184970412 0x6400b83190656 0x6c40be81870056 0x5e31680230102))) (q (q (w 0x1552011c18702dd 0xd2c18582650aba 0x8c094859306ae 0x8e0d68017030e) (w 0x232015c2d50105 0xc2c072811f0cda 0x8c359824f0662 0x5c0d6817d030e)) (q (w 0x53c089802c8047 0x61c359816d0ade 0x8c0d881ad02fa 0x55a016c0170246) (w 0xe60d880170246 0xe401b803104fd 0xa5c01582b907b6 0x61c08983c70782)))) (q (q (q (w 0x18540118003030a 0x125c0168017035a 0x125c016861504be 0xae00080828047) (w 0x5c01181410006 0x5940b54017830a 0x7d4088817d01ca 0x4941a4402383fa)) (q (w 0x4440fd86a8805b 0x18f401181b303fa 0xc616e838a8047 0x59407581d10d2d) (w 0xde109820f01ca 0x144a01cc1810455 0x8e0888023006e 0xde16680770581))) (q (q (w 0x12a00bc017036d 0x4d402d401d803a 0x13c42d184b08097 0x100428d842d0446) (w 0x8841304057880a 0x23616582fe80c7 0x76400bc0170365 0x12c096409381e2)) (q (w 0xc2400480f700b6 0x12e0b781050b6e 0x12c09180070055 0x5bc34381b50c22) (w 0xac05885a88057 0x1a1c30881b50096 0x18c278402b82de 0x39425881d900ae))))))) (q (q (q (q (q (q (w 0x1004228842d0446 0x32c0dd80c1080a 0x13ca025c2010412 0x100421682230c7a) (w 0x132425d80c90b6a 0x12841e5816f0096 0x204056802b0376 0x67c02d809b0c8e)) (q (w 0x1bc015816f0b52 0x161202bc1f70097 0x7402b819f0b06 0xac0d7816f0006) (w 0x90411886368007 0x39430681150ada 0x240ad805f0612 0x7dc015819f0246))) (q (q (w 0x12c0b78003026a 0x741088584803b 0x3940eb804b03ee 0xac025819f026a) (w 0x15e1518082803b 0xebc2c2803b05cd 0x10402b859b0342 0x88c2168401018a)) (q (w 0x74425d84f3019e 0x3940ec81d7003a 0xc0cf81f7026a 0x5bc03781af0096) (w 0xac0dd84a10796 0xc2417185b68007 0x2c4057800901f6 0x5bc00182290b0e)))) (q (q (q (w 0x33c24082be8007 0xc074401d80ea 0x82c100807a8007 0x13ca015c0c301d2) (w 0xee0c783cb01a6 0x352025c39b0715 0x73404840578192 0x17e17c83aa80b7)) (q (w 0xb2031c0cf02e1 0x794054402d827e 0x7e0b3801e8103 0x54a038c2d300e1) (w 0x37c0404091824a 0x2a618784d28103 0x17dc1db801300a9 0x1912009c0290d86))) (q (q (w 0x143a02ac3970052 0x5ea056c5030796 0x69c0c982ad00a2 0x1dc0e1858f0112) (w 0x115421383fb059e 0x11fa028c44f08fa 0x80406140c98596 0xb3c00e40cb81d2)) (q (w 0xe6c2d98614803b 0x33e07480c302de 0x1852069c0b102fd 0x94416d40d58656) (w 0x185408481e90632 0xc2415780d50d76 0x5bc2538567019e 0x129a067c0e90186))))) (q (q (q (q (w 0x5bc06780c30a7a 0x3562e482e6819f 0xdca078c0030931 0x824072832702ce) (w 0x70407840fb86c2 0x19640a34105819e 0x171418e809b0472 0x13bc14883650baa)) (q (w 0x407dc2cb01f6 0xac08284cf00fa 0x62411b83090726 0xe8c1d083910196) (w 0x5bc06180e9071e 0x41606783b10006 0x125c242840b0839 0x1f416580fb076e))) (q (q (w 0xb2c2a440fb899e 0xc11b810501f6 0xc241c980cb0056 0xe3c1d183a10722) (w 0x5bc06180e9019e 0xc379836881f7 0x8c406a809b0056 0xc62082c0e901f6)) (q (w 0x101407c851b076a 0x156425c85e30002 0x27c26741118762 0x4441db8105090a) (w 0xe4c065802b0006 0x8fc04d80cf071e 0x35405880af0012 0xe4418480e90462)))) (q (q (q (w 0x185204fc0fb02de 0x407c8319065a 0x2411f809f0312 0x8c406a80b1015e) (w 0x3a4065800301f6 0xc2406180cf0762 0x5bc306816f0722 0x4c322409f8186)) (q (w 0x113c205842708fa 0x4e15f854f08aa 0x1f400982cb019d 0xac0b7837901e2) (w 0xa6c06780e903de 0xc067848b013e 0x1b62001c0cb093a 0x1ab40a9401382b2))) (q (q (w 0x197c08986628057 0x2c608e80fe813f 0x122049c09301c9 0x17b2002c005000e) (w 0x70428440c38b82 0x1922065c4d509de 0x33e26784b1008e 0x184206ac13f0bd9)) (q (w 0x35e07580d7021e 0x22078c29106dd 0x16e0e6805b0a5e 0x135a07dc07d09a1) (w 0x1b9a082c4cd07a2 0x38414383390b9e 0x45e2f3853c8223 0x3940f282fb0435)))))) (q (q (q (q (q (w 0xa44277411f833e 0x10442d981168247 0x47c15941178736 0xe6c2be811705aa) (w 0x2ac16e82df05f2 0x6f208bc51301d2 0xd5c088411f82ce 0x664143800304b2)) (q (w 0xb9a088c5ed048a 0x4a60c5806180c2 0x11c1f8806b0ad5 0x1bc00a83e1014e) (w 0x4a40118027036e 0xd0c29e8151092e 0xb6c01782af0682 0xef4089832b021a))) (q (q (w 0xd5c162835104b2 0x16cc2f6835d05aa 0x45c06a811101ca 0x9e05585130736) (w 0xd0429e80610a71 0x1aec2f681d904e6 0x35408880e5004e 0x1860558513022e)) (q (w 0xafc22a84350825 0x18414d80150d82 0x1aec0dd81e503b2 0x17b41ae82d5004e) (w 0x44407285b3058a 0x144c1cd811701aa 0x3ea013c0e90156 0x18615f82bd047a)))) (q (q (q (w 0x1a6a053c16704b9 0x2ae33386af0302 0x94a07dc39b0b65 0x1ad421f411181de) (w 0x5bc0c18002822f 0x104407d85528253 0x4b6125821c81f7 0x127206ac0d501f5)) (q (w 0xb2c30040fb8046 0x4fe11c8036826b 0x3e631380f90da1 0x2420a0c02d04e9) (w 0x4940a0409181b6 0x50616585e881b7 0x51e11e82cb0581 0x6a20a7c1590a7d))) (q (q (w 0xc9c2fc41538386 0x920abc01f045a 0x55a012c13b0646 0x65c241413b82ce) (w 0x15602a80c082af 0x56e18384570cb5 0x1a0a0aec3910949 0x41e0928655020e)) (q (w 0x2fc04e823b05e1 0xcac30b409d808a 0xe6c01880d50186 0x6ac07386d2817f) (w 0x39414984270b2e 0x1244195832908aa 0x1f40bc82c50c2e 0xec2a5849c82d7))))) (q (q (q (q (w 0x2a403e817903fa 0x4a400180e5030e 0x12cc1e584ba82db 0x17940dd816c82df) (w 0xa6c150816b0786 0x4a405f80a90716 0x5ae0018027030e 0x5bc06882cd011d)) (q (w 0x2a403e84970002 0x5c60fe849c82db 0x5c40ed80410b2d 0x5b4054817902de) (w 0x1794072802500d2 0xc0c38129017e 0xbbc3224171804e 0x5ce03e80410da6))) (q (q (w 0x5cc06380bd0075 0x5c42cb86d3029a 0x394012806902da 0x2fc05481790bca) (w 0xc01381870252 0x941dd8616804b 0xec322402582d6 0x2f62cb81fd0082)) (q (w 0x40b780d10321 0x42407280bd092e 0x114c16082390632 0x1f42fb842507e6) (w 0xc0bc81290152 0x120416040bf8376 0x33c18c8239029b 0x1b040f580150212)))) (q (q (q (w 0x6ec16284970002 0xd542c140cf8782 0x33c30a80ef0206 0x4a41e080bf0402) (w 0xe14013818702f2 0x2fe1628003004a 0x101c0ac857b01e1 0x1a408d80bd02a2)) (q (w 0x5bc068808e817b 0x1f405e84970002 0x39430a80a900d2 0xc74188832b0646) (w 0x61c09482c5017e 0x2fe0018025004e 0xaac052c0b50149 0x30424882ff0052))) (q (q (w 0x34416686490112 0xfe41f9845308c6 0x17dc000842502de 0x1854054807d017a) (w 0x6ec18e831101ca 0xf0c2f583bf0b66 0x5e40948379017e 0xe14013818703de)) (q (w 0x722012c003004a 0x56435d802f021a 0x10d411182250376 0x127403d806108aa) (w 0x30c10581f5058a 0x12c018829b01aa 0xbe0c382010736 0xc606386910075)))))))) (q (q (q (q (q (q (q (w 0x119c0aa840b07fd 0x1f40478441092e 0x40fa81508097 0xc402582cd02de) (w 0x44c198810d00d2 0x13d2025c0270006 0x18611e84fd0796 0x1a420e811f092d)) (q (w 0x102c2e2828b0522 0x2034c2c108aa 0x344018816f02ca 0x12c1e340318076) (w 0xb14166816f03d2 0x2a403e803100d2 0xc24094802f00c2 0xc0138187004a))) (q (q (w 0x46c09c80fe8063 0xb340b780e50002 0x4a401781870062 0x941848003004e) (w 0x107402082ea8097 0xb0422a840b0c8a 0x184054807d0096 0x941848129005e)) (q (w 0xc40018027030e 0x40b086188063 0x31c01d80d102de 0x94184802f0062) (w 0x9600180270252 0x121413082210b45 0xbe252826908aa 0x29a018c1630b3d)))) (q (q (q (w 0x604252403b83ae 0x1861cf84a48097 0x1292034c38d0949 0xe3c252407b8716) (w 0x29e18384a4811f 0x1292054c3790619 0xa8425240b58712 0x2fe15184a4817b)) (q (w 0x1292060c1870949 0x157c25240c3873a 0x33e1bc830a818f 0x129206ac5ef0949) (w 0x14c425240f185ee 0x40e31184a481ff 0x1292084c379091d 0x187c25241138562))) (q (q (w 0x4a635d84a48237 0x12920b0c63b0949 0x16ec252416b8d8a 0x3f61bc80fc82db) (w 0x129206ec37901b9 0xde402f41338266 0x5be1bc820c80bf 0x12920b8c1750949)) (q (w 0x8a425241738cfa 0x5ee1bc818c82eb 0x1292082c3790209 0x2ac25240d781ae) (w 0x56e0ad84a48157 0x129201fc03f0949 0x9425240398072 0x5f6246849c804b))))) (q (q (q (q (w 0x14920bfc20109b5 0x36a0c0c421059a 0x26c03c40db814e 0x60e104802680f3) (w 0x1a220c2c3710649 0x61411b41878a8a 0x29c22b835701e2 0x1b4c08e80a881e3)) (q (w 0x3dc072815502a2 0x2a400f415583ae 0x49c054401f8276 0x17aa054c0090636) (w 0x59c0b18555087a 0x61610084a882c7 0x54a0c5c55b057d 0x4b4045415380ee))) (q (q (w 0x5a096c26d0112 0x8607181cf0042 0x5ac1af809f01c9 0x27e05380db024a) (w 0x102c11380130189 0x18740a54013886a 0x24a06dc0f50292 0x4dc07240218042)) (q (w 0x166409d82370aae 0x3dc018835700be 0xdf418240318166 0x1cc068847f05fe) (w 0x2c202fc2d30386 0x185c2f2409381be 0x38e19880b1814e 0x764079826b0631)))) (q (q (q (w 0x7541e340f38656 0x37c3478125018e 0x5cc36d8068818f 0x5e40738003014e) (w 0xfbc28d81a70352 0x9409c809280d3 0x31c07240938002 0xfc0498025004e)) (q (w 0xaa01fc2c50002 0x5742f8811d0d02 0x12400480bf00f6 0xae05380f90292) (w 0x8f405080110aa1 0x127c24d84950596 0x461f0813d094e 0x4405381110055))) (q (q (w 0x5bc0aa40118002 0xae070800101ba 0x46066801101d1 0x33428980f101d1) (w 0x144c01c85748127 0x126403786b5019a 0x127c11e85d70aa2 0x125424d80a10126)) (q (w 0x409e84a70596 0x87c07240118022 0xe62aa816303c2 0xc0a008c0270021) (w 0x11cc0744093859a 0x129c0a380530726 0x9c2ea828f0522 0x674176822f08da)))))) (q (q (q (q (q (w 0x114422e82ff05d2 0xf84147828d0a36 0x15c2ea84050802 0x126c24a80a100ea) (w 0x4f4008841b0926 0x10404d810680a7 0x26e32285e300af 0x1c07b80050a2d)) (q (w 0x2860bc81a6800f 0x5da05fc0d10301 0x7fc28940c7859a 0x2cc01240dd842a) (w 0x38607b801281bf 0xeda078c1c30259 0x15207ac1c106fe 0x22c02782c1001e))) (q (q (w 0x10941fc83f308a6 0xe5a007c0730bee 0xa4045804f0016 0x13e09382668017) (w 0x1560e180730501 0x11ba039c1570cd1 0xa1407240f98516 0x118c04941118b16)) (q (w 0x284047411d8516 0x3242338393084e 0x11742f440a185fe 0x93413684768193) (w 0x163c1dc806700ca 0x22c18182ff0bd2 0xfe4231847d0112 0x5e40d384250a82)))) (q (q (q (w 0xb4c0e180030166 0x19e030824280cb 0x49e07281a30485 0x168a09bc41d092d) (w 0x4e628d845103c6 0x71c09c842f0445 0x1d420d80fb094e 0x15404e85be827b)) (q (w 0x9f402f81c3001e 0x104a02fc3d1020a 0x8040c48139085e 0xf2425484a700be) (w 0x34420d813d0d82 0x2762ef809280bf 0x10ca068c12d05fd 0xd5c3768471023a))) (q (q (w 0xbe0e3802e823b 0xa6c0b683930269 0x3ec096c1c7003a 0xe4c17d8472826b) (w 0x11c4145852100a6 0xa4404e413986ae 0x1ac0a6409d838e 0x27604e8075038e)) (q (w 0x129c0e38139026a 0x8c24e841b00be 0x71c2b0804c826b 0x4d42548143009b) (w 0x4d625380230836 0x17c09a802f0939 0x7b2017c4a70046 0x12c01180ab025e))))) (q (q (q (q (w 0x3e405f404b8182 0x106c02584970842 0x119c07084968097 0x12c01e844100e2) (w 0xc06081c70836 0xe4c20c403d80ea 0xc2402c807b028e 0x1d400e829b007a)) (q (w 0x106c0e380030182 0x17c253802f093a 0x7601180150046 0x178c01b81f10a99) (w 0x1a40e284050472 0xbe0e18077014e 0xf624281cb08f9 0xa0a025c0a707c5))) (q (q (w 0xbfc050845d0536 0xbfc00680f080b3 0x109c22e808b0352 0x115422780a307f6) (w 0x3601b85d70336 0xda038c17f099d 0x44c11c81790a9a 0x1dc053804b02e2)) (q (w 0x7424c40778386 0x474096809c80f7 0x129c20d804d0952 0x1ec00e805f0806) (w 0x12c028813e809b 0x32017c1c3005e 0x22e0e184dd09d6 0x276028814709bd)))) (q (q (q (w 0x360e1806b0019 0x61c00681d30881 0x27401e83b9063a 0xf540e1802f0116) (w 0x11541fd800a801b 0xdc2eb865d0282 0x1a411c840508be 0x2e1e681c30096)) (q (w 0x1141fd845d01a1 0x66c22a844f0086 0x2ec01b85d70cba 0x70c00684a90016) (w 0x1b0420d804d094e 0x2e03d801d00be 0x12840bc83d3001d 0x4c40e1800300ca))) (q (q (w 0x1b0420d807b0016 0xbc253400b803a 0x1b0402f841b07aa 0x129a006c07b003a) (w 0x17c20d800d00ee 0x13ac01b400d80f6 0x7bc1ea820100a2 0x39c1f78152801f)) (q (w 0x5a404d8151080a 0x504261402f824a 0x31c200845d03fe 0x110403540378842) (w 0x100432e845d007b 0x24404d802f0082 0x12a424e8037092e 0x13400684a7001e))))))) (q (q (q (q (q (q (w 0x1ec005805f0836 0x5e41ec84f0801b 0x3e05680030402 0x11ec2c782ad0149) (w 0xfe4229847d0112 0x69c01484250a82 0xc0bc80550b7e 0x106c00781c300b2)) (q (w 0x7bc00e86c100be 0x2e006807b0016 0x2a006c09b026d 0xafa005c4930032) (w 0x146c1f7845101ea 0x76013800a801f 0x114422e803d0581 0x125a014c4050802))) (q (q (w 0x16d4062842100ae 0xd4251402f80ea 0x106c22081830b2a 0x100422e80930516) (w 0x7400580df005e 0x2f4330403780ba 0x3540e786ab0782 0x2c072810300c2)) (q (w 0x128c0af8144807b 0x4a40fc82790232 0x39c24e810d0106 0x5c24b81330236) (w 0x9401380d70042 0x2c01e80f303b2 0x15f40124017806e 0x74060867705ca)))) (q (q (q (w 0x5e01b800b002e 0xabc16d819f0491 0x2c030806702c2 0x38c268401d81ca) (w 0xb04220823d09aa 0x1014200845108ba 0x1d4005841b005e 0xf619580b08043)) (q (w 0x56424b804700c5 0xb6c12a8579023e 0xcc41e083c70186 0xa401740438016) (w 0x106c021802980ea 0x2fa021c00b007a 0x1a3c24b80290c62 0x84021810f022a))) (q (q (w 0x74012803d093a 0xdc0058017004e 0x32425e40218836 0x106c01782070802) (w 0x10b40df82228087 0x940178401093a 0x9410484a90086 0x2c00b80270042)) (q (w 0x39c0d44017806e 0x60c25440218026 0x5400b402f8792 0x2c1008026802b) (w 0xde00a801780ba 0xf405381210039 0x2c01b8025004e 0xf61e48184806f))))) (q (q (q (q (w 0x5420d80810051 0xa60058027004a 0x9c01481fd0039 0x5401b80170016) (w 0x2a2005c4930032 0x15bc2ec866900fe 0x31400980410376 0x53a009c0f70016)) (q (w 0x77c211804100de 0x409280fb0ade 0x5605982090016 0x1cc084800701c9) (w 0x119c205801300de 0x54251802b0882 0x407d80f70062 0x1e1e484a90016))) (q (q (w 0x21c007842f0dd9 0x442007c10501b2 0x4e14582e90532 0x1104181808d0196) (w 0x56216845d0446 0x48a006c00d0931 0x54181808d0026 0x824006840108ba)) (q (w 0x12a4059800f094e 0x7c2ca400d8792 0x3e08283c90952 0x135414882950b29) (w 0x82400a8445001e 0x41403884d9024a 0x12a4059800d00fa 0x2c00080070792)))) (q (q (q (w 0x183c01c40078202 0x183c093400d8016 0xbc254826305aa 0x1c06f80270792) (w 0x1e338800b0002 0x3e083800502f5 0x4e2ea80790315 0x3ac00585ab0d95)) (q (w 0x124294401581ca 0x49406d811703e6 0x524005805b002a 0x1a34172800e802b) (w 0x54067849b024a 0x1a0407e400f819e 0x2c000800f005a 0x2cc00383d1019e))) (q (q (w 0x1c01e80cc800f 0x3e01d800a800f 0x94a00ac4270041 0x3bc00380a70276) (w 0x18aa00bc00b0002 0x4a00cc053042e 0x19c424e83e10202 0x1fc350805305f6)) (q (w 0x1ad42ed800f00de 0x144c00580010032 0x2dc05c8094801f 0x3fc02482e70036) (w 0x1a24027827107ba 0x1a541ab8035034a 0x2c00082d902ce 0xbec10b821901ca)))))) (q (q (q (w 0x88a009c00700a6 0x118c095401982fa 0x6424e401b8866 0xf84338800f0036) (w 0x3a401385130026 0x5422a8146801f 0x1fc05781748027 0x30406981b90012)) (q (w 0x260058001000e 0x5c016817101c9 0x2c0008007014e 0x1274246854a802b) (w 0x2424c800302f2 0x24137800f002a 0x56c0064003801e 0x2c0008007013e))) (q (w 0x3c0038003004a 0x1954171808e8007 0x49400382890346 0x1262006c00b0002) (w 0xac00f0012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(1,15503720480),(2,1204367),(3,115),(4,1532087),(5,152),(6,15772115125),(7,1573050),(8,12483526809),(9,433315587556248482697191882774),(10,1572918),(17,1581239),(18,16712024178),(25,842269899086971035),(31,9187514476687478636633),(39,129758144094347),(54,995394484165582994),(72,1058452027854938254),(76,1884231),(77,10552596058890377289760),(90,124808731189362),(110,1581213),(164,129207784300683),(243,1917053),(315,132505983983792),(552,3449175),(582,136351656190009),(689,1058448728581857446),(772,1058466872805515403),(809,1058448728716075162),(821,1135039063399309484),(824,1572897),(831,101716571013289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x127c24e848d0025 0x400a807d094e 0x3c00480030016 0xfc04c82c08027) (w 0x1c04d840508a2 0x4c001800b0002 0x3c004801500fa 0x19c40098007004a)) (q (w 0x2c00880dd0007 0x19ac13b80968013 0x13c05a860900da 0x194c02480850292) (w 0x158c01980ed0216 0x19fc0ff8165000a 0x3409280e50122 0x7f41008023000e))) (w 0x2400580010006 0x2410084a903ce 0x6 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h61 h72 h94 h95 h109 h111 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 Z1530 94),Z3460,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z546,(R u39 Z1965 39),Z3861,Z546⟩,⟨(R u18 Z972 18),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4159,(R u18 Z972 18)⟩,⟨Z1265,(R u61 Z2931 61),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z128 65),Z1606,Z3572,(R u65 Z128 65)⟩,⟨(R u15 Z621 15),(R u109 Z2096 109),(R (R Z3913 u8 8) u72 72),(R u15 Z621 15)⟩,⟨Z1058,(R Z2670 u50 50),Z1058,Z1058⟩,⟨(R u82 Z1329 82),Z2997,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z300,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3661,Z300⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3946,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1129,Z2732,Z1129,Z1129⟩,⟨Z1401,(R (R Z3119 u123 123) u128 128),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1877 u33 33) u45 45),Z3761,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),(R u111 (R u109 Z2313 109) 111),Z4060,(R u82 Z907 82)⟩,⟨Z1210,Z2793,Z1210,Z1210⟩,⟨Z1436,Z3317,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1535 94),Z3465,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z588,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3868,Z588⟩,⟨(R u82 Z998 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4163,(R u82 Z998 82)⟩,⟨Z1277,Z2958,Z1277,Z1277⟩⟩,⟨⟨(R u1 Z205 1),(R u94 Z1646 94),Z3581,(R u1 Z205 1)⟩,⟨Z652,(R u34 Z2134 34),(R (R Z3917 u8 8) u72 72),Z652⟩,⟨Z1069,Z2681,Z1069,Z1069⟩,⟨(R (R Z1366 u31 31) u59 59),Z3010,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R u34 Z1801 34),Z3686,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u15 Z778 15),(R u48 (R u43 Z2228 43) 48),Z3960,(R u15 Z778 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2748 u119 119) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1420,(R u63 (R u61 Z3125 61) 63),Z1420,Z1420⟩⟩,⟨⟨Z486,(R (R Z1901 u97 97) u103 103),Z3787,Z486⟩,⟨Z935,Z2329,Z4064,Z935⟩,⟨Z1217,Z2875,Z1217,Z1217⟩,⟨Z1440,Z3325,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 Z1540 94),Z3496,(R u1 Z99 1)⟩,⟨Z598,(R u48 (R u39 Z2019 39) 48),Z3881,Z598⟩,⟨(R u82 Z1008 82),Z2624,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1288,(R (R Z2964 u123 123) u125 125),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1735 98),Z3617,(R u65 Z221 65)⟩,⟨(R u109 Z664 109),(R u98 Z2151 98),Z3925,(R u109 Z664 109)⟩,⟨(R u18 Z1089 18),Z2691,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1381,Z3071,Z1381,Z1381⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1827 98),Z3719,(R u1 Z414 1)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 Z2240 48),Z4044,(R u48 (R u15 Z784 15) 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2753,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1425,(R u63 (R u61 Z3137 61) 63),Z1425,Z1425⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1932 98),Z3823,(R u15 Z513 15)⟩,⟨Z951,(R u48 Z2344 48),Z4077,Z951⟩,⟨(R Z1231 u72 72),(R (R Z2906 u119 119) u128 128),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u61 Z1466 61),Z3335,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z1546 94),Z3543,(R u65 Z117 65)⟩,⟨Z616,(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R Z3901 u8 8) u72 72),Z616⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),Z1023,Z1023⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z2990 u50 50),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z3632,(R u65 Z237 65)⟩,⟨(R u94 Z703 94),(R u98 Z2160 98),Z3938,(R u94 Z703 94)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2696 u114 114),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1839 98),Z3747,(R u65 Z440 65)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R Z2270 u107 107) u112 112),Z4048,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1182,Z2782,Z1182,Z1182⟩,⟨Z1429,(R (R Z3203 u30 30) u64 64),Z1429,Z1429⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1943 98),Z3849,(R u43 (R u15 Z525 15) 43)⟩,⟨Z962,(R u109 Z2363 109),Z4155,Z962⟩,⟨Z1235,Z2912,Z1235,Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),Z3437,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1532 94),Z3462,(R u65 Z24 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3863,(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 Z981 18),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4160,(R u18 Z981 18)⟩,⟨Z1268,Z2946,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3575,(R u65 Z129 65)⟩,⟨(R u15 Z632 15),(R u109 Z2109 109),(R (R Z3914 u8 8) u72 72),(R u15 Z632 15)⟩,⟨Z1063,Z2678,Z1063,Z1063⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2998,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3670,(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3955,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1135,Z2733,Z1135,Z1135⟩,⟨Z1404,(R (R Z3120 u123 123) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z452 65),(R u109 Z1886 109),Z3762,(R u65 Z452 65)⟩,⟨(R u82 Z910 82),(R u111 (R u109 Z2315 109) 111),Z4061,(R u82 Z910 82)⟩,⟨Z1212,Z2794,Z1212,Z1212⟩,⟨Z1437,Z3318,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u94 Z1536 94),Z3467,(R u1 Z89 1)⟩,⟨Z590,Z2011,Z3873,Z590⟩,⟨(R u82 Z999 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4164,(R u82 Z999 82)⟩,⟨(R Z1282 u81 81),(R (R Z2959 u123 123) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1657 u95 95) u128 128),Z3613,(R u1 Z207 1)⟩,⟨(R u109 Z653 109),(R u34 Z2135 34),Z3918,(R u109 Z653 109)⟩,⟨(R Z1070 u81 81),Z2682,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3015 u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R u34 Z1812 34),Z3688,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u15 Z780 15),(R u48 (R u43 Z2229 43) 48),Z4031,(R u15 Z780 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1421,(R u63 (R u61 Z3126 61) 63),Z1421,Z1421⟩⟩,⟨⟨Z497,(R u34 Z1910 34),Z3794,Z497⟩,⟨Z948,(R u48 Z2341 48),Z4073,Z948⟩,⟨Z1223,(R (R Z2880 u55 55) u64 64),Z1223,Z1223⟩,⟨Z1441,Z3327,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z1541 94),Z3536,(R u1 Z100 1)⟩,⟨Z612,(R u48 Z2025 48),(R (R Z3895 u8 8) u72 72),Z612⟩,⟨(R u82 Z1009 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2965,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1736 98),Z3618,(R u65 Z231 65)⟩,⟨Z671,(R u98 Z2154 98),Z3935,Z671⟩,⟨(R u82 Z1103 82),Z2692,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3092 u59 59) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1828 98),Z3722,(R u1 Z421 1)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u48 Z2242 48),Z4045,(R u48 (R u15 Z787 15) 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2755,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1426,(R u63 (R u61 Z3139 61) 63),Z1426,Z1426⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1936 98),Z3829,(R u15 Z518 15)⟩,⟨Z952,(R u48 Z2345 48),Z4078,Z952⟩,⟨(R Z1232 u72 72),(R (R Z2907 u119 119) u128 128),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u61 Z1467 61),Z3337,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 Z1547 94),Z3559,(R u65 Z125 65)⟩,⟨Z618,Z2064,(R (R Z3902 u8 8) u72 72),Z618⟩,⟨Z1051,(R (R Z2646 u119 119) u123 123),Z1051,Z1051⟩,⟨(R u82 Z1322 82),Z2992,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 (R u39 Z1751 39) 43),Z3635,(R u65 Z239 65)⟩,⟨(R u94 Z713 94),(R u98 Z2161 98),Z3939,(R u94 Z713 94)⟩,⟨(R u82 Z1115 82),(R Z2697 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1394,Z3111,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1840 98),Z3756,(R u65 Z443 65)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R (R Z2271 u107 107) u112 112),Z4049,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨Z1184,Z2783,Z1184,Z1184⟩,⟨Z1430,(R u94 Z3221 94),Z1430,Z1430⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1948 98),Z3854,(R u43 (R u15 Z530 15) 43)⟩,⟨Z963,(R u109 Z2365 109),Z4156,Z963⟩,⟨(R Z1260 u17 17),(R u61 Z2918 61),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u94 Z1527 94),Z3439,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1533 94),Z3463,(R u65 Z25 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3864,(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 Z985 18),Z2488,Z4161,(R u18 Z985 18)⟩,⟨Z1273,Z2947,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1630 u30 30) u31 31) u64 64),Z3578,(R u65 Z130 65)⟩,⟨(R Z643 u45 45),(R u34 Z2122 34),(R (R Z3915 u8 8) u72 72),(R Z643 u45 45)⟩,⟨Z1064,Z2679,Z1064,Z1064⟩,⟨Z1341,Z3003,Z1341,Z1341⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1799,Z3680,(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2223,Z3957,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2745,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1407,(R Z3121 u123 123),Z1407,Z1407⟩⟩,⟨⟨Z471,Z1888,Z3763,Z471⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u111 (R u109 Z2317 109) 111),Z4062,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,(R Z2804 u114 114),Z1213,Z1213⟩,⟨Z1438,Z3321,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z1538 94),Z3489,(R u1 Z91 1)⟩,⟨Z595,(R u48 (R u39 Z2013 39) 48),Z3874,Z595⟩,⟨(R u82 Z1000 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4166,(R u82 Z1000 82)⟩,⟨(R Z1285 u81 81),(R (R Z2960 u123 123) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1723 34),Z3614,(R u1 Z211 1)⟩,⟨(R u109 Z654 109),(R u34 Z2137 34),Z3923,(R u109 Z654 109)⟩,⟨(R Z1072 u81 81),Z2683,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1370,(R Z3016 u114 114),Z1370,Z1370⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u34 Z1815 34),Z3706,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 (R u43 Z2230 43) 48),Z4034,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1161,(R Z2751 u125 125),Z1161,Z1161⟩,⟨Z1423,(R u63 (R u61 Z3128 61) 63),Z1423,Z1423⟩⟩,⟨⟨(R Z510 u66 66),(R u34 Z1916 34),Z3799,(R Z510 u66 66)⟩,⟨Z949,(R u48 Z2342 48),Z4074,Z949⟩,⟨Z1226,(R (R Z2883 u55 55) u64 64),Z1226,Z1226⟩,⟨Z1446,Z3328,Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u94 Z1542 94),Z3540,(R u1 Z101 1)⟩,⟨Z614,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z3896 u8 8) u72 72),Z614⟩,⟨(R u82 Z1011 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1308 18),Z2966,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),Z3619,(R u65 Z232 65)⟩,⟨Z678,(R u98 Z2157 98),Z3936,Z678⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2693,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3093 u59 59) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1836 98),Z3724,(R u1 Z423 1)⟩,⟨(R u48 Z796 48),Z2265,Z4046,(R u48 Z796 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2776 u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1427,Z3177,Z1427,Z1427⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1937 98),Z3830,(R u43 (R u15 Z519 15) 43)⟩,⟨Z960,(R Z2354 u45 45),Z4153,Z960⟩,⟨(R Z1233 u72 72),(R (R Z2909 u119 119) u128 128),(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨(R u94 Z1478 94),Z3339,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z1551 94),Z3560,(R u65 Z126 65)⟩,⟨(R u15 Z619 15),(R u43 Z2068 43),(R (R Z3903 u8 8) u72 72),(R u15 Z619 15)⟩,⟨Z1053,Z2647,Z1053,Z1053⟩,⟨(R u82 Z1323 82),Z2994,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z244,(R u43 (R u39 Z1763 39) 43),Z3639,Z244⟩,⟨Z719,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3944,Z719⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2699 u114 114),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1395,Z3117,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z446 65),Z1850,Z3758,(R u65 Z446 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u111 (R u109 Z2303 109) 111),Z4050,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1187,Z2787,Z1187,Z1187⟩,⟨Z1432,(R u94 Z3222 94),Z1432,Z1432⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1950 98),Z3858,(R u43 (R u15 Z531 15) 43)⟩,⟨(R Z966 u81 81),Z2375,Z4157,(R Z966 u81 81)⟩,⟨Z1262,(R u61 Z2919 61),Z1262,Z1262⟩,⟨(R u94 Z1528 94),Z3445,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u94 Z1534 94),Z3464,(R u65 Z28 65)⟩,⟨Z565,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3866,Z565⟩,⟨(R u82 Z997 82),Z2525,Z4162,(R u82 Z997 82)⟩,⟨Z1274,Z2948,Z1274,Z1274⟩⟩,⟨⟨Z194,(R (R Z1631 u31 31) u64 64),Z3579,Z194⟩,⟨(R u109 Z651 109),(R u34 Z2128 34),(R (R Z3916 u8 8) u72 72),(R u109 Z651 109)⟩,⟨Z1065,Z2680,Z1065,Z1065⟩,⟨(R (R Z1364 u31 31) u59 59),Z3004,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u34 Z1800 34),Z3684,(R u39 (R u15 Z320 15) 39)⟩,⟨Z777,(R u48 (R u43 Z2224 43) 48),Z3958,Z777⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1413,(R (R Z3122 u123 123) u128 128),Z1413,Z1413⟩⟩,⟨⟨Z472,(R u109 Z1898 109),Z3764,Z472⟩,⟨Z917,(R (R u109 Z2327 109) u125 125),Z4063,Z917⟩,⟨Z1215,(R Z2805 u114 114),Z1215,Z1215⟩,⟨Z1439,Z3323,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u94 Z1539 94),Z3495,(R u1 Z92 1)⟩,⟨Z596,(R u48 (R u39 Z2016 39) 48),Z3875,Z596⟩,⟨(R u82 Z1007 82),(R (R Z2620 u55 55) u59 59),Z4167,(R u82 Z1007 82)⟩,⟨(R Z1286 u81 81),(R (R Z2961 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3616,(R u1 Z213 1)⟩,⟨(R u109 Z663 109),(R u98 Z2145 98),Z3924,(R u109 Z663 109)⟩,⟨(R Z1074 u81 81),Z2690,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1375,(R Z3017 u114 114),Z1375,Z1375⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1826 98),Z3716,(R u1 Z411 1)⟩,⟨(R u15 Z783 15),(R u43 Z2233 43),Z4035,(R u15 Z783 15)⟩,⟨(R Z1176 u95 95),(R (R Z2752 u119 119) u125 125),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1424,(R u63 (R u61 Z3135 61) 63),Z1424,Z1424⟩⟩,⟨⟨Z512,(R u34 Z1917 34),Z3816,Z512⟩,⟨Z950,(R u48 Z2343 48),Z4075,Z950⟩,⟨(R Z1229 u72 72),(R (R Z2884 u55 55) u64 64),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨Z1447,Z3333,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u94 Z1545 94),Z3542,(R u65 Z116 65)⟩,⟨Z615,(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R Z3900 u8 8) u72 72),Z615⟩,⟨Z1021,(R Z2643 u119 119),Z1021,Z1021⟩,⟨(R u82 Z1316 82),Z2978,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3620,(R u65 Z233 65)⟩,⟨(R u94 Z700 94),(R u98 Z2158 98),Z3937,(R u94 Z700 94)⟩,⟨(R u82 Z1109 82),(R Z2694 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3094 u59 59) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1837 98),Z3745,(R u1 Z424 1)⟩,⟨Z815,Z2269,Z4047,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),Z2781,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1428,(R u61 Z3183 61),Z1428,Z1428⟩⟩,⟨⟨(R u43 Z522 43),(R u98 Z1942 98),Z3848,(R u43 Z522 43)⟩,⟨Z961,(R u109 Z2361 109),Z4154,Z961⟩,⟨(R Z1234 u72 72),(R (R Z2910 u119 119) u128 128),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u94 Z1481 94),Z3434,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u94 Z1552 94),Z3561,(R u65 Z127 65)⟩,⟨(R u15 Z620 15),(R (R Z2089 u33 33) u45 45),(R (R Z3912 u8 8) u72 72),(R u15 Z620 15)⟩,⟨Z1057,Z2664,Z1057,Z1057⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2995,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z282,Z1782,Z3641,Z282⟩,⟨(R u15 Z735 15),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3945,(R u15 Z735 15)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2700,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1400,(R (R Z3118 u123 123) u128 128),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z447 65),Z1852,Z3760,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),(R u111 (R u109 Z2304 109) 111),Z4059,(R u82 Z906 82)⟩,⟨Z1191,Z2788,Z1191,Z1191⟩,⟨Z1433,(R (R Z3224 u125 125) u128 128),Z1433,Z1433⟩⟩,⟨⟨Z541,Z1955,Z3860,Z541⟩,⟨(R Z967 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4158,(R Z967 u81 81)⟩,⟨Z1264,Z2922,Z1264,Z1264⟩,⟨(R u94 Z1529 94),Z3449,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
