import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129205167038635) (lf 14564368533) (lf 139104060407996)) (node (lf 783713206178758790) (lf 133603213598867) (lf 139103053652125) (lf 9664413712)) (node (lf 101715094462601) (lf 102816351084699) (lf 61030211084387) (lf 1335374)) (node (lf 2214830105) (lf 14027399367) (lf 16443662547) (lf 16643981379))) (node (node (lf 13355901063) (lf 15906250925) (lf 66526963769429) (lf 8658067553)) (node (lf 10134659219) (lf 12685058197) (lf 4722803383716721328160) (lf 10201186328)) (node (lf 32437673615371) (lf 8389107741) (lf 139104396091627) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 9298276040562678857908) (lf 126458199326806))) (node (node (lf 10403029131) (lf 96768768688294) (lf 123709622395033) (lf 3260709)) (node (lf 1237015) (lf 12282388631) (lf 1089999767986790562) (lf 10469621788)) (node (lf 103914386186389) (lf 4228341791) (lf 7584210991) (lf 12214452278)) (node (lf 100617059377319) (lf 1712209) (lf 576527279736946744) (lf 126458870415456))) (node (node (lf 43432789811215) (lf 132503030849705) (lf 1810525) (lf 3244397)) (node (lf 118207768879239) (lf 136901614280857) (lf 128108608643239) (lf 10603839518)) (node (lf 87421510402190) (lf 1679561) (lf 132507057856689) (lf 123157785346106)) (node (lf 15637749927) (lf 1008921229187940496) (lf 8255135803) (lf 133056342933606)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 9003002018649834406036) (lf 1056879)) (node (lf 114910844559503) (lf 8929061901273685835922) (lf 6510338135) (lf 128652524994576)) (node (lf 828746454143238280) (lf 103366643761306) (lf 4501501008774590709802) (lf 1335386)) (node (lf 6509830173) (lf 15638077641) (lf 1099011914909499570) (lf 15033172046))) (node (node (lf 110511187370119) (lf 8707709976289488486540) (lf 136903762043093) (lf 1056889)) (node (lf 12013723795) (lf 1499191) (lf 123709823844560) (lf 15369175064)) (node (lf 87421711769739) (lf 139100906021037) (lf 139104127639725) (lf 11677679662)) (node (lf 1417385) (lf 14832771277) (lf 2039991) (lf 136353804124246))) (node (node (lf 11476885643) (lf 96218677297294) (lf 9150562459341049888920) (lf 3350935)) (node (lf 30238650327059) (lf 3825655833) (lf 958565) (lf 15369207836)) (node (lf 846763051944411276) (lf 4228358201) (lf 7449927759) (lf 12214640694)) (node (lf 100617059360903) (lf 53331750412305) (lf 136905641238745) (lf 136354475212896))) (node (node (lf 43433863667727) (lf 797232803100295312) (lf 53332555816989) (lf 3187075)) (node (lf 100615985488007) (lf 1116994424628641944) (lf 1908841) (lf 15369224222)) (node (lf 10671538318) (lf 1876173) (lf 132506990543024) (lf 128655343566906)) (node (lf 12416524425) (lf 63228026216531) (lf 68727731888189) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 423386749323493398) (lf 1007711)) (node (lf 792713258540826760) (lf 7852204085) (lf 6376087631) (lf 138548129792016)) (node (lf 972878684850667656) (lf 4094124077) (lf 129758144512170) (lf 15704342563)) (node (lf 6509830161) (lf 15638012041) (lf 139104933028083) (lf 16107044942))) (node (node (lf 110512261243017) (lf 4058562945784431853582) (lf 123709622509721) (lf 3162371)) (node (lf 7748434236364146507923) (lf 279253416822489110) (lf 123709823844560) (lf 133051108442136)) (node (lf 102815008776339) (lf 851282596235411612) (lf 9298240007368016167116) (lf 126455514972206)) (node (lf 1876141) (lf 14832738445) (lf 1892567) (lf 1876058))) (node (node (lf 112709673787531) (lf 7583703087) (lf 67626206978075) (lf 3293509)) (node (lf 47832447049751) (lf 8120639541) (lf 2007269) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 576494841190809632) (lf 62129856946257) (lf 131953610063926)) (node (lf 8486322024707362447522) (lf 62128917192721) (lf 8389615723) (lf 15705350250))) (node (node (lf 96216999387271) (lf 63225878470707) (lf 68725987057741) (lf 86871082516496)) (node (lf 7896026202252887867526) (lf 67624059232283) (lf 132506789404873) (lf 133051511095326)) (node (lf 2214846493) (lf 56630151012359) (lf 67627817787443) (lf 138550948364346)) (node (lf 1400875) (lf 117661972979858) (lf 4722929499900524331068) (lf 136355548954736)))) (node (node (node (lf 10134610055) (lf 11611234445) (lf 1777753) (lf 778303)) (node (lf 936845489248239752) (lf 16443154611) (lf 6375989279) (lf 95667712540696)) (node (lf 32437673631771) (lf 4094074909) (lf 1941613) (lf 16644333688)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 139104933028021) (lf 14362034262))) (node (node (lf 1812062219) (lf 97318524510351) (lf 136904298930389) (lf 3326211)) (node (lf 117108525703317) (lf 101717107859607) (lf 106994141370980030466244642) (lf 10940022812)) (node (lf 837756402512576650) (lf 516151) (lf 9298240007367613317292) (lf 136351119769646)) (node (lf 30239724216359) (lf 4058707078566841499718) (lf 2039929) (lf 16241279066))) (node (node (lf 918828891648401546) (lf 7583703057) (lf 4501428942933745877066) (lf 3162467)) (node (lf 87421443301511) (lf 136901614297269) (lf 495453140528414758) (lf 95668115193886)) (node (lf 3468267126628559306766) (lf 614467) (lf 4722875450107926216752) (lf 12482797626)) (node (lf 7046832169) (lf 132506252353737) (lf 8255332443) (lf 16912449637))) (node (node (lf 711647915559436422) (lf 102816485367955) (lf 139103322218701) (lf 102264245534736)) (node (lf 48932092911641) (lf 4501284809600976371738) (lf 132506789159081) (lf 12215148598)) (node (lf 53328528793625) (lf 126458200129735) (lf 549502933931933746) (lf 15033172035)) (node (lf 102816082665643) (lf 16443416787) (lf 139104127525053) (lf 138555109113976))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 16443482325) (lf 1139544861982818492)) (node (lf 1187857) (lf 6863008549520194945170) (lf 1008927826794610844) (lf 123154966773776)) (node (lf 119309428007063) (lf 846779546229620890) (lf 61030076801067) (lf 14362001443)) (node (lf 53328528777241) (lf 14564270279) (lf 16443662515) (lf 16912449603))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 66526963769417) (lf 1056893)) (node (lf 10403094675) (lf 16443220149) (lf 4722803383716452892704) (lf 117657945423896)) (node (lf 50029859659787) (lf 103916399665309) (lf 132507057873101) (lf 11677491246)) (node (lf 1384611) (lf 14027432139) (lf 2040051) (lf 128657222615126))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 136904298930329) (lf 3162407)) (node (lf 30238650343447) (lf 828762948696850582) (lf 827491) (lf 117658213859356)) (node (lf 121506572230805) (lf 4228309039) (lf 7449960551) (lf 117659958689846)) (node (lf 96218610196615) (lf 53331750412365) (lf 16712114409) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 132503030849681) (lf 53332555817045) (lf 3285391)) (node (lf 118209782161559) (lf 136901614182553) (lf 15638257831) (lf 117658348077086)) (node (lf 87421510402190) (lf 1745097) (lf 132507057660081) (lf 12483076154)) (node (lf 12416589993) (lf 1080978823225868432) (lf 2072701) (lf 136354877866086)))) (node (node (node (lf 1335435) (lf 6862972516324592599178) (lf 1761367) (lf 1056863)) (node (lf 97316510998665) (lf 3825639475) (lf 6510338127) (lf 131951059927056)) (node (lf 972861642219094152) (lf 102816283967642) (lf 130307900334283) (lf 15033720928)) (node (lf 2214797329) (lf 14027399305) (lf 2007157) (lf 1876046))) (node (node (lf 92919001391241) (lf 1433647) (lf 119311441764505) (lf 8657969249)) (node (lf 14161207443) (lf 279253966913945638) (lf 15101296856) (lf 126454038577176)) (node (lf 102815008792731) (lf 139100906021021) (lf 139104396091597) (lf 123156980039726)) (node (lf 1482921) (lf 15906513101) (lf 1990887) (lf 138552827412566))) (node (node (lf 13624369291) (lf 1450033) (lf 67626206978131) (lf 3178821)) (node (lf 47830836371475) (lf 8120639543) (lf 1876195) (lf 126454307012636)) (node (lf 990878240020267148) (lf 279256166004293664) (lf 7449927727) (lf 15369420854)) (node (lf 127005875364007) (lf 62127843434513) (lf 136905641107641) (lf 138553498501216))) (node (node (lf 87420906365067) (lf 1080961229026328744) (lf 68725718605853) (lf 3219847)) (node (lf 118208171532423) (lf 1116994424494424216) (lf 66528037642343) (lf 126454441230366)) (node (lf 87421510402190) (lf 1876181) (lf 132506722107568) (lf 131953878499386)) (node (lf 15637881001) (lf 63228026183699) (lf 4722929499901061333084) (lf 136355146301546)))) (node (node (node (lf 2617434119) (lf 7315365933) (lf 423386199232135190) (lf 1007679)) (node (lf 936828446616682632) (lf 12416622771) (lf 6376087583) (lf 85772107743256)) (node (lf 972878684850651272) (lf 4094124061) (lf 1062978719843958954) (lf 15704809578)) (node (lf 319523) (lf 8560262142083443769480) (lf 139104664576213) (lf 16241279054))) (node (node (lf 900812294115631238) (lf 4058562945784431820814) (lf 136903762043081) (lf 3187075)) (node (lf 86321931657363) (lf 101717107957927) (lf 1859683) (lf 136349643374616)) (node (lf 102815008776331) (lf 1135011022429913260) (lf 9298240007368016167084) (lf 128654538260526)) (node (lf 1876149) (lf 15906480269) (lf 1892535) (lf 15435874394))) (node (node (lf 112710479093899) (lf 7583703085) (lf 67626072694859) (lf 3342667)) (node (lf 87421443301523) (lf 8120639529) (lf 1892455) (lf 136349911810076)) (node (lf 990895282651824268) (lf 576494840922374176) (lf 62129856913457) (lf 133053121708086)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 8389615707) (lf 16108003440))) (node (node (lf 96217938927759) (lf 63225878437907) (lf 68725987057693) (lf 10939924496)) (node (lf 7896026205551422750854) (lf 4501284810151336230954) (lf 132506789404841) (lf 136350046027806)) (node (lf 53328528793629) (lf 127008023060679) (lf 64329148555347) (lf 639043)) (node (lf 58827831877675) (lf 133055135768722) (lf 139104664527069) (lf 138554572243056)))) (node (node (node (lf 11208351879) (lf 15906218155) (lf 66526963769431) (lf 576527829895462974)) (node (lf 3422740499) (lf 12685090997) (lf 1843297) (lf 100065759117336)) (node (lf 50029859676187) (lf 8389107765) (lf 68727060930667) (lf 16912449571)) (node (lf 1400995) (lf 129206375243915) (lf 139104664330421) (lf 123159664394326))) (node (node (lf 2885804043) (lf 97318524477583) (lf 123709622493337) (lf 3178789)) (node (lf 117110136348821) (lf 12416639143) (lf 133606435250403) (lf 95667980976156)) (node (lf 1286173) (lf 516143) (lf 7584211051) (lf 138550143057966)) (node (lf 56628540153895) (lf 4058707078566841499662) (lf 576527280542384216) (lf 16643981402))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 4501428942933745877018) (lf 3260771)) (node (lf 100615985504407) (lf 101717107875993) (lf 495453140528185382) (lf 100066161770526)) (node (lf 3468267126628559273998) (lf 680003) (lf 4722875450107926020144) (lf 12482887738)) (node (lf 7046897705) (lf 123709085524113) (lf 8255332411) (lf 16913309820))) (node (node (lf 783705509597364358) (lf 133603213615283) (lf 123709890863261) (lf 9664225296)) (node (lf 84122774184073) (lf 103916399648939) (lf 9150634525732254580904) (lf 12482723875)) (node (lf 2214846481) (lf 117661167575174) (lf 549502933931802674) (lf 15435874371)) (node (lf 96218878664843) (lf 14295916693) (lf 139104597410012) (lf 96218878664843))))) (node (node (node (node (lf 1204359) (lf 129205167055019) (lf 14832803989) (lf 1139544861982818492)) (node (lf 114908697059469) (lf 8929043885775664726162) (lf 1135028616360984732) (lf 15369109520)) (node (lf 119309428007061) (lf 103366643826858) (lf 4501501009324950700106) (lf 14362632278)) (node (lf 2214830097) (lf 13490512009) (lf 134706483716275) (lf 14362001486))) (node (node (lf 84122371432583) (lf 15906349229) (lf 66526963769369) (lf 8658034801)) (node (lf 12013707411) (lf 16443154581) (lf 4722803382616941264928) (lf 10201284632)) (node (lf 50031738740763) (lf 139100906021045) (lf 132507057873069) (lf 11677581358)) (node (lf 1417379) (lf 14832738507) (lf 2040039) (lf 131955757547606))) (node (node (lf 11476787339) (lf 96768768688270) (lf 136903761928345) (lf 3277107)) (node (lf 47830836387863) (lf 1515577) (lf 860261) (lf 10469720092)) (node (lf 103914386186381) (lf 4228309023) (lf 7449960527) (lf 12214550582)) (node (lf 127005338443943) (lf 53331750412361) (lf 16712114393) (lf 131956428636256))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 53332555817037) (lf 3309941)) (node (lf 100615985488019) (lf 1116994424628740264) (lf 15504007335) (lf 10603937822)) (node (lf 10671571094) (lf 1876169) (lf 132506990739664) (lf 15369453626)) (node (lf 11879653513) (lf 1728595) (lf 68727732084797) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 8633859947400709554314) (lf 423386749323591750) (lf 1056831)) (node (lf 114910844559501) (lf 4094074931) (lf 6510338079) (lf 133050571571216)) (node (lf 972878684850667668) (lf 1548349) (lf 130307900334251) (lf 1876131)) (node (lf 53328528744465) (lf 15638143177) (lf 68727597867123) (lf 15435874382))) (node (node (lf 110511187435657) (lf 61026184060943) (lf 123709622509769) (lf 1056881)) (node (lf 12013756563) (lf 279253966913945622) (lf 15101296848) (lf 128653061865496)) (node (lf 102814874558611) (lf 139100905971869) (lf 139104396091565) (lf 11677769774)) (node (lf 1876137) (lf 14027432077) (lf 1990871) (lf 15033172058))) (node (node (lf 13624500363) (lf 3288719401) (lf 51133398278171) (lf 3195205)) (node (lf 30238650327047) (lf 66524279136297) (lf 1908965) (lf 128653330300956)) (node (lf 990895282651873428) (lf 576494841190875184) (lf 7449731119) (lf 126456051843126)) (node (lf 127005338427527) (lf 62128917192781) (lf 1121530463204868280) (lf 15436914790))) (node (node (lf 96216999387275) (lf 1080961228892078224) (lf 68725987057749) (lf 83572547584016)) (node (lf 118209782210711) (lf 1531963) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 18144022470681) (lf 125358554317000) (lf 1085497268139327664) (lf 133053390143546)) (node (lf 15637749897) (lf 102158438020455122562727954) (lf 4722929499901061333052) (lf 138554169589866)))) (node (node (node (lf 9597689991) (lf 11879686315) (lf 14564384919) (lf 909407)) (node (lf 936845489248256140) (lf 12685058227) (lf 6376054863) (lf 86871619387416)) (node (lf 1269787) (lf 8389107771) (lf 129758144315562) (lf 16107462768)) (node (lf 417827) (lf 1663051) (lf 139104664576181) (lf 16643981390))) (node (node (lf 900812294652502150) (lf 4058562945234340462606) (lf 119311441666201) (lf 3285391)) (node (lf 117108257235091) (lf 101717107957911) (lf 63229100089443) (lf 138548666662936)) (node (lf 711654513434574986) (lf 1135011022027194524) (lf 8855504637150434525356) (lf 131953073193006)) (node (lf 1026919682631073954) (lf 61028331806795) (lf 1761463) (lf 15704342618))) (node (node (lf 95118293082253) (lf 3288670225) (lf 67626072694811) (lf 3342675)) (node (lf 100615582834835) (lf 8120639513) (lf 61029808365607) (lf 138548935098396)) (node (lf 1302559) (lf 576493741410746400) (lf 62129856716849) (lf 136351656640566)) (node (lf 1384489) (lf 123709085556881) (lf 8389615675) (lf 16242221170))) (node (node (lf 96217938911371) (lf 92487031319405306755432466) (lf 139103322218709) (lf 95667175669776)) (node (lf 1253401) (lf 4501284810151336230938) (lf 136905372803273) (lf 138549069316126)) (node (lf 18144022437905) (lf 118210990497927) (lf 67627683438643) (lf 14362001475)) (node (lf 58827831894059) (lf 14564368595) (lf 139104664527037) (lf 136355683172466)))) (node (node (node (lf 13355835527) (lf 12685025453) (lf 53332287348761) (lf 8658067577)) (node (lf 5570224147) (lf 12416622741) (lf 4722803383716721393744) (lf 102264782405656)) (node (lf 50031738724379) (lf 4094009373) (lf 110016382146554406048989228) (lf 16912769148)) (node (lf 1466531) (lf 13691871370) (lf 9298276040563618513076) (lf 14362124374))) (node (node (lf 5033287691) (lf 96218744414351) (lf 136903762026649) (lf 3195173)) (node (lf 954862087250813074) (lf 100617327796375) (lf 1053968771944571042) (lf 100066027552796)) (node (lf 33537319477275) (lf 516127) (lf 7584211047) (lf 102266795671606)) (node (lf 56628540203047) (lf 4058707078566841466894) (lf 576527280542384184) (lf 16912449626))) (node (node (lf 1171471) (lf 132503030849709) (lf 4501428942933745811482) (lf 3211625)) (node (lf 118208171548823) (lf 136901614297257) (lf 495452590436827174) (lf 102265185058846)) (node (lf 3468267126078467915790) (lf 811075) (lf 4722875450107657584688) (lf 117660227125306)) (node (lf 11879653543) (lf 132505178546321) (lf 8255266907) (lf 128658296356966))) (node (node (lf 783713206245908618) (lf 102816619585683) (lf 139103322218653) (lf 9664315408)) (node (lf 101715094462613) (lf 103916399648923) (lf 9150666052578913616040) (lf 12483584058)) (node (lf 53328528793617) (lf 126457260597382) (lf 549502383035138098) (lf 15704342595)) (node (lf 129204361732267) (lf 14832836821) (lf 139104597409980) (lf 129204361732267))))) (node (node (node (node (lf 1335431) (lf 129204361715851) (lf 16443416725) (lf 1056891)) (node (lf 114908697059465) (lf 8929061900174174208146) (lf 6510338139) (lf 126453501706256)) (node (lf 119309428007049) (lf 103366643826842) (lf 4501501009324950700074) (lf 737315)) (node (lf 53328528777233) (lf 14564335817) (lf 16309313715) (lf 737358))) (node (node (lf 92919001325703) (lf 15906218125) (lf 123709622509781) (lf 8658034785)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 123709890961617) (lf 123155503644696)) (node (lf 87421711769747) (lf 103916399599773) (lf 139104127639757) (lf 117659421818926)) (node (lf 1482915) (lf 15906480331) (lf 2040023) (lf 133055269191766))) (node (node (lf 13624270987) (lf 96768768655502) (lf 9150593986187843240136) (lf 3309875)) (node (lf 47832447000599) (lf 3825655849) (lf 893029) (lf 123155772080156)) (node (lf 121506572181645) (lf 4228243487) (lf 7449960495) (lf 123157516910646)) (node (lf 100616656707719) (lf 62128917192783) (lf 16712016089) (lf 133055940280416))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 68725987057755) (lf 3252619)) (node (lf 118208171532435) (lf 1116994424628740248) (lf 1044962122311188646) (lf 123155906297886)) (node (lf 10671571086) (lf 1745101) (lf 132506990739632) (lf 126456320278586)) (node (lf 15637815465) (lf 63228026200147) (lf 68727732019293) (lf 131957099724906)))) (node (node (node (lf 89070240874630) (lf 8633913990596238000266) (lf 423386749323591702) (lf 1007727)) (node (lf 114910844559497) (lf 7852171315) (lf 6376087639) (lf 136349106503696)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 129758144512202) (lf 15436374118)) (node (lf 6509830169) (lf 14564270217) (lf 112434676543674628493180980) (lf 15704342606))) (node (node (lf 110512261177481) (lf 4058562945784431853606) (lf 136904298930391) (lf 1056865)) (node (lf 14161240211) (lf 279253966913847318) (lf 15101264080) (lf 131951596797976)) (node (lf 102814874558603) (lf 139100905906333) (lf 139104127393965) (lf 15369355310)) (node (lf 1482925) (lf 15906611405) (lf 1990839) (lf 827482))) (node (node (lf 86321394720907) (lf 3288719377) (lf 67626206978123) (lf 3227973)) (node (lf 47830836371463) (lf 66524279136281) (lf 1941733) (lf 131951865233436)) (node (lf 990895282651873420) (lf 576494841190875168) (lf 1974385) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 8389615731) (lf 15704342629))) (node (node (lf 87420906365063) (lf 1466419) (lf 53332555767837) (lf 85771570872336)) (node (lf 118209782145159) (lf 33539064487979) (lf 136905372803303) (lf 131951999451166)) (node (lf 18144022470673) (lf 56630687948871) (lf 1990771) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 4722929499901061201980) (lf 133057014022256)))) (node (node (node (lf 11208302727) (lf 12684992683) (lf 972895731106496662) (lf 909375)) (node (lf 936845489248256136) (lf 12148170901) (lf 6376054815) (lf 10939990040)) (node (lf 17044376608787) (lf 68723570860061) (lf 129207784521898) (lf 16241680498)) (node (lf 811043) (lf 58829979639883) (lf 139104933028053) (lf 16912449614))) (node (node (lf 1138699) (lf 97318524510375) (lf 136903762043033) (lf 3293443)) (node (lf 99516339658901) (lf 12416639155) (lf 106993846205060452603936802) (lf 86871887822876)) (node (lf 837755303000948874) (lf 516155) (lf 9298226494919463764140) (lf 133052584837166)) (node (lf 1368103) (lf 61028197556239) (lf 1117025763931635894) (lf 16107044954))) (node (node (lf 112710479126669) (lf 7583703081) (lf 67626072629275) (lf 3318163)) (node (lf 118207768879251) (lf 101717107974297) (lf 495453140528414790) (lf 10940039198)) (node (lf 3468267126628559306774) (lf 581699) (lf 4722875450107926216784) (lf 138550679928886)) (node (lf 3288670247) (lf 132505178579089) (lf 8255332459) (lf 16644874360))) (node (node (lf 96217938911367) (lf 102816619602099) (lf 123709890928797) (lf 100065222246416)) (node (lf 48930482233367) (lf 4501284810151336165402) (lf 136905372803241) (lf 11678277678)) (node (lf 2214846489) (lf 127007083520135) (lf 549502933931933778) (lf 737347)) (node (lf 58827831861259) (lf 14832804051) (lf 139104664395965) (lf 138554706460786)))) (node (node (node (lf 11208417415) (lf 11879686285) (lf 66526426882073) (lf 8658067569)) (node (lf 3422773267) (lf 16443187381) (lf 4722803383716721393696) (lf 10201096216)) (node (lf 50029859659795) (lf 8389107757) (lf 110016824881924623227781164) (lf 100067235512366)) (node (lf 1859747) (lf 1679437) (lf 9150688575524852891828) (lf 15369683030))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 136904298930377) (lf 3227941)) (node (lf 954862087519248530) (lf 12282388647) (lf 1089997568963535010) (lf 102265050841116)) (node (lf 86322065875085) (lf 4228341815) (lf 7584211023) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 4058707078016750108686) (lf 576527280542253112) (lf 15369764960))) (node (node (lf 25840603766799) (lf 97318524493969) (lf 4501428942383386017818) (lf 3178861)) (node (lf 100615582834823) (lf 136901614297241) (lf 15638257891) (lf 10603749406)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 132507057856721) (lf 12482986042)) (node (lf 12416524455) (lf 132506252353681) (lf 8255266875) (lf 131956831289446))) (node (node (lf 783713206245908614) (lf 133603213631667) (lf 139103053717661) (lf 117657408552976)) (node (lf 119307280507029) (lf 103916399583387) (lf 1925227) (lf 1335363)) (node (lf 6509830175) (lf 1646665) (lf 16443662563) (lf 16107044931)) (node (lf 102815948431499) (lf 16443449557) (lf 139104597278908) (lf 102815948431499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fee12c82510ce9 0x1ff629e853f0f19 0x1ffe0c9819709b1 0x1572400c38706d9) (w 0x150439847fb8ff6 0x152c39a48038fbe 0xd4a401c8030a7a 0x6f426e4805849e)) (q (w 0x1f0427587c8900f 0xcf409281569013 0x203621a836c9017 0x1c7a407c4eb0b75) (w 0x56a408c33b0672 0x14f430d4813867a 0xce416582aa902b 0x20661d18800902f))) (q (q (w 0x8ba40dc2050491 0xf042ae481d837a 0x20861288352903f 0x208e3db84690d9d) (w 0x59a412c3130d9d 0x1b72413c169014e 0x16ea414c6d9040a 0x177c3af482b89d2)) (q (w 0xce439e482d8bba 0x150c3ef482f866e 0x4940ac48318a76 0x1fee27587fa9067) (w 0x20d60bf817b0d05 0x20de19d83370e41 0x20e60ce8281001d 0xd3241dc0ed02d5)))) (q (q (q (w 0xa7c2d0483d862a 0x20fe27584da8b43 0x1874420c4eb0b81 0x91402385149087) (w 0x85c10d85fc908b 0x21262908564908f 0x12ba425c33d06a1 0xcac183484d8882)) (q (w 0x214606e8168909f 0x1c9c429c0dd02c9 0x1c1400748558db2 0x42a42cc07510af) (w 0x3a42dc43101ba 0x1c7c37c885d80ea 0x1c7442e873a90bf 0x218616d810890bb))) (q (q (w 0x12ba431c33706a1 0xcfc36e486587b2 0x1d7c2e9877090cf 0x21ae317876090d3) (w 0x1eb2436c6230f95 0x1c24007486f8c5e 0x1d7c096812f0e13 0x21ce38e800e90e3)) (q (w 0x3a385c70b001d 0x49c09486fd8dfa 0x11e423a836c90eb 0x2036215880c90ef) (w 0x21e624884950f31 0x21ee24784910f09 0x21f637084970f09 0x21f424c84950dc5))))) (q (q (q (q (w 0x1c36386800e90fb 0x21fe26784d10bf5 0xdb42cf83ab0bf5 0x220e05380f29103) (w 0x912442c6f9001d 0xb2c3d4488783f6 0x106c3aa48898e86 0x1f22445c7470e86)) (q (w 0x17ba446c7470596 0x18d4322488f8b9e 0x6d231ac64104ea 0xd7a320c79f0e0a) (w 0x13442fe464b8c96 0x1c740da4705899e 0x14fc370471d8fb6 0xce436d48918dde))) (q (q (w 0x225603a81669127 0x4c444bc0d302c9 0x1cf437c800f1133 0x4cc09887088df3) (w 0x227610282409137 0x4cc44fc07502d5 0x228e19c87409143 0x22960998131001d)) (q (w 0x1d1a453c2050a29 0x12ec28848a98672 0x22b61ec88769157 0x1bba457c61d0de9) (w 0x22c637486f5115a 0x1ea2459c6290de5 0x22b43a848b58c52 0x1bca456c74b0eae)))) (q (q (q (w 0x1f2245bc6e70c4e 0x1ed245cc62f0c52 0x20b641687690bc2 0x22ee377853b0dd9) (w 0x1b8245ec1cb0491 0x1bb245fc6eb0a92 0x1b52460c6e10a8a 0x186a461c3150626)) (q (w 0xc4c3b648c58b9e 0xc8439d48c78da2 0xc843f648c98d76 0xcec36c48cb8d9a) (w 0x1bdc00748cd867a 0x10140a180be919f 0x15243d048d18146 0x1c0400748d38f0a))) (q (q (w 0x1bc425a86ec8e03 0x235e14b80be91ab 0x2366363811b0f59 0x8ca46dc2030489) (w 0xe2427d48dd868e 0x1f9a46fc5690ace 0x15aa470c5430a7a 0x1cd2471c387071a)) (q (w 0x1cca472c7e70a8e 0x239647285410a76 0x239e393841b0e71 0x23a639585470f85) (w 0x1b1c3e5846b0f59 0x85c112851491d7 0x133c1d5853891db 0x23c62c685be91df)))))) (q (q (q (q (q (w 0xb9a479c321069d 0xbd2173c2e90356 0x18442bc42e984e2 0x13ac2ab48f5896a) (w 0xb9247cc51b11ef 0xd3a47dc1a9035e 0x78c13448fd8312 0x7460ef81d091ff)) (q (w 0x24063a281bd0f65 0x1844481c2710af1 0x241e0988164920b 0xe4a484c12702c9) (w 0x121c3c3490b83d6 0x39c007490d8916 0x133c29b490f81d6 0x16c42d687e08a6f))) (q (q (w 0x1e842d587a69223 0x182c47c49119222 0xa6c18348f98c2a 0x12443d649138526) (w 0x19a431849158f12 0x245e0d080010c76 0x246644d806f0d01 0x245248dc58d0de5)) (q (w 0x16943d4490d921a 0x24443d587a10b1a 0x24760db84dc922b 0x1ea248fc401017d) (w 0x1e82490c7e30b62 0x248649085a50b4e 0x1faa491c24f0465 0x246c37a49258596)))) (q (q (q (w 0x168c2d387a69237 0x24a62d687a8924f 0x1e9a495c9270fea 0x1d4a496c7430b5e) (w 0x24b649685b50b5a 0x223a497c24f0461 0x18c40004931862e 0x146c2f846318c66)) (q (w 0x24ce16782ae8c67 0xd3a49ac215041d 0x24d412349379112 0x92c1a849358492) (w 0x24ee186834e9273 0x92249ec24b06a5 0x24d449fc1990336 0xb2416586b2926b))) (q (q (w 0x250e165871e9283 0x16fa4a2c1bd055d 0x6f411a4947859e 0x67c26584be846b) (w 0x12402585169293 0x253628c85109297 0x1f1a4a7c5190be1 0x169c2d687c90b1a)) (q (w 0x15a41c483e092a3 0x11c28b49538ace 0xb2c1a94955808a 0x2566290851092af) (w 0x9124adc313069d 0x9c4155495d840a 0x13ac1e8855c92bf 0x258e29085fa92c3))))) (q (q (q (q (w 0x25963a385a90f91 0x259e2d485a70e85 0x156a4b4c2710af9 0x168c25f496b8a32) (w 0x16cc25f496d8b4a 0x185411a496f8b5e 0xffc2cf49718c32 0x8ce0de823292e7)) (q (w 0x25d616780c30559 0x17ea4bbc2710559 0x9124bcc6010546 0x9124bdc21b0442) (w 0x18044bec217043a 0x774122497b92f6 0x77400f81d292ff 0x9224c0c2450492))) (q (q (w 0x15f24c1c9350092 0xe3c0f7498587ca 0x26262788564930f 0xd42252c3d10949) (w 0x39c0b2498b861a 0x263e2018600931b 0x91a4c8c58d0f2d 0x13a42e049938496)) (q (w 0x1cd4127868a932b 0x156a4cbc22b04a2 0xff41b649998a36 0x26760d7826c9337) (w 0x15942b481e709f5 0x26861ff836c933f 0x268e213842d06d9 0xdb24d2c6191265)))) (q (q (q (w 0x16342bb49a7887e 0x26ae4d184ae9353 0x15ea4d6c5190bd5 0x13a426d49af84e2) (w 0x156627585589363 0x9224d2c1bd1349 0x1a5c00749b3840e 0x1e2c24887b08d2f)) (q (w 0x26de2c585be936b 0x26e63ca84910f75 0x1c020d1c1a3001d 0xdb24ddc7090922) (w 0x1ac0b349bd87b2 0x1d142488740937f 0x1a8424886a49383 0x12bc1d484aa9387))) (q (q (w 0xd841b38449138b 0x1e1c2478784938f 0x9fc185487990f2 0x272e1e5855a9393) (w 0x273625683870955 0x1c9a4e7c3ff0bf5 0x1b0a4e8c725092a 0xcd24e9c799023a)) (q (w 0x12f22fbc5f70546 0xbc1b644bd8996 0xe0c1bd402f835a 0x275e1e884a293ab) (w 0x218a4ecc3c10775 0x181c1a749db8626 0x168c39c49dd8c26 0x181c20e849e93bf))))))) (q (q (q (q (q (q (w 0x250c15649e18c22 0x18d631a81a093c7 0x1eda147c28f0ae2 0x17743db45718bc2) (w 0x279e308815693cb 0x27a624b80c502ad 0x27ae1a0831505e9 0x186a4f6c3d50959)) (q (w 0x12fa4f7c4870c42 0x116a25fc5ad0b62 0x188c47949f187d2 0x27ce314834e91e7) (w 0x11724fac62d0c35 0x10ec1b649f7824a 0x10e44d349f98882 0x26f61e989bc934f))) (q (q (w 0xc124fdc3970a11 0x5624fec2990546 0x10942e049ff80c2 0x5401a4a0189d6) (w 0x1172501c099012a 0x922502c5d308ce 0x153430d497f92fe 0x28260f48032940f)) (q (w 0xe6431c86490ca5 0xb542e043998002 0x282e2e987288ca7 0x1042506c3c70aad) (w 0x1ac0b04a0f818e 0x284e06084109423 0x1cea50ac06102b5 0x187450bc7350a42)))) (q (q (q (w 0x3442084a198c4a 0x2876234849e9437 0x287e1a280d102ad 0x135c2e984eb142d) (w 0x174c39d4a178c36 0x288e10489c89443 0x135a512c467093d 0xf242514a2789d2)) (q (w 0x28ae230849e9453 0x1042516c3c90ce9 0x119c2f54a2f86de 0x28ce239849e9463) (w 0x28d641c821b0415 0x1cc451bc5490c35 0x1cec19586ba9473 0x1cea51dc46708d2))) (q (q (w 0x28842c585931462 0x175430d4a218b26 0x28fe1a2871e947b 0x135a520c80f0e69) (w 0x1cd44018a4389d6 0x162c28c8a30948b 0x291e2c9873b0ba6 0x278a522ca450e61)) (q (w 0x12724f1c71f068a 0x11451a4a4988ce 0x283251ac5870a2e 0x186a525c54909d6) (w 0x174c30d4a4d9022 0x14645258734949f 0x2946248861a9497 0x1c84529c2091071))))) (q (q (q (q (w 0x162428b8a51067e 0x294252ac5af0e3e 0x22941854a518a92 0x294452bc33f0e42) (w 0x1b6452a85870a1a 0x148439d85d31436 0x28842d7871f1496 0x152428c86f711ce)) (q (w 0x1ce4393836f0922 0xffc20184aa9443 0xa0c004820a9497 0x21dc2ff829505f6) (w 0x162428b821b0a72 0x29662598a4494ab 0xd9c39786f714aa 0x82c4a5816694ab))) (q (q (w 0x162428b8a3514a6 0x12441b78a16946b 0x161c2868a570a92 0x286c36c8a350966) (w 0x12445258a550a4a 0x2884395873906de 0x1c942d687270b46 0x16bc38f87310e52)) (q (w 0x174c526450d8dee 0x106425584750e76 0x288439585af0a1a 0x152424885ad0b46) (w 0x143639887290e4a 0xee250bca410e61 0x1c942a48a2186de 0x1cac2548a358782)))) (q (q (q (w 0x1c9c1ca8731148e 0xffc2d689d10e52 0x12ac3954a418806 0x278a52bc8e714a7) (w 0x2a40b286d901a2 0x1c7c37b800f015a 0x59c36c49e384de 0x11c392836f1436)) (q (w 0x142c39889e31296 0x16b439385af0e3e 0x16b44e885a30e72 0x14342858a410b12) (w 0x20e4023816693c7 0xcfc36c8721114a 0xcfe38f86f7068a 0x229618b811d05e9))) (q (q (w 0x296e39885490e49 0x1cec52ec8770955 0x1cac19f8a5b149e 0x16244f1841911ce) (w 0x1cbc39489d11482 0x16b42d7850d0a16 0x106452b433f8b46 0x14360c7849e8a17)) (q (w 0x1ca24f1c12513d5 0x107c4a349eb948e 0xffc4f58a529483 0xf1c39249eb8806) (w 0x1cd440184eb0aae 0x291e39587310a32 0x1cc4392881114a1 0x148439d85d30b5e)))))) (q (q (q (q (q (w 0x1ca42d18739148e 0x29461e08556948f 0x1cc452a836f0e49 0x168c39c87270b5e) (w 0x27ae52385ad13d6 0x1cec2e985af1499 0x1c942a48521148f 0x2744394873113d6)) (q (w 0x250c2e049eb8b5a 0x250e398873509d6 0xc1b3839d13d5 0x1064255433f867e) (w 0xcfe2d5833e93d7 0xcfe19f8a1913bd 0x28324efc3c70ab5 0x12b43954a4d8c3e))) (q (q (w 0x1ce439284eb149a 0x146439888030b46 0x148c39a83ab075e 0xcfc1b685270e76) (w 0x283219fc5ab0e5e 0x53435d4a0d8c56 0x4f61868115027a 0x1c94526c36f0819)) (q (w 0x29562c5880e94a7 0x127a52bc8cd0c35 0xf1c24e4a5b91ce 0x193e327835e94bf) (w 0x1c944e8850b1499 0x142e3938731075e 0x200c28c8a0d0e49 0x1cc439c873509d6)))) (q (q (q (w 0x1cac52884a8941b 0xdb41fa83f7141a 0x1cd440184eb0a16 0xcfc1f285190e5e) (w 0x28642d685ab0e62 0x294a285c5a30e72 0x2836393873111ce 0x1c941b789eb0819)) (q (w 0xfdc4e88a0d0e56 0x1c9c285852306da 0x16ac2d685a30e62 0xcfe397833f07ca) (w 0x17ea1f2c18f0945 0x1cac43b850b8b22 0x1cbc30f862b0e76 0xf1c244849c941b))) (q (q (w 0x294608a845c9433 0xd3a328c65106bd 0x16ea529c2d50302 0x3a530c4eb0c4a) (w 0x243c0b4812700de 0x1b6435d86750252 0x5fc0c4819110aa 0x127237bc40b0dee)) (q (w 0x17844fb48558c4e 0x27de1b784d6921f 0xe7252cca590a1d 0x298e288850f009a) (w 0x127c502813d0bdd 0x1b6209ec4670ba6 0x11d42fd4a05947e 0x1cac532c593147f))))) (q (q (q (q (w 0x299e30e86270e76 0x118423385fb0e75 0x1ca4535c85514d3 0x291a536c99f0782) (w 0x1ca43928549147e 0x12ba523c33f0e62 0x250a537c4ad07fa 0x1cac47387390b5e)) (q (w 0x250e2d685a3148e 0x1cac47383c114d5 0x267c2d68739148e 0x250c397833f0b46) (w 0xe9452c49438e52 0x1cc4392836f13d6 0xe941d184ac93d7 0x291652284b30a1e))) (q (q (w 0x2912523c8770bf5 0x2916398872506de 0x291452cc9bd133d 0x1ce42d68727067e) (w 0x1cbc4a1836d0b46 0x29a450c87249287 0x29b439487350e4e 0x1cbc4a1872b11ce)) (q (w 0x168c39c85ad067e 0xdb44f5880e9287 0x1cc439787351496 0x162c2d187390e4e) (w 0xcfc2d689d11286 0x203c51a899e901f 0x168c39387310e5e 0x250c2bf850f072a)))) (q (q (q (w 0x203e19f85ad13a2 0x100c39d813d0e51 0xe8c1b68593080e 0x239c52a8735133e) (w 0x143c1ca880f0e56 0x1cbc4a1858b0afe 0x168c39c8731067e 0x1caa09ec5ad13a2)) (q (w 0x189c533873514b2 0x168c39c813d0c4a 0x159209ec33f0e5e 0x16ac09e433f89de) (w 0x203e30f861a827b 0x1ce24a1c2c906a5 0x235a4f5ca0d0c4a 0x67c25e48d7814a))) (q (q (w 0xa1e0ce8286897b 0x167a0e7c199039d 0x67c260459f89a2 0xa160ce82848983) (w 0x83a105c19b0415 0x66c106420f8336 0x74e0cc81d2841b 0x1672144c19d0511)) (q (w 0x674141459d89a2 0x168626885a08507 0x13f229ac4cf0a69 0x133c29c44fd899a) (w 0x14c626785308a73 0x13ea299c4cf0a65 0x6640e844fb899a 0x25ce268897283a3)))))))) (q (q (q (q (q (q (q (w 0x25ba4b6c19f12d9 0x67c25f496f833e 0x13b626284ec897f 0x9d22c7c4c90b1d) (w 0x131c28f4275832a 0x1476263851c8a3f 0x6fa1f6c35b07d9 0x65c25b41938326)) (q (w 0x12de0cb84b8837f 0x26ca25cc4931015 0xcdc41e480b80ea 0x24fe49f8980907b) (w 0x27ba4c0c62b13ad 0x132414749b38ba6 0xe661ac8398851f 0x25d23fdc53d0ff5))) (q (q (w 0xd141564975868a 0x27be244841093af 0x128a506c62f093d 0x12644ff4a198916) (w 0x28d62438a2493ff 0x155a522c48d02ad 0x121c22d4a4b8a7a 0x231631188c494ab)) (q (w 0x283a500c6271401 0x21fc4404a0f883a 0x215620d88549103 0x2252c62b0949) (w 0x18e400046378c6e 0x18e631d81a08003 0x68231dc63d0341 0x19341af41a18c7e)))) (q (q (q (w 0x18f6334865886bf 0x18ea31fc6690c85 0x19ac1af463b8cd6 0x68633381a086bf) (w 0x196a321c6670c9d 0x195c31b464d8cc6 0x193e32b86508c6f 0x3a000c6490001)) (q (w 0x69c00741998332 0x67e0cf800e834f 0x3a0cdc19b001d 0x694007419d833a) (w 0x192637f800e834b 0x3a328c6d7001d 0x1c5c00746578e1e 0x196e38a800e8cb3))) (q (q (w 0x3a331c6b9001d 0x1c4c00746678e32 0x3e339800e8cd3 0x6d2003c0070369) (w 0x340da400b8016 0x6d61ae81be801b 0x6d20dfc35d096d 0x130c0df41b58986)) (q (w 0x12de26584c0837f 0x287a260c6231079 0x654147466b892e 0x19ce249890e851f) (w 0x28d235cc6250ff5 0x125c50d46d78c42 0x1c3e24a88548dff 0x1c4e2a183971441))))) (q (q (q (q (w 0x1c9238ac5430c35 0x1c661e087178e26 0x1fee00580070339 0x116241ec5dd0c35) (w 0xebc2b44855872e 0x286e00c80f0921f 0xc1a50fc0490419 0x85c1064a21826a)) (q (w 0x218a52cc30b060e 0x49417a4a67862a 0x29ae1cb845e94d3 0x103a31bc6370c8d) (w 0x1cd2323c71f018e 0x27ae1d583d313d6 0x16b44e887170e4d 0xf0409e87330e52))) (q (q (w 0x1cc4397836d14de 0x294450981648e2f 0xd144e286d90832 0x17744e885af0e3e) (w 0x1ccc394839708c2 0x1c5c392836f027a 0x186c39885ad0e4e 0x16b44e887310a86)) (q (w 0x4f439987290bba 0x294638c84ac9427 0x2942536c11b0cd5 0x274439387311426) (w 0x4f439987290b5a 0x2946295899e9427 0x1874312873b0e6a 0x168c39c872f13d6)))) (q (q (q (w 0x275a38bca130e2e 0x151441e49eb81a2 0x2396472861a9427 0xd3a538c5450c35) (w 0x12443944a7385aa 0x4ac1834a758e4a 0x29e6538873294ef 0x29ee07480e5033d)) (q (w 0x2f238bc5ab0e2d 0x52c0a780a10542 0x11ec4f64a7d82ca 0x29fe022820c93db) (w 0x233a540c93d0ad1 0x2a0e005800d000e 0x117a542c2d50b7d 0x46c4f44a87822a))) (q (q (w 0x2a26068815a93d3 0x1c62545c8c90bdd 0x2a2a38cc7250922 0x1ca42ec847708c2) (w 0x1c5c39b87390b1a 0x1cbc1b684750e76 0x2a3625985769517 0x17c4472851914c5)) (q (w 0x176439d88c91022 0x11842d487370e52 0xdb423b84751292 0x169454587170e5e) (w 0x169c4e84a8f9516 0xd3a547ca8b151e 0xb1446481851022 0x1ccc531855f0b9a)))))) (q (q (q (q (q (w 0x1aec1ef87190cea 0x29bc2d287310e52 0x11d42d485a70e4e 0x2a3c2d2894908ee) (w 0x1cbc1b6840307fa 0x116a38cc7171516 0x176430d445b823a 0x11ac19085ee9517)) (q (w 0x233a547c58d0bb2 0x17fa548c0e901ca 0x86c29c4a938656 0x2a5e29f861a952b) (w 0x285a54cc7190955 0x6c0cc4a9b8b1a 0x1c7c2d98a16953b 0x1cc250bc58d128e))) (q (q (w 0x204428c85b311ee 0x1cd450b873b0bf6 0x191a47bc6170782 0x23dc54588030b66) (w 0x106439c871914de 0xfa421d869907fe 0xdb454c84270e4e 0x191e38b87370e5e)) (q (w 0x210247bc93b0bfd 0x1cc250bc73105aa 0x20442d98725149a 0x109c39383e90832) (w 0x1c5c39b872f06da 0x23de47b873a953f 0x152438f85b30e61 0x23dc2c6861b128e)))) (q (q (q (w 0xf7c39286750316 0x1a6454f82d514de 0x2a6420c843b07fe 0x1ce438c872f06da) (w 0x191c38b87370bb2 0x18ec32e84ec8c8f 0x19d62d887308c77 0x5a247bc3e91499)) (q (w 0x16345304a4d80de 0x2a8625a8504953f 0xd4a551c5d70c35 0x2a5c39a4aa5858a) (w 0x191e3238728954f 0x191c255842713a1 0x191e38c872f06da 0x1c662a283970771))) (q (q (w 0x1cca498c46b1261 0x10e454c49d19426 0x191e397836d0c8e 0x28e254cc5490e61) (w 0x4543354aa98b4a 0x2ab629285669557 0x180254bc5d9152d 0x25e44404aaf8546)) (q (w 0x2ac61e98aa69103 0x191a559c2a30b3d 0x176422c4ab5938a 0x59407f814a956f) (w 0x1b6441b812b01ff 0x2a342874ab9867a 0x21543994a8d8bb2 0x1c9c1f48a8d951a))))) (q (q (q (q (w 0x1c5c39b858d0bb2 0xe941d784610e72 0x2a7c39a4abb8c8e 0x2aec2d88731133e) (w 0x1cdc39783af0752 0x2aee39c86470e2e 0x2ae435d846b1519 0x176439389c707d2)) (q (w 0xeac1d187390b1a 0x2a6a546c4ad075a 0x12b41e98a8d0b62 0x191c38b87371576) (w 0x2202546c4190e72 0x1cec23c84ad0756 0x191c1b38717151a 0x220655a87290e4a))) (q (q (w 0x1cd4415c82b0ac9 0xebc1d48a8b0a7e 0x12b2546c58d0832 0x1c9454685d91562) (w 0x2a3638b87370c8e 0x20ae2c685231055 0x2392546ca8d0e71 0x239632385270a56)) (q (w 0x2a6e2fd8ab30c01 0x1c5c39b85d911c9 0x11e438b83671536 0x2204546873b0c8e) (w 0x143a440cab50e52 0x1cbc54148e5874a 0x2a360c48a0c9507 0x1802558c21d1505)))) (q (q (q (w 0x1cd2559c4611476 0x4f43994a5f94be 0x1cc42a4861b0bba 0x1ca439287370b56) (w 0x159413383e09573 0x127255dc4f30ace 0x2af630d8459076a 0xd9c1978abb1505)) (q (w 0x2a6c3008abb8b36 0x1cc4399852112c6 0x1cd454585490a8a 0x118423486bb152e) (w 0x2afe2b787250e56 0x2a820edc1db09d9 0xfa455e44ed872e 0x1cc42d887271543))) (q (q (w 0x176455f8a8b0a92 0x1ca4392872b1572 0x12041b64ab98e76 0x2afe3008abd88fe) (w 0x19d2560c4b30af9 0x1ca43928a8b0a92 0x16b4473467591ce 0x1cac55c86750e6e)) (q (w 0x273e1fe89ce8ceb 0x12fc5314ab99536 0x1cec33a852106c2 0x2b0e473849b0e5e) (w 0x17ac44782130a39 0x1476330851c8427 0x1cca562c5b1133d 0x19d2561c5451586))))))) (q (q (q (q (q (q (w 0x19d61e0856509e2 0x2a2c54b8ac30e69 0x1bde37b84a09587 0xf0c32186610425) (w 0x1bdc2a287230e5a 0x108c54b8ac30b1a 0x1a6454588e70842 0x1272210c739084a)) (q (w 0x1cec290849b0cea 0x15243988a970e6a 0x108454585450e66 0x190c1f384588ceb) (w 0xf141e182130cc2 0x12742c68545076a 0x1ce4391872d0cea 0x84e2108a8b152e))) (q (q (w 0x17ec30083631575 0x1cc439985211536 0x1aec54585490a8a 0x118423384690e76) (w 0x15bc54b87350426 0xe242b342138936 0x16ac51c43c38ad2 0x84e1098737078b)) (q (w 0x163a1f3c24b10c5 0xa462dd85c10522 0xee401e80110001 0x2741f68655077a) (w 0x16fa000c40d0822 0xd7c32e85bb03b6 0xf60bf834e8023 0x167a04ec2130e51)))) (q (q (q (w 0xf1c25141db8532 0xc2c194820c8427 0xfb62bf851086bf 0xf0c2ca84f91561) (w 0x14844b188490c02 0x10861e083c70e6a 0x1c3a2c7ca2d1431 0x1ca42908ab30842)) (q (w 0x1034225849c8843 0xf1c2d5873106de 0x1c8409e84210e6a 0x1cec2ec87370bc2) (w 0x1ca42ee87330ba6 0x239c393809d0e72 0x298c2bf85fc8843 0x120c1958a5f0a42))) (q (q (w 0x126c09e836106c6 0x1cdc2f0872111ce 0x1ccc2e9873b0bb2 0x118404e87290bba) (w 0xa54142413d8842 0xc2c225c3090843 0xe1c1c688488c87 0x17642d687368cab)) (q (w 0x27609e809d0e52 0x82409ec12f0611 0x2ad420c882a8cbb 0x1cac323873907a6) (w 0x26f42564661813a 0x29e433087368ceb 0x2a2c2d98a988cc3 0x110434c89470e3e))))) (q (q (q (q (w 0x163439484af0832 0x1cac1ec87390e6e 0xf1439d8661013a 0xf1639d8a0b154e) (w 0x198633a84270955 0x219237bc9cd1101 0x1ccc55387218caa 0xf1404e872b14e2)) (q (w 0x1bdc43b87290bb2 0x27439583c50e5e 0x14ac54d46f78e6e 0x20ae27889488e5b) (w 0x2206290884914c6 0x1c5c394872113a1 0xf1404e872b0dee 0x16ac35c8730878b))) (q (q (w 0x1cd438b83c107b6 0x16ac50b87348d73 0x12bc20c84410d32 0x1bdc38b87390d72) (w 0x2761e2809d0e56 0x44408980a1017d 0x1ae61948a82878b 0x2a5237bc3970775)) (q (w 0x251e2878517075e 0x17ea4e8c3c70941 0x10a41b64a0b8a56 0x10f41b644338866) (w 0xea44004a17888a 0x148c2b2480187fa 0x14a41948600945b 0x166419285fe9473)))) (q (q (q (w 0xc24056828494bf 0x2aa404e4a71860a 0x29e639b87290bb2 0x2a56294832f0c01) (w 0x9a254bc02b0221 0xd9c3234a99842a 0x26f4424464786c6 0x28b64de8a2c954f)) (q (w 0x15b2554c18f1419 0x8942ff4ab184ca 0x29160608a449567 0x120a55ac0550121) (w 0x14b42fe4abb8656 0x1ae614d86b89587 0x27604e85a314f1 0x1c5253cc3e90819))) (q (q (w 0x149c54d4ac78bae 0x273c2234ac986da 0x2c2565c5210caa 0x16344474acd816a) (w 0x2b461b18482959f 0x163424e85510bd5 0x19544e7836c8aa3 0xd9c2234ad38a42)) (q (w 0xa041854ad586c2 0x27604e872495af 0x1cb256cc58d0b75 0x1994148472d86ce) (w 0xd9c29a42918c9e 0x19961f4840e8c9f 0xc1a56dc12702c5 0x3940b24add9072)))))) (q (q (q (q (q (w 0x2b2643b8ac895bf 0x1caa570c8f70e61 0x11a422e4ae38c5e 0x274311873a95cb) (w 0x12b421f887695cf 0x17142fd4ae9895e 0x274316873495d7 0x15942778ae095db)) (q (w 0x1c5c29587270e6e 0x106421f89a7085e 0xfa422c47178e5e 0x168c2d387370e4e) (w 0x13d44248733072e 0x1c5c254846110ee 0x1c9439486070e5e 0x16542ff471795c6))) (q (q (w 0x2bbe314873895c3 0x16542fe4af1813a 0x27438b8af095e7 0x2bba38bcaed15ce) (w 0x1cbc1e9809d134e 0x2bc62af85fa95df 0x26f423a8aef0955 0x1cbc5738aed0e2e)) (q (w 0x2ada04ec09d15c6 0x17242fd471787d2 0x1572397c52b0aca 0x18342ad4ab7878e) (w 0x36c0b44ae38c2e 0x5c40b386da95cf 0x2bbe2e9874495db 0x1af257ac2090611)))) (q (q (q (w 0x119c23487570656 0x2be62ee874e95ef 0x2bee3a785450e81 0xc2257ec4691419) (w 0x49c4424aff8406 0x2c0e0f882309603 0x2c1635e89db0e79 0x1d02583c4731419)) (q (w 0xb543aa4b098a7e 0x2c36102830a9617 0x912587c0490335 0x10944c04b1183e2) (w 0x266629d89989627 0xc2a580c1291601 0x9641a84b158412 0x2c662ea873c962f))) (q (q (w 0xd42319c5d10c65 0xc6c1a74b1b84a2 0x11dc1b64b1d85a2 0x11a45464b1f88f6) (w 0x2c860b88350951b 0xc24591c2950615 0x340058884964b 0x11d43004b278e96)) (q (w 0x15942c689ac9653 0x18243a589a70eaa 0x16ac3a983610c1e 0x21243ab85490e9a) (w 0x15143a7853f0ea2 0x19da4d6c38d070e 0x98c24e8b2b8792 0x1854304841911c6))))) (q (q (q (q (w 0x26b43a3854d0e3e 0x28a24d6c53f0ea2 0x238c1318677031e 0x285c21f869b0e8e) (w 0x185430484190e96 0x1c7c29f875106c2 0x11b40084b2d8a9a 0x14fc2a4860908e2)) (q (w 0x1104542869a8023 0x1d2439f80110e8e 0x26b41bf86090832 0x1d5c59687550b1a) (w 0xe1c29f87511092 0x15143a785ab0ea6 0x1d041c685490e9a 0xdfe0038b268023))) (q (q (w 0x17244a488e512c5 0x21242908ad309de 0x11c62e3856488db 0x1d0c2338aa10e81) (w 0x148c4d384330e8e 0x1d2c236875708e2 0x183c30b86090832 0x11b63a98afb0c2a)) (q (w 0x163430786091461 0x1d2425687468e93 0x14841b6875707fa 0x443a585190a46) (w 0x2b623a4c75315f6 0x13a43a986090832 0x11b43aa87490aca 0x21dc5628aca935b)))) (q (q (q (w 0x26b43ab8ad30e5a 0x1d2c23687550e92 0x1d02236cafb0022 0x138c12047498a92) (w 0x11b62368744935b 0x16ac3a4c7490e99 0xcac300446d88da 0x2a8658487509463)) (q (w 0x1c4123446d88da 0x18543048a489597 0x1d1c3a283c115b3 0x11b429f875107a6) (w 0x16943964b2d8832 0x20042d58b2d0eae 0x1d442a4874d0e96 0x2922596c46d0a7e))) (q (q (w 0xf0430a86090832 0x14fc3a889630eae 0x44596836d07fe 0x29263a5846d1002) (w 0x16ac3a9858d1509 0x1a6c2a4874d0c12 0x1d1c21c89f90eaa 0x258c3ab87451492)) (q (w 0x1d4423688010832 0x2cb41b683ff0a7e 0x912008c74b0022 0x814184446d84c6) (w 0x4600887409493 0x2bea542c25d0489 0xfd41f840118022 0x25fc0e98248965b))))))))) (q (q (q (q (q (q (q (q (w 0x2cc614a85fe965f 0x1d32599c32d0bfd 0x28b44d34b358b4a 0x98c1234b378872) (w 0x2cee09581669673 0x1d5c0e28325164d 0x1d4c25b88f109ce 0x28bc3a64b278b56)) (q (w 0x2cfe3328752967b 0x2d0625e85890b6d 0x1d3259fc5ab167d 0x16943a98b4391ee) (w 0x2cf25a2c4190b46 0x186420c8741167e 0x2cf606087430e8a 0x1864008805d077d))) (q (q (w 0x2d0259fc745072e 0x4c41808b2d136e 0x1a6c16a8b3f02d6 0xcf436d860d0832) (w 0x2d143aa882f167a 0xdbc30c87450e9e 0x1be24dbc7430e9a 0x26dc596c16900ee)) (q (w 0x2cf419e86db066e 0x26de408882f0406 0x1d1430c8613150d 0x23c42ff8756950f) (w 0xffc1fa80b105f6 0xe3422483fd0802 0x217c11e89d509ce 0xb54543816b00ee)))) (q (q (q (w 0x12dc1f48b2d0d36 0x1d544db85ab0ea6 0x183420c8203168a 0xcec19b882f0c32) (w 0x1d0c19e86db1022 0x1d143a08397167a 0x79c4d649b78e9e 0x1d5c194800d164e)) (q (w 0x1d542db82d511e2 0x1d342d287530e96 0x9e4596869b11ee 0x2b5c18583090ea6) (w 0x1dc42f89d50262 0x1864306841900ea 0x204419d8337105e 0x2cf43a1833d0db6))) (q (q (w 0x27564db87450e82 0x1c192827b0609 0x1184235875712f6 0x23dc3a9845d0e96) (w 0x1af444281cd0e9a 0x4cc095813103ba 0x5ac1228249022a 0x1d041cb89b713aa)) (q (w 0x20bc30c86130832 0x1d1419e86db1022 0x25ee3a78b3d0e86 0x1dc12481cd1685) (w 0x4c444249b7840a 0xe9c1ce49d58266 0x2b04543c5170a22 0x5ac185807504de))))) (q (q (q (q (w 0xfa43a089b713aa 0x1b6c30c86130832 0x2cf43a18745067a 0x20bc408897b040a) (w 0x1dc48e8248936f 0x12cc2c3830b13aa 0x24762d5874d040a 0x2a1c03a804b02d5)) (q (w 0x1d041b7891d0a2e 0x1d4c2d5874d040a 0x1d0c59e897b136e 0x1b6c408882f0022) (w 0x10540b4491d867a 0x1dc4ea816492f7 0xcf436d841512f6 0x105648e882f1022))) (q (q (w 0xc1a1bfc74b06fd 0x18bc30d491d8502 0x54a4dbc33d12f7 0x280a560c14f0146) (w 0xe4604c81ed0722 0x280e10e82210c01 0x902593c1e103a5 0x2b41824b2d838a)) (q (w 0x8742b44b3d8612 0x1d040398b2a967f 0x88c02c4b2b8e3e 0x11725a0c14b029a) (w 0x2d163a08b43872e 0x2d1e08d849302b1 0xfe62c083f90b3d 0xa122c0c5190a0d)))) (q (q (q (w 0x640ce4b498532 0x97446f4b4b8152 0xb241a74b4d8352 0x2d4614a8334969f) (w 0x2a40ce4b53843a 0x2d5e101864296ab 0x9225acc25914cd 0x1c225adc19b0332)) (q (w 0x5a25aec0eb01ce 0x6144ed4b5f81d6 0x1a8c073869696c3 0x2d96444835296c7) (w 0x17fc2fe83af0905 0x2da6128894296cf 0x130e1ae84c3122d 0xbca26dc1bd09b5))) (q (q (w 0x89429c491783ea 0x2db6128823096d7 0x2dbe07480e510ad 0x3c21afc35f060d) (w 0x1b0a5b8c0030012 0x6f43e049db93b6 0x34c06c870896e7 0x24ca5bbc16916eb)) (q (w 0x28c0b24933818e 0x2dee127835096f3 0x1ef25bec52f0c01 0x2e063dc8b7f8b1a) (w 0x15e25c1c12902cd 0xe9c28b4b85896a 0x187c51e43a78a22 0x18c0348670970f)))))) (q (q (q (q (q (w 0x1b8402f867c9713 0x10bc43e4b8b9712 0xf2c2ae4b8d921a 0xd1c1a186da971f) (w 0x2e4e034815a9723 0x103a5b9cb730e8d 0x4ac0b24b9581a2 0x2e662928510972f)) (q (w 0x1fca5cdc0991069 0xdbc1df4b9d8c5a 0x14445b58308973f 0x184c5724b6b874e) (w 0x16a43b74ae58c32 0x2e8e2d787369743 0x1c32c4ba58e3e 0x9025d3c7d50016))) (q (q (w 0x66400580070336 0x1bf25d4c00b000e 0x2eae3b2800b000e 0x2eb600580070e11) (w 0x3645d7c07702d1 0x219e43386da9763 0x2ece30c861308b9 0x19425dac58d1261)) (q (w 0x90400d8043167a 0x2ede0fc8309048a 0x91412080431539 0x2ee61f48a54953b) (w 0x2b925ddc00d1755 0x2e445024ae5872e 0x2e460998308940b 0x2ea25decb3d1539)))) (q (q (q (w 0x2ef41844ba9801a 0x224a5dfc1f9177b 0x6141aa4bc1867a 0x2f161f4857a9787) (w 0x19425e3c3f707e5 0x2f2637480070016 0x2f225e5c3cb1331 0x167a5e4c6e9001a)) (q (w 0x18045e6c5fd0806 0x2f4615b8304979f 0x2f2436e8215043a 0x2f4c15d824097a7) (w 0xcdc36e8bc903f2 0x2f0416d82d7119a 0x2f2e3068bca97a7 0x14da5e9c33d17a5))) (q (q (w 0x2f562b3856b0756 0x5aa5ebc07712f9 0x69a5ecc0d30262 0x66a5edc07500ee) (w 0x90412381fb00ee 0xdbc26e4bdd84ba 0xf242504bdf8c2e 0x185c1e486f697c3)) (q (w 0x5945e946f78c32 0x2f964b78a8697c7 0x9025f3c29b0609 0x28e25f4c1e303be) (w 0x2f361948529179a 0x186430b8397077d 0x2fb63098bb897d7 0x228a5f5c36f17d5))))) (q (q (q (q (w 0x29c25f7c05d0dee 0xfdc1f84bf18652 0x263e4c7859e87e3 0x24d2014c0290215) (w 0x2f2a49ac24903fa 0x14b45a64bf384b2 0x2fde294851097eb 0x1dc0b54bf983fa)) (q (w 0x7e44be830897f7 0x34c42f816697fb 0x2f4c5f180db01b2 0x2f9a5f1c3390676) (w 0x2ec44ea4be78526 0xcdc5e988110e7a 0x16725ffcbe30672 0xf443c8459d931e))) (q (q (w 0x11a436a498f8792 0x7241244c0188ce 0x4cc098870a9807 0x258433c4c058ec2) (w 0x18343b7876b0ece 0x2ffa4b0c3370c2e 0x237a603cbd315ce 0x2f92604c1b10a4a)) (q (w 0x2e7c3b34c0b8362 0xe5c2da85b30eba 0x1d6c3af8c0b0ed2 0x17430c86170262) (w 0x2f8c6038bff00ea 0x1d40d28bd3066e 0x2e7e5e98c0700ee 0x1cec35c852f0bf9)))) (q (q (q (w 0x42c20c89f911e2 0xb1432380bf0b3e 0x14be39b87390362 0x1cac5728be50e65) (w 0x5439285af0a5e 0xb6c16b81150c1a 0x2ffc16f81b101b6 0x4c409988cf0e52)) (q (w 0x2f4c41b812b0d76 0x301c5cf833b17c6 0x4c43b2800c8c8f 0x302e2348bec973f) (w 0xcec54180db175d 0x92c5e1800e981b 0x9245d4830d00e6 0x6740cc8663060a))) (q (q (w 0x4cc0958c0d0e1a 0x191c5418b9f1756 0xcec19b82c50c1a 0x2ffc16d82d717c6) (w 0x30340cd464797a6 0x2e7e0248337173e 0x16bc572852f0e55 0x1ccc60380150e4a)) (q (w 0x8040fc87290d76 0x45419d860d0256 0xb6c3238b9f01b6 0x2f8c5ff82d705be) (w 0x91a297c00517a6 0x14bc41b81c900ee 0xb5c16d8b9f042a 0x191c5e98be317fe))))))) (q (q (q (q (q (q (w 0x2ecc23587708a5f 0xe5c2d7859d108e 0x1da435f875f0eb6 0x20dc37e81fd024e) (w 0x85c0248115066e 0xb7c16d8b9f0436 0x2f4c5f18bff05ae 0x233a423c52f0c8e)) (q (w 0x14bc423813103f2 0xb5c19d8bd3173e 0x191c0248bff05b6 0x1094352452f97c6) (w 0x26f42b546478f76 0x18643068a28908f 0x1cac50087349453 0x2b9639c86990e62))) (q (q (w 0x1afa5cfca010ed5 0x159a5d5c76108d2 0x12449f4bb38a42 0x2f4e093898c9787) (w 0x11ec25683ad02a5 0x2636098898c97c7 0x1dc0398075001d 0x14bc2d382e697ff)) (q (w 0x303619c874e980f 0x301a5f9cbf30ea1 0xce442f4c078b6a 0x2952607c22b00ee) (w 0xce43a24c1188ce 0x2a0e19d8a829827 0x300436284730f79 0x26464c887929803)))) (q (q (q (w 0x1a3260acc01093d 0x16fa60bc6910b1a 0x10642df4c198c1a 0x59c02283089837) (w 0x27142424c1d8266 0xd0c3934c1f8956 0x2d2c1834c218e86 0x16442fe4b4b82ce)) (q (w 0x309603183bc9847 0x2d2a613c36f0e81 0x247c0844b4b983a 0x247e06c80270222) (w 0xc1260ec3af0a69 0x2ec434d4c29864a 0x30ae5e088110672 0x59a616c0a30211))) (q (q (w 0x1d437c4c2f93aa 0xbb440886f9985e 0x30ae5e08c2b0d36 0x592617c13302cd) (w 0xce46154c3196aa 0x30ce09881669857 0x59a61ac3390d35 0x4ac61bc811181e)) (q (w 0x30ee1028a869873 0x1af261ec33906fd 0x184c5a24c3f8672 0x7c40d8c0d0c32) (w 0x275408a874502d2 0x10542554b459022 0x2d1423084691152 0x7c0b444158e8a))))) (q (q (q (q (w 0xce420a4b459036 0x30e44088c0f187e 0x81428b4415986e 0x185c30689ca981f) (w 0x30de19c87569397 0x105261cc3390ced 0xb9c0f74c339866 0x12bc21f838d071e)) (q (w 0x12b423b847b06da 0x2fca620c1ad01ea 0x6b423b89bd0672 0x52c1d68b4097e7) (w 0x2fce61c8c4117e6 0x2fcc4548bef1825 0x30f460681650142 0xc8c1028239047a))) (q (q (w 0x30ac183830b064e 0x228c20a81310012 0x204461980731872 0x2fbc4278c3697df) (w 0x1d4a427c4150262 0x185c4ec4bef8672 0x276660983970c32 0xb9c43b838d130d)) (q (w 0x276457484ad095e 0x6b460986f71152 0x8e411e8c3d181a 0xc2c1948325040a) (w 0x4c461580f5060e 0x30e4451805d082a 0xb9e4088c3300e6 0x12161b083630909)))) (q (q (q (w 0x12cc2b9858917dd 0x183422c85090bde 0x11ac30c86170c26 0x304c15180ab072e) (w 0x7e4606833502ca 0xc2c18681f1040a 0x228c20a8131060e 0x30dc4278c3f1022)) (q (w 0x2a40b240ab85ce 0x105409880ab05cf 0x105660088ea8157 0x12f2242c4851399) (w 0x2cf42c482050b56 0x1bb2284c91d015e 0x30742ff45738a36 0x213e14f86f78bfa))) (q (q (w 0x228e120820517a9 0x2f24454c1c31595 0x23ae0fc82030336 0x904038806d0331) (w 0x1b92475c8eb048a 0x1b4328498788d6 0x2ac5e049d980e2 0x70c038823e8157)) (q (w 0x110c2554bf384be 0xf541ed836c9803 0x6400f8246981b 0x98412e8bc8983b) (w 0xea443b84829857 0x2eda619c403157a 0x25ba5dbc2250442 0x7f45cc4c398dd2)))))) (q (q (q (q (q (w 0x31062a0855c987f 0x310e37a85d30dc9 0x83a622c6e910ee 0x2fa4623c247008a) (w 0x31260f181df0352 0x15662a582510ab1 0x312e13282671791 0x1b92626c02d0215)) (q (w 0x258a627c6f10bb2 0x1802557c521155e 0x159a619c5fd1866 0x18bc2504c5189de) (w 0x12445454c538322 0x116e2f0845a98ab 0x315e2cc83250bf9 0x16a462ccbc112f5))) (q (q (w 0x126c4868c5898b7 0x126c4868aa898b3 0x317647b86e09553 0x1bac2eb854318b1) (w 0x16a42d185a50de2 0x21dc21f886498b3 0x1bb462c86e718bf 0x1ba452f8c570a42)) (q (w 0x17cc0f185cc98c3 0x318e27b85650ad6 0x1ba443b88b1087e 0x128a632c54f0bc6) (w 0x2aa434a4c678c5e 0x20042b2852b142e 0x118427b86e90832 0x19c2634cc650dce)))) (q (q (q (w 0x314e1e08c4b18a6 0xb8c34a841d1551 0x314c2b385f30b9a 0x169c3718c6918c6) (w 0x1184632890d0dce 0x175c62d4aa989ee 0x1bb42a185a30de2 0x169437584f71766)) (q (w 0x314e2d386e30912 0x314e62984ab0dcd 0x1bb262dc9bd0951 0x318e37888491546) (w 0xf141b78a0f0d29 0x318c2b18a310dc2 0x316c48686e70c5e 0x28142e6854b0b2e))) (q (q (w 0x30ac0f181e50db2 0x2aa427b86e918a6 0x1b8c2d486db0b46 0x28162d286eb0b4e) (w 0x624164862f069d 0x1adc5e086950dce 0xc341958a17134e 0x17142fd85ff0a56)) (q (w 0x1ba42d486db140a 0x23542bc4a059552 0x31845028bc89463 0x314e51886f0940b) (w 0x2ecc0268c2b0415 0x314c29085110a1e 0x169436d86eb04e2 0x6ac37485a912da))))) (q (q (q (q (w 0x1bc42ed858b09ee 0x314e50286dd0b22 0x176c31787150dd9 0x1bac0f186f11766) (w 0x314c2d285cd0b46 0x13dc2d488670dba 0x314e24d890d140a 0x19c45c581bd1245)) (q (w 0x22fc62483df0db2 0x16944b1856b0dd6 0x1ba40f18c5b0b2e 0x13dc2d488670db6) (w 0x165c62d46d998ca 0x1b9c63286d90b9a 0x281437484f718a6 0x1a5406389768db3))) (q (q (w 0x1b6c43386e30de2 0x169c2d182c505c2 0x166436e85cd0b52 0x10264c284089247) (w 0x116a4c2c5210bf9 0x2af437286b707d2 0x2e2e37886e908c2 0xa84295840906d9)) (q (w 0x258c2ff85fb11aa 0x176c37484891716 0x2bc425444098de2 0x9c420486e710ee) (w 0x168c36d86e30de2 0x248c27a85a90b4e 0x2f242cc85a50dd6 0x281436e86e90db2)))) (q (q (q (w 0x269c43b8a0a8813 0x24344bd46d98dd2 0x177c27a86d90dce 0x17244b186ed0a86) (w 0x1ada277c4ef0dd6 0x13bc55e86e5151a 0x1b6448686e7066e 0x1b7437484f50b92)) (q (w 0x13be2048419140a 0x1b9a36cc5f90ac9 0x17f42958c59134e 0x1b642cc88490dda) (w 0x2f2236cc6e91002 0x13bc20486d91552 0x248e31789428db3 0x92c62586710322))) (q (q (w 0x16a42b586db10ce 0x285c4d386950dce 0x171437485fb0a56 0x1b9c0c88c6690cf) (w 0x1ba44e789bd171a 0x158c33883c10832 0xf92505c8671896 0x1a5448686e70c5e)) (q (w 0x159c2958a17134e 0xf0420c86e91416 0x13bc2048a0510ce 0x16642fd43e58db2) (w 0x1bac317871489df 0x1b9c48683370b4a 0x177c277852b134e 0xf942cc89630dda)))))))) (q (q (q (q (q (q (q (w 0x281436e84090db2 0x62453943e58dd2 0xc3419683370d6e 0x102631386dd0bfe) (w 0x189c2efc41f0a19 0x102634a840908c2 0x20b42308b430dc1 0x153c45888490dda)) (q (w 0x1b74372811d0bc6 0x294a36cc47d0d6e 0xcb419b86b71166 0x1b9c36c85ff061a) (w 0x1a5437986dd0812 0x177437244098dc6 0x22cc460861b0db3 0xc942fe85210dda))) (q (q (w 0x4d4284820c90cf 0x9ec18283070092 0xf9443384089167 0x183423085de90cf) (w 0x16cc62e86ea8bbf 0x11f437288b30de2 0x219c5e085df0dce 0xc942ff85fd0a42)) (q (w 0x1bcc371841f0812 0x12ba204c69507ca 0x178c37489a31162 0x17f429585ff0a9e) (w 0x219e1ee836c8bbf 0x1b9c45b84250a19 0x118434a83e50de6 0x10242ef83250bfe)))) (q (q (q (w 0xe3427e4409864a 0x177e23386e48a1b 0x1812436c62f10d9 0x248a458cabd065e) (w 0x239c39548b3831e 0x239e297810c916f 0x248e3b7841f0d39 0x16d439c841f0e4d)) (q (w 0x281638f86990b52 0x282e34d85b50d45 0x199a27ec38909f9 0x1a9a529c697083e) (w 0x1f22554c41b083e 0x2aa655486b3083a 0x2bc63cd84250d45 0x2e2e1b1836707c5))) (q (q (w 0x2aa65548af10f51 0x1fb2578c46908b5 0x16d442b4b8d872e 0x3166022824098a7) (w 0x181262ec1c11791 0x14d61b384750a6a 0x2112630c38b0065 0x31641234845840e)) (q (w 0xd844fc886498b3 0x31962d586f098c7 0x319e0f381e1048d 0xc2a634c4f717a9) (w 0x9f4635c16b047a 0x1d446d4c6d81ca 0x27be1b789ee98df 0x29ae30c861314d5))))) (q (q (q (q (w 0x31c609981310331 0xc1c184820316a9 0x31d619c874298e7 0x156c24e85e70c35) (w 0x12761e3848b0c56 0x20d433881910dcd 0x12762a0849c8bcf 0xbd241ac62b1881)) (q (w 0x2dc0894c778232 0x31ee034874098f3 0xd422cdc59b06d9 0x221263ec3130312) (w 0x25b263fc0d301b2 0x132c4b7496d8996 0x12fe26584be92df 0x2dba5e3c0af178d))) (q (q (w 0x36c63f4b6f81da 0x32063118a6698ff 0x1fea4ccc61f1331 0x187456747fb801a) (w 0x18ce30f8632959f 0x19925cac4971729 0x3645264c83891e 0x2fd60d88bf4990b)) (q (w 0x2292389c4910e25 0x124c41948a58ba6 0x23de24888f69067 0x2c724f4c16d13d1) (w 0x125c5444b1d8c3a 0x123624689b6892f 0x2742261c1970985 0x6bc5e649b78c56)))) (q (q (q (w 0x2a2629f8b8e93a3 0x279a2acc6250ab1 0x122450749e78c26 0x23c630e88f0941f) (w 0x2d62562c5a71589 0xce45b44b598c5a 0x2e3e19d8b6c96d3 0x3022583c189160d)) (q (w 0x6c44584bcd8352 0x247e0d5891e9163 0x186a604c1a918d1 0x18745474c698c3a) (w 0x321e31185ee951f 0x117a539c62714e5 0x123c22c4c89891e 0x323619d82309917))) (q (q (w 0x28f24a1c3391285 0x151462a4a3d866e 0x323e31384a298ab 0x2082459c3391165) (w 0x18542a84c918676 0x185624c861a8aa3 0x127a649c6291501 0xc03f4c95890e)) (q (w 0xd04419407d80fa 0xd062478a7880ff 0x26da419c345092d 0xa04284448b8916) (w 0x14262438a8c8503 0x2d5a4dbc1b11699 0x18b45b44a798012 0x2d362a08b8e951b)))))) (q (q (q (q (q (w 0x31a248fc005123d 0x15144fd4b578b9e 0x284e2488a1296d3 0x299a440c3611101) (w 0x63c5394a678c5e 0x28f63118a3c94e7 0x3242247c48f0e2d 0x18242a847178c5a)) (q (w 0xdbc1e48c248aa3 0x160c0ed44898912 0x2e3e3b28bba83b7 0x321a5ddc33d0c35) (w 0x14f45214c258642 0x2cd659a87549487 0x2ee2634cb71026d 0x1a42648c469023a))) (q (q (w 0x83a64bc7970792 0x32661208c590436 0xe7264dc3610a6d 0x119c5f64c9d8746) (w 0xda42678a6297db 0x133c2b34c9f8996 0xdbc3f24ca1899a 0x70446f4ca38f2e)) (q (w 0x326c27d4ca58396 0x329e0938ade9937 0x2a7250cc3c71431 0x28a43474ca98092) (w 0x28be30c8a2e9957 0x592656c0751705 0x1341054caf81b6 0x5a2026c5110a1e)))) (q (q (q (w 0x3a45ad420b80e6 0xf2c3c44cb181ca 0xfa46444cb38d06 0x32de0748168996b) (w 0x1b9265cca9f0de9 0xe9c29c4cbb9906 0x13ac3fa4cbd8a22 0x345ad4cbf8fc2)) (q (w 0x2c00686669983 0x5aa661c7d7000e 0x320c3cd4cc581ca 0x16343d54cc78f5a) (w 0x29c09a4cc98f4e 0x33360fe82409997 0x21ca667c04300f1 0xb0a5f6c65917da))) (q (q (w 0x29c1834cd18382 0x33562358ace99a7 0x2b0a66bc52d0c01 0x1c9a66cc52d0b3a) (w 0x11ec4d14cdb8b6a 0x337e20f8a2e99bb 0x4d2670c5a90e71 0x340cf4ce3800a)) (q (w 0x339626580070016 0x662673c2770ff5 0xf2c3c94ce9801a 0x12d42be4ceb8d1a) (w 0x1fcc2c687ee99db 0x1b4423587b899df 0x2e163098b8499e3 0x33ce3a9858d0ea9))))) (q (q (q (q (w 0x1b8c37588d513ed 0x31449649f78c2e 0x33de1028bbc99eb 0x18ca67cc1cd1291) (w 0x6242504cfb88d6 0x33fe0e382c299fb 0xc0a680c8bd1291 0x922181c32304ee)) (q (w 0x9fc1824d0380e2 0x341e554849e9a0b 0x1442684c1c90ca1 0x1b741028bb71872) (w 0x30ac4664bb7866e 0x2a2654486709873 0x1942685c0710ca1 0x16a42cf4d0d8086))) (q (q (w 0x1bbc12589ca9a1f 0x1b8428c88cd04c2 0x184c46a85069397 0x3446376851b0c2e) (w 0x1bd2689cc1d0ca1 0x107c65d4d119a22 0x13ac20486ee9977 0x18342df85c11236)) (q (w 0xb1419b86dd0c32 0x1bc414f86f30a5e 0x107c2d785b30dd6 0x14bc34a85a90de6) (w 0x18344ca85b50dc6 0x16a4379841f058a 0x16d4371852f0d2a 0xcdc36e81f91792)))) (q (q (q (w 0x1bba204cbc1119a 0x141c28c85671082 0x1bb430b86130c1a 0xcdc36e889d11aa) (w 0x7ac0f188cd0dd6 0x16bc2d982bb058a 0x1a542da86e3083e 0x7c420486f30a5e)) (q (w 0x10260d7884e8577 0x2f9c1758be91199 0x1b7444985a90576 0x320a15dc52f066e) (w 0xca45e44507883e 0x2f3c327859e9083 0x30ac120464f8dee 0xc0e0978302909f))) (q (q (w 0x224a4cacbcb0dd9 0xc944204bc18b52 0x7043788cd50dea 0xb0c35b86e50b5e) (w 0xc2c18680a7025a 0x2f0437982bb167a 0xcdc36e889304fa 0x2f2e13e83049083)) (q (w 0x2332420c8411199 0xcdc36e812f1a12 0x33543724c2b9126 0xc345e086f30dea) (w 0x1adc44985af0de2 0xcdc36e830b1856 0xca462e4c2b9082 0x1b7461588cd064a))))))) (q (q (q (q (q (q (w 0x3432615c893066e 0x9244664c5d8032 0xaec61582c318ba 0x1b7418588411126) (w 0x1b43384c2b866e 0x34261258259047e 0x1b82686c9551035 0x92c12f84eb1512)) (q (w 0x1bbc2d982410dd6 0xca467381c1109e 0x2f04379860d0dd2 0x1b74615889304ee) (w 0x9dc19a4a89866e 0x146c28a86ec9a2b 0x19c41e58ae30a32 0x1b84684804700da))) (q (q (w 0x2dac12c899495c7 0x19445f9896f0ce2 0x2a2437a82fd15c6 0x30ac13b884f0dde) (w 0x1b8419b86dd1126 0x874120484f9082 0x30ac374884f19ce 0x213e19b86dd1126)) (q (w 0x206c3758b850dd9 0x246c137884f117a 0x30ac13f86f11512 0x2f0419b86dd1126) (w 0x1bac5db8a30909f 0x213c0e081cb19ce 0x184c3748a891236 0x9fc378826f1782)))) (q (q (q (w 0xcdc36e88931856 0x1b74182884f919a 0x8845e74995866e 0x8842884a898c9e) (w 0x272c3384ae3997a 0x339c2888a9d04be 0x210444986e9176e 0x213c19b86dd0612)) (q (w 0x9bc51889cb919a 0x184c2698949132a 0x224c4278d050de2 0x224a4cac3370dba) (w 0x16cc3754a318b66 0x26564498995170b 0x25244e58a891539 0x21042a788cd1462))) (q (q (w 0x246c18282770612 0x2f0468286f1132a 0xcdc36e8893109e 0x30e454e88cc932b) (w 0xc2413b89950dde 0x1b74420884f060a 0x3442420c893066e 0x7e40f886ef0c9e)) (q (w 0x210419b86dd040a 0x224c2d986eb0b52 0x91c00a81ee909f 0xafc328884f1872) (w 0x1ba413b827d19ce 0x80c0fc88930576 0x7be19b86dd1082 0x1044427c36f0dc1))))) (q (q (q (q (w 0x186634a841f0c32 0x72416180c101be 0x265646688930576 0xb0c0db8bdf0dc1) (w 0xaec4ca8651014e 0xc1c42082031126 0x7bc46683370dba 0x16d437185a90de6)) (q (w 0x224c2d986eb11aa 0xcdc36e88cd040a 0x27dc37041ef9082 0x16cc2da81ef09d2) (w 0x1b7446682051126 0x1bca0f7c841066e 0x30406f86eb0c32 0xb0c37185b30b52))) (q (q (w 0x224c15d81c90b6a 0x21040f782fb119a 0x2f5230cc3370dba 0x1bbc65288d59936) (w 0x8dc5e483251a22 0x7e40f886e90382 0x210419b86dd040a 0x265644985a909a6)) (q (w 0x30406a8cbb0d29 0x16a437989950586 0xbec37888930576 0x80c30c865103de) (w 0x210419b86dd119a 0xaee20f88f083df 0x16d437181ef1709 0x7be44985af1126)))) (q (q (q (w 0x1baa30ccacf0de5 0xdbc00048418a7a 0x224e20d849e8003 0x1bb24cac5cf18c9) (w 0x2fa467249cb8c66 0xc9418349f797ce 0x2e1658185149463 0x30925dbc4af1219)) (q (w 0x3ac5b14bc18b1a 0x3434b4b638816 0x1aa400386a90016 0x2c003866897bf) (w 0x2cf2612c7d1001a 0x1c0cd4c2b83f2 0x1c3804c39801a 0x326e3c5800d0016))) (q (q (w 0x32963c681bd0e81 0x1f7265dc33705ed 0x272682c54b0a8e 0x4643624d09906e) (w 0xba62ed82e88233 0x1d6a08cc1250231 0x1d7c3ae8d1191ee 0x1e4a68bc76d0ece)) (q (w 0x175c3b44d1980c6 0x30c3514d1b8bb6 0x189c30d4d1d81a2 0x1c2c23487089a3f) (w 0x1c3854d218cc6 0x3a691c00b001a 0x19b2692c663030e 0x162693c1870306)))))) (q (q (q (q (q (w 0x34a60a9814d0082 0x9124afc33712bd 0x83e001801b041e 0x34ae08e81250d6d) (w 0x124e24884930dc1 0x77c0e8820f03a5 0x1a6c062874283a3 0x2c0074d2d9a3a)) (q (w 0x348e3df8d229a5f 0x2c00680070cad 0x345d347cd8f9a 0x1d540de87e2974f) (w 0x34ce486861a9a63 0x2e1a69ac499077d 0x1a41df4b87866e 0xbd269bc54b06de))) (q (q (w 0x6141a74d39866e 0x34f6128834c9a77 0x8ba5fbc20117ed 0xdbc69a4d3f83e2) (w 0x153403488dc9a6b 0x350e2a5861a9a83 0x7ba4d7c3e9135d 0x21c0194d45867a)) (q (w 0x151c3c74d478716 0x78c1354d498a9a 0x18b431487f09a97 0x1aac0bb86ea9a9b) (w 0x35461ff84489a9f 0xef26a9c07308d9 0x1e926aac36f0a92 0x2526abc7a30a76)))) (q (q (q (w 0x215a113c2270442 0x356e5d88d598252 0x5926accd5902cd 0x1e625a5c12b1696) (w 0x8945de4d5d8bb2 0x35860398b3a9abf 0x64a6b1c279060d 0x4b442b40138026)) (q (w 0x19ce1ca86728327 0x240a6b2c127112d 0x1eac2ea87a71992 0x359e03981669207) (w 0x22aa6b4c1250f31 0x81c12248ab83fa 0x236e03688da9ad7 0x215a6b6c129137d))) (q (q (w 0x92c6404d6f80ee 0x35ce19b834e9ae3 0x14726bac3150c46 0xf7c2b441a18342) (w 0x98412e86408a3b 0x35e619b861a9aef 0x234a699c3371a65 0x29a43cc4d7b8b56)) (q (w 0x15143c24d7d866e 0x12ac23b8c0c9aff 0x27e46c1c4af1b03 0x19fc3618d8593da) (w 0x5fc0bd81710f36 0x361e0bb86a30f3e 0x22226becd7d0dc5 0x12cc4a64d898b46))))) (q (q (q (q (w 0xbcc48185ed03e2 0x178c19b8921122a 0x9c418a86230baa 0x35ec46984d30f4e) (w 0x240a48ac7430f46 0x248413882f30a06 0x150c3d085ab1222 0x178c3a18337122a)) (q (w 0x1b0a281c3150baa 0x62c0c286a31aca 0x1dc03a867f10ae 0x12442b490380e6) (w 0x25360698ada922b 0x1d7456dc8791479 0x363608a8d389b17 0x362a6c7c2cb1ae9))) (q (q (w 0x2452281c75d0a06 0x24560538245183a 0x6143518d5b0d85 0x5a40b380a70316) (w 0x17458849039206 0xbde19b815905ee 0x34e2588c5ab0f41 0x11ac3cc49d393a6)) (q (w 0x356e06686309a73 0x1e625a7cb4f0d45 0x36466968d8b8972 0x364e05480ad02c9) (w 0x36563d2853d1221 0x19026cbc56f04c2 0xbda6ccc32d065e 0x36241a742f78c1e)))) (q (q (q (w 0x2eca6cec3371b37 0x35fc3d14d9f89e6 0x140c3d58d7f8a42 0x18041e18abc9b43) (w 0x14a44554da38a5a 0x14ec29e87a30f42 0x22ae3cf8da30f4a 0x32642a181c50f41)) (q (w 0xd4a6d2c5210f46 0x1d7419b824b1b12 0x2a941534da78c5e 0x9743208595016e) (w 0x36641258609066e 0xa9e2b78d951b2e 0x36942b384f311a5 0x3652552c56f1b2a))) (q (q (w 0x19042ca85fd1b42 0xa9c5528d991156 0x140c3d5856f0eba 0x1e943168d9c854f) (w 0x22ae1868d9904c2 0x2a9623e8da70f35 0x98432085950bfe 0x365628187ab04ba)) (q (w 0x92c2ff859116c9 0x36543d28aa50c5a 0x1eac3ae83371156 0x307403c48ab8a06) (w 0xdb422383d70222 0x7b42c98c59137a 0x142c0f581e118ce 0x15a42b383c30bf6)))))))))) (q (q (q (q (w 0x27e425541ed8f3e 0x2224314803d0f36 0x7b429585a31256 0x1b8c3ae83370f3e) (w 0xc3428187ab0ade 0x2af42fc83c2807b 0x1eac6cc879f007a 0x17843cc403d8a06)) (q (w 0x111e6ce875c83db 0xf43d2862d061a 0x2cc079403d9156 0xc410781110226) (w 0x190464c8c4911c6 0x1654295852106da 0x368c2ff86010b26 0x142e3cf85030f56))) (q (q (w 0x21f43cd85e112f5 0xcdc285847d0f32 0x142e28187ab0eba 0x21f42f0862d1af1) (w 0xf428587a50f32 0xf63ae82a71156 0xd42153c62912ad 0x142e19b879b0c5e)) (q (w 0x36722fcc01b164d 0x35e2455c6c30626 0x18a4495497b8bc2 0x15bc3ae8d891ae6) (w 0x1d7401e86c30626 0x34b46c5875c807b 0x19040f08c98954b 0x1e7c6d18521108e)))) (q (q (q (w 0x1b8a593c47d0c02 0x1e8a01ec03d154a 0x14f43d28bb30a86 0x2a960e281e10f42) (w 0x1902624c02d012d 0xd4a570cd9915c2 0x92c2854c598c5a 0x300660087a88a17)) (q (w 0x142c4318d8b8c52 0x18fc31c450b8496 0x16e426a89208c7f 0xbe401d815889ab) (w 0x32406684c30242 0xcdc2bc84d50562 0x4863d382710bb6 0x130e12e8a951aad))) (q (w 0xb1c2ff858b0241 0x1d0c19b83531112 0xc44186824b0f56 0x1e6c317890d061e) (w 0x1e9c2ed879b091a 0x243 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271292217673407947080801596536380030198497314),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,119309226336310),(9,10847144907794660253719),(20,7969898747490334834823),(23,954875282531164297),(30,4929155428245936084436877331578912),(38,8707921672960638042284),(62,95668115996815),(63,409860003831472142),(78,95663820357678),(85,12550848575),(127,66498926681891257304948876),(140,85765866643483),(144,2698695098581077331393126899540370267274739743),(158,846779545692643467),(201,64684431138816591129526358),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,2271899778577775211286597128749090),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(223,194621209395299),(231,819750800968704134),(232,579425458483207871248723181735),(233,1035927981128999046),(237,136355885252787),(246,117655999266875),(247,10603716638),(261,96217938968721),(262,1053937981860438154),(263,70729023428980979902242951),(265,38689795628729638756933664),(275,1067467472507117710),(281,33249260347934903160397838),(282,33249260347934903093248014),(314,11289920815357093109778),(320,9003105586046356021395),(321,837769598330101906),(322,1089971177462849682),(323,1089973376486105234),(324,1089973376620322962),(327,37178785752499914044407826),(328,174245177351909003295848051172846326054978),(339,544969643463671840),(349,4612231017210057261081),(371,98416962257043),(372,4243030393119402549274),(379,3570137402807603630151163296604186),(385,6899906541816393212043),(415,1121528814205984976),(416,517963990832963654),(431,76473192009122789901680778),(447,819754099772031030),(456,8597119583838369095820),(460,262466865186225991416331452422),(467,129207784546474),(481,132506990485680),(482,65289816507438526236926088),(498,9335174030106943537182),(499,797207506815770656),(502,1103515515208163498),(504,121510397894802),(508,136355885244596),(516,9335133493863080468661),(522,138553498763357),(528,1089975025887764626),(537,1121521666105204940),(547,601703543487052717188471816224),(549,73146911988722182323912850),(557,3468402267056396263453),(566,1085463728873414798),(568,1121528814205870288),(578,138553566240924),(580,33249260505578484384784401),(581,508960090381475872),(582,67077592064031),(583,517964540790104138),(585,10603978843),(587,3210012722241076453390),(590,309519165554813892500698562607),(594,4169401060405654323217),(603,16242262243),(604,409860003831472150),(606,15705358563),(607,1859799),(608,68723436617776),(609,5131994388025220469589417300713558),(621,4058752127206894788655),(630,302092130261716851470801526863),(631,1139547610761887925),(637,1117020816129196200),(638,1117024664621293736),(641,963872587053506646),(643,4464630029828476837910),(644,53332421574685),(645,544758301347753203735657406496),(646,1117024664621359272),(654,1085497267669303441),(655,13429788193594314162220),(663,12416393279),(664,1135039063399416012),(665,1135039063399415980),(666,626471413208890032881357258924),(667,1135037413930401964),(668,1135039063399170220),(680,2535603294400293739227754827317336),(684,544997684567400495),(696,131949650640955),(697,8633787863964255625246),(704,8744306190573187645482),(711,430846659723621842732498403360),(717,9335156008563756302517),(718,9150688575525389566132),(719,1117027414004367540),(720,1135043461982617785),(751,711637467111596062),(755,123155906691105),(763,1103503417425625244),(764,1049465169229701263),(778,4722915982502626050079),(780,74959230550247482564509726),(792,14351864145614343323654),(793,563012083009683516),(794,2312442300355490579888528234397714),(795,11326598117525976858630),(796,14315123789751604543522),(797,2271889873848535090615370251567138),(798,3187043),(799,10884029392041627942946),(800,963869287847886934),(801,8929066404872709161106),(803,1116976276981891161),(804,80273610948675),(805,14315123807345938333762),(806,3285347),(807,626472622208523650349258932396),(808,711649014735487006),(809,576527279736946713),(810,1139543212648243401),(811,1035908187906162790),(812,1089951383434608754),(813,1080944184179867760),(814,1058449279075721355),(816,1085492869623152855),(817,702641815480746012),(818,4243174525351855054870),(819,1116972981198831736),(820,1053922586415644778),(821,391843406298734618),(825,914281307998478367),(826,1085492869623152852),(843,684627416971264024),(860,76471531802160004332847150),(875,563003285842886688),(876,86869673861150),(891,9335151511563211866284),(892,463044587274601270700449153078),(894,837749804301860922),(895,396364600662482975),(896,80273610948686),(898,16980418748),(900,80273610948698),(901,1008886590141939808),(902,125903880405126),(903,4464548965584940433487),(905,3948067152569081397327),(906,4722915980854969483326),(907,62126165450784),(908,3948026620171965292614),(910,1135006073687965820),(912,1139543212648308937),(918,9335169527061703000269),(919,76473745654662473696542925),(932,126456051916854),(998,1035926881885814886),(1021,1026919683100868776),(1022,15435964527),(1023,60480119693347),(1024,125359158403281),(1025,131956831797359),(1026,4722645736836022140945),(1027,4058747620858488348719),(1028,9150621011627119288416),(1029,1058442130840871051),(1030,1026940026482163865),(1031,4612235519711716819006),(1032,12215238719),(1033,423355959239426062),(1034,4722915984153504366654),(1035,66524144877606),(1036,1026940026280878283),(1037,1058448728514674830),(1038,33249260347934903160397866),(1039,7711315545692685795376),(1040,4722875423716157022240),(1041,1080949679992873053),(1042,1080949679992578107),(1043,10671513742),(1044,8670739917045080899614),(1045,1090003616613032137),(1046,15704998011),(1047,12483739711),(1048,131956831281259),(1049,391843406298734606),(1050,4169432588351288246319),(1051,12483674175),(1052,1094477525801844870),(1053,968374535870169230),(1054,4722861937658837033022),(1055,4464621033075656671270),(1056,1035914783298019358),(1057,4612231016111619637304),(1058,1062978716488294539),(1059,8892375604000980631728),(1060,1139543212648366288),(1061,576493740873744415),(1062,123709018415257),(1063,711625371812421662),(1064,118208171548814),(1065,118208171557017),(1066,36876185524866912287866959),(1067,963850593868234838),(1068,64683988425961073888247894),(1069,8302003194510626160776),(1070,76168193357941247314985006),(1071,55011991514685236757053486),(1072,6752269523437428572296),(1073,576493741612072992),(1074,132506252411081),(1075,8892357580805304320145),(1076,138550948356154),(1077,123157785616442),(1078,16913268865),(1079,15033442394),(1080,707150362641645626),(1081,1134987379708313724),(1082,6862904954082770862138),(1083,1139536065151606984),(1084,1753183),(1085,14362075227),(1086,14362591327),(1087,16980418780),(1088,9335142504913780211913),(1089,7896026205551691227270),(1090,819735405792378934),(1091,792729753295634571),(1092,1117010367546572857),(1093,9150593984536427307062),(1094,1117015865104793657),(1095,4722929496602459209788),(1096,131951999442974),(1097,38690090776634818378260512),(1098,96217939001483),(1099,87421510426771),(1100,102815008759955),(1101,842260551895662682),(1102,1058448728581857446),(1103,788217356300238987),(1104,842269348257251467),(1105,623994626140594960057253593254),(1106,4612095880082298912797),(1107,1062978718233223343),(1108,792729753027223687),(1109,601703543339361671008483762208),(1110,68010231755555856700014646),(1111,1134993976173994014),(1112,9335151509361906786461),(1113,53330005327897),(1114,136353804197974),(1115,9150593984535890436142),(1116,16644833409),(1117,1080992564033478686),(1118,1040432130981970062),(1119,126454441304094),(1120,128653464559646),(1121,138548934582331),(1122,563013182722654270),(1123,1089973374874959933),(1124,1135002774078464046),(1125,1135035759427665981),(1126,11678236735),(1127,783706608773414958),(1128,121508115734677),(1129,126458199400534),(1130,5111781311226231937892171847663784),(1131,116560246309013),(1132,1008892084880662555),(1133,842269899086766219),(1134,4058499894839288782862),(1135,74962293209726508034556072),(1136,131957099716711),(1137,132505715417264),(1138,1062978719844114637),(1139,972861642219094079),(1140,1053965469784858720),(1141,463043982848657011876903919646),(1142,129206173802669),(1143,1135039063399211180),(1144,563016481593032760),(1145,562984042040131613),(1146,4280162597888548659250),(1147,4243215057748501389391),(1148,37783396483988588099002448),(1149,136351858475181),(1150,4722803366122387603485),(1151,833263249520951440),(1152,1035927975893524519),(1153,7895994680899423969297),(1154,4280162592940209168439),(1155,102815008735379),(1156,87421711728787),(1157,65289669010057027776749704),(1158,1835103),(1159,1085489020191482032),(1160,7651246166),(1161,102816753819802),(1162,64684025391511763684540502),(1163,36876185380734129878220847),(1164,6899798441129872670736),(1165,9298275992726473170974),(1166,1094478076094660755),(1167,6789163014883785252999),(1168,8053899350),(1169,9150422813659485626426),(1170,1117021357562339383),(1171,16711041110),(1172,136355750281302),(1173,8053997654),(1174,7651115062),(1175,4058562945234340290574),(1176,38690238436167345779466269),(1177,4464503913093844484121),(1178,6862977020473640075402),(1179,614082943732089349876553842720),(1180,797207506949996576),(1181,851250702478409760),(1182,797207506949963808),(1183,8486322025257252348046),(1184,136349642858551),(1185,576490992094674969),(1186,3800308533151081553942),(1187,9298240006267967611082),(1188,16242229475),(1189,129207784136843),(1190,716158662683549838),(1191,8744333220418295660604),(1192,1008924522420543584),(1193,8892393616199057277072),(1194,129207784038539),(1195,4722911452513108885536),(1196,1139543212648317098),(1197,4722645738485893562397),(1198,1058448728581857422),(1199,517946396499173414),(1200,614090803521065516708879917104),(1201,1139544862318485724),(1202,123153356161078),(1203,16710811702),(1204,4501523521823851372599),(1205,8744333213820420489264),(1206,2040035),(1207,1859767),(1208,3800457151388492054542),(1209,1117027414004408500),(1210,544965794837291033),(1211,4243030392569445408790),(1212,139104060407989),(1213,576521231751929915),(1214,103915594293390),(1215,96218677321870),(1216,4169401061505165950993),(1217,8633913992245169840270),(1218,1139544862318485692),(1219,711637466842644509),(1220,1085497268072218825),(1221,851250702478344224),(1222,118210050646163),(1223,131947905556497),(1224,1135040155125456974),(1225,96218408665137),(1226,1040418383730794526),(1227,131951059410991),(1228,563012083009585200),(1229,1026942225639637192),(1230,1080963428250878096),(1231,74962293209726508034818248),(1232,1103507267595632840),(1233,1026944424662982860),(1234,36573806500493921026777110),(1235,1121521666642092236),(1236,4612235524110098907218),(1237,1026944424528707788),(1238,1049465718582927530),(1239,36876517660835281210138679),(1240,1049399193229639718),(1241,563010433071145022),(1242,1876063),(1243,9150670557827942441133),(1244,16643981407),(1245,80273610948703),(1246,1085492869623087313),(1247,87421510361227),(1248,12214591542),(1249,10201325592),(1250,15101264077),(1251,1117016417008984216),(1252,1094477526070542490),(1253,70727990181595180941410334),(1254,15101296841),(1255,139104060383445),(1256,9335169527061300076717),(1257,64683287283020095793094706),(1258,6899902026121131114550),(1259,252231819058208790),(1260,6457072074813548388382),(1261,64683287310041693490118688),(1262,67623992098848),(1263,38689795687284131098124336),(1264,4538335941879778246681),(1265,4612235507613666000927),(1266,131949650641003),(1267,553960348433203222),(1268,3357699268669660700697),(1269,391843957598208031),(1270,123708816728209),(1271,3800466176732373311510),(1272,36876480672772091640733722),(1273,544969643799281696),(1274,549501284328915006),(1275,8375664084311025746090),(1276,1026944424662892697),(1277,36876296263881448235851818),(1278,134702725243050),(1279,2914864804417272758289),(1280,4464621029226963206169),(1281,139102986313901),(1282,783709904019308590),(1283,4722915973706533027887),(1284,900821639964467334),(1285,83568655515672),(1286,436900847076180000),(1287,436896997308817433),(1288,716157013214765195),(1289,576519582283063358),(1290,28412671625748202878320657),(1291,1121521666105114777),(1292,4722875442959758254112),(1293,7896026202252887867535),(1294,38689205319406831901343773),(1295,1053937981860438171),(1296,56826413405898744144216202),(1297,8966176068551893532811),(1298,38690238350587407987572768),(1299,1049399193229869126),(1300,3579064710501799034897),(1301,8154037394664548139040),(1302,72846451646456524242059469),(1303,3800425643785434161174),(1304,1139513522210095258),(1305,38690238350587407785787421),(1306,4722929486155488100384),(1307,4722915978655342125118),(1308,1139539913106481325),(1309,57128644842754463595454510),(1310,68726859481147),(1311,1139544861982859477),(1312,4722911482202070376473),(1313,544997684231815238),(1314,5571353593511147724826),(1315,9335151509363786260680),(1316,1058449279075868826),(1317,4722875449008146145360),(1318,87421241925767),(1319,4722929493302515032126),(1320,626472622171585122908373622984),(1321,74959009283906837427200087),(1322,4501442453732627988506),(1323,6420178576768980861022),(1324,8633918497494601515146),(1325,5030567472635424364516660964868128),(1326,1139536065151566024),(1327,1139547609687875765),(1328,544999334170386520),(1329,129758144512204),(1330,1139544312227045589),(1331,563003283695075360),(1332,36875595084923771172569119),(1333,3948013104425213616154),(1334,3357699264821437128733),(1335,15101239504),(1336,8929070911221921120426),(1337,544988885387018265),(1338,11677720622),(1339,846779546229530781),(1340,8929066404873044705419),(1341,1022417731398590602),(1342,66498742214450520209424524),(1343,1053937981860438159),(1344,72846488431803294082859040),(1345,810743601982406719),(1346,1085463729074946190),(1347,129207784259722),(1348,626472622208523650349258932401),(1349,4722884457306241327166),(1350,508936997617008665),(1351,563016481593057309),(1352,6752292044734167334958),(1353,1139544860908806301),(1355,7969822195092963901585),(1356,797232803033186448),(1357,9335169527061367455956),(1358,792729753094414482),(1359,4612231017211802476632),(1360,131953610055734),(1361,4722884457307113766974),(1362,626462343903793938560296280150),(1363,76473450479742294387597524),(1364,1117015867252736089),(1365,698105774689484831),(1366,1085496718383251629),(1367,1139543212648267957),(1368,8892393620597372199057),(1369,1139544862049927341),(1370,6494033123002691993736),(1371,38689795687281932074868784),(1372,9335169527061367455961),(1373,76472823227382396752470203),(1374,1139536064882999453),(1375,9335115476166841434269),(1376,990895282651816076),(1377,1139544862318100653),(1378,8892393618398818992328),(1379,4722884455657577889854),(1380,626472622208501129055070486728),(1381,792729752825897095),(1382,64383048328715367900954771),(1383,563016481593065532),(1384,1008927826257715356),(1385,9335137998015148269772),(1386,1117015867454570701),(1387,1094477525197996179),(1388,4612185971318447603792),(1389,117656133681211),(1390,8965964399367460831366),(1391,100615985512595),(1392,626471110239475265143055818838),(1393,9298240006267967250602),(1394,614090803521236669991085342766),(1395,100615985504398),(1396,1139547610225058000),(1397,1139547610761887961),(1398,6715308475241841565725),(1399,100063947743286),(1400,3579091738697908314141),(1401,1139544312226742453),(1402,1058449279075696779),(1403,57128644878783260614418486),(1404,1053942376617959478),(1405,128655075172406),(1406,3579091738698310746141),(1407,846779546028163211),(1408,6715331001493094449206),(1409,6309281903255759478798),(1410,56221765929555001138872352),(1411,563003286044213277),(1412,100063142338614),(1413,1116992766971658265),(1414,1058448728716075162),(1415,94018647244934),(1416,133605024907350),(1417,36574175444404033942659089),(1418,1058448728715903115),(1419,4722875423716425334801),(1420,837769594638655542),(1421,4722875423716425457696),(1422,563016478035976224),(1423,1026944424931295389),(1424,4722645739035112497181),(1425,851283146058317978),(1426,102816485294234),(1427,2821372337204713954132390471024544487310598230),(1428,1139540463198052540),(1429,55011991501149145550733358),(1430,1040428282691272873),(1431,8486322025257252274310),(1432,1139544860908757171),(1433,1139544860908757149),(1434,100063612026934),(1435,75264524660127665212891353),(1436,1085463728604979342),(1437,102815008792718),(1438,103366643761299),(1439,1085497266528559277),(1440,66498447057536491931697290),(1441,36876185524866912287842330),(1442,8670811983991746445447),(1443,3357586662186302021646),(1444,1103514961828012178),(1445,103366643671197),(1446,62125561430030),(1447,529884280718041940091950522400),(1448,1135011021960085660),(1449,1135011021960126620),(1450,98416425255046),(1451,4612231017211601076286),(1452,563012079787966481),(1453,788210208669253766),(1454,968361341193633882),(1455,118208171458695),(1456,576493191117905937),(1457,7932816107608877383704),(1458,614082943732089349876553744416),(1459,9335151502765642449052),(1460,4501487493027436552234),(1461,76171182131347188388020378),(1462,4169459590705384341518),(1463,824246153117778006),(1464,963870386017198219),(1465,8486511180284925698087),(1466,716156463526002778),(1467,716156462922023002),(1468,87421241958547),(1469,4722645739035045396497),(1470,1139531665762648237),(1471,1134973634403524698),(1472,1135040155125456986),(1473,87421711663243),(1474,584378730387581885042152300558),(1475,563012083211026491),(1476,711647911263723535),(1477,131955691233424),(1478,9298212923638247186507),(1479,837768498281513018),(1480,846779545692659851),(1481,28412671625756449282711574),(1482,396364601467789343),(1483,102815008792726),(1484,1085496717980573866),(1485,67707520536664406315245599),(1486,138554572284028),(1487,594267438372170602137740836889),(1488,102266863288378),(1489,100616991817774),(1490,95665162469422),(1491,8929251051358054056050),(1492,8412526042313250930856),(1493,8264979100320718872634),(1494,8412526040113757700186),(1495,96217938968711),(1496,96217938993287),(1497,1139543212648366256),(1498,38690238458685343916318749),(1499,14497218655),(1500,36876480686282890522845210),(1501,576527829895462943),(1502,846779546095444138),(1503,846779546095444141),(1504,4612235524110098858013),(1505,69519950030899164897984651),(1506,4501528034769931788338),(1507,133055739748507),(1508,810742502202261534),(1509,846779546565165203),(1510,9150670557278186635437),(1511,9335169527061367193780),(1512,846779546699489450),(1513,118208171581587),(1514,9298244509318241452204),(1515,851276548451590279),(1516,842260551761551502),(1517,815247750492995727),(1518,8892118868581690892434),(1519,810742502202212376),(1520,38689205319407381053177873),(1521,1013422628717961364),(1522,1058471269039947914),(1523,102816753819818),(1524,101716571013289),(1525,32342566113845914739662862),(1526,41875590571869138056984573562346528794),(1527,133053121708095),(1528,76473487157030168680571050),(1529,788223404620783751),(1530,9335169526511208620205),(1531,1139539913509134509),(1532,1139539913509036205),(1533,788217356300238983),(1534,842269349196808334),(1535,788217355763310608),(1536,8302025742745332547670),(1537,824254950485901447),(1538,8264857502583775559738),(1539,14429921343),(1540,9298280541963685331113),(1541,34760196392146287500435482),(1542,1026944424327389329),(1543,1058470170803527855),(1544,4612235510914348630042),(1545,12214550591),(1546,76168082596386720312918048),(1547,9298248963432396005392),(1548,544999332492337208),(1549,977351496004698168),(1550,96768768532615),(1551,1135030815652741276),(1552,963870387493060671),(1553,1139547611231781052),(1554,1053941280395296874),(1555,819711762869313590),(1556,1139513522210095274),(1557,846779546028318867),(1558,6789099961190064480392),(1559,102815008669835),(1560,806231754809622662),(1561,9335115476167445512380),(1562,100065759191064),(1563,138550679928895),(1564,8412526040113959207050),(1565,1058470169796796554),(1566,819754099772031039),(1567,1085496717980590253),(1568,4722875446807511826479),(1569,138549069307934),(1570,8302030238648714092574),(1571,70729023428980979902275750),(1572,7674750854955567030414),(1573,8892141388778314014750),(1574,7969898747490334834833),(1575,133051511169054),(1576,1121528814205984944),(1577,824239005419749462),(1578,4722884455656772460606),(1579,1139547610761617589),(1580,508940846511816736),(1581,8892357587952868196564),(1582,5829869268257387700254),(1583,9335174030110702182621),(1584,941344690761965702),(1585,1085492869622997145),(1586,127004197142558),(1587,128104850071694),(1588,529894558580072327507948527762),(1589,56523849896095909200216214),(1590,56524034363536646295732371),(1591,842269899086880907),(1592,842264950210781318),(1593,6936818041062713122950),(1594,117659958689855),(1595,36874525164759746403885085),(1596,7969822201690302128264),(1597,819684822149750799),(1598,4722803366122320429085),(1599,716156463526002742),(1600,68723436552224),(1601,517963990832963606),(1602,87421443252359),(1603,563017031415988284),(1604,4501415429385480650778),(1605,4501419935184466886730),(1606,495422350444281870),(1607,4464548966684519170080),(1608,36876480686282340498366493),(1609,72846488431799445792161824),(1610,4722803382617142657056),(1611,1134986279256858705),(1612,8744810635517526139046),(1613,98967590600782),(1614,14027415690),(1615,1925349),(1616,16175112368),(1617,1135033558256771143),(1618,1035927975088218151),(1619,100615985537171),(1620,792729752087707787),(1621,614061785242710218238216101920),(1622,96217939026059),(1623,100615985512601),(1624,6752296548333794738314),(1625,1008885488952279121),(1626,4501523517975896342554),(1627,100615985414279),(1628,623969536834336478325738504222),(1629,549472143847800858),(1630,9298240006267967209642),(1631,9150675058121249792105),(1632,564555066033151200969620537478),(1633,1116991675178483832),(1634,824246153319178382),(1635,8265105178570498179094),(1636,9298249001915302977622),(1637,711654513434615946),(1638,1058442681200779430),(1639,711653962940539014),(1640,6789226075725204103318),(1641,846779546229465235),(1642,4612231017210325729309),(1643,1139543211641372845),(1644,76473708765689468830515373),(1645,100616991588398),(1646,8412728729038313152669),(1647,36573806464478319221088278),(1648,100616991866926),(1649,711654513434509447),(1650,124806650757288),(1651,8412557571359201657000),(1652,68915413320611904489603206),(1653,1089950282312196177),(1654,4501523526773063172146),(1655,9298249016208954138736),(1656,1089956880120168541),(1657,9150675031733708955702),(1658,513440046414766103),(1659,1058449279075877039),(1660,1089995916138832007),(1661,4612194984015260254237),(1662,4722803383716721328157),(1663,6789226075724801294471),(1664,8929246549407895470222),(1665,788223404419457159),(1666,128658296397871),(1667,5030592243526353851597226603413536),(1668,102266259095598),(1669,52896334436872588398510110),(1670,8670987630975357599883),(1671,1103514963841310900),(1672,56219293827138005125226554),(1673,53199193135121246081597470),(1674,76169300347255247863120028),(1675,8929260077249945337914),(1676,1089933785140699151),(1677,128655343706227),(1678,963853886832238615),(1679,4501550550019692281918),(1680,8264843986837359870045),(1681,1008905284121591904),(1682,47153494062834282639663137),(1683,684626314707345437),(1684,66498447197157976588845200),(1685,711654509138894875),(1686,963870386016215063),(1687,564555065922452710034360025104),(1688,9150620988537844391975),(1689,1008876693463351355),(1690,33249260460538089728892942),(1691,31133308234819161901359135),(1692,963839045975851037),(1693,4722645739035649351697),(1694,4722875423716425531439),(1695,6309281903255759478822),(1696,355810761995763743),(1697,4722915978655341985839),(1698,1294399),(1699,941344690694856838),(1700,15704383535),(1701,1080965627274182828),(1702,16644964481),(1703,1035914785915191329),(1704,9150688561780017922200),(1705,1085463728873529489),(1706,3800452665383265624078),(1708,64683398121143515860746326),(1709,963137299869344482792256454666),(1710,117655999504470),(1711,8744598960837414461610),(1712,842269348257308817),(1713,846779546430816403),(1714,87421711753363),(1715,96217939001489),(1716,963817603216957467),(1717,1058442681200525451),(1718,87421711687819),(1719,64683988425961073888280662),(1720,97315168149536),(1721,576493741612138528),(1722,68723436617760),(1723,8892294512816187367510),(1724,576527829895462971),(1725,133605024981078),(1726,64683361069996390631301170),(1727,9335137999113719504982),(1728,8412728726288996737169),(1729,1026944424595398801),(1730,1026944420635943057),(1731,117653515804703),(1732,1094492369409720377),(1733,8302025742745332621398),(1734,698125016478736434),(1735,563016477834666016),(1736,64684246648819917443563551),(1737,12013789331),(1740,9335016375532414804054),(1741,601703543339235547127562600480),(1743,9335137998015349260457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c1308aaf0c81 0x130c29f85450f4a 0x13562ed8d788987 0x130c6c58a958f4e) (w 0x1eac090878510fa 0xbda090c50b0dc6 0x150c3d042f79ad2 0xbde17b875c8987)) (q (w 0x22241a985530b79 0x1e842d286090f52 0xcdc6bf87a50a7a 0x162c3ae85030f56) (w 0x140c3d585ff0c02 0x35f217bc2f7061a 0x1d0c3d382710bb6 0x165c593450b8eba))) (q (q (w 0x1e6c3d487a50b32 0x2a5431786290c5a 0x1d7428187ab0bfe 0x48417b850b061a) (w 0x1b8c281875d10fa 0xc4c63b4121807a 0x1b8c19b81210d86 0xf43d382710bb6)) (q (w 0x142a090c75d0e86 0x168c28542f7888e 0xbde17b86290f52 0xa2405680a50299) (w 0xa242c185fe8513 0xbdc18683130d86 0x140c3d5875d0242 0x9c401e87a68243)))) (q (q (q (w 0xf63a1875d04de 0x34b416483370559 0x48435187430dc6 0x29a2090c75d007a) (w 0x1b8c19b87990bc2 0xbde27a88468513 0x334318803b05f1 0xcdc0ab81590192)) (q (w 0x18e401dc1250bc2 0x1c0c3ce8775058e 0xf7462442c78e86 0x95412b867f0f4a) (w 0x56401d805d0c72 0xcdc381879d0eea 0xb1c1a9824b024a 0x11f43cc879b0c5e))) (q (q (w 0xc4c18786c3157a 0xcdc3cf82890622 0x364443e86e30e86 0x1eac3ae803d0242) (w 0x2b8201dc6e30a06 0xea01ec25b04be 0x186a01dc6e31b0e 0x9c43d383371af6)) (q (w 0x21ec3ae85e10e86 0x2cc0a641218f32 0x1d455288571b32 0x7c4122824100ee) (w 0xcdc17a82f3022a 0xf9c3d587990bc2 0x1d74281803b0242 0x59c06988588243))))) (q (q (q (q (w 0x48430d425582ca 0xcdc3cc85e110f6 0x1d7419b8b4f0eba 0x10e425541218e86) (w 0x1e94163c6750513 0x18a4316879b0f52 0x532179c79f0c5e 0xd3217ac0b71b1a)) (q (w 0x9c417a86a30592 0x1e9c6cc86410bb6 0x92c01e825b04be 0x240c33f82f3066e) (w 0x25345d88d58807b 0xbe648a816685eb 0x240c33f80730416 0xec1798121007a))) (q (q (w 0x1d743a185030f56 0x1d40938856807b 0x4865d882f504aa 0xcdc49e42558076) (w 0x1a8c16482f305eb 0xf9e0db895e85e7 0x35ba17cc2f902d1 0x111e0b28169024e)) (q (w 0x532285c5db1a65 0x215c22381270142 0xbcc17c807700ea 0xc3401d874304aa) (w 0x54a12ac75d007a 0x303404682f38802 0x1e6c223c4ab095a 0x1e7c09086a3031e)))) (q (q (q (w 0x1cc17c89030cfe 0xc3412a89030cfe 0x19fa01ec03b007a 0xcdc174425596c2) (w 0x1d7401e89da85d3 0x30043cd42f98496 0xbe617c862f0c52 0x12ac256843b1819)) (q (w 0x19fc2c1c79b0aa7 0x1e7c17c89030312 0xbe601e86c30076 0x1a8c16481810695) (w 0x1d0c19b824b05f2 0x1d7401e86c30626 0x216612c886285f3 0x83c19881ab03a5))) (q (q (w 0x22aa107c2251932 0x274a43dc75d007a 0x21ec3d385db04e2 0xf436183130e86) (w 0x170c2b3487b8eba 0x258c10745f58bea 0x83e2d285f50bf6 0x17fc2cb85c518b5)) (q (w 0x1e6c3d487a5041e 0x1e7c31786290c5a 0xbe401e85030f56 0x19fc2c186a2841f) (w 0x21ec48181810312 0x1b0c01d879f041e 0x2134634403d807a 0x82c1ed8167014e)))))) (q (q (q (q (q (w 0x140c3d5879f10ee 0x83e01d8073007a 0x21dc4868cfd0f35 0x1e7c2b483c30782) (w 0x205217cc6c308c2 0xcdc49389210bb6 0x63c17a45838b72 0x484351847d0f36)) (q (w 0x16940e885cc85eb 0x326424f8aa909ea 0xf0c2f985210a5a 0x1e7c55e846111c6) (w 0x11f43cd818f121a 0x48435182c905ea 0x1eac01d803d0e86 0x341a0e8c75d0a06))) (q (q (w 0x1a8c3cd818f121a 0x248429e850a85eb 0x1e9417a85b9124e 0x1d7423e812103a2) (w 0x118401d85030f56 0x31f43cd403b807a 0x1d7401d86c3066e 0x83c12a41218496)) (q (w 0xec361824b0242 0x23f43cd41218eba 0xec3618313066e 0x19fa0e8c8890eba) (w 0x22240e8820f1a76 0xec3618313066e 0x1c543d141d18eba 0x248417c85db0a42)))) (q (q (q (w 0xcdc2c187a5124e 0x1d7401e85030f56 0x24340e885b90242 0x21643d242558076) (w 0x614189879f05ee 0x11d4107867f0d86 0x4840e8825510ee 0x1eac3ae879f0076)) (q (w 0x1e9201dc03d0a06 0x18b43cd87a918be 0x1e7c01d862f0c52 0xee01e85030f56) (w 0xf6393854d0f09 0x48601d83370c36 0x15a447183af06d9 0x83e56d87aa83a3))) (q (q (w 0xebc1d883910ad9 0x12bc25689a70886 0x93c3d2867f07be 0x9563cf824b04a2) (w 0x1d7401d803d041d 0x83e2a58b10807b 0x269a064c0c91ab5 0xbd625684af08f6)) (q (w 0x48217bc17f0dc5 0x1d743cd862f121a 0x17fa090c75d03da 0x14842b442f98b26) (w 0x152c3148d788723 0x19fc1ef83908a07 0x92c128824f0f4a 0x18a419b87a3069a))))) (q (q (q (q (w 0x25c1c788768a17 0x1e7c02e84af095a 0x1e9433f83df12e2 0xd341258251049e) (w 0x18a419b850b03ea 0x19d43d241f58a06 0x164c117879f04a2 0x9c417787a70bfe)) (q (w 0xc340de854b066e 0x7d418986c308fa 0x8be1ef84ac83eb 0x7d60de81f5102d) (w 0x22240fa82711221 0x1c9c01e81210f52 0xbbe3ae87430076 0x142a281c3370699))) (q (q (w 0x222419b82ef122e 0x1c9c01e81210f52 0x1e9a285c75d0076 0x18f40da85ab0af2) (w 0x1e7440b81b90c72 0x17fc2c587a10e06 0x1b8a0dac47d03ea 0x21e46bc41b99a5a)) (q (w 0x1b0c17781b50a8e 0xc341888313061e 0x1d7444486290a16 0xf401d87270e86) (w 0x7420dac7a90242 0xf7c33f41d187fa 0xd2c3cf818b15d2 0xbbe2d181b483eb)))) (q (q (q (w 0x2b0430285990179 0x10e45f183ad0756 0xbd425589a70886 0xc3418986c308fa) (w 0x318c52e434b8f3e 0x7d4351450b8886 0x140c31687a50a16 0x1c9c12a83370f3e)) (q (w 0x11f44e941f58696 0xb2435184430956 0x1e9c138834b03ea 0xec3a1875d05de) (w 0x7b40da8121007a 0x119c567403b8eba 0x88428a403d862a 0xf5c4334121842a))) (q (q (w 0x99c1328640836b 0xec2d988d283db 0xa7c14d85fc83eb 0xbbe06a885684ab) (w 0x15621a5c3dd1311 0x6dc69f45038a32 0x13c41ee856a8a17 0x160e2758c408ab3)) (q (w 0x20521a5c34b157d 0x2a3c36145f5866e 0x1c0e2d4803a8c7b 0x1e76290852707c5) (w 0x18a419b81f50c35 0x16bc3d385db0f52 0xdb20fac03b0eba 0x1c0c0fa485989f2))))))) (q (q (q (q (q (q (w 0x1c0e023839c83eb 0x12aa0fac87903e9 0x12b41ea8867934e 0x21ec1ed887690f7) (w 0x62c351487b95d2 0x11dc4de82f490fb 0x23f616b8c789157 0x213248ac0470241)) (q (w 0x614361491787b6 0x20c447087dc924f 0x2386165834e9063 0x24f63f485450f25) (w 0x25c62e885d30f69 0x9d24e9c5cf0f71 0x119c3dd46378c6e 0x18441949db8ff2))) (q (q (w 0x2a56137881694d3 0x1d12552c1f917a9 0x93c4ab4abf8dae 0x4f6101813c9583) (w 0xcd256dc0c11905 0x2b86183830b042e 0x2f12574c5471545 0xd6c2094b118b1a)) (q (w 0x27c31b4b2786ae 0x16ac420409f832a 0x351430d46378dde 0x119c2e985ee9083) (w 0x274e2e989d2969f 0x2d862e885cf0fd1 0x201a5f1c3210d81 0x19ac3ab480786de)))) (q (q (q (w 0x31261028d029803 0x31a63fb85d90f79 0x31de2a2853b0f21 0x1a2a63ec8310c35) (w 0x263e4c7867d078e 0x1e324e9c9d318d1 0x32662a68c698a96 0x31a267ec41b0f75)) (q (w 0x1e1a503c61b140e 0x127c25184670792 0x7e412d824498d3 0x31ee63d86da9a07) (w 0x2c2e4a08b0b0d35 0x102c69680c70d29 0x1a842a286ac9a0f 0x34ee19d86989a67))) (q (q (w 0x24ba61cc00b1871 0x2c09a492f83e2 0x17743f44d3f801a 0x341430d4d578bb2) (w 0x355c32e86589ab3 0x152c1194d5b8bb2 0x27ae16589ea8467 0x35a63f885210fd5)) (q (w 0x151c37785210dd9 0x11a464a4d6f8a82 0x2a2c3fa4d7b8d9a 0x208616588209afb) (w 0xc126bfc5dd0f85 0x1f545d34b039606 0x362e4198750974f 0x1e3a4efc25113bd))))) (q (q (q (q (w 0x335a6c6c7870bba 0x15043c84d918652 0xb2c33b4d958a9a 0xd3c1278d978d1e) (w 0x13e42b54d9986a2 0x36862eb87ee9b3b 0x326c3c682671b3d 0x15346a4854b1b2a)) (q (w 0x233e19d88ce9b47 0x1c9439b88f70e61 0x284c3764da58e52 0x28c20380be9b4f) (w 0x1fcc23387b69b53 0x1a4423386809b57 0x36be1d483e09b5b 0x4d22efc5df0de9))) (q (q (w 0x46c3db4db18086 0x18c432f4db38d9e 0x1fec61c830a8c63 0x36d62e787a68cbf) (w 0x1bca18cc319069d 0x1e6a6dbc6db11c2 0xc845674db98c5e 0x36f61b784da9b77)) (q (w 0x1baa5e2c60f1789 0xcbc66b4dbf98ca 0x37062ea87bc99af 0x132626484c50b75) (w 0x16ee3cc80d10e89 0x279a6e1c1f11919 0x27ca4f3c49f08a2 0x11a43684dc58bd2)))) (q (q (q (w 0x1ed42eb87b89b8f 0x4bc0c94d579aae 0x53e02a814e8327 0x338a6e4c41b0dad) (w 0x106c6bd4ce38006 0x19626e5c7eb0f6a 0x28c26e6c7091516 0x34ba6e7c00b19ce)) (q (w 0x186a697c007001a 0x15c0a54dd193a6 0x53e197814e9ba7 0x375605b832d0299) (w 0x2a5a6e0c5e11b81 0x18a44104a9785b6 0x2aae55583069043 0x375e097812d0e15))) (q (q (w 0x205a6ecc5e10f59 0x19ba6edc6eb037a 0x19426eec1890322 0x355c30d4ddf81aa) (w 0x1ef42ee87ec9bc3 0x106c2e0497192e2 0x42a6f1c62f0596 0x1f9a6f2c3fd080a)) (q (w 0x2be43a249e593ca 0x1fcc2e987b695f3 0x36403781609bcf 0xc9c1918bc882c3) (w 0x37ae400814a9bd3 0x1e526f6c3230c81 0x330a6f7c7410596 0x198a6f8c37f0596)))))) (q (q (q (q (q (w 0x37ce0058007001a 0x196a508c1291421 0x37d60058007001a 0x15f26fbc1890d81) (w 0x1b926fcc27107d2 0x8945ea4dfb8bc2 0x119c3da4dfd8ace 0x88c0a54dff8fda)) (q (w 0x85461c4e018666 0x1e8a702c1e71c07 0x1fb2703c7a70bae 0xdbc37f4e098bae) (w 0x17743dd4e0b8836 0x17743d94e0d8fd6 0x174437a4e0f8fba 0x176c3784e118dda))) (q (q (w 0x21a66e088689c27 0x1c726e0cdfb0db9 0x1fda6fdcb8f0baa 0x1db270ac5db0baa) (w 0x385670a87710b9e 0x1eca70bc5d30d01 0x385c3484e198ba6 0x386e2e987b09c2f)) (q (w 0x1e8a577caef0ead 0x63c3574dcb9b96 0x17642f0876c9c3b 0x1d7c2ed87b89c3f) (w 0x63c34a4e219c3e 0x178434e4e2382fe 0x17643584e258d4a 0x178439e4e278d4a)))) (q (q (q (w 0x10744f34e298e8a 0x2eb24f3c0c50c36 0x389c30d4bad801a 0x37d63e98df49c57) (w 0x1e52716c36f0fbd 0x2d0a717c6a1084a 0x1ec45d64b438bba 0x38c6212876e975b)) (q (w 0xf2434784250cd9 0x38be24f84a11c5e 0x19ba697c6851a5d 0x6366938693031a) (w 0x1fe205ec0a50179 0x1a72693c6b5084a 0x11cc3694e319c62 0x127c2338c969c67))) (q (q (w 0x26046d54c978946 0x119c6934dab9b5a 0x10743d54d279c5e 0x38cc3fc4e358d6a) (w 0x349e6938c969c67 0xc226e5c5471b95 0x14840264e378256 0x38e62d98802809b)) (q (w 0x2d865b08e090fed 0x28d63d98a350fc9 0x36b43de864718d1 0x2952323ce2f1a4e) (w 0x1ef252ac467024a 0x1a32634c771024a 0x1fba693c7930792 0x1c674448b8916))))) (q (q (q (q (w 0x17843c34ce98016 0x15c43b54dad8eb6 0x1dbc5cf87668ae3 0x2eae5d5875e973f) (w 0x186a704c4f317a9 0x2a2c3db4e2f9c2a 0x173c38e4e3b8fde 0x37ce3648df29c7b)) (q (w 0x2f3a71fc8031ba1 0xeac1134e418b52 0x2932113c5330a62 0x11cc567453181d2) (w 0x2e7e5cf869c8a67 0x24404a838b0069 0x21cc19b8b569c87 0x391632c86670dfa))) (q (q (w 0x1e52723c12902c9 0x1a32724c68f00c6 0x546a34d199a32 0x36a61528da89a8f) (w 0x2d8a62ec15f18b9 0xaa46834b6381ba 0x229619b88a49a0f 0x10226aac4951aa9)) (q (w 0x124438c44098536 0x2bc62438af08e33 0x28b25b4c5dd16d1 0x2a46694a2d86d2) (w 0x12262a6848899a7 0x201269bc4951a6d 0x152440348058676 0x237e65088de900f)))) (q (q (q (w 0x31b266cc1af19b1 0x17644d74c6d8262 0x68626381a0935f 0x387a263c54d13bd) (w 0xcec56049df9ab6 0x8ce1a182329583 0x20826adc5491b79 0x17646fc48218686)) (q (w 0x37e631385be9b7b 0x16f2725c33b0699 0xce44ab4e4d8c3a 0x2e4e24c8b929c9f) (w 0x33b2332c4870cc9 0x7bc6db4e518bae 0xa4626482909b6f 0x2264c5cf101d))) (q (q (w 0x121c5454001892a 0x12560538c5c890f 0x25da407c36518c5 0x18845a74977866e) (w 0x2d0e2488b428c43 0x2b02263c62d098d 0x183c2a84ac18c52 0x2d3e3148e4e8aa3)) (q (w 0x2e4a0e8cca103a1 0x5cc5a34347868e 0x3a4072819a82e7 0x1a04234866e98bb) (w 0x393e10d8c3898c7 0x348442b8bb90cb1 0x4cc08a849b1136 0xd841d4899e9ca7)))))))) (q (q (q (q (q (q (q (w 0x18042fe84030906 0x13a42b64e558366 0x395672a8bce9caf 0x1f02427c84f0dd5) (w 0x17843404e598b66 0x18c6aa4e5b8cf2 0x397e6b6870a9cbb 0x112265fccbf0b81)) (q (w 0xf8c730c4af14de 0x248c3ae4e63938e 0x399618b8cd49247 0x399e3af846b0d7d) (w 0xbce23b82f30955 0x1b9434081750d49 0x1bd40b686d49cd3 0x39ae4fc84ae82db))) (q (q (w 0x39b6255843b0ce9 0x1eca737c5b30fc1 0x39c62088c8306de 0x3552739ce210c35) (w 0x2c9c3ba4e758796 0x39de1128cbc964f 0x39e63d1841f0d59 0x39ee365811d0f65)) (q (w 0x67273ec30102d5 0x3545104e7f84fa 0x12946774a218586 0x12966d58c19182e) (w 0x1dac33c89810ec1 0x14f451a4dab866e 0x1d7420d87609d03 0x1f7c2a487908ebb)))) (q (q (q (w 0x17d43f147fd8ffa 0x3a0e3b787f10beb 0x1ad2742c41b1905 0x35e43b74e878b1a) (w 0x1fa42a187e09d13 0x1fb42a187e49d17 0x130e26187a29d1b 0x1e2246ac8d511bd)) (q (w 0x1e5a747c7c10a92 0x31840894e918a92 0x106c3d54c61895e 0x150c3b34e938f96) (w 0x150c3664e958ed2 0x150c3da4e978d96 0x173c3f94e998f66 0x119c3d94e9b8fde))) (q (q (w 0x1d8458986789d3b 0x119c2a84b138d3a 0x356404e4e9f8f66 0x3a862a2878c9ab3) (w 0x1eda748ce910fc9 0x1eca751c79111ee 0x1d9a752c7670bc2 0x1f02753c76b0a7a)) (q (w 0x902754c7c50a7a 0x106c6914c47988e 0x1b72755c6411986 0x176c3b74e139c26) (w 0x1d763ae876e9d5b 0x1b92757c4690f75 0x2d0a758cd2b0232 0x7e461c4eb3823a))))) (q (q (q (q (w 0x1dbc589876a9d6b 0x1d9c54f876c9627 0x211275bc7710ed6 0x1b46b54eb98a32) (w 0x3af60cd8cbc9d77 0x355210cc2191c85 0x20543f14e43878e 0x3b0616a87169d7f)) (q (w 0x2b92761c2d50d2d 0x34ec24d833b05aa 0x4c456f4ae59c7e 0x200c41b8e2e9d8b) (w 0x30be03a8c2e9d8f 0x126c55484a51d86 0x260400744a595ca 0x3b2e0958e529d93))) (q (q (w 0x1294039861302ce 0xb0a252cd4515ca 0x31b613e80e518da 0x37e460b898119dd) (w 0x4c4162816b00e6 0x7bc2528c6d01ca 0x2b9424d8aa9067a 0x305e0c88bfe894b)) (q (w 0x4cc766c18f0d2d 0x3b147118c1702ce 0x8145b54ecf9c46 0x3b464a48dd11062) (w 0x20c41028ae31539 0x3b464a48ed11ba2 0x32f4769c2251679 0x374441882050a22)))) (q (q (q (w 0x252476784a51da2 0x329c72244a595ca 0x7bc51986bf1ada 0x185c19e87711626) (w 0x129424d8aa9066e 0x2b9618a86209467 0x2c4e3f98cef0f6e 0x28cc75b861b1d02)) (q (w 0x129470a849b1552 0x37460c7869c9467 0x63c30d853d0d55 0x28cc70e8dd1066e) (w 0x2802252c4a51c2a 0x16bc2524a3385aa 0x39160978c14894b 0x195a252c5b50949))) (q (q (w 0x592768c65b0a7a 0x233a76ac8cd0266 0x233406d8ed51132 0x195c54f88729dab) (w 0x36c63688a10cb2 0x2a7e76a8d450a5e 0x3b5e63688a10cb5 0x14bc19e81ef01b6)) (q (w 0x2a7e2528ed5153e 0x3b6606d8c1702d1 0x126c2da833b116d 0x3b7619d87349db7) (w 0x36c63688a118a5 0x106c76d833d03de 0x2a7e252852f153e 0x32e63758cb90de1)))))) (q (q (q (q (q (w 0x2daa71fca9f1c7d 0x2a7c30d4b6b9296 0x3b62740ce8113a6 0x5fc65c8edf9132) (w 0x32e671f84a51d02 0x196a5b5c20316d5 0x8142888cbd1da6 0x3a6c5b5cc7d16d6)) (q (w 0x2a7c4a48e3f1972 0x24b42e78e9298fb 0x16d43d04cb98b6a 0xaa465c4e818a7a) (w 0x32e4740861a9973 0x32e45b5849b0836 0x2a7c63e841b1c7e 0x2a7e2d7849b1292))) (q (q (w 0x9644b04b6b9d8e 0x258606d820b0cf2 0xcdc3b5833d03de 0x1f9474f87e098fb) (w 0x31f470a861b0a7a 0x2c4c2528a9f16d6 0x7d2252ca9f1d6e 0x2dae20d8b138b6a)) (q (w 0x12962d78a9f094a 0x1cc427586531a75 0x194e76d8ed50676 0x2a7e18483291b9d) (w 0x1d418582bd0491 0x31f610188a10266 0x1a5c7618a010cad 0x3b2263ecc7d1d8a)))) (q (q (q (w 0x36c63688a10416 0xcf40f78c7d0a5e 0x31b4450885698fb 0x106c554852f01b6) (w 0x3b3a65cc5b50936 0x32e463e8e3f9dbe 0x194e329833d03de 0xcdc34e82d5173d)) (q (w 0x36c1058daa973f 0x7bc41b849b173e 0x38c25cfc653067a 0xcf40f7833712c2) (w 0x3b6409386be92c3 0x2e7c6e88189195e 0x20dc19e81ef12c2 0x196a329c3370ca6))) (q (q (w 0x196a4b0c0e5185e 0x7bc4b088a1120e 0x1dac19d833d0e6a 0x373a329c3370ca6) (w 0x193a483ca9f03fe 0x9fc0ce865d03fe 0xc24183827d04ee 0xb54715464f8656)) (q (w 0x27440185af0e2e 0x121c3f049618ca6 0xcac5a544878f66 0x63c7118693153f) (w 0x258625289610312 0x37825cfcdc30615 0x9444c583090412 0x194c2d7809d1006))))) (q (q (q (q (w 0xc1c13e8dcc985f 0x16bc04e82511316 0xc1c13e819a98fb 0x30bc63e4dab8612) (w 0x1452617c6531006 0x200c30d8d570a06 0x121c024804b013a 0x30bc32988030b5e)) (q (w 0x19642ec8e52890f 0x4c444d812b0b6a 0x2f2c2858a2098fb 0x4d6128813504fa) (w 0x4d409689df10e1 0x27438b861b058a 0x31f44c585af05da 0x121c04e82510b5e))) (q (q (w 0x25843298803185e 0x1e4c2ec8786826b 0xbbe07182ee890f 0x1294657864f0d6d) (w 0x4d40bf818912c2 0x4cc09786b68a17 0x258606d8dde8c9f 0x277e098812b0cc5)) (q (w 0x277c35b812d0ca1 0x6240bf850b0c9e 0x16bc71d4135826a 0x4d609a88030ca6) (w 0x1c22285c5d70fcd 0x127a510c6fd0bc2 0x2cc0844bab9756 0x31f62d78e20985f)))) (q (q (q (w 0x194c09a88030c36 0x370456f8a20826b 0x19444b081649b87 0x36c3494dcd8d2e) (w 0x10c0b48dcf8252 0x133c4834ddf9b82 0x80c68685110382 0x1ff430d8d57120f)) (q (w 0x80c185827f1292 0x38ae1e38dac9bc3 0x15742ab824b1d71 0x15762d78e128aaf) (w 0x3a9471584eb0aad 0x37843fe861b105a 0x155e09a8653094a 0x145a6f0c6530c35))) (q (q (w 0x12c2d78d571292 0x1ff46f08e2b8092 0xb1466845578aae 0xc34194834f001a) (w 0x9f46d582ef1462 0xbbe42b86a30f3e 0x3346102827d0615 0x1556251855506a5)) (q (w 0x19626f0c7fd1bc1 0x38ee38485d90b5e 0x3344729c5af1aad 0x4d46f08e3b18fa) (w 0x3b4430d4e818aae 0x16d444987a09d3f 0x20543d986cb08d2 0x194c2ab8e9f025a))))))) (q (q (q (q (q (q (w 0x84c3c648939d02 0x194c449881516d6 0x15562aa861a8427 0x340e08be90585) (w 0x14441928329099e 0x25246ab8205167a 0x194e05380ad0b5e 0x3a041098e3b18fa)) (q (w 0x84e09a84a50aae 0x155e0c4817f0d6d 0xcac09e817f1b99 0x3b3c76f80f50aae) (w 0x38ee0bf86e09127 0x3732740c17f0dd5 0xcac6d54dcd831e 0x3b7c09785569d3f))) (q (q (w 0x5fc3284eb79d9e 0x3b0e2ab812d1d73 0x31f2763ced91d99 0x5fc2ae4e3f9c7e) (w 0x370a2aec0091126 0x155c2ae8e9f02fe 0x3adc0bf8dde8abb 0x3b0c63e48938276)) (q (w 0x155c07a855d1126 0x84c6f08e3f1c46 0x15c2109c135094a 0x1576715865b0ca6) (w 0x142a329c02d0125 0x9fc4a487ef120e 0x142e2b882030616 0x33443f385af1b41)))) (q (q (q (w 0x378428585710cb6 0x142e1098135094a 0x1294285855d1bc1 0x205209ac213026a) (w 0x1f8c3f887390676 0x16bc3fa4213826a 0x36c5548665094b 0x2284285c7a90182)) (q (w 0x126c19e86f30b6a 0x1fc43f1853d0c36 0x4d43dd8213026a 0x1e540398caa8abb) (w 0x394297816b1552 0xcf437985b518da 0x199c332c61b0936 0x1fc43f1853d0aba))) (q (q (w 0x4d47418213026a 0x157603a883a8427 0x12963dd85d90949 0x1fd2109c213026a) (w 0x17842ec876f1446 0x1eea41dc7bb1c1a 0x3afa449c76f0bc2 0x1fc409986f3067a)) (q (w 0x1dba483c213026a 0x4d43f889070bea 0x4c45dd86f28beb 0x199c3f887e30a7a) (w 0x3a0c10981350bea 0x4cc3334213826a 0x129410945f58262 0x35b43334213826a))))) (q (q (q (q (w 0x1b4c34786f3194e 0x84c0c4819102fe 0x372c68f4135826a 0x2a2a109ca5b0676) (w 0x1aec3688e970676 0xcec57444a588d2 0x129439487b50f72 0x84e44a85af0426)) (q (w 0xc2c1848b9916a1 0x2524109820912b2 0x163c39242138b5e 0x356424d833b116e) (w 0x133c1f08564894b 0x2c1b28369099a 0x31bc181897f04ba 0x35b4252820300ea))) (q (q (w 0x129624d81350426 0x129410489590c8d 0x84c6578d6d1292 0x1b82109c1350b5e) (w 0x1bc420d84a591ee 0x84c37586e50dc6 0x3452109c5b50b5e 0x256418583091732)) (q (w 0x2ee4261458f8412 0x3a5c234811b0c8f 0x163c19e861b1d16 0x16022c7c5af1292) (w 0x23346ac48b783e2 0xcac09e490782aa 0x106c24f84671d1a 0x241e4838bbb0986)))) (q (q (q (w 0x27464c815514ad 0x912511c155119a 0x133c0058a2304c2 0x14444aa8b990606) (w 0x4d42c789070412 0xc0e2d789490426 0x1e1a2c7ce990c35 0xc0c3d9833d146e)) (q (w 0x1b423642138426 0x84e2da82128607 0x1ef436284151b75 0xcec51d849e920f) (w 0x186c511cedb1b56 0x11a43654a3b8426 0x106c51a8c951d3e 0x16d451d854b0f42))) (q (q (w 0x288e1098a23013a 0x127c2338adf10e5 0x7bc65c833d03de 0x2b7c6904a35867a) (w 0x7bc74f849b093e 0x288c1098a35067a 0x28d465c8d44946b 0x6741854a359446)) (q (w 0x3a3251dccd1040a 0x186a52bc61b144a 0x295c20d8a5b8986 0x195c2a1866894af) (w 0x1b4474b8a8a95d3 0x28ec51a849f08d2 0x295c74f8a230426 0x288c1098a3b146a)))))) (q (q (q (q (q (w 0x106c21282ee9733 0x28ec51a8a571732 0x16bc2da82131446 0x1cc514868085df) (w 0x32e4072878702d6 0xcf419d81ef0e52 0x10946a18728884b 0xbbc10987090f66)) (q (w 0x288c51d858e9447 0xbbc1098709084a 0xfa4060840e8427 0x1d40fa875d02d6) (w 0x1db419e81ef0aba 0xbbe24d8337106e 0x84c1778a071a11 0x4941cc8c88867b))) (q (q (w 0x1c4437680cf0196 0xde01b85430a92 0xdc065cea10fb9 0x119474280c1113e) (w 0x3a54745849f07d2 0x16d40fa841b0c36 0xde19e821305de 0x16d40fa841b192d)) (q (w 0xdc10389590606 0x84c09a8949067a 0x33e528836c806f 0x1f9201bc5af006d) (w 0xd2460c403d807a 0x1db43b8858d0c42 0xcdc68b42ef866e 0x84c0fa841b0c36)))) (q (q (q (w 0x150c2a4878e867b 0xcf619e80cb8196 0xcdc3b38d110ed9 0x28943b843498836) (w 0x264457243998836 0xe64212c5490f2e 0x84c0fa83490c36 0x84c0fa8399007a)) (q (w 0xf451287f6807b 0xf610981f50836 0x1484287872d0739 0xcf401e8a2b0693) (w 0xdc10981f50836 0x16bc2da8949026a 0xf66bc875e806f 0xf419ec5490f0d))) (q (q (w 0x704120458f8f66 0xdc2c7462184c2 0x2bf436840378426 0x24b4104841b1d3e) (w 0x387c4e98d5712b2 0x16bc2ec82a91292 0x389a109c037026a 0x27cc05882d501aa)) (q (w 0x258c54d83f9080e 0x1e6420d8a0d08c2 0x16d413e830d064a 0x148410487091b56) (w 0x38844e98d5712b2 0x132058c6131292 0x2c21fcc959042e 0x4d401b82130b5e))))) (q (q (q (q (w 0x2c657f8daa806f 0x1d6a109c19d06bd 0x2cc21afc7670a92 0x36d43d5458f8532) (w 0x13e401783929447 0x28960968c14805f 0x215a514ce45006d 0x351251ac70917da)) (q (w 0x28d608a8a350262 0x295c3dc8871120d 0xbb45b0849b146a 0xdc51489078b6a) (w 0x1e9c6a288c49453 0x106c24d8e930986 0x28a401b81330b6a 0x1d7a483c037120e))) (q (q (w 0x295a177c33705de 0x28a648382ef16c2 0xf65b08e990079 0x241c01e85b51451) (w 0x321a01ec90716d6 0xfa4608447388e6 0x1c2432c887310ae 0x252c08a8a2513a6)) (q (w 0x18f43d349079292 0x3a4c20d87990326 0xf424d85b5120e 0xbbc717403d806e) (w 0x1b5c21287e485df 0xe6617781f50732 0xe6419ec33d0f65 0x2dac2da803d05de)))) (q (q (q (w 0x287474b403d807a 0x4bc6a2861b1d32 0x3b2c42042ef8266 0xdc17785b515d2) (w 0x25644a5819a85df 0xe646ab82ee8733 0xf44a48037026a 0x11a42da864685df)) (q (w 0x210474c8e8b1d2e 0x256417f8e54884b 0x109231ec9490a42 0x4c4096863d1aae) (w 0x45409a849b05de 0x296a177c03d006e 0x4cc212cd450b6a 0xbbc20d803718a6))) (q (q (w 0x191c09884248c8f 0xbbe177841b006e 0x25241cc812d0c79 0xe646ab82ee8733) (w 0xf401b81350936 0x126c19b8baa85df 0xe661778e210c36 0xe6474c85091d2d)) (q (w 0x1bf45748d788733 0x388401b83990252 0x3514739439985de 0x32c1778399084b) (w 0x1afa1ccc2ef16d6 0xcdc3b6875f1816 0x142671081f50c36 0x3a2c74a8c911d2d))))))))) (q (q (q (q (q (q (q (q (w 0x16d40fa85091d32 0xe647108115024e 0xbbc21282ef006e 0x1bac2a186ec8733) (w 0xe660658398884b 0x7d41a4841b1455 0xdc1cc894b0b6a 0xbbc09a803d1292)) (q (w 0x63c33640378b5e 0x36c4df803d8322 0x1bb45a186e085df 0x1bac25286f08733) (w 0x3732252c17f0dca 0x55456f816505de 0xbdc20d84a485df 0xbde2da803705de))) (q (q (w 0x1426099818913bd 0x5a40c4818f1b9d 0x23dc380463d8086 0x2dac32b87090cb2) (w 0x1b02323c63d0a12 0x1b1436886cb11ee 0x191c20d81270312 0xdc2848b13006e)) (q (w 0x4bc761464785ee 0x152c73988418aae 0x191c466809d1d02 0x3702323c03705ee) (w 0x16bc32348cd82fe 0xbde2d782f68c8f 0x49c0b480731bb9 0x18f631e8ec7014e)))) (q (q (q (w 0x16d42d784a503e9 0xbdc31e884116d6 0x1ba201bc647006e 0x20ec30d42f782fe) (w 0x1ce42a5833b0cce 0x227a252c0370fc6 0x199c252855d0a16 0x129601b87bb0936)) (q (w 0x152c19d8d7d0f75 0x16bc01b87e30e72 0x3a242a486648a17 0x1f8c2a487f50bb2) (w 0x142c3ca85af006e 0xbbc01b87bb094a 0x129638a87ea85df 0x1f8c41d8a370f29))) (q (q (w 0xdc33382ef1a8a 0x351454587ba8a17 0x1f8c39c854b05de 0x18f62d780370fea) (w 0x12962ec8a3b0949 0x19ca323ca550de5 0x35a41a4850f08c2 0x150c3f586470ff2)) (q (w 0xfa4252876f091a 0x35143f1854f0f52 0x142c00482ef0de6 0x17644a481350c7a) (w 0x16d401b87bb0fea 0x12643c342ef8b5e 0x1a821a4c4930dca 0x78c75a449382ee))))) (q (q (q (q (w 0x1e3224cc2470492 0x1e42252c7b30922 0x2e02285c7b70922 0x16fc31ec9910922) (w 0x1996101830a8c8f 0x21e2339c4b51485 0x10b406747158b6a 0x12b4486478d884e)) (q (w 0x133426785649077 0x2876160830a920f 0x23d6185826f11e9 0x28963ad84910ebd) (w 0x28a63de84910f2d 0x2ae2515c63d190d 0x12ac21789a30756 0x6e668381b8946b))) (q (q (w 0x12ba51bc60b0b79 0x6143364a51885a 0x29360758a4c94ab 0x191e20c860b0c8d) (w 0x1ed252bc7151381 0x142a52dc78f0922 0x16c456284a51086 0x21dc4d18a29075e)) (q (w 0x295c4da89b9059e 0x1064218883b1386 0x59241dcbb7121a 0x107c3504843978e) (w 0x20ee41d887894af 0x2b160c0818b0cdd 0x1aba52aca550d25 0x105a572c68b0316)))) (q (q (q (w 0x69475e4ae981d6 0x26ec1ba8ae895fb 0x10b41b1834907e6 0x1ee2574c90d10f2) (w 0x21e2248c7930922 0x20ee486883b14a2 0x2bf2528c375082d 0x87c02d4afd833e)) (q (w 0x3a02dc093012e 0x169c43c421f8316 0x12bc217887895ff 0xd2241dc83b121a) (w 0x7a46a34b13912a 0x374428885b021a 0x20ec48684a70692 0x5a400e841683d3))) (q (q (w 0x23d2598c34901d6 0x26ec0998167008a 0x2414512898d1662 0x21dc1b6863d07ee) (w 0x1c544e089b50692 0x20ec1d4890d094e 0x16b424884b51372 0x21e42d884a514b6)) (q (w 0xd2442184168923 0x210e41d890d094e 0x1c5403a8bc31625 0x26944e148f58692) (w 0x2ba447a80dd14ea 0xe0442180c101ce 0x16b42d884a50922 0x270443c83491372)))))) (q (q (q (q (q (w 0x21e42d3883b0e2a 0x23d621884aa8923 0x243433088f90a15 0x26d443c883b0782) (w 0x243247cca291372 0x3ac4dd490591ea 0x269643c834901ce 0x16c42528a3511f1)) (q (w 0x21e441d890d0b5a 0x169c24889b514b6 0x12ac486449190f2 0x4c4099865a91f3) (w 0x29d63e9836c94b7 0xb3c574c0c712ed 0x2d862d688789627 0x118430883151456))) (q (q (w 0x2bfc4dc8a251452 0x18f460d88f88c23 0x182c4dc82cf16c2 0x1c544e089c30c22) (w 0x182c21784aa8c17 0x182e308890d10f2 0x59a308c133137d 0x26ec512c94b12aa)) (q (w 0x142c4de83f71662 0x12fc2528a3709d6 0x2434253898d0b62 0x21e424883491076) (w 0x1c544e082cf136a 0xfdc32388f887ef 0x27044dc82cf0c7a 0x2d8430587151386)))) (q (q (q (w 0x10140f443f795fe 0x243441d89bd0cc2 0x27141ce894683d3 0x59402184bf120a) (w 0x2434218849102d2 0x26d40f4834901ba 0x23420f4c3f710f2 0x5940858111053a)) (q (w 0x12962908a6287ef 0x7a44868a351075 0x210c51289a48a17 0x142c43b84bf0702) (w 0x20ec1a4890d16c2 0x26d443c849103d2 0xd265628a5483d3 0x124634e81810d7d))) (q (q (w 0x1fca285c1e90c35 0x1f9a305c6250c3a 0x1fc231ecc770a7e 0x19ba323c61d0c3e) (w 0x1b82337c17b02e2 0x1e2238ac6e51b4e 0x5fc3e1483b9c76 0x1e240c8867c9087)) (q (w 0x23e60c8868090f3 0x1b92482c1910d11 0x210c376490d82fe 0x1a940c086c4928f) (w 0x1b940b886c4934b 0x26e60bb8692936b 0x1ab24ddc1e9170d 0x7a424f49c1831e))))) (q (q (q (q (w 0x270e4328b1e893f 0x2f82482c9050f85 0x62c3414a2983d2 0x1e1a01ec03d0d4e) (w 0x1eb2515c7b50a8a 0x7a46bc4a35921a 0x99c1328bac946f 0x243e1d4890e94ab)) (q (w 0x2bfe1d483af133d 0x243e1d28121121d 0x1e3e63b863d0f1d 0xaba598c3db095d) (w 0x19a2166c2cd0376 0x15cc3774b619ada 0x182e30587f88ae7 0x8ca4dcc1711371))) (q (q (w 0x5ec33e4b6b80c6 0x18a43ca4b818dc2 0x2e6631487ba970f 0x1b1a4e0c9c10f85) (w 0x1ac0494bab9d66 0x1b1c0b886e6976f 0x15143e14bb98aae 0x7a40ab4bbb8f12)) (q (w 0x1566131855882af 0x2f1e05980d70215 0xf0a4bdc1e912f5 0xc4c6b943c38a42) (w 0x2b461b08ad097c3 0x1b125f6c1850d01 0x1b475c4c0b8312 0x1eb45d587889823)))) (q (q (q (w 0x290c3754bab8f86 0x30662168876982b 0x1fe260dc2cb1925 0x19b2629c6230c52) (w 0x6040c286970c22 0x193c4df8ac498df 0x55463786930cc6 0x1a540c086b68c9f)) (q (w 0x5a40378348958b 0x193e4c6864f01d6 0x1e5a4dcc9b91589 0x5c436a4ac597c6) (w 0x31be19d8b1a97c7 0x1ef2305c6470c15 0x187c2f546478c46 0x6f433b451b8a36))) (q (q (w 0x6a470445eb8d0e 0x2b7609e8adc98ef 0x2a72565c1cd1595 0x31f6097812d0336) (w 0x29620acc1e902b1 0x7a422c4c899072 0x3246095885288b3 0x392a64ac431095d)) (q (w 0x4b40cf4c979616 0x32e66b686969957 0x20e4096819b0609 0x32aa56ec13d15ba) (w 0x7a42504cab825e 0x344608a81589a0f 0x66a5cec6231739 0xc345de4d158406))))))) (q (q (q (q (q (q (w 0x229a68bc34f0496 0x1baa6a1c3af074a 0x7a45034d5982f6 0x35a60308678940f) (w 0x5626b9cac10d01 0x7a468f4d7980d2 0x7a4706861a9a3f 0x20f60f4883c8c37)) (q (w 0x1d3a6bec1890d99 0x19c26d0c7451426 0xd4a6d3c6b7030a 0x37dc3c44d179a2e) (w 0x1b3c0c487c49b57 0x1f240bf86f29b6b 0x1d1c0bf86da9b77 0x1ab42ee86a49b87))) (q (q (w 0x1484619899e9b97 0x13dc2b24dcd8e0a 0x7a42ee88549b9f 0x19be3378da690ab) (w 0x1e526d3c4af07be 0x15143f549919322 0x15143f64ddf8f2a 0xed42504de18f2e)) (q (w 0x11760f4845d03d2 0x10320adc1e902b5 0x7a4251440d83d2 0x5760f4815c8943) (w 0x104a208c1e90821 0x7a4207441383d2 0x117e0f4845e881f 0xef21ddc1e90775)))) (q (q (q (w 0x7a41dc43bd83d2 0xefe0f483be8773 0x2312251c1e91025 0x7a4506481383d2) (w 0x26060f48980918b 0x2a2a506c1e916ad 0x7a426a4a8b83d2 0x2760f4809c89ab)) (q (w 0x2c1a51ec1e91479 0x7a422d4b0783d2 0x2b1e0f48ac688b7 0x2a8a5abc1e9191d) (w 0x7a46844aa383d2 0x293e0f48a4e991f 0x2852264c1e90991 0x7a44f34a1583d2))) (q (q (w 0x27d60f489f493cf 0x27c240ac1e91029 0x7a473949f183d2 0x37de0f48e709a13) (w 0xda593c1e9164d 0x7a409a403783d2 0x15560f48554826b 0x9220f4c1e905dd)) (q (w 0x9f415e819d0032 0x300e00c8c0285df 0x12b44d383af08e1 0x26f2238c7d5095e) (w 0xf643ea8b1f0512 0x18c24c809c8513 0xcc40ef8d5500ba 0x14b42e6829b174e))))) (q (q (q (q (w 0x24ac2fd85ff0abe 0x1e4c3ea85b90c1a 0x165c2d287e10782 0xf7c34683d910ee) (w 0xa243ea89bd0872 0x188c3fb428988e2 0x6e436d42898512 0x188c3d541b99a5a)) (q (w 0x157e063840e88e3 0x26f2495c6230fc9 0x188c3ed4d2d8996 0x382606384108fb7) (w 0x1a4270fc1b902b5 0x38be311879700c6 0xa2271dc6230f2d 0x188c3f64e3f8b46))) (q (q (w 0x39561b784129c8b 0x39c6122801b03a5 0x1732739c36f1c11 0x17e41224b37966e) (w 0x17c0ad45f98482 0x215623588549d07 0x322a32fcd3f0cbd 0x128a645c3e9072e)) (q (w 0x36143684d3f8186 0x3a26027814a9d0b 0x31ba745c2591095 0x39c0b44e8d861a) (w 0x3a5e1cb83ba9d27 0x1ee274cc05d0945 0x74425744b98972 0x3a8655e81529d3f)))) (q (q (q (w 0x2cfa759c2590d19 0xb144024eb58a5a 0x59409386589d6f 0x3afe5088c851d7b) (w 0x1a32761c5410a15 0x62436881911d7e 0x5fc378818f0d62 0x2af40da86529d7f)) (q (w 0x1534285465388fe 0x1962764c7931d8f 0x3afc06980d91ada 0x1bc435886d10d1a) (w 0x5fc0c781890322 0x36406986589d7f 0x3b3640081129d97 0x3b3e08588010131))) (q (q (w 0x142a046c08d02a5 0x3646304ed197de 0x1d45424ed3821a 0x3b6629f850a9dab) (w 0x23440854edb8f26 0x4cc58a4edf8956 0x3b8629d850a962b 0x1452771c1250f71)) (q (w 0x2cc43464ee58756 0x21dc3688441030a 0x3afc3e387d508fa 0x3ba63118a369dcf) (w 0x1db40958caf1da1 0x1bc43fb86231dd2 0x1b4477389d302f6 0x1fbc3c9853f030a)))))) (q (q (q (q (q (w 0x6143688b1f101e 0x1a3475f87c70faa 0x274c06d8ed09dd3 0x3ba4311806b02d2) (w 0x3b4629f8ee70fee 0x82c09888371a11 0x3b44765865902ca 0x3ba464286230a7e)) (q (w 0x34263c98ee70fee 0x342437881711d09 0x3afc3e387d51dd2 0x1d4c2d9899e9a13) (w 0x27e41d7880f0596 0xf7c25784430fea 0x3afc3e38d090fde 0x1cda742cee90faa))) (q (q (w 0x15a412582631c96 0x27e419083af1d0a 0xf7c6c284af0da2 0x188c7748d090fde) (w 0x1f1c3ea8ee70fee 0xb2c3a94d099d7e 0x32a60048ca89c97 0x3afc3e387d50aa5)) (q (w 0xeb407f4e859a12 0x614368817b0de2 0x1f544fc8e850d1a 0x3afc3e38d090956) (w 0x342475f87c7095a 0x18a46ca850a9da3 0x110c4fc87f507a6 0x1f1c3ea84ad0956)))) (q (q (q (w 0xcdc7108d091d7e 0x2ec439b812b0eda 0x3b4409381290cb2 0x5ec37881850da2) (w 0x1cda684ce850d1a 0xcdc19d876d1ac2 0x29c60e86589d0b 0x5dc378820b1ace)) (q (w 0x3424358818b0d1a 0x7444e14ed18496 0x9443f783df045e 0x1f541258ed10e6e) (w 0x62c3468ebf0f8e 0x342435881810da2 0x1b44742850a9da3 0x1bc40c5868d0302))) (q (q (w 0x188c68486b102ee 0x3b9c2a687929dcf 0x3b0e3168ec29dcf 0x1fdc23e822f0fde) (w 0x5dc3788e851dce 0x62c3468ebf0f8e 0x342435881810da2 0x11f419684469dcf)) (q (w 0x111c26087f6888f 0xb2449a825f174e 0x19643a9801f183a 0x359c0538cb10eda) (w 0x274039820b1ac2 0x3a143ea8ed11dce 0x62c34681810da2 0x342435881770de2))))) (q (q (q (q (w 0x2eda223cebf0f8e 0xe3c4e98447009e 0x360c23e8b1f094e 0x62c34681810da2) (w 0x342435881770de2 0x2ede3ea8ebf0f8e 0x32c602781290295 0x3a162ff832b1c41)) (q (w 0xffc658844713a6 0x2edc2568c0d0802 0x1bc434686d11b06 0x1ac40bb818b0302) (w 0x1f5475f87c71a12 0x274c1ff8e84888f 0x2d2c19589d2976f 0x149c3004cb19c42))) (q (q (w 0xa642e289729a13 0x35e22e2c5ff060e 0x76c2ff4d798c26 0x8144a483050b4a) (w 0x1e4c6bc809d1876 0x171408a8613088e 0x1bc44e9832b1aae 0x76e7108bb71962)) (q (w 0x4bc4e9832b15e9 0x76e0ed8d571c42 0x1e4a2e2c33b13e9 0x1fd431484471432) (w 0x106c410892c93eb 0x1cdc3fa844713ea 0x105c2d8837c93eb 0x23140ed8dc686fb)))) (q (q (q (w 0x150431684190a16 0x3afc3dc83fd0676 0xc3416a834c83b7 0x10ec2ff87f50d62) (w 0x9440ed87c70872 0xffc1fe833b0c5a 0x28666ab850a83b7 0xcec21c87f50c52)) (q (w 0x1fbc4b187e90a8e 0x2bd61fe83ff03b6 0x76c3f789631aad 0xcec28583ff07fa) (w 0x1fbc4b187e90a8e 0x18bc1ff83fd03b6 0x25220edcaf50f8e 0x298c5d38af59b3e))) (q (q (w 0xf5c61983250652 0x1fbc29083910786 0x92c12782510d1a 0x38846ab89d30faa) (w 0x32c619586d0976f 0xf746838c3308d2 0x1fd26bcc7d50782 0x16c43d34dc78b4a)) (q (w 0x274275fc41b1d0b 0x3884100851112da 0x3b466ab89d30a52 0x30a22e2c5410b89) (w 0x30a63ea8ba719ce 0x30ec45082c11629 0x1741df4ee792de 0x3bae1e083b89dd3)))))))) (q (q (q (q (q (q (q (w 0x3bb613e80a70615 0x104a777c3e90825 0xf2c1de4ef18182 0x90448a82489de7) (w 0x245610182bd19ce 0x8fa77ac2b70615 0x814597423f96a6 0x3bde0f889fa96a7)) (q (w 0x80c4bf8bfd0015 0x3bee1e583ba9df3 0x2d5a77ec0c70a0d 0x12fc61d4eff8782) (w 0x3c0e23084589e03 0xf4c51684f3019d 0x2a9a516c36106ce 0xa6c2ff485990b2))) (q (q (w 0x87411180989e0b 0x3c1e1cb8cb48447 0x2721f2c3e50de5 0xb7c0884f0984c2) (w 0x1abc3a8868b005a 0x27a453689ff0182 0xf5425842df82ae 0xb7c345887714ea)) (q (w 0xb7e3e9860d13fe 0x106471f83410c8d 0x2e74629842f08e2 0x10bc2388ca310da) (w 0x314c2d2886d18a6 0x147e318851e93d3 0xe72318c62313d1 0x188c3b849e9874a)))) (q (q (q (w 0x188c22d86d493ff 0x2e7471f864707d2 0x12ba311c86d18a6 0x27fa785c86d0c62) (w 0x355449546238c46 0x11c462985a513ff 0x11c2786c3c11c76 0x1741e08e3b13fe)) (q (w 0x27fe7858c530b4a 0x27412282050c45 0x298c2b18f0d1c5e 0x11842d28b1f1292) (w 0x314c71f856f0c1a 0xf641e983df08e2 0x21b43ed8b9d1e16 0x21b431884ab13fe))) (q (q (w 0xdbc2d2892a8c47 0x2c0038cc08c63 0x38ec38c86468fb7 0x188c7228f0b0782) (w 0x38ec2388c530c62 0x348a238cc530b4e 0x18b43e246238c5e 0x6c431146318c5e)) (q (w 0x188a323c1b3035a 0x11c462b85fd0652 0x21b631487f48e33 0x1f0238cc4f70e31) (w 0x85c302492b8c5e 0x18b43f746058a5a 0x1e941f487b693ff 0x18bc3e14b9d8c5a))))) (q (q (q (q (w 0x3306738824098a7 0x188a717c62f0f8d 0x11c430089791d6a 0x25164a2809c9c77) (w 0x1faa170c2e10b99 0x18a46614e458c52 0x3c2e2d288b89ce3 0x39c2786c5ab10d9)) (q (w 0x18b43674f0f92f2 0x3c4e31687b69e23 0x1aba78ac62d0ddd 0x18b43d24f178c5a) (w 0x3c6e31787889e33 0x3c7625a860909ad 0x181c1f582730af9 0x7dc0f9851e84e7))) (q (q (w 0x1824303827313f6 0xd5c1b887ff0bc6 0x153c23886091e3a 0x141425a8f1b0c62) (w 0xe7c295856509d2 0x12d447b8db90866 0x106423886090c0e 0xe5c45c86470c62)) (q (w 0x168c71741f39e36 0x22e443781f303ef 0x21220f9c92b18a6 0x22e423881f30b8e) (w 0x172438c41f38c62 0x9ce31888b90aca 0x106443788f703ed 0x10cc6dc8f1b1172)))) (q (q (q (w 0x7cc43582730a56 0x18c445c84711256 0x7ce45c85a50c8e 0x3c6c031862f0d05) (w 0xdc674b8c5284e7 0x191c400856315d5 0x7cc45c863108e2 0xfae2d2892a873f)) (q (w 0x3c6c3048e9710dd 0xf5c5698c530782 0x7cc318864708e2 0x17245d983708867) (w 0xf841d5886f0bf6 0x11c4304839f0866 0xf0478d86311172 0x7cc1c386471002))) (q (q (w 0x106447b83ea86e3 0x21bc2148db91e36 0x7cc0da85a31c5e 0xe7e45c86470c62) (w 0x188a139c37104e6 0x11c412e826109de 0xeea1b8c6311172 0x18241f5c24500ba)) (q (w 0x12d443783971dee 0x159c2e4896318a6 0x38bc785892b06e2 0xe7c1f085a30756) (w 0x20041c38273013a 0x191c78d81f30782 0x182430388b90c62 0x39120f9c4710c1a)))))) (q (q (q (q (q (w 0x2e1a139c1f3134e 0x21b21b8c1f3134e 0x269c3f142898512 0x19d21cfc1f30c52) (w 0x7cc2538471139e 0x1d542af86b287c3 0x32841f044298c52 0x129c787847087c3)) (q (w 0x21fc4d3443383e6 0xf8412e82610866 0x7cc1e984a708e2 0xf8426789a687c3) (w 0x10a2219c1f307a6 0x2482214c5b307d2 0x134c20c84290c52 0xcc40048b4089df))) (q (q (w 0x3c32141c283015a 0x10cc5cc89f909de 0x7cc1e983e1099e 0xa0c17d83ea89df) (w 0x16242ff858f0b5e 0x14b41ef83c10c12 0xe5c20083ff0ac6 0x129c33a83f51732)) (q (w 0x133c13983710866 0x13bc25e81f307a6 0xa0e23883e10a42 0xa0c14488f71169) (w 0x268c5cc84ef073e 0xf8426783710866 0xa0e0f983d30832 0x18243148e490775)))) (q (q (q (w 0x2b4c1398b99072e 0x11c41b5843906e2 0x2741ef83d30782 0x9ce0f9860d0506) (w 0x11c2141c9bd03e5 0x9cc14143e190fe 0x9ce0f984a707c2 0x18a435980c70ea9)) (q (w 0xe7c1b782838822 0x10ec20c85ab0b5e 0x22d41b5836706e2 0xf860f98439084e) (w 0x23dc1cf843b0851 0x106421388b506e2 0x10e45cc83e10512 0xdc61b3836b03e6))) (q (q (w 0x2e621f0c31305d1 0x268c1cf88b511ee 0xfae5c381f30832 0x6cc0d681b11ce1) (w 0x10ce23c872c87ff 0x2e6221cc6290ea9 0x268c4fc88b50852 0x11c41ff843307d6)) (q (w 0xfae0f982890832 0x322a214c1f3134e 0x1e7c3e887b108c2 0x181c214878b10fe) (w 0xfac217828908e2 0x11e4397428983e6 0xfac13984710512 0x21dc4b1428983e6))))) (q (q (q (q (w 0xa2442484cd0b92 0xfac21f827308e2 0x134c067428983e6 0x38fc1ff837108e2) (w 0x7cc13982890ade 0x18a43f14371871a 0x13cc75a8e7087d7 0x38fc139837107d6)) (q (w 0x18044bc81f30ade 0x9cc2b284710512 0x39cc2d5839e84e7 0x22d421c8b870832) (w 0x15bc71f83ff1346 0x27e435981f30512 0xa242b78e3f07fe 0x9cc29585af03e6))) (q (q (w 0x9ce314828908e2 0xa0a1b8c5ab0511 0x1592141c8b50b5e 0xdbc141439f8be6) (w 0x110445a837107d6 0xffc13988771832 0xa242b78e3f170e 0x9ce0f9841908e2)) (q (w 0x12b2141c62d0fbd 0x16946a64289981a 0x168c4ff437184e6 0x10641b8828311ee) (w 0x9cc6a6842f1e32 0x7ce1398f1303e6 0x7cc1b8c62d0f21 0x11f425541f384e6)))) (q (q (q (w 0x18c40f984aa84e7 0x10a65988a5c87d7 0x104a21cc5a50505 0x18b42d48751018e) (w 0xfa42d2828306de 0x168c4ff85a71e32 0xfdc35742839a9a 0x2e7420980c1018e)) (q (w 0x35341c585a313fe 0x1f4c78c83eb10ee 0x18b423881f30c62 0x21341418f1687ef) (w 0xfac789887707ee 0x18b423886310fa6 0xfde05f810a8507 0x1d44141836f0871))) (q (q (w 0x16a43168f191a9a 0xe5c24742839a9a 0x36cc0b882de8873 0x7cc78c82831e2a) (w 0x3c4c31684751a9a 0x18c41f5847d1e22 0xa0e6a685a708e2 0xffc16fc86514b9)) (q (w 0xfae0f984711172 0xe7c62d43ff8506 0xe7e2cb85c3137a 0x11c46dc879f05bd) (w 0xffc2d3828303e6 0x38fc0fb448f87d2 0xa0c24783eb03ef 0x11c40f982de87d7))))))) (q (q (q (q (q (q (w 0x21bc1f587b10506 0x8742b343eb87d6 0xe946e78e3a891f 0x11c428784a50746) (w 0x395c26b43a59172 0x36e4311836f043a 0x18242d3860112f2 0xe9462984b508e2)) (q (w 0x3c2c495856f1292 0x129e14188b903ee 0x12f62d387131b71 0x24ac43784a70782) (w 0x3c2c4a483a518a6 0xa0c45c81f70ade 0x24ac25e886e894f 0x3c2c4a483a518a6))) (q (q (w 0xa0c45c81f70ade 0x12f41e08564897b 0xa0c45c84a709ee 0xe9462983971e06) (w 0x252443783eb0c0e 0x22e40fb856f1e16 0x13b462943a58506 0x24ac1d285190a42)) (q (w 0x22e443781f71e16 0xa0c23886090c0e 0x7dc26782de83ef 0xe9623881f30506) (w 0x316a1f5c597147d 0xfae1f585fb09a2 0x7cc14184d1073d 0x30921cfc47103ee)))) (q (q (q (w 0x19045d687cd0e26 0x129424783c103c6 0x9542fe85650ace 0x11e41cf85cd0b4e) (w 0x7cc238894907d6 0xa0c0fb8e3f0ade 0x291a1cfc5a5074a 0xe7c2e184f5099a)) (q (w 0x11c414181f7074a 0x344418441f787fe 0x7cc16f8f1a8507 0x7dc23883710f16) (w 0x142a0fbca1903e7 0x256c363437183e6 0xd3a1cfc1f30ec2 0x7cc68343a583e6))) (q (q (w 0xffe2a187c287d7 0x272238c5211865 0xe8c531448f9022 0x30fc39244a78a1e) (w 0x2efa25ec0cb1932 0xce428544d784ba 0x13b60f985a90e82 0x148428789e912c5)) (q (w 0x13dc1308bb289df 0x81c27785991936 0x1c944b684bd12b2 0x169427680cb1932) (w 0x12f42d18486897b 0x13b670c87e4897b 0x27a2277c2051a2d 0x187c28545058096))))) (q (q (q (q (w 0x16261948b7c8a3f 0x142a2cbc1710d81 0x18522e1c1f31a8a 0x9ec67c45c78ba6) (w 0x2e1439345c99892 0x7cc2ad8519114e 0xe540fa83cb0a7e 0x3bea2f9c3970f46)) (q (w 0x16bc6c446158a7e 0x188e0c48d068c3f 0x2cb42708aad0c81 0x18c61028d770482) (w 0x191e6c38b4b0dc5 0x1c660388025012d 0x1cb61ef8e9f045d 0x1ffe0c7872f8f36))) (q (q (w 0x32146b6889910ad 0x21b66c386e290d7 0x1ffc35181f510d6 0x1b0c0c4872e8fff) (w 0x184442b472f8ffe 0x5c43718899190a 0xc8c323461183ea 0x7b60fa872f03da)) (q (w 0x5fc351886b0dc5 0x1a8a323c79b031e 0x1b0c308c1810c22 0x293c3cc41ed83da) (w 0x1c9c1868c968e5f 0x269c128885719a6 0x360c393806f16de 0x2cec4df8b9713da)))) (q (q (q (w 0x1e943cf8d611b0a 0x1b0c0fa81f303da 0x11ec6e941ed8c22 0x7b60f6886c8fff) (w 0x7d40f6812b10d9 0x1b0c32386110d86 0x1e6a0f6c1f50c22 0x18460f6867f0322)) (q (w 0x3640b2812b03e9 0x191c0bd86e28c8f 0x1e12323c1ed0cfe 0x191c493486b9d8e) (w 0x19fc43e81ed0cfe 0x2e2c53e464783da 0x203c58f8e6c90db 0x1e642f9861490df))) (q (q (w 0x1e14127886f0f4a 0x32bc02e872718ea 0x1b8c0c98b3b1206 0x6140bd86a30d86) (w 0x184432381f50316 0x64e3cf81ed0cfe 0x9e01380df10c1 0xb920f6c05d02b1)) (q (w 0x42a2e5c5cb053e 0xc9c6f645f38032 0x18560428dea8c23 0x262323c4f30ad5) (w 0x52a371c05707ae 0x841c948618166 0x2fe20280be8727 0xfde1b1838707ed)))))) (q (q (q (q (w 0x21f60d581af04d5 0xdea1e8c3d11a0d 0x7e468b401d803a 0x147e2e8851e86f7) (w 0x277241ec83d0f31 0x31d428548b5861a 0x240e54587989173 0x1e9c2d188890e2d)) (q (w 0x1c9c0c985c50bb2 0x22cc35145c58f32 0x154c48b88768d47 0xa3614686349167) (w 0x95c129828f0b79 0x168c3d484eb06a6 0x1e843d381930136 0x14f428582ab055e))) (q (q (w 0x16ac30f82ed0f42 0x7cc01d87430f4e 0x14f4481425398ea 0x381c77042579242) (w 0xb2c12b428f8f46 0x94c0f98c750e86 0xa3c0c984ee84af 0x31d4129856f04ae)) (q (w 0x94e01d85c503e6 0x147a12bc53b1079 0x7cc12b428f8a76 0x343461d425798ea) (w 0x6dc01d85c512da 0x94e12b87a304a6 0x1e8c129888909dd 0x17140f98c7504ae)))) (q (q (q (w 0x17f2129c1930076 0x256212bc32513fa 0x9545e7451f840a 0x11d427888468b8b) (w 0x76431d484790ee 0x139c1c0801c83b3 0x13cc0e28647048e 0x18ee2a2850a803b)) (q (w 0x147c70387a30f0a 0x7cc01d82530f4a 0x130c285490398ea 0x24ae2698920924f) (w 0x256e1258c7516c9 0x16e427488891c99 0x25744aa839c92db 0x14441d385170ac6))) (w 0x64c4ad49fb840a 0x4adc61d0b72 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,119309226336310),(9,10847144907794660253719),(14,72846304045474636931391657),(19,824251650810216583),(20,7969898747490334834823),(23,4888595568657767060404891605606545),(27,74961887142613322904313953),(29,117660227911766),(30,123155504037921),(38,76473450479738993033724076),(45,62871669594184056575180936),(62,95668115996815),(63,409860003831472142),(70,66498631664601462463430801),(78,11677450286),(79,282270278373146871828672757766),(85,12550848575),(88,6936818045462168944774),(94,954862089062776981),(95,995394484165582994),(100,117570471175457090184601610),(101,15705358447),(103,626472622171585122908642083016),(127,66498926681891257304948876),(140,85765866643483),(144,129206173704365),(154,74962256289190918019350625),(158,846779546028187787),(167,9335043388333347782801),(171,279240771163602966),(172,279240771163602958),(173,279240771163570190),(174,279240221072211982),(176,716157013416091783),(182,9297870667660967288857),(185,3579078211952684802062),(198,702645114417979425),(201,14362001441),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,277331515939561726010775109666),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,1085492868750647441),(220,963870386419859479),(223,194621209395299),(231,819750800968704134),(232,1085489020795486384),(233,1035927981128999046),(236,2271889873848535090615370587144226),(237,9335142491718163513391),(244,74961887142624318423302241),(246,644048833722179610),(247,10603716638),(249,129),(250,14362820694),(251,133056611336254),(261,96217938968721),(262,1053937981860438154),(263,1094492364644991023),(265,626468388938715869480406302854),(268,435807186179695350994978324614),(271,5387097863744825597977),(273,936852637952909448),(275,9298240007368015487118),(279,132506252443793),(281,463901001410535438),(282,33249260347934903093248014),(287,623978908149531051570102501518),(297,117659958911062),(298,139104060121269),(299,1139540460647653546),(313,139103322177693),(314,11289920815357093109778),(320,9003105586046356021395),(321,56826413369817162244677646),(322,1089971177462849682),(323,1089973376486105234),(324,1026944424864284817),(326,2312442301262406305528384630046738),(327,68727060914238),(328,21270163250965454503833656164096737346),(339,544969643463671840),(349,4612231017210057261081),(355,1121528813669064924),(358,4464575970687882436630),(367,1139543212178546904),(368,9187577554574280925337),(371,98416962257043),(372,517946946456313882),(375,56524034381555443589898378),(377,1013427026764472460),(378,1121521666642018461),(379,125904685375521),(380,1139544311153205436),(385,1085463728873414795),(396,4722645736836424794141),(414,15435948122),(415,1121528814205984976),(416,517963990832963654),(419,355810211233259542),(420,85772108693537),(421,626470506366937860168507170961),(431,126456320352314),(440,8188182590),(445,56523739206602820701061152),(446,7969961829224554872966),(447,819754099772031030),(456,1139543212648169648),(457,70125667467947568205463687),(460,8633787845820836724762),(463,67706708789828976325885984),(466,34088887451680),(467,129207784546474),(476,495439944778072134),(477,495439944778072078),(478,495439944778039310),(479,495439394686681102),(481,1139543212648112304),(482,65289816507438526236926088),(488,4722875442960026304529),(496,517946396431851546),(498,9335137963375833579550),(499,752164363649351735),(501,53332488618016),(502,1103515515208163498),(504,121510397894802),(507,517519691585255102223878340744),(508,76473450479738993235148974),(511,1053965465556934752),(516,1139542662825058485),(518,48384350765126),(519,48384350765078),(520,48384350666774),(521,47834259308566),(522,138553498763357),(528,1089975025887764626),(530,1053968767246000158),(532,1139536065151565969),(537,9335169527061703041229),(540,4243233072696968011855),(547,16241279009),(549,73146911988722182323912850),(556,549489738181656650),(557,414381199000559645),(558,2596450520188270024089781601042458),(559,549489187821797402),(566,1085463728873414798),(568,76473450479740094089068732),(569,4612235521360111566877),(578,138553566240924),(579,16241352782),(580,3800466176182080364561),(581,73148867037304135663345696),(582,67077592064031),(583,12215238702),(584,837755302798901281),(585,83568118472735),(586,85222285762590),(587,3210012722241076453390),(588,68915671633582329186009230),(590,309519165554813892500698562607),(591,576514084792107040),(592,576514084523606048),(593,17594266599438),(594,1139543212648317132),(595,129758144512209),(603,16242262243),(604,8928737574470683975702),(606,139104932995150),(607,1859799),(608,68723436617776),(609,1053968771004096598),(611,508966138030972975),(612,563013182924111934),(618,70376462598203),(619,1085470876840091821),(621,4058752127206894788655),(630,138553901146214),(631,71031291772843339081515040),(637,1117020816129196200),(638,1117024664621293736),(641,1067419639724433455),(642,14832722075),(643,4464630029828476837910),(644,6899798441129268748321),(645,70376932360254),(646,1117024664621359272),(653,4612235521361185693788),(654,1085497267669303441),(655,9335137998015013806255),(663,12416393279),(664,100615985438855),(665,4612231017210728382493),(666,626471413208890032881357258924),(667,1135037413930401964),(668,1135039063399170220),(680,309521584070648515997811310680),(681,1026944424863801489),(682,316949526463956654768890773536),(683,86871888371745),(684,1085494517279613073),(686,7932924206644854997131),(687,396364601467789337),(696,131953878589552),(697,8855491084563197567006),(704,8744306190573187645482),(705,38690090848697359412887599),(708,1139531665762640045),(711,139102986346675),(715,85767141728287),(717,9335156008563756302517),(718,9150688575525389566132),(719,1117027414004367540),(720,1135043461982617785),(733,963870381855465495),(737,10604200046),(738,9335169527061367193785),(739,38690238409132553070428191),(740,581900431904289392926215250055),(741,1103501218134016168),(751,1134993974026280990),(755,123155906691105),(757,8486322008206566809616),(761,7969682571958972121223),(762,9150427321111833264248),(763,1103503417425625244),(764,8597218666330316988586),(770,9335151512112028033195),(773,138555110064257),(776,7896057746692873887830),(778,564566249851293671611146838159),(780,74959230550247482564509726),(781,9150638973249540440126),(783,133605024776249),(784,1085468127255675049),(785,576514084792041501),(792,4888642616122358569327925799542870),(793,563012083009683516),(794,2312442300355490579888528234397714),(795,1094506661450473502),(796,14315123789751604543522),(797,576527829694013502),(798,131957099716687),(799,10884029392041627942946),(800,963869287847886934),(801,8929066404872709161106),(803,1085494517749383337),(804,80273610948675),(805,14315123807345938333762),(806,3285347),(807,7932942212247070113825),(808,711649014735487006),(809,5132046385739734056614862401945740),(810,1139543212648243401),(811,1035908187906162790),(812,1089951383434608754),(813,1080944184179867760),(814,1058449279075721355),(815,68915671611059932532818076),(816,1085492869623152855),(817,702641815480746012),(818,842270998598467723),(819,1116972981198831736),(820,1053922586415644778),(821,391843406298734618),(823,86871888756769),(825,4464630041924447559750),(826,1085492869623152852),(843,684627416971264024),(849,7895891064023134167088),(860,76471531802160004332847150),(875,563003285842886688),(876,86869673861150),(881,8892253978219175354504),(891,9335151511563211866284),(892,463044587274601270700449153078),(894,837749804301860922),(895,396364600662482975),(896,80273610948686),(897,13691871375),(898,16980418748),(900,80273610948698),(901,1008886590141939808),(902,125903880405126),(903,4464548965584940433487),(905,3948067152569081397327),(906,1053929182813732894),(907,62126165450784),(908,7674638264415126954119),(910,1135006073687965820),(912,1139543212648308937),(918,132506252083345),(919,7895782993026850930750),(932,126456051916854),(942,9150593984536695742522),(966,5132063720829625326874743373750480),(967,16108044399),(974,9335119983615363580048),(998,1035926881885814886),(1005,8412526041763293757582),(1021,1026919683100868776),(1022,16108011631),(1023,8301958157414907936913),(1024,125359158403281),(1025,131956831797359),(1026,576491541783379985),(1027,3800470679781707800623),(1028,9150621011627119288416),(1029,1058442130840871051),(1030,1026940026482163865),(1031,132506252288153),(1032,12215238719),(1033,68727195156542),(1034,576527830096863294),(1035,66524144877606),(1036,1026940026280878283),(1037,1058448728514674830),(1038,33249260347934903160397866),(1039,7711315545692685795376),(1040,544997681010171936),(1041,1080949679992873053),(1042,1080949679992578107),(1043,10671513742),(1044,8670739917045080899614),(1045,1090003616613032137),(1046,15704998011),(1047,12483739711),(1048,131957100691567),(1049,391843406298734606),(1050,4169432588351288246319),(1051,12483674175),(1052,1094477525801844870),(1053,123155906150433),(1054,7895782984780312395838),(1055,4464621033075656671270),(1056,6899793937529641377825),(1057,1053965465220816927),(1058,1062978716488294539),(1059,76473450461725696653500592),(1060,1139543212648366288),(1061,576493740873744415),(1062,123709018415257),(1063,1035914781552861214),(1064,118208171548814),(1065,118208171557017),(1066,4612167953620799184925),(1067,963850593868234838),(1068,626470506330030859574549512361),(1069,8302003194510626160776),(1070,76168193357941247314985006),(1071,55011991514685236757053486),(1072,8117274542246364078220),(1073,576493741612072992),(1074,132506252411081),(1075,1121521666642116812),(1076,16912957563),(1077,7895782991375972679727),(1078,4868323061665927315697924033347724),(1079,1085492869622636697),(1080,707150362641645626),(1081,1134987379708313724),(1082,6862904954082770862138),(1083,1139536065151606984),(1084,123154966626337),(1085,1139547610225057937),(1086,131953543487662),(1087,16980418780),(1088,9335142504913780211913),(1089,7896026205551691227270),(1090,819735405792378934),(1091,792729753295634571),(1092,1117010367546572857),(1093,9150593984536427307062),(1094,1117015865104793657),(1095,4722929496602459209788),(1096,131951999442974),(1097,136351925100664),(1098,96217939001483),(1099,87421510426771),(1100,102815008759955),(1101,842260551895662682),(1102,1058448728581857446),(1103,788217356300238987),(1104,842269348257251467),(1105,623994626140594960057253593254),(1106,562999985160208413),(1107,1062978718233223343),(1108,792729753027223687),(1109,9187564041576979865757),(1110,68010231755555856700014646),(1111,1134993976173994014),(1112,9335151509361906786461),(1113,1139536065151049873),(1114,103912103673888),(1115,8744526873552199966818),(1116,7896026189056801882198),(1117,1080992564033478686),(1118,1040432130981970062),(1119,126454441304094),(1120,128653464559646),(1121,138548934582331),(1122,53332488683552),(1123,1089973374874959933),(1124,1135002774078464046),(1125,1135035759427665981),(1126,837756400364691489),(1127,783706608773414975),(1128,121508115734677),(1129,126458199400534),(1130,623996742093032377854448730280),(1131,116560246309013),(1132,1008892084880662555),(1133,842269899086766219),(1134,4058499894839288782862),(1135,9150670557827942449320),(1136,4722911452513444487200),(1137,132505715417264),(1138,1062978719844114637),(1139,972861642219094079),(1140,1053965469784858720),(1141,463043982848657011876903919646),(1142,129206173802669),(1143,1135039063399211180),(1144,563016481593032760),(1145,562984042040131613),(1146,123709823836313),(1147,4243215057748501389391),(1148,79171347496993),(1149,136351858475181),(1150,7969817698090674757768),(1151,833263249520951440),(1152,1035927975893524519),(1153,76473487332688146468298838),(1154,1053965467771551777),(1155,16175112400),(1156,87421711728787),(1157,65289669010057027776749704),(1158,86867928891425),(1159,1085496717645291693),(1160,7651246166),(1161,102816753819802),(1162,4766930814040091064588401508540555),(1163,123708548259985),(1164,6899798441129872670736),(1165,9298275992726473170974),(1166,1094478076094660755),(1167,6789163014883785252999),(1168,8053899350),(1169,9150548933144977547322),(1170,1117021357562339383),(1171,70730646913570410303504446),(1172,136355750281302),(1173,15503130710),(1174,7651115062),(1175,6309281903255692124174),(1176,38690238436167345779466269),(1177,4464503913093844484121),(1178,6862977020473640075402),(1179,614082943732089349876553842720),(1180,797207506949996576),(1181,851250702478409760),(1182,133056611369071),(1183,8486322025257252348046),(1184,136349642858551),(1185,576490992094674969),(1186,6419930842501162131478),(1187,1053965468711075873),(1188,16242229475),(1189,129207784136843),(1190,716158662683549838),(1191,8744333220418295660604),(1192,1008924522420543584),(1193,8892393616199057277072),(1194,129207784038539),(1195,4722911452513108885536),(1196,1139543212648317098),(1197,7896026215995038179414),(1198,1058448728581857422),(1199,517946396499173414),(1200,6752197464743073595422),(1201,1139544862318485724),(1202,123153356161078),(1203,16710811702),(1204,4501523521823851372599),(1205,8744333213820420489264),(1206,70427825018739556894015574),(1207,1859767),(1208,16913350779),(1209,1117027414004408500),(1210,544965794837291033),(1211,517946396499173398),(1212,139104060407989),(1213,70376126898235),(1214,103915594293390),(1215,96218677321870),(1216,508960090112655377),(1217,8633913992245169840270),(1218,1139544862318485692),(1219,711637466842644509),(1220,1085497268072218825),(1221,851250702478344224),(1222,118210050646163),(1223,131951059804241),(1224,1135043461780512846),(1225,96218408665137),(1226,1040418383730794526),(1227,131951059410991),(1228,563012083009585200),(1229,1026942225639637192),(1230,1080963428250878096),(1231,74962293209726508034818248),(1232,1103507267595632840),(1233,1026944424662982860),(1234,85772108251169),(1235,1121521666642092236),(1236,4612235524110098907218),(1237,1026944424528707788),(1238,1049465718582927530),(1239,4280162589091381600311),(1240,1049399193229639718),(1241,563010433071145022),(1242,86871888314401),(1243,9150670557827942441133),(1244,86871888822305),(1245,68727060938811),(1246,1085492869623087313),(1247,87421510361227),(1248,1053965468308422689),(1249,8892357587952935305373),(1250,15101264077),(1251,1117016417008984216),(1252,1094477526070542490),(1253,70727990181595180941410334),(1254,15101296841),(1255,139104060383445),(1256,9335169527061300076717),(1257,16913416315),(1258,6899902026121131114550),(1259,252231819058208790),(1260,6457072074813548388382),(1261,1135043453593067613),(1262,67623992098848),(1263,6899798441129537486876),(1264,4538335941879778246681),(1265,4612235507613666000927),(1266,131957099815024),(1267,2596420805395865422849153186390041),(1268,14832722058),(1269,544983387359035423),(1270,123708816728209),(1271,3800466176732373311510),(1272,4501523518525920698394),(1273,544969643799281696),(1274,9150675027334924214369),(1275,8375664084311025746090),(1276,1026944424662892697),(1277,8892389113699277168815),(1278,134702725243050),(1280,4464621029226963206169),(1281,139102986313901),(1282,783709904019308590),(1283,1035898291227181103),(1284,900821639964467334),(1285,83568655515672),(1286,563016481593212990),(1287,436896997308817433),(1288,716158662482206859),(1289,576519582283063358),(1290,2914864804417272725521),(1291,1121521666105114777),(1292,1089999761274945598),(1293,7896026202252887867535),(1294,842273747041992855),(1295,1053937981860438171),(1296,837749804301860987),(1297,1135040161366630486),(1298,129207784169611),(1299,1049399193229869126),(1300,4722803382616336891921),(1301,15704383578),(1302,626472622171607640907651326121),(1303,3800425643785434161174),(1304,1139513522210095258),(1305,544997684231807001),(1306,123155906248737),(1307,70376932360251),(1308,1139539913106481325),(1309,71031291808897980798419078),(1310,8389509179),(1312,4722911482202070376473),(1313,544997684231815238),(1314,5571353593511147724826),(1316,1058449279075868826),(1317,4722875449008146145360),(1318,118208171483271),(1319,576529479162880062),(1320,7969961829224621981831),(1321,74959009283906837427200087),(1322,1085466478122246234),(1323,684613669787197518),(1324,8633918497494601515146),(1325,8855279415932480438384),(1327,1139547609687875765),(1328,544999334170386520),(1329,129758144512204),(1330,1139544312227045589),(1331,563003283695075360),(1332,3210089283434741751825),(1333,3948013104425213616154),(1334,3357699264821437128733),(1335,15101239504),(1336,8929070911221921120426),(1337,544988885387018265),(1338,1080980472493310064),(1339,846779546229530781),(1340,8929066404873044705419),(1341,1022417731398590602),(1342,66498742214450520209424524),(1343,1053937981860438159),(1344,72846488431803294082859040),(1345,810743601982406719),(1346,1085463729074946190),(1347,129207784259722),(1348,626472622208523650349258932401),(1349,576523981604741182),(1350,508936997617008665),(1351,563016481593057309),(1352,6752292044734167334958),(1353,1139544860908806301),(1354,98414411309094),(1355,7969817691493336531089),(1356,797232803033186448),(1357,9335169527061367455956),(1358,792729753094414482),(1359,139100771573917),(1360,131953610055734),(1361,576523981604872254),(1362,623994626214584604382704558251),(1363,76473450479742294387597524),(1364,1117015867252736089),(1365,56826413405859704702500895),(1367,1139543212648267957),(1368,8892393620597372199057),(1369,1139544862049927341),(1370,6494033123002691993736),(1371,38689795687281932074868784),(1372,9335169527061367455961),(1373,76472823227382396752470203),(1374,1139536064882999453),(1375,6715177846115918069792),(1376,544965794635972625),(1377,1139544862318100653),(1378,138548934721597),(1379,576523981403512894),(1380,626472622208501129055070486728),(1381,1040428282691068039),(1382,64383048328715367900954771),(1383,563016481593065532),(1384,123160135016604),(1385,9335137998015148269772),(1386,1117015867454570701),(1387,1094477525197996179),(1388,4612185971318447603792),(1389,680106771759169623),(1390,8965964399368870273158),(1391,100615985512595),(1392,9298001285247925452954),(1393,9298240006267967250602),(1394,1080947483117223969),(1395,100615985504398),(1396,4243142982560129671193),(1398,6715308475241841565725),(1399,138550679920694),(1400,436899197137412125),(1401,1139544312226742453),(1402,76473487400253688770855081),(1403,57128644878783260614418486),(1404,128655075270710),(1405,128655075172406),(1406,9298240006262598221958),(1407,74962293182703810289180872),(1408,6715331001493094449206),(1409,465521978620906287563681423374),(1410,56221765929555001138872352),(1411,68725987016733),(1412,100063142338614),(1413,136351656902713),(1414,1058448728716075162),(1415,94018647244934),(1416,37783433413509929778208818),(1417,4464630027627574779929),(1418,1058448728715944075),(1419,4722875423716425334801),(1420,837769594638655542),(1421,4722875423716425457696),(1422,563016478035976224),(1423,1026944424931295389),(1424,4722645739035112497181),(1425,851283146058317978),(1426,102816485294234),(1427,14361845782),(1428,1139540463198052540),(1429,55011991501149145550733358),(1430,1040428282691272873),(1431,8486322025257252274310),(1433,1139544860908757149),(1434,100063612026934),(1435,616567892931504986278508372152),(1436,1085463728604979342),(1437,102815008792718),(1438,103366643761299),(1439,1085497266528559277),(1440,66498447057536491931697290),(1441,481935743771074586),(1442,8670811983991746445447),(1443,3357586662186302021646),(1444,1103514961828012178),(1445,103366643671197),(1446,62125561430030),(1447,66524144861216),(1448,1135011021960085660),(1449,71032878246906568029356166),(1450,98416425255046),(1451,544988887132012576),(1452,563012079787966481),(1453,788210208669253766),(1454,968361341193633882),(1455,118208171458695),(1456,70728027219216661935603818),(1457,968361341193633816),(1458,614082943732089349876553744416),(1459,9335151502765642449052),(1460,481939042305957930),(1461,3800385093794521276433),(1462,4169459590705384341518),(1463,824246153117778006),(1464,963870386017198219),(1465,8486511180284925698087),(1466,716156463526002778),(1467,716156462922023002),(1468,87421241958547),(1469,4722645739035045396497),(1471,1134973634403524698),(1472,86871082909729),(1473,87421711663243),(1476,711647911263723535),(1478,9298212923638247186507),(1479,837768498281513018),(1480,846779545692659851),(1481,2914864812663677116438),(1482,396364601467789343),(1483,102815008792726),(1485,67707520536664406315245599),(1487,56523849801488973494083598),(1488,102266863288378),(1489,100616991817774),(1490,95665162469422),(1491,1089970077414260850),(1492,8412526042313250930856),(1493,8634085118580951318587),(1494,98967590600794),(1495,96217938968711),(1496,96217938993287),(1497,1139543212648366256),(1498,38690238458685343916318749),(1499,1089938737439580207),(1500,123155906789409),(1501,128657893744736),(1502,846779546095444138),(1504,4612235524110098858013),(1505,69519950030899164897984651),(1506,4280162600086766542898),(1507,7969961800084342595720),(1508,810742502202261534),(1509,846779546565165203),(1510,9150670557278186635437),(1511,9335169527061367193780),(1512,846779546699489450),(1513,118208171581587),(1514,9298244509318241452204),(1515,851276548451590279),(1516,842260551761551502),(1517,815247750492995727),(1518,8892118868581690892434),(1519,810742502202212376),(1520,576493191654801437),(1521,1134992876326101023),(1522,1058471269039947914),(1523,102816753819818),(1524,101716571013289),(1525,32342566113845914739662862),(1526,79170877267997),(1527,133053121708095),(1528,76473487157030168680571050),(1529,788223404620783751),(1530,9335169526511208620205),(1531,1139539913509134509),(1532,1139539913509036205),(1533,788217356300238983),(1534,842269349196808334),(1535,788217355763310608),(1536,76169041809058652980764698),(1537,824254950485975175),(1538,8264857502583775559738),(1539,14429921343),(1540,9298280541963685331113),(1541,85768417263649),(1542,1026944424327389329),(1543,1058470170803527855),(1544,433326771706860244160326934561),(1545,12214550591),(1546,69519064343966153659957278),(1547,6457076578413041164321),(1548,9335079445721964552407),(1549,72846488431799445792153632),(1550,96768768532615),(1551,1135030815652741276),(1552,963870387493060671),(1553,1139547611231781052),(1554,1053941280395296874),(1555,819711762869313590),(1556,626470806790395641032617558130),(1557,846779546028318867),(1558,6789099961190064480392),(1559,6789108968389319221384),(1560,806231754809622662),(1561,9335115476167445512380),(1562,100065759191064),(1563,138550679928895),(1564,1026919682631098536),(1565,1058470169796796554),(1566,819754099772031039),(1567,1085496717980590253),(1568,4722875446807511826479),(1569,138549069307934),(1570,8302030238648714092574),(1571,8633913992795529773222),(1572,8670811983992216232071),(1573,8892141388778314014750),(1574,7969898747490334834833),(1575,133051511169054),(1576,1121528814205984944),(1578,4722884455656772460606),(1579,1139547610761617589),(1580,508940846511816736),(1581,8892357587952868196564),(1582,824252750724522122),(1583,9335174030110702182621),(1584,557138306461838821665126088838),(1585,702640713217318928),(1586,127004197142558),(1587,128104850071694),(1588,1135009369000501275),(1589,56523849896095909200216214),(1590,6899911046515867771027),(1591,576522878737309728),(1592,842264950210781318),(1593,6936818041062713122950),(1594,117659958689855),(1595,9298244509318174343337),(1596,7969822201690302128264),(1597,819741997224288271),(1598,6899875013319594303622),(1599,716156463526002742),(1600,68723436552224),(1601,517963990832963606),(1602,87421443252359),(1603,563017031415988284),(1604,73450877460084016599351430),(1606,495422350444281870),(1607,12483674158),(1608,968376734893449369),(1609,72846488431799445792161824),(1610,123709488234649),(1612,15435948079),(1613,98967590600782),(1614,14027415690),(1615,1925349),(1616,16175112368),(1617,1135033558256771143),(1618,1035927975088218151),(1619,100615985537171),(1620,96768768565387),(1621,1022419930287661190),(1622,96217939026059),(1623,100615985512601),(1624,9335142476323255894044),(1625,1008885488952279121),(1626,4501523517975896342554),(1627,100615985414279),(1628,48060594291948071934803992),(1629,549472143847800858),(1630,9298240006267967209642),(1631,5030636814202585928514251344511032),(1632,8486322025807343861928),(1633,1116991675178483832),(1634,824246153319178382),(1635,8265105178570498179094),(1636,9298249001915302977622),(1637,711654513434615946),(1638,1058442681200779430),(1639,711653962940539014),(1640,8670811988390866796691),(1641,103366643605651),(1642,4612231017210325729309),(1643,1139543211641249949),(1644,9335169527061702738093),(1645,100616991588398),(1646,8412728729038313152669),(1647,36573806464478319221088278),(1648,100616991866926),(1649,86871888846983),(1650,124806650757288),(1651,8412557571359201657000),(1652,1026919682631073959),(1653,1089950282312196177),(1654,4501523526773063172146),(1655,9298249016208954138736),(1656,1089956880120168541),(1657,9150675031733708955702),(1658,513440046414766103),(1659,1058449279075877039),(1661,4612194984015260254237),(1662,1116946039942357079),(1663,6789226075724801294471),(1664,8929246549407895470222),(1665,842269349196734606),(1666,128658296397871),(1667,576514084792041504),(1668,1139539913106628796),(1669,52896334436872588398510110),(1670,8670987630975357599883),(1671,1103514963841310900),(1672,698092029250625550),(1673,53199193135121246081597470),(1674,842269349062525062),(1675,56523739193092021818949664),(1676,1089950282311655439),(1677,128655343706227),(1678,963853886832238615),(1679,549505682375450686),(1680,8264843986837359870045),(1681,1008905284121591904),(1682,47153494062834282639663137),(1683,1089950282312065105),(1684,66498447197157976588845200),(1685,711654509138894875),(1686,1085492319867273425),(1687,810742502202146832),(1688,9150620988537844391975),(1689,128653061906456),(1690,33249260460538089728892942),(1691,3800421135787424604191),(1692,963839045975851037),(1693,95667712679960),(1694,4722875423716425531439),(1695,247715573772001294),(1696,355810761995763743),(1697,1058467422225785007),(1698,1294399),(1699,114910240563337),(1700,15704383535),(1701,1080965627274182828),(1703,1035914785915191329),(1704,9150688561780017922200),(1705,1085463728873529489),(1706,463918595744325646),(1707,16242262139),(1708,1035914782559182865),(1709,3837386685927263756335),(1710,117655999504470),(1711,8744598960837414461610),(1713,846779546430816403),(1714,87421711753363),(1715,96217939001489),(1716,6862837357200896417807),(1717,1058442681200525451),(1718,87421711687819),(1719,9335119941277587988510),(1720,97315168149536),(1721,5313207278264977317920),(1722,68723436617760),(1723,8892294512816187367510),(1724,2821373700993083835039412427045494552882012192),(1725,579403091215366856953171738656),(1726,1053928081825996833),(1727,1053965466362183771),(1728,8412728726288996737169),(1729,1026944424595398801),(1730,1026944420635943057),(1732,1094492369409720377),(1733,72542264296171569928200206),(1734,15704481870),(1735,563016477834666016),(1736,1139543211641364653),(1737,12013789331),(1738,16107036719),(1739,1116992772810154000),(1740,614073270923579870046956412960),(1741,601703543339235547127562600480),(1742,1085481872895901865),(1743,9335137998015349260457),(1744,8633895952002297872438),(1745,9334863243797691490351),(1746,8929260055253136105518),(1747,8892344072202022518817),(1748,134700644655253),(1749,123155771932705),(1750,12483256398),(1751,1008927826593251472),(1752,711654513434574991),(1754,1080987066341130273),(1755,74960116142588953004081182),(1757,1117015863494377505),(1758,4243192539750297198647),(1759,86869069840414),(1760,102265185591326),(1761,1008906382692761633),(1762,37783470306985980622995488),(1763,133056410091634),(1764,4612231007314721300512),(1765,128653062004760),(1766,76473708761182573486997692),(1768,837753100084658209),(1770,9335043392731394293913),(1771,8264983604474263158880),(1772,123153557487675),(1773,69519064343934264601337886),(1774,85771571437601),(1775,136355146301551),(1776,138554169589871),(1777,544992736026746935),(1778,995412625906122888),(1779,138554572234864),(1780,6973711525362110013470),(1783,136351656296505),(1784,9150404814659709632569),(1785,810742502202245148),(1786,1080962878159519856),(1787,8486020236247892090902),(1788,544999333096521784),(1789,9297996781647895527547),(1790,9298244509318241558704),(1791,1135035756072149085),(1792,623988277693617491513252724884),(1793,1026919682966642856),(1794,1049464069583937707),(1796,396364600662482969),(1797,36573806509518714615291935),(1798,136355146326136),(1799,128658296496230),(1800,1135035759562022942),(1801,1089973375009251358),(1802,138554706968699),(1803,138548129783824),(1805,15368953979),(1806,1080947480969617441),(1807,529893348768790931806861123598),(1808,16241868923),(1809,86871619936289),(1810,102264782938136),(1811,133051108515864),(1812,102266796204086),(1813,1035928530012168315),(1814,8855473044873370263623),(1816,9150422813660022513722),(1817,9298275991627162722397),(1818,9298122867041077305433),(1819,846779545692659869),(1820,131953677680751),(1822,9297969755651815989363),(1824,9335142502161846821044),(1825,4169428084752130891790),(1827,87421711728779),(1829,1089971173502894137),(1831,1067478468093370536),(1832,517972787932577842),(1833,15704973435),(1834,463918595878543382),(1836,123157584068704),(1837,102264246067216),(1838,3800421136337515962385),(1839,67705712670180088998838368),(1840,9150598488137800417432),(1841,74962256266689966742110352),(1842,4612231017210325721117),(1843,837755300987248698),(1844,711652313672663073),(1845,1026944424058912921),(1847,133053188816998),(1850,4169428079254035374094),(1851,76171182140359338062487722),(1852,8634040080387332194393),(1853,1035913683047768091),(1854,6899888521919587336334),(1855,842273747645841542),(1856,1035914782559707169),(1857,2287607951916737413137),(1858,133056410042454),(1859,9297843626821280489496),(1860,8117274542246028517515),(1861,4722875422615034650641),(1862,851250705900888096),(1863,126458870489184),(1864,138553901154415),(1865,118208171499662),(1866,1053968769125048378),(1868,78617229123606),(1869,1135040163111460976),(1870,1035896640617848925),(1871,1085491220087177392),(1872,76472970706746196960116876),(1873,8854955130917296472151),(1874,126456320450662),(1875,1080990366889271354),(1876,1080990369439408224),(1877,74961665921321318558793817),(1878,1116994970424639603),(1879,1116958684795871261),(1880,86871888060443),(1881,1089950282312196145),(1882,1139543210836074669),(1883,833236302962098193),(1884,5829828728713110102049),(1885,1058442681200550027),(1886,73145878858448118838509682),(1887,8929264529717450252377),(1888,544997680473178137),(1889,67077793103919),(1890,102816619421843),(1891,576527827814826031),(1892,8928800659505586618415),(1893,8928940288138948984946),(1894,68916926120267930039124104),(1895,4624936612328326437093035213947016),(1896,16241762427),(1897,557138306461838824963996549264),(1898,8892118868581959327883),(1899,4868241350068433632791428345151600),(1900,576527830096666686),(1901,8928800659505587036222),(1902,131953073193023),(1903,68010047157495888950247560),(1905,1089933785946120219),(1906,1058460825156141226),(1907,1058448729051619487),(1908,644075225155715142),(1909,941312800562167878),(1910,842273747041968275),(1911,517963990765715478),(1912,83018967040070),(1913,4169459600052776476686),(1914,842274847426166938),(1916,68915671611061580860604555),(1918,4464630029828477083673),(1919,941318849084194848),(1920,1058464122482843786),(1922,1139544860908789941),(1923,36876480731318336772235290),(1924,1085464828317253678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c4b689fb0ad5 0x256e12987a50076 0x25b62b38d5f17a9 0x64c4fdc24b169d) (w 0x151445c49ff8e86 0x33244ad87a30f0a 0x288c3d5892b0c3a 0x130c45c492b9206)) (q (w 0x1eac30e803b040a 0x24ac2dc85b68987 0x1e6c50b86a29173 0x27f42b08b370b9a) (w 0x1e7c1d3851117ce 0x249c1028d770496 0xeea351c7a90f4a 0xf041ca878511a6))) (q (q (w 0x30242b5805d0a2e 0x1e9466085f9048a 0x81449348d384a6 0x7cc63a86a311a6) (w 0x288c129803b0e86 0x22e43d4892b1206 0x22e64ff87a88d47 0x18443618d39190d)) (q (w 0x332445c8bbd061a 0x1ea40d587ab1446 0x1e944a486310b4a 0x1a8c25b820504a6) (w 0x148412b48b98076 0x252431882051172 0x1e9401d86a3096e 0x9a41e1463184a6)))) (q (q (q (w 0x22245408c33036a 0x1e7c0c986410b32 0x180420181f31842 0x94c3d285210bfa) (w 0x14842d28bce8d47 0x22e625b89490356 0xec32083250d45 0x234e1678df88d47)) (q (w 0x19fa481c2cb13e5 0x308443549279582 0x1e9c6ae86310e4e 0x21ae2a3850a8c63) (w 0x2f9c4898521143d 0x7cc318492b84aa 0x1e1450987988c63 0x17f429087a312b7))) (q (q (w 0x7cc4ad49ff83e6 0x35dc5de82050f46 0xec31889ff0b2a 0x256e12987a518ea) (w 0x7cc31881931b35 0x256e4ad830d18ea 0x249a49dc1931275 0x1e7c0c98a81036a)) (q (w 0x92c0da856a924f 0x13e456083530cfe 0x2224493852b06da 0x64c2c885930f52) (w 0x94c3d2879f0e86 0x1c9c63a81f30c62 0x151c41e44f992b6 0x1c9c2fe85210f46))))) (q (q (q (q (w 0x1e940f98c751276 0x190427c8d8904a6 0xc1227cc95b0c62 0x1a8c5188591943e) (w 0x13e40d5827b064a 0x13e64ad803b0c62 0x249a2c8c591060d 0x164c39387a91112)) (q (w 0x14b456184d71846 0x1e943a184f90652 0x7cc01d863104a6 0x13dc49b44f998ea) (w 0x94c3d281f30326 0x6fc32686448cff 0xabc26c809b04ea 0x21aa04dc1bd0556))) (q (q (w 0x64c47941bf8ba2 0x187c30886c30f56 0xec27c86310cfe 0x9d601d80ab061a) (w 0x13660f98193126d 0x184610285ab11a9 0x7cc318820f0e5d 0x83e63a84f90f56)) (q (w 0x27426b86111779 0x1e9427c8631041e 0x31d413a803b04a6 0x13e42618bbc8c23) (w 0x13cc3d482750076 0x130e30882530f4a 0x31d40f9854b0a15 0x13cc3d084c30e4e)))) (q (q (q (w 0x130e30882530f4a 0x1c9c26c831b0135 0x183c2e887a319ee 0x13cc3d088890986) (w 0x15bc17687430c22 0x1e9427c87ab0c62 0x9d4274803b04a6 0x168c318409b98ea)) (q (w 0x207204dc09b04eb 0x9d45b244c38a96 0x64c63a809b0496 0x2d3c3d4409b83e6) (w 0x18c43a181930b46 0x2a944b642758496 0xc2c096833489b3 0x70c0d5883910ae))) (q (q (w 0x33dc2d58ebb1982 0x81412085670a4a 0x18c427c809b09b2 0x1c9c12987a504ea) (w 0x1e2279c03b041e 0x9146548a9d0262 0x20e42c389548c23 0x6c2798611161a)) (q (w 0x13641028241048a 0x1e9431884f90136 0x83c393827504a6 0x22bc379403b8076) (w 0xc9c1918ba88137 0x1d04783874e841f 0x1bc2129c7530e8a 0x1b8437286ed1e0e)))))) (q (q (q (q (q (w 0xcdc055873c84eb 0x13e618a8cba89e7 0x80c53c85ab127d 0x18c60f98a368c3f) (w 0x16c44a582530075 0x92449f84e50b56 0x5a408a80491c52 0x1916413888502ce)) (q (w 0x19144ea861f1141 0x3682322c827110a 0x7cc0c08b051036 0x36434d84f30e82) (w 0x191400f8c1d0496 0x142a322c1690d7a 0x33cc498464d89e6 0x22b42d585a50ea6))) (q (q (w 0x152425584af0e9a 0x1d0432680111612 0x38a43a2873d0d7a 0x1dc03a88850262) (w 0x1524285464d8c8a 0x27343ce8ab88cff 0x116c23084ab095a 0x1d143a983e904a6)) (q (w 0x116e0f9864c84a7 0x94e08e85e104a5 0x1d4c1298bb50ead 0x178433f874d0b56) (w 0x7cc3aa84f30e82 0x2c346d042538e8a 0x1d040f982530e7a 0x2d5427980730d7a)))) (q (q (q (w 0x116c0b280e70076 0x191403b8075110a 0x12bc1e083bc84a7 0x15241b784110832) (w 0xec12985a50e9a 0x1d040b280c101ce 0x1dc03a888500ba 0x2d52129c45b0c8a)) (q (w 0x2c3444a816500ee 0x1d521dec12b1676 0x1d2c4d3845b959e 0x270c5ac87508c8b) (w 0x1d2c0c583150c8a 0x11f43ab847b08c2 0x31fc34d8d670cee 0x1916129889502ca))) (q (q (w 0x2d0425683ad0295 0x1a8e0f9867e8c9b 0x1d4c397c5ab0e9a 0x2843268e290c8a) (w 0x359c0b28077110a 0x13cc3a08167112a 0x2cd2322c73d04a6 0xfa4209850706de)) (q (w 0xec39787530e87 0x5a434d80c101d6 0x1dc5d887451c52 0x13cc3a086451602) (w 0x25c431d464584a6 0xef419581f30e9e 0x94c27986451696 0x1d0c34d42538e82))))) (q (q (q (q (w 0x2c040b243bd8e82 0x2c0457886bc8c77 0x31fc0b2464587d2 0x1d1c5d88645112a) (w 0x1912397c74504a6 0x3040b4816500ee 0x1d1c3a2872f077a 0xef43a2464584a6)) (q (w 0x27540b283bd8182 0x5a2397c6450e7a 0xef63978077077a 0x1cf41de8bb10df1) (w 0x39c42f43bd8c8a 0x1cf2322c16702ca 0x8ac32289d509aa 0x16c43a6854903e6))) (q (q (w 0x19163a083bd0076 0x191437cc07716bd 0x10421dec3bd0076 0x94c2d685a31116) (w 0x1d4c2d5874d06de 0x19161de892d0e82 0x91c2b581b71361 0xf1c33b875104c6)) (q (w 0x8ac1e08b2b0792 0xdbc2a482530e8e 0x1d043a985ab0e9a 0x82a397c3bd125a) (w 0x2c023a1c6450182 0x5940b486bd00ee 0x1d0c33b84a1030e 0x222c32280c10e5e)))) (q (q (q (w 0xef43a985ad0b46 0x61e129874703e6 0x22e016808b1d41 0x170a129c521114d) (w 0x2cf432d87fd1c56 0x7240588a5b0396 0x35144f2850a877b 0x8142e1c83103e6)) (q (w 0x7240588a5b077a 0xca46fa43bd8396 0xef60e083bd064a 0x2c34322c8310a15) (w 0x32f456387e68e5f 0x3b5c6a2872f05fe 0x16bc4b787ef1d36 0x339c6fa829b03e6))) (q (q (w 0xef40e481c10fa6 0x2a2a397c1cb0fbe 0x1e763db87439062 0x16bc4b787ef0a22) (w 0x35140f98217044a 0x1cbc0e481cb14b6 0x207674d86448f3f 0x1743c88beb0f6d)) (q (w 0x35142da816b0f4a 0x252428887e7103a 0x85c0f9879f1392 0x72c3ef872f044a) (w 0x724058472f877a 0x4bc32d479f8e5e 0xafc182481d825a 0xc12413c72f03f2))))))) (q (q (q (q (q (q (w 0x1d0c3f7483d8092 0x16a42d782050c16 0x20f432d87b71796 0x72c3e9882719ce) (w 0x1e7c39783bd0382 0x1e7c52d8d450392 0x22842e143bd8392 0x16bc2d989491a1a)) (q (w 0x8746fa45c3877a 0x1cbe14d824117d2 0xbae14d85a905d5 0x16cc20f8ea30fbd) (w 0x1e9417582dd0fe2 0x1fbc29786af0b6a 0x1dc6a242eb8b5e 0x9f417d865b0492))) (q (q (w 0x170c1de82eb0586 0x1f7c67687e685d7 0x196c03b88bd1036 0x184c2e1826f04fa) (w 0x16d43d287b707d2 0x1d0e1de85af0fde 0x1d0c3cfcbd10585 0x196a3a1c2eb077a)) (q (w 0x170c13e830117f6 0x23c420487f2904f 0x296c20f80770932 0x16a435783070fe2) (w 0x209c16182c50a5e 0x16d43d28743040a 0x16bc3f787d31a8a 0x1fba175c2eb077a)))) (q (q (q (w 0x1ff469a44098f3a 0x1dc1ca86ef0f22 0x206c102851700ba 0x10264a487df0812) (w 0x1e9228bc17b06a1 0x16bc2d985b50812 0x9f432d82eb077a 0x1e7a204c1f30b86)) (q (w 0xef420482c30e5e 0x1fbc0f98aa2877b 0x20c43f382eb0b5e 0xbae2d983bd040a) (w 0x3a432d8a5b0cc9 0x196a1dec2eb01ca 0xbac1248c030086 0x182c6a28b208813))) (q (q (w 0x2a743ed824b064a 0x1bbc18687d312fa 0x196c40e80430d9e 0xc2c20481c10392) (w 0xef61758eed077a 0x7cc377817b1095 0x1b412580750d16 0xaf4124824105de)) (q (w 0xef6175830d077a 0xaf4124804305dd 0xef4160830485df 0x16cc32243bd85d6) (w 0x31746a281f3040a 0x175c17583bd0406 0x8143f385af0fde 0x1dba175c5a9077a))))) (q (q (q (q (w 0x22ec28543bd8596 0x1b4a204cd4503e6 0x4943b545c382e2 0x20843fa45d78f6e) (w 0x824225460b8ea6 0x14b446f444b962a 0xddc27346458352 0x19961308b2c86ef)) (q (w 0x127a397c41f1c11 0x3afc24f47438836 0x3a34300479d888e 0x20761658dc68f3f) (w 0xd3a413c0d11d09 0x20741a9483d903a 0x212e3908876903b 0xd4242fc34503dd))) (q (q (w 0x34641dd486b918e 0xcac32e8d569113 0x79c42448ad9c42 0x17645d648af8722) (w 0x16ec74148c7974e 0x235630986810dca 0x181c683844f0775 0x17642438d270c1e)) (q (w 0x16cc7258a808777 0xc9462b8dcd0fea 0x22041c88265174e 0x181c1dd8d79115e) (w 0x1a42ec8e210c26 0x274c6ab8521090e 0xeee24385d90916 0x11d4553882b12b1)))) (q (q (q (w 0x389a227c7d510ee 0xc34684482b951a 0x2edc0ed835106da 0x355c4e986130c0e) (w 0x1f5443b84a90faa 0x3b02440c44713a6 0x389c21f87f5088e 0x355c32a87ef0882)) (q (w 0x13bc39b48f193a6 0x1fd471382d511e2 0x184c303843f0882 0x10fe2238e211aae) (w 0x181c3a982c909dd 0x355c71084470c26 0xb5465f87ee91e3 0x24b43fa851f083e))) (q (q (w 0xaa42d985a912de 0x355c710860711e2 0x183c444451f93a6 0x25bc53c488999d6) (w 0x12c44487370a22 0x388428a8395073a 0x12e4b584871aae 0x33ac1b0860f0c0e)) (q (w 0x12b21cec9170fde 0x10fc440488988fa 0x183c30982309103 0x8c40f8804a8463) (w 0x8c644084ae8097 0x2edc30786070095 0x11d4606804b9a32 0x1fbc4e987d508f2)))))) (q (q (q (q (q (w 0x12a440c2310782 0x12e1e0836107b6 0x181c1f185270f3d 0x149e3f78d5713a6) (w 0x149c60681db0851 0x111c4e987d50096 0x12e11888810fde 0x181c1ec898b08e1)) (q (w 0x355c5db87d50c26 0x111c025823113a6 0x76e27289488097 0x30c458642319036) (w 0x1d403b81a30262 0x56c0618cf487b3 0x184c02e83d9189e 0xf662238d571c42))) (q (q (w 0x81412281dd1035 0x38846ab83d90a4f 0x10ec2218ac887b3 0x163c182479f8faa) (w 0xf644638881864a 0x2734255879f1c4e 0x12c39b82051472 0xf6671089d31aae)) (q (w 0x274c1ec843f10ed 0x3acc1ce443f8faa 0x147c25786b107b6 0x21dc22787ef087e) (w 0x12c39b820507b2 0x274c3ea8d571c42 0x16cc4a48a868097 0x1b4419588ad14e2)))) (q (q (q (w 0x1ee44e9861302e6 0x355c102804b0f8e 0xc9414141739c42 0x8144e9861302e6) (w 0x1f1c0bf8e211aae 0x2a543a941738096 0x297c61483050fea 0x149c4e981af064a)) (q (w 0x17440d81b7040a 0xa0e7108d5702e6 0x1f6c5fc8d0117e1 0x5cc02e85270506) (w 0x355c10287d513a6 0x24e459641739c42 0x64459e8949061a 0x1dc34681a31876))) (q (q (w 0x181c293807300ea 0x81402587c70c26 0x231a141ce211aae 0x355c4e98e211472) (w 0x5cc37882831102 0x355c4e98e21040a 0x297c4fa87ee82e7 0x355c4e98e21155e)) (q (w 0xa0e0b9804b0f8e 0x5cc02589f50f8d 0x16a42618752873b 0x2745db85a50fc2) (w 0x7c41ce861302e6 0xf662348622873b 0x18041e0832b0da2 0xe743f78521115e))))) (q (q (q (q (w 0x388430382011872 0x1ee43ea8d5713a6 0xe76141804b0f8e 0x22bc36883c107b1) (w 0x28e43008ba70656 0x274c71086070a42 0x12c3e387b91aae 0xf1e1e3848687b3)) (q (w 0xf643f7804b0f8e 0xcac71b42838506 0x6241418d0687b3 0xe741ec86d108d2) (w 0x274c71086070de2 0xe7602587c70f72 0x1464290855b0fdd 0x184c3038350887f))) (q (q (w 0x183c303843e889f 0x1fba21fcd5713a6 0x32c430044c3878e 0x181c683843f08d2) (w 0x2edc3dc89d31c42 0x5fc3098173013a 0xa0c02587c7073a 0xf041c884c282e7)) (q (w 0x12c3e38d5713a6 0x181c683824b0507 0x5cc230804b0f8e 0x1f1c3038d06873b) (w 0x10fe0b984610096 0x14843f784c7090d 0x1f1c6ab89d30a32 0x130e309809d0096)))) (q (q (q (w 0x12c3e383bb0f71 0x5cc309809d08c2 0x143c45c848a8777 0x12c3e3848713d2) (w 0x38846ab820908c2 0x122e0b989d30986 0x130e30986071315 0x3884263c5a914e1)) (q (w 0x181c1418d068a3f 0x5cc230804b0f8e 0x11c61e184708507 0x3214358455b8722) (w 0x2a0409882d50336 0x16640da83070fea 0x9a461c84030532 0x184c303848b0bfa))) (q (q (w 0x148414181730faa 0x38846ab820913a6 0xe7426183bb0de2 0x16943ce87f48533) (w 0x181c14c89591292 0x5cc230804b0f8e 0x12f214cc9d31aae 0x99466c868d1452)) (q (w 0x388430382990652 0x118402587c713a6 0x147a14cc28302e6 0x3b44135848b10fa) (w 0x17321ddc2830532 0xcac2fb88c50832 0x1f1c4e98e210776 0x352c0b984610096)))))))) (q (q (q (q (q (q (q (w 0xa64768826b03ce 0x9c09a41e78506 0x1ac418488d10b66 0x182c18682d50916) (w 0x79c3fa835106a6 0x1fbc43e8ed104d6 0x184c303809d0532 0x5cc02587c71c42)) (q (w 0x231a013c283073a 0x1484130825d04ae 0x38846ab820513a6 0x1fbc1e3843e826b) (w 0x12c3e38027026a 0x1b12013c4470506 0x5ec0c286e507b2 0x321444d8d668097))) (q (q (w 0x79e45987ac82e7 0x12c3408173121a 0x9c2ec87b113a6 0x5ce7108d57040a) (w 0x9ae303846107a1 0x149c141c04317c9 0x28e42ff826d1692 0x5cc3d8826b0533)) (q (w 0x2cf41828a4913a6 0x33dc09a87b7040a 0x9c2ec8e211aae 0xa6467b426b8106) (w 0x81459e83051492 0x27f46878b488533 0xe761028b3d060a 0x79453882ef021d)))) (q (q (q (w 0x14a413681ab17d2 0x27e446b839d0bfa 0xa6423e847908ea 0x1ec4041826b0f5a) (w 0x8141828a4913a6 0x17646ab8cf7026a 0x44a041ce21004e 0x4d643b89f9005a)) (q (w 0xf640848a45189d 0x274c3098ad1005a 0x17643d681151c42 0xff4089426b804e) (w 0xa5c09a826b06da 0x1ec40b98a4917ce 0x96c463858f1a86 0x33dc041868104be))) (q (q (w 0xc144e980270bb2 0xa667108d57040a 0x226c0608157189d 0xff414c8025021a) (w 0x350c09a826b06da 0x231c2c78be7052e 0x20c340825f04b6 0x33dc5248305022a)) (q (w 0x5cc10287b10c26 0x274c6ab80270bb2 0x252461d40839c42 0x81412f806d165a) (w 0x2c5c3db41358a4e 0x181c12081e11766 0xc340b982050c26 0xca446381350d02))))) (q (q (q (q (w 0x355c4e98083064a 0x24e401385d91c42 0x184c3038083061a 0xca4463408382e6) (w 0x5ce4e98e21064a 0x2ecc34082590f6d 0x9040b981e1026a 0x17644e9824b19ee)) (q (w 0x38846ab8205004e 0xb5426387ba83c3 0x62c1a88353061a 0x181c0d581350d02) (w 0x81401385d90c26 0x20c7138e211aae 0x16cc3a2413583c2 0x39a461d8d3f1292))) (q (q (w 0x1c2403b8c49189e 0x389c02e823b0086 0x9c2ec8cf70106 0x4d40b98b3d1492) (w 0x7867108d57040a 0x339c0e5894917f1 0xa6616482aa84d7 0x206c0db826b0e8a)) (q (w 0x5cc182826f03c2 0x1ec44e98613026a 0x355c10280270bb2 0x20e0418e271c42) (w 0x20209ac0ad1b61 0x2b405481650106 0xa14056c0050012 0x1eda0f0c2b70526)))) (q (q (q (w 0x1ec4141426b8e2e 0xade63787b68507 0x26d4303896f12b2 0xa0c184830d0656) (w 0x9c2ec8d5713a6 0x38843098083013a 0x14845a687b68507 0x7c417d85a9179e)) (q (w 0xa0c177c27700ba 0x17643098083013a 0x38844e98d57004e 0xc340258b7a8507) (w 0x226c03583090d02 0x274c71086070e12 0x20c04e80270bb2 0xc5f2439d8c26))) (q (q (w 0x9f41778283073a 0x1ec46ab89d31c42 0x20c04e80270bb2 0x20ac3db42838c26) (w 0x5402582ef8212 0x226c48c815f0a42 0xa14184829704ae 0x355c4e98e210842)) (q (w 0x7843098083013a 0x9c2ec82830e8a 0x24040404b9b26 0x57e0258083000a) (w 0x24340848d3f1c4d 0x1c243d68019002a 0x163c021813508fa 0x10841428309052e)))))) (q (q (q (q (q (w 0x38840258c4f02be 0x1d140f0805d13a6 0x12e01385d90506 0x4d60bb81091c4d) (w 0x424086838f1335 0x22e425388ae82bf 0x2db43db41e18a42 0xbec0568b49130a)) (q (w 0x183c141804b03e2 0x17646ab89d31c42 0x184c041809d004e 0x79c340404b80ba) (w 0x5ec4868e27015b 0x17643d889d302ee 0x2c0a0f3cc4f004e 0x3884141c60f0c26))) (q (q (w 0x274128804b00ba 0x79c74686130106 0x184c041809d0c0e 0xe760238c9c83cf) (w 0x2524646824b1b3d 0xe7428a850f03e2 0x2743078173115e 0x148402e86130106)) (q (w 0x1f21ddc9d31aae 0x92c141407d836a 0x2614201807d0722 0x1ec471083bb0c02) (w 0x1743098083013a 0x79c3db85210096 0x274c6ab80270bb2 0x79e096814880fb)))) (q (q (q (w 0x183c3098d11173d 0x10f45b343c784a2 0x4443dd81731b52 0xb14165891f0212) (w 0x2264384801513a6 0x2c5401385d916ea 0x1f40958d570096 0xb0c3a2443d9c42)) (q (w 0x6c1a982c5087a 0x1bc340824f173e 0x2c545ba88990e12 0x184c041809d1aae) (w 0x183c025860700ba 0x9c2ec8e2100fa 0x27e423c85fe887b 0x42408881731b52))) (q (q (w 0x9c2ec87b1123e 0x10fe4e98e210256 0x122e21d84411591 0x2e7c21e8eb7087d) (w 0x93c00a860f0c0e 0x2264384806f0d02 0x12c58a805d16ea 0x176403e8e211aae)) (q (w 0x184c041809d004e 0x61409586c4887b 0x1bc340843d02ca 0x17645ba88990e12) (w 0x1f40258b15004e 0x1b1221ece211aae 0x29da21fc181153e 0x24bc48c44c38656))))) (q (q (q (q (w 0x183c3098307060a 0xeec15b44c780ba 0x389c21f84c7061a 0x181c025807d087a) (w 0x9c2ec89d31c42 0x12e3098083013a 0x9443db8af512b1 0x10fc1a8407d8496)) (q (w 0x1f418686071c4e 0x5cc71082ff00fb 0x17643098083013a 0x2ddc4e98d57004e) (w 0xade01385d90096 0x2c6a1ddcb7502d5 0x16da21ec6130c0e 0x92c6cf8bb309ee))) (q (q (w 0x5ac2278b5d18ba 0x389c21f843d0f6e 0x2c5415b830b0776 0x27401385d91aae) (w 0xc3402586130106 0xade4e98e2102e6 0x388415b82fb00f9 0x184c041809d02e6)) (q (w 0x274c6ab80270bb2 0x5ac06d844a80fb 0xbf403e83bb17b2 0x9c2ec8d57056e) (w 0x2e4203ece210096 0xb5c5d642b78412 0x17645bb43bb85b6 0x1f415b804b004e)))) (q (q (q (w 0x324a21ece211aae 0x1edc290850f193a 0x1eec0c082d51d82 0x339c26185a90d8a) (w 0x184c041809d13a6 0x16cc4a4843d1c4e 0x355c100807d056e 0x9c2ec87b11c42)) (q (w 0xb0c0e3889a889f 0x31742278e7d060e 0xadc02580270bb2 0x71e7108d5700fa) (w 0x14443dd85030f6d 0x25243d985a912b2 0x184c041809d0b66 0x9c2ec89d3038e))) (q (q (w 0x252428841c79aae 0x18044f4850e889f 0x1eda263c2b70a42 0x20c04e84f7951a) (w 0x1d1421e8e270c26 0x140e01385d9038e 0x2b4426f8c331091 0x131c5a489490986)) (q (w 0x140c2908601130a 0x17640e387b113a6 0x38846ab807d004e 0x252426f8aa68a07) (w 0x13dc29084c71652 0x2743d889d30a06 0x10f471386130106 0x355c03e81c70e8a))))))) (q (q (q (q (q (q (w 0x71e01385d91c42 0x17644e9843f1c41 0x10f621e8e27004e 0x4c421fccd302d5) (w 0x3884025843d038e 0x3274090404b80fa 0x22e419f8c51175a 0x131c12a85c51292)) (q (w 0x10f413582b70a42 0x27401385d913a6 0x355c03e86130106 0x12e02582c51c42) (w 0x21f203ec4eb09b5 0x29c45a481c7930a 0xa1219fc305167a 0xbba0e3cb49038e))) (q (q (w 0x17646ab89d3130a 0x184c041809d004e 0xbbe0258c4f026a 0x169c2dd8b93090d) (w 0x2a34713810f12e6 0x184c041809d0f6e 0x4d401385d90e8a 0xbbc0f0804b189e)) (q (w 0x9e40528e0303ca 0x1d143d881c719a6 0x20c19f80270bb2 0x4d671089d31aae) (w 0xa0c0e3c069090d 0x243423e87ac83c3 0x78404e4283936a 0x92c0258c4f0c26)))) (q (q (q (w 0x4d67108083026a 0x352c47f892b14a9 0x80401385d9026a 0x38844e98083067e) (w 0x26d41a841359aae 0x92c09a830d0656 0x184c4e98e210c0e 0x4d601385d90096)) (q (w 0xac42ba8807090d 0x313c2d387990b76 0x20c04e81bd0096 0x9c2ec87450c26) (w 0x184c041894483c3 0x9c2ec87450596 0x5ec48680ac85df 0x181c40240ad8f62))) (q (q (w 0xe441eb8a62867f 0xcfc340826b0a42 0x30c71380ad0596 0x25240f087bb05de) (w 0x2746ab89d309a6 0x12c62786130106 0x4d401385d90e8a 0xb2c2d287ba815b)) (q (w 0x184c041809d0e2e 0x9c2ec804b121a 0x2b401385d90f66 0x78601385d90e8a) (w 0x274c45985b111a9 0x20c04e804b0f62 0x1eb405687b30c26 0x9ae01385d903c2))))) (q (q (q (q (w 0x9ac71381c71a7d 0x2743a2804b189e 0x9c2ec86130106 0x389c2a9868084d7) (w 0x274c0bb817b0506 0x1eb40258c4f0f62 0x9ac01385d903c2 0x367c0b98c3283c3)) (q (w 0x1edc29083910786 0x274c05687b303c2 0x9c2ec87b11aae 0x22cc34040ad826a) (w 0x7862d480ac826b 0x2b2135c96f0159 0x10cc25242ef8b66 0x5cc17d8cfe867f))) (q (q (w 0x18020b9ce21015a 0xdc06f817313d2 0xeec3dd86070f5a 0x176405681e113a2) (w 0x824290850f004e 0x38844e9826b12b2 0x9ac19f82ef1aae 0x5ce0f08d5713a6)) (q (w 0x183c303881f0951 0x9ae3db84eb04a2 0x21dc13585b30f65 0x1eec3098083013a) (w 0x7842458173015a 0x355c01385d90f62 0xb0408742ef93a6 0xf1c46b8ce70062)))) (q (q (q (w 0x9ac0bd805f08fa 0x16cc45987b30d02 0x1ec424582ef06c6 0xeec3dd804b189e) (w 0x355c4e981e113a2 0x5cc3db80ad1c42 0x20c04e80270bb2 0x181c55b405f8c26)) (q (w 0x13ac24382510c1e 0x17c3d685b30f66 0x1edc05681e10f76 0x27401385d902e6) (w 0x56a02fc6130106 0x17c71381770c26 0x272087c04b189e 0x313c3098083038e))) (q (q (w 0x16d405640838096 0x1e64062810e815b 0x17c7138083015a 0x12c62780270bb2) (w 0x12e40081d0804f 0x17e316817b1d15 0x904041c25d0ff5 0x142a056c2770c42)) (q (w 0x5dc37340c5804e 0x1ac2087ce230d4e 0x3120b9c6b50b9e 0x27b443341c783e6) (w 0xdbc77741d1963e 0x9ae23c858883c3 0x142a160c3a31dc9 0x1452177c1f30676)))))) (q (q (q (q (q (w 0x177c373433f8736 0x179c0978e888737 0xbdc3df43a39772 0x263c65987c485ef) (w 0xf0e6a482ee8777 0x1d821e3c2050a21 0xfa4728443d9756 0xf6c3c5836c890f)) (q (w 0x136e15480aa898f 0x1c9226fc0c102c9 0x61c0f744f78676 0x2872281c4f70672) (w 0x7ba28fc1330406 0x3b143ad457582d2 0x1c040f78503066e 0x13dc0f7857500ee))) (q (q (w 0x1d6c27b81ef1142 0x147c3804575866e 0x1d6c2ba80e901ca 0xcdc0f784f70a06) (w 0x13dc0aa8d4489ef 0x1e4c545878689ef 0x124e24986e08a07 0x2fc228fc3c11aa9)) (q (w 0x181c4ab4575835e 0xca45d345898c26 0x184c30388e08b33 0x173620d8df88b8b) (w 0x176660585dd1af9 0x251a2efcd7f0f59 0x1764261890d0bba 0x1a222ecc82d0936)))) (q (q (q (w 0x5ec2fbc6ad1166 0x20b426186ed02ee 0x6142fb460b8fa2 0x1f4430586cd0302) (w 0x372a2fbc5d90bbe 0x1b140c08185026a 0x97c38c41358f62 0x372c3408c0d0b22)) (q (w 0x164c438821b1c9e 0xc140bb817b0b2a 0x180437285ff060e 0x4d419584c308fa) (w 0x177c2fb85dd0f62 0x20b41768d570bb2 0x37c4b0413592e2 0x17de09989de8bb3))) (q (q (w 0x323a263c3d5098d 0x7ec76a460b8d72 0xf4631583d083f7 0x20fa310c53f1de5) (w 0x189c01b46238a7a 0x12e650804a806f 0x3512313c907133d 0x28bc27b462b98e2)) (q (w 0x1c9666f84f68d73 0x55a11ac54b0469 0xd8457f479d868a 0x20160d688588f3f) (w 0x76240fc3691459 0xe2c1fb41d9898a 0x122e221848a87ef 0x279a262ca6b09ed))))) (q (q (q (q (w 0x18942e0482b82f2 0x160e3128582907f 0x2e4a017c363005d 0x7bc38a4345868a) (w 0x216606e837c8e2b 0x3662433c1331df1 0x98400e48718676 0x112e004844a803b)) (q (w 0x11722aac62f0aa9 0x15142e3445d8c12 0x62a480008b8f 0xd42304c6290a15) (w 0x16e401b435183e6 0x16e63128814806f 0x1e7a11ac3430469 0xf74017462986d2))) (q (q (w 0x1e7e03a8866805f 0x355a433c0d917f5 0x17443fc487d8b46 0x16ac3ee48818fd6) (w 0x16ac3d948ad9aae 0x36341b788ad0bba 0x168c706841f0822 0x394c57c80c71aae)) (q (w 0x22be2ee8668915b 0x226a456c8ad1b95 0x35ea45cc131115e 0x231609a86070bba) (w 0x22b40b28bb11171 0x36445748c78406 0x80c46380d316ea 0x17745d648af915a)))) (q (q (q (w 0xc9403b897f184a 0xc1409988b90652 0x22be45789710616 0x59a438c5a310e1) (w 0x23146b948c794fe 0x25c426181350836 0x184c04e8e5315f2 0xc1c09988b9190a)) (q (w 0x231670688ad115e 0x18044fc88d11da5 0x23ec46285df04d6 0x32142c881a91ca6) (w 0x22bc18381331172 0x25c46ab8c23115a 0x25c42c887050436 0xc342e2426b915e))) (q (q (w 0x355c2d18e0d04d6 0x9ae7298af9026a 0x16423eec5dd0fb9 0x9ac4b881af064a) (w 0x181c438426b915e 0x27472981351aae 0x3214182830d0c26 0x9ac18581331172)) (q (w 0x9ae41688ad115e 0x1646194832519c9 0x1b6a438c87d1c19 0x1b64376487d8596) (w 0x22b61958aaa8db3 0x25c409a8a6d0d9a 0x1b647298af9105a 0x18d2457c5dd04d6))))))))) (q (q (q (q (q (q (q (q (w 0xb2c3d787070632 0x184c6ab856f05da 0x34416589d70c0e 0xdec518865e8633) (w 0x181c0ea824d013a 0x20b44b881350c26 0x2be413588710596 0x75645787b11ca6)) (q (w 0x184c303831d069d 0x16240ea8318849b 0x19ac08a8117049a 0xb2c41681350276) (w 0x1b644388e5315f2 0x1b1208bc8af04d6 0x25c409a8117115a 0x2be413586d9105a))) (q (q (w 0x1b1208bc8af1ca6 0xea09ac6cd0bba 0x355c72981170b5a 0x4ee0318e74822f) (w 0x7563e585d50ec1 0x149a126cdd10ec1 0x163c3fd426b92aa 0x9ae1358c3a8633)) (q (w 0x159218ec53914c5 0x148c25385691c0a 0x174c3ab437b874e 0x14e6700814c874f) (w 0x162634e82d50edd 0x1b843c381250eb5 0x181e55985fa8b1f 0x18d63d6897b0ec1)))) (q (q (q (w 0x4e23d7c1fd1981 0x2403c41398086 0x2e343de4871800a 0x1b941cd8398915b) (w 0xe6e43e86f28733 0x12921dec3bd0e79 0x35c617437b86f6 0x23164068bc6915f)) (q (w 0x23466a2839b18b1 0x234246acd450749 0x119c3cb48d184a2 0x1bbc034879091af) (w 0x1eb42e987ca91e3 0x1afc190877091ff 0xe9c48048c39186 0x2cca1d3c4ed037a))) (q (q (w 0x235c3c349078b2a 0x20e130808291af 0x24663ca85490fc5 0x1f4248fc5ad004d) (w 0x2402493c7b10bba 0x9fc57c81bd0fba 0x9fe4168027022e 0x1f76313842d0951)) (q (w 0x1fda480c5ad07e5 0x38b43c8492b99e2 0x1d3406886ea925b 0x1cf42ed8752925f) (w 0x24ee58c8756926f 0x24fe3d885e10ec9 0x377436381850d05 0x255e00a8168928b))))) (q (q (q (q (w 0x94085495b81b2 0x63c6ec824c92c3 0x168c013496b9c4a 0x1e446aa87de92db) (w 0x2e54613892e92fb 0x1034427840f081a 0x224e4b68892925f 0x1bca41fc4eb107d)) (q (w 0x2f224c5c69505aa 0x26e24c7c25b04be 0x33dc36c499b8656 0x263c621899f9336) (w 0x2b5c24a8c2c934f 0x20a45f488eb004e 0xbb44c7822b12ba 0x269c36c802b1b82))) (q (q (w 0x101c05e49a79b82 0x23aa05ec14d060e 0x11f454980bd025a 0x263c4cd810f1372) (w 0xbec5f48108817b 0x22ca203c0a9014a 0x33dc38a49b18dd2 0x7cc5dc89d18656)) (q (w 0x2f605e89b1131e 0x1bbc0f7828f0dd9 0x26c441482409363 0x8ac0ef81eb1146) (w 0x228e37a82ed0352 0x23ac42084071619 0x263c015895d00e2 0x1bac32389b0880f)))) (q (q (q (w 0x228c08986150cfe 0xac37a86e903de 0x2ee4059812d03e6 0x16e437949b18dc2) (w 0x136450b86eb0dde 0x91c63383ad038a 0x26c408980970122 0x1ba40f788eb0166)) (q (w 0x228c2038bb90056 0x263c4d380bd0dce 0x1b44d88650880f 0x53226cccf700e2) (w 0x4b405981df1d9a 0x25c37488eb048e 0x101c26c898f0056 0x263c05e89a71772))) (q (q (w 0x13662028112880f 0x1bcc22182e3183e 0x1bc42a98461159e 0x228e01586f50dd2) (w 0x42421d84430b41 0xa0466980a30216 0x1adc19088a3123a 0xac37a86e91b0a)) (q (w 0xcd2140c98f11d6 0x6a437482811b0a 0x142a05ec0bd080e 0x7cc140c1ef1182) (w 0x168645f850a880f 0x7bc1158829165a 0x7bc28548a385da 0x310c4518280934f)))))) (q (q (q (q (q (w 0x26e41918de9131e 0x742140c99b03e6 0x1ba40e8c2f507b6 0x228c04d850a9147) (w 0x43c708842503de 0x7cc4cf850a8137 0x26e21281ef0136 0x2b2c56e8d57080d)) (q (w 0x286204dc2810136 0x98c45d81ef04f6 0x109604d898f03e6 0x7cc2128117134d) (w 0x26e04d82631176 0x312436d81b70531 0xc14328826f04ee 0x292432e898f025a))) (q (q (w 0x8ac04d882919ee 0xa0434a82ed03de 0x350c2a9409b9372 0x11ac4fc86330dda) (w 0x29c05186e5021a 0x1bbc47586f50dd2 0x43422186f28503 0x1bc405480a5159e)) (q (w 0xa044c38ad70616 0x2f2447586f503f2 0x27a447689ca814b 0x88c08384b1130e) (w 0x2a41854107861a 0x42c2ec80d71106 0x3034043843b016a 0x147437780a5020e)))) (q (q (q (w 0x236c4758d03000a 0x8940fc830d0dd2 0x1adc5e483290dea 0x1862043c09b1772) (w 0x15ca052c6f108c2 0x17c428c851d114e 0x245c23089e9188a 0xc3446d86e90aa6)) (q (w 0x21c19281f30dea 0x1b92043c09b1772 0x253c28e40b599f6 0xc8423586330dde) (w 0x33dc36c86e50dda 0x41c45986f4820f 0x1adc04381f30dd2 0x2f2043c09b1772))) (q (q (w 0x1bb205ec09b0356 0x1bd419086ef016a 0x15e42d2891a816b 0x9ec37889490b9e) (w 0x32f418284b304de 0x8ac37a80b51052 0x96c13188b305da 0x92205ac6e9131e)) (q (w 0x293c3724107839a 0xa0637a81f303de 0x263c44880b5064a 0x1adc5dc808704c6) (w 0x2b8a043c0bd0136 0x263c18286510b92 0x33dc32e8b3d04c6 0x2d6176822b1052))))) (q (q (q (q (w 0x22ec70881f3134d 0x21c05e8de9016a 0x1c641ef83988533 0xe66131811518fa) (w 0x15c13c8d1302bd 0x5241838913029a 0x2dc14c82630732 0x4f405a809b0dd2)) (q (w 0xa6605e80871bd2 0x30ac26b8d0b044d 0x2f240fc80550452 0x2d409e8299131e) (w 0x2d604380bd1bd2 0x10220f3c0b303cd 0x7c62442278db2 0x2cf45f386510212))) (q (q (w 0x89c176822b1052 0x4f437482630116 0x2742045c0b71bd2 0x2ad2045c08b03e6) (w 0x30ac3288071004a 0x4f4045898f1792 0x2f40438de9016a 0x7bc33f40878136)) (q (w 0x9cc4e689a08117 0x268c6c0409b88fa 0xbba05ac9ed1356 0x169405240bd8a96) (w 0x1ba443b86f50b56 0x4f62d8803a814b 0x21dc37a83210149 0x2963748b1f0d6e)))) (q (q (q (w 0x29462281ef0b41 0x152435040a583e6 0x32c64f884a83df 0x355433e42278ffa) (w 0x13ac6ad42298d0e 0x1694113850a8533 0x308c10a85748733 0xe62204c21d0442)) (q (w 0x280c1108c23004e 0x102441781f3043a 0xdbc33943998b52 0x44414e810a8813) (w 0x46c69586be853b 0x262208cc1190ebe 0xc4c360411b8a5a 0x148453288048627))) (q (q (w 0x110e16486a4884b 0x309228ec17b0ced 0x9846cf45738a8a 0x1bcc4278c148b43) (w 0x5c436745c98dde 0x80422745d98dde 0x3902227c5b30a52 0x1ca22f8c329035e)) (q (w 0x13dc281461991ee 0x1c9c20487388a07 0xcec5d287310e66 0x10262da82a9038e) (w 0x1edc39a833b1515 0x90428184090fde 0x1e3c0f985a9057e 0x17c4110821b060a))))))) (q (q (q (q (q (q (w 0x86e2d98329089e 0xca410d85a919b1 0x13f4257421b8b5e 0xa7c78242218a1a) (w 0x1a3c45987c8857f 0x6040c281890d66 0x64434744098fae 0x11fc17c444f8f92)) (q (w 0x1a4c0c486a685f3 0x63c0c086c689fb 0x2c7c256450389fa 0x2ec40698b0e8a1b) (w 0x17c61058d671aa6 0x2c32319c54d1419 0x152c26e46519072 0x2394252465d837a))) (q (q (w 0x1dc32b46738a42 0x5940b481310cff 0xcec3988d451142 0x1bba349c3370ece) (w 0x1b6a363c68b02f6 0x1a14437451d8a3a 0x1a160bb817b0cda 0x1c662c682711789)) (q (w 0x347a39ac41b1dfd 0xfd408548058ba6 0xc6643f831887eb 0x15f42bc83e916fd) (w 0x160c74088088afb 0x36ec0f982511882 0x1bbc0bf87c49053 0xcca414c8291097)))) (q (q (q (w 0x16bc14342238446 0xfd61fd83f4850f 0x9a143c2870585 0x94441a48a38b5e) (w 0x229e6ec8760906b 0x22ee35285d30d69 0x1ba637481710d91 0x12bc2a983b113f1)) (q (w 0x23962a682ee8763 0x188a475c5d30d82 0x2d44524462386de 0x6ac4ce494f961a) (w 0x263e56786d4930f 0x198a4cec4eb1bc5 0x1442331c0e501d2 0x14fc360499f9cee))) (q (q (w 0x16ac36544c98992 0x268626486d10a7a 0x269e09481270ccd 0x31cc3cf82031645) (w 0x272e12c86889363 0x2e8a4e8c42f095d 0x61c40849d38676 0xce46a285b31023)) (q (w 0x206c03b819c93af 0x6765868cd11016 0x1bf24efcb97106d 0x279e0b3889500ee) (w 0x4a437e80e9175d 0x27d66a28127066e 0x1bf44fec0e902d5 0x27d419b8d45198a))))) (q (q (q (q (w 0x1dc65386fc93ff 0x20bc19b8d4513fe 0x351441789f5112a 0x27fe03a8b3a93eb) (w 0x27d20f0c1e10cb1 0x78250fcd45172e 0x3940748b6f0b5e 0x27fc27b8a1f0182)) (q (w 0x27d20f0cd4513ea 0x329c33f4a1f8156 0x287c4ff81e11676 0x7864eb8d4513ea) (w 0x19fe30b8ee902d5 0x13da4fac36f1de1 0xdbc33f485590aa 0x19fe6a284f7072e))) (q (q (w 0x19a432c83e910a9 0x29ec5b78c3b0b5e 0x21566a280e901ca 0x2c418582bd047d) (w 0x3a403a82030266 0x2154331423f9a8a 0x7842f18d45047e 0x19642438668847f)) (q (w 0x9bc13e865710ae 0xb0c11e816a857b 0xaf41858ae11226 0x16d42d789491876) (w 0x16a433342bd9a8a 0x4c42d7865919aa 0x35140f089d7057a 0xaf6190823f0bc6)))) (q (q (q (w 0x8fc15e8baf1a89 0x30ec33f86cc857b 0x1b0c45085af1292 0x121e3658d450b6a) (w 0xaf42438baf0bed 0x275c6a2823f1142 0xce46a2818703c2 0x1db42c68ba0847f)) (q (w 0xcdc11f882f0b5e 0x399c30685d30bde 0x178c11f88c3066e 0x2b7c4f341e183c2) (w 0x1aec66a8ce0847f 0x178c2d787371192 0xaf60f0833b091e 0x121e19d89d3091d))) (q (q (w 0x17be19d8cdb091d 0x13dc19d89f50e61 0x78424385ef07d2 0x78415e89df13ae) (w 0x169c01d41e19a8a 0x1a9c49987c8857b 0x34409e45ef8e8e 0x118455789da827b)) (q (w 0xbcc02a85348c1b 0x12b44f68c0d0136 0x784285409b88fa 0x267c5718cf685e7) (w 0x14ec0fb4535840a 0x35543d341f78fd2 0x1d4c2d985b50fc2 0x1e4c67581f70672)))))) (q (q (q (q (q (w 0x1fda0fbc05d00e6 0x2c2331c7b903c2 0x2c619c875313fa 0x317416181f70931) (w 0x1d4c58682030382 0x351419d83390e6e 0x85c3318a311872 0x1db43ea83070616)) (q (w 0x1d432c41f7866e 0x1c94358467f80ee 0x16a406080db0fea 0x16cc3f0867f02d6) (w 0x1d4c2da827d0f4e 0x351419d83390e6e 0x7de0fb83370eda 0x32da1e8c46907a1))) (q (q (w 0x1d4c361c6590cfe 0xce409981310e6e 0xcdc3b68d450676 0x15aa0fbc1f70e4b) (w 0x17416181eb0a3e 0x2e9c0b582610382 0xc2c3cf832918ba 0x1f843318a31060e)) (q (w 0x1e9c27b87d50b66 0x351419c87530b6a 0xcdc3b681f70fde 0x1b0a0e0c33b0e6e) (w 0x1d4c0e081330262 0x1db419d83390e6e 0x9120e0cd45066e 0x19fc04180b105f6)))) (q (q (q (w 0x1db43ea827d04ee 0x1c940e08d45066e 0x2c65f781f70fde 0x2c6058833b0e6d) (w 0x7de01381c18a16 0xb7a28fc0b1038d 0x7cc0e0466395a6 0x2c476487368383)) (q (w 0x12b2361c02703e6 0x16cc3a947259d3e 0x1f842d887a701a2 0x1e9e7658ebc8e6f) (w 0x1fbc31680b11db5 0x2d1432c462d9c42 0x1b0c52481310cfe 0x252a316c30d0c5a))) (q (q (w 0x18b4405889503b6 0x12e43b641db8d86 0x34433581151492 0x1d4c223830d0d86) (w 0x1f842d989110de2 0x76e0ed87ef0a7a 0x16943fa862503ed 0x1e9a0edc1db0fde)) (q (w 0x7de3618bb1195a 0x245425cce990a4d 0x3043ea8b0d0c86 0x18b636182030012) (w 0x1e9e00f80191035 0x19645aa80a71619 0x1bc232cc6c30f4e 0x1e9c3ea89b10c5a))))) (q (q (q (q (w 0x252a316c6590d86 0x196431680430462 0x24f4118c4470d86 0x8c61188d570382) (w 0x16943a988e10fe9 0x19662728c3e8c5b 0x1ee23f4c41b160d 0xc942cc47b9823a)) (q (w 0x13e62ea84f88b33 0x209e058882702ad 0x24f21c8c3911279 0xc343ea839108e2) (w 0x16cc40e87528723 0x2c43c985490fc2 0x32ec1c884718496 0x28dc1c8c4f90fee))) (q (q (w 0x1db240ec02703e6 0x13e43b6482f9dc6 0x13e636181f1040a 0x2c42778d750ed9) (w 0xb2c42ac4470d86 0x245649e851e9193 0x147c0f9844708e1 0x24ce3dc881c88e3)) (q (w 0x156a4cfc4e31765 0x21541a787f7061a 0x111c05887d50592 0x24f4358847103e6) (w 0x147c3c9853f0fde 0x1e4c2a48e6e869f 0xd3c3a946b18a3e 0x7c4499434f8d62)))) (q (q (q (w 0x8c611881648d63 0x4c454e82051279 0x11c428f86c30462 0x267c4958d068463) (w 0x1f841c881f10482 0x349c29f85490fde 0x3b2c10589150f26 0x111c36181151952)) (q (w 0x11c428f860f03e6 0x8c43b6834f03ee 0x91444b867e8723 0x14fc3f786b10d86) (w 0x11c428f84470f26 0x1db41a781f70da2 0x20ba0fbc3910462 0x19ac0ad805d12ba))) (q (q (w 0x16cc488875301a2 0x1bc422386c30162 0x56e269891503ee 0x56c3f085490f25) (w 0x209c3a9415b8a3e 0x7dc37884470b66 0x7c440e876c8463 0x111c361824512ba)) (q (w 0x111c0588158869f 0x1e4a1c8c1f70de2 0x7dc378839100c2 0x56c36182630d1a) (w 0x14f411887e08723 0x8c628f83910fde 0x1b0c10e8a49105d 0x4540ad81f70de2)))))))) (q (q (q (q (q (q (w 0x14f439b43918462 0x11c60fb86f10a3e 0x8c40fb8ee30de1 0x8145918a488cff) (w 0x9845d3867f0eda 0x56c36184710fde 0x56e1c88231022a 0xc2c14a84b9174d)) (q (w 0x111c36182051492 0x8c408a81f70de2 0x1bc4417815b0722 0x147c49e823103ee) (w 0x7de0e68c4882b7 0x76c22380b111c1 0x1fd431285b30ea6 0xa9a0edc7ef0b4a))) (q (q (w 0x111c0588cf70496 0x7cc46442318d86 0x1d4c11885990fee 0x16942d986650fea) (w 0x8c60ed86c3040a 0x20f214ac4330cc5 0x7cc18684470162 0x144a153c5b30ea6)) (q (w 0x15a427083d30e06 0x72c31643918ace 0x7cc22380b10482 0x1b443b687f7062e) (w 0x76c11887d50ab6 0x13e218bc6c3054e 0x156c3fb83170f72 0x8c43b681db0faa)))) (q (q (q (w 0xa5218bc6d1054e 0x7cc43542958b4a 0x111c05883170496 0x12c4e140b18462) (w 0xd3c1c882408097 0x34a408a81fd0a4a 0xd9c20083df029a 0x12c33a84ad0956)) (q (w 0x1f1c0ed86c30faa 0x35c405882a702b6 0x1db422382950fee 0x1f1c0ed87d50462) (w 0x355c0e040b182b6 0x2c6058893d0162 0x7020a6c5610bf1 0x2c43f087930a92))) (q (q (w 0x151c17740b1804e 0x1a8429f86ae82b7 0x2b247438a608383 0x7f62d680b083b7) (w 0x1acc35481db0161 0x109c21684190b5a 0x1f720edc42f0d56 0x1abc4de86290a46)) (q (w 0x1aa44d1842f03b6 0x282a0edc5b1084e 0x142c118c40b0672 0x189435082a78a8a) (w 0x355c21786b30d5e 0xc5e0ed86ad0b5a 0x26f421785b10f19 0xc5e3548427062e))))) (q (q (q (q (w 0x187435685d1054d 0x76c35086b30d6a 0x142a0edc42f062e 0x1ad430e85ad02e6) (w 0x16d434d83390d66 0x16c42d386ab03de 0x5ce0ed86a905be 0x1aac29e85ad038d)) (q (w 0x8c40b986af0b62 0x71e2d6864282e7 0x1122118c11d05d1 0xa9e2908655139e) (w 0x2b3c174844d0af5 0xc5e2ea858d04e2 0xd3e34c854d0d41 0x1a5c60e82630381))) (q (q (w 0x359c0398169014e 0x2c21a7c34f195a 0x49c0cd44018b56 0x49c34b440b8252) (w 0x118c232864a888f 0x14c46538cb8889b 0x25ac54f88ba88cb 0x11c627e86a71c46)) (q (w 0x18bc2328c350a15 0x13f4238834f1c46 0xd3e01e86a71c46 0x1aaa232c5a30161) (w 0x1843a041ef83de 0x1843ca44718cee 0x3641fb44b98d1e 0x1a0c72e878889f3)))) (q (q (q (w 0x13f61dd872b0f82 0x1d4228fcb730bdd 0x1eea291c6af018e 0x104c1f486a5083e) (w 0x318c24f44118822 0x306433044139302 0xfa401d449f85be 0x1a2c031897c8a63)) (q (w 0x30e06181728b33 0x355401d45a38372 0x16662cc87908b5b 0x2c2061c0c31a39) (w 0xfb42fd457f8afe 0x17be335803a87db 0x1fc22fcc54306e1 0x1b4041868f00be))) (q (q (w 0xc3418582490482 0x2c943cf86f30612 0x344494405f8fae 0x1bcc3ca817b142a) (w 0x1f5c592879f10be 0x77446d868f0eaa 0x17c4e4800303a6 0x1b6125824080bf)) (q (w 0x330c4ae83291101 0x2c9412081c30036 0xc341b889390612 0x2724184875510be) (w 0x2fcc661401b83e6 0x170c0bd83270d1e 0x1bcc1848b250036 0x2f5c4bf8cc28037)))))) (q (q (q (q (w 0x17c41c801b00ee 0x24641858b250612 0x17e03b89fc8037 0x35140e4881b1431) (w 0x145c34741c383e6 0x1bcc6a281c300e2 0x10840e4806d00be 0x1400d8919061a)) (q (w 0x142a036c30903e6 0x6c01381f31232 0x1b4333827d0156 0x36c1b7841080db) (w 0x157445087a90182 0x1f8c3ca8a791a8a 0x31400d806d0162 0x6e0f9801b1232))) (q (q (w 0xc2a036c1f305e5 0xca4661401b8036 0x293a055cb250612 0x70e0f987bb03c2) (w 0xf1c64e84e10ad9 0x377c3f888ed108a 0x89412081c30a7e 0x70e3ca8309043a)) (q (w 0x1e5429f8d450c35 0x1eea0e9c4ff03e6 0x330c13d80b11516 0x33dc182825b04be) (w 0x14fc6a281d30fd6 0x1eea0e9c1f30f2a 0x149a0eec7f90ba6 0x142c0ee859103da)))) (q (q (q (w 0x8143ca853f03a6 0x1bcc2e18d45022a 0x7b423641d383e6 0x35142e181d30fe2) (w 0x74e08a86f3040a 0x2c942938bfd1985 0x70c3fc41ed840a 0x2c9400d80ab1986)) (q (w 0x16cc21040ab840a 0xce406241c390e2 0xc2c0e1819d0eaa 0x7142d581ed0612) (w 0x97c33287f10a7e 0x1e54055801b165a 0x562055c1f3040a 0x45402e86f302f6))) (w 0x17d20cec68f0156 0x1c380ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,119309226336310),(9,10847144907794660253719),(13,74961887160650264221007992),(14,8892371099301103132841),(19,1982587),(20,7969898747490334834823),(23,72845750544066088493457553),(27,1035928528602734689),(29,14362787926),(30,123155504037921),(37,8892357587952934977693),(38,76473450479738993033724076),(45,62871669594184056575180936),(47,824254949747802247),(54,68727664918619),(62,36574175502955779451183151),(63,409860003831472142),(65,8892357563211104788655),(67,6899870500373311791134),(69,5829747655121643888670),(70,66498631664601462463430801),(77,626470204061682467768225734801),(78,11677450286),(79,282270278373146871828672757766),(82,1013431425616298014),(85,9150643509288452178040),(86,596756014607177867081553363110),(88,1982578),(90,1026944424528289937),(94,8188125231),(95,995394484165582994),(97,1013393482733314071),(98,133049497796670),(100,117570471175457090184601610),(101,15705358447),(103,626472622171585122908642083016),(127,66498926681891257304948876),(131,1040427732599685255),(135,123155906756641),(139,15704932475),(140,837756402578743323),(141,9335137995814782705837),(144,129206173704365),(154,128653330440220),(156,837756402512576655),(157,4169428079254035619857),(158,1040431573171953687),(166,72846525437937515333279914),(167,9335043388333347782801),(171,279240771163602966),(172,279240771163602958),(173,8188157999),(174,279240221072211982),(175,68916926097749931902288020),(176,716157013416091783),(182,9297870667660967288857),(185,123709487775768),(195,100067303481398),(198,702645114417979425),(201,14362001441),(204,91819019944070),(205,94018043199622),(206,5030619470047817532925748727185470),(207,124804368777350),(208,277331515939561726010775109666),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,1085492868750647441),(220,963870386419859479),(223,576529478961315887),(224,131951596789784),(225,74960300686607932571377784),(227,7932942224892393373842),(231,819750800968704134),(232,1121521666641600657),(233,41210834797670551777269355502640439416),(234,1135030263882932320),(236,277330306866150144393750085666),(237,1013429227599626264),(238,138555109105784),(240,8389353535),(243,6936818031167041331340),(244,74961887142624318423302241),(247,126454038650904),(249,129),(250,14362820694),(251,8671010148973494280327),(253,1085463729074856075),(254,1761394),(261,96217938968721),(262,1053937981860438154),(263,68915745429563624255717533),(265,626468388938715869480406302854),(268,435807186179695350994978324614),(269,139100771770541),(271,5387097863744825597977),(272,1117024664621424808),(273,76170001332538897415151752),(275,1139537164663234671),(276,8486150840086859743246),(279,132506252443793),(280,4243160997508596293661),(281,463901001410535438),(282,463901001343385614),(287,6863013050369701003322),(294,1008908581313396769),(297,9335137998013403193519),(298,139104060121269),(299,1139540460647653546),(309,1058470169796796585),(313,139103322177693),(314,73148645874547378312429594),(319,1053968764896665639),(320,138549069201438),(321,1139532212363542561),(322,1089971177462849682),(323,56221839838157080735432850),(324,1026944424864284817),(326,2312442301262406305528384630046738),(327,68727060914238),(328,21270163250965454503833656164096737346),(330,76473487400253689039716577),(332,36574175471421786570547247),(334,972877035583225992),(339,76473708761182572614697112),(347,1058449279075737739),(349,4612231017210057261081),(350,16711598166),(351,139102986379445),(352,129206643695786),(355,1121528813669064924),(358,4464575970687882436630),(367,1139543212178546904),(368,9187577554574280925337),(371,98416962257043),(372,517946946456313882),(373,1080966727188471920),(375,8188182575),(378,1121521666642018461),(379,125909115060257),(380,1139544310683238557),(385,1085463728873414795),(393,85767141957691),(395,37783396492986988374745143),(396,1139531664017686696),(398,9298240006267967471788),(414,15435948122),(415,1062978718434410635),(416,517963990832963654),(418,2914833287466285522966),(419,355810211233259542),(420,85772108693537),(421,626470506366937860168507170961),(423,123155503128600),(424,34088887386144),(431,126456320352314),(440,8188182590),(443,8560329705973458714759),(445,9335137998015148343476),(446,7969961829224554872966),(447,819754099772031030),(456,4888645093211510583189242364878991),(457,70125667467947568205463687),(460,1139547610023338157),(461,1116992773749678110),(462,14027415695),(463,67706708789828976325885984),(465,67707963308071667656384545),(466,34088887451680),(467,9298194941127722131495),(472,8412728721887192031373),(476,495439944778072134),(477,131956428898385),(478,1116994974383554617),(479,495439394686681102),(481,15704473647),(482,65289816507438526236926088),(483,1062978719843836079),(488,4169401059852140388369),(492,1139513521471742109),(496,517946396431851546),(498,9335137963375833579550),(499,752164363649351735),(501,53332488618016),(502,9335147005764628611242),(504,121510397894802),(506,959382729375531144),(507,63173790476715710720688274),(508,76473450479738993235148974),(511,1053965465556934752),(512,1892466),(515,128653464649758),(516,1139547053219913757),(517,770202957992124550),(518,48384350765126),(519,48384350765078),(521,47153420203786647385079840),(522,138553498763357),(530,76473524293741836055969961),(532,1139536065151565969),(537,9335169527061703041229),(540,4243233072696968011855),(542,8634085135077652299868),(543,6936818032266620067982),(545,83568923975735),(547,48060594305462168882036760),(549,73148682898672905106964619),(550,117269494288334069109948482),(551,1117015862554853409),(556,549489738181656650),(557,74960115993963020622987318),(558,302090920856209824533436432410),(559,549489187821797402),(562,2039922),(566,1085463728873414798),(568,819734300642762767),(569,4612235521360111566877),(578,138553566240924),(579,11677876287),(580,3800466176182080364561),(581,76473487373228242582053017),(582,67077592064031),(583,12215238702),(584,837755302798901281),(585,86871619780641),(586,85222285762590),(587,3210012722241076453390),(588,68915671633582329186009230),(590,309519165554813892500698562607),(591,1139543212178546903),(592,576514084523606048),(593,17594266599438),(594,1139543212648317132),(595,129758144512209),(603,16242262243),(604,1116971880478400527),(606,139104932995150),(607,1859799),(608,68723436617776),(609,1139513522008613021),(610,481935193411149850),(611,1013426478417846350),(612,5755947164180303822876),(618,70376462598203),(619,1085470876840091821),(620,8154433775209471484040),(621,12549873719),(623,10671570967),(630,138553901146214),(631,71031291772843339081515040),(633,12214329398),(635,639039),(636,517519691585268614672229220487),(637,1117020816129196200),(638,72544035688053640583184471),(641,123155772538913),(642,14832722075),(643,4464630029828476837910),(644,6899798441129268748321),(645,70376932360254),(646,1026944424058880157),(653,4612235521361185693788),(654,819742003264143393),(655,5030607101830246737927361733836847),(657,8855256894083166822423),(659,1058448728514699406),(663,12416393279),(664,963870383533678675),(665,4612231017210728382493),(666,9298240006267967332527),(667,1135037413930401964),(668,76170444040882567483965588),(680,309521584070648515997811310680),(681,1026944424863801489),(682,36876406899304394714972192),(683,86871888371745),(684,1085494517279613073),(685,9335137998015148032176),(686,7932924206644854997131),(687,396364601467789337),(696,131953878589552),(697,8633886968998272032847),(698,9335142475223409205418),(702,76166828186274406544891954),(703,16443531378),(704,8744306190573187645482),(705,4464621029225822289967),(708,1116994972370288697),(711,102265185222683),(712,1139535512979595432),(715,85767141728287),(716,72544035327731581707747375),(717,9335156008563756302517),(718,9150688575525389566132),(719,1117027414004367540),(720,9335137998015349252265),(721,68008792679818029053501463),(726,7896026175310087708686),(732,549505682576826430),(733,963870381855465495),(738,554009278647033888),(739,38690238395621754188316703),(740,74962256289177171707748382),(741,1103501218134016168),(742,544999333096513592),(747,1080966172666748955),(748,1080950782457413665),(751,128657893843040),(755,123155906691105),(757,8486322008206566809616),(759,7896026148918587023386),(760,1085463728135282833),(761,7969682571958972121223),(763,842260551895662620),(764,67077390786622),(770,9335151512112028033195),(771,139104597278893),(772,67078330368062),(773,9334903783343110029358),(774,74962293205195963123900509),(776,56523776109121263360934022),(778,564566249851293671611146838159),(780,52592516368292468266491950),(781,9150638973249540440126),(783,56523997470041351514079371),(784,508950193299922958),(785,4464621029226292305958),(787,9150670557827942711496),(789,842264949942173759),(792,8188182587),(793,4612231017209520439343),(794,1008908579703210080),(795,1094506661450473502),(796,14315123789751604543522),(797,6715331001492758904886),(798,131957099716687),(799,10884029392041627942946),(800,963869287847886934),(801,8929066404872709161106),(802,9335169526511208628397),(803,1085494517749383337),(804,80273610948675),(806,68010194627865137105731722),(807,7932942212247070113825),(808,73450914353572713774268550),(809,5132046385739734056614862401945740),(810,1139543212648243401),(811,1035908187906162790),(812,8892389116445774422183),(813,1080944184179867760),(814,463924642386993199),(815,68915671611059932532818076),(816,1085492869623152855),(818,1085494515534741673),(819,1116972981198831736),(820,1053922586415644778),(821,391843406298734618),(823,86871888756769),(825,1139543212648317149),(826,1085492869623152852),(834,8892344039765488967711),(841,126453904359487),(843,684627416971264024),(849,67077122154558),(860,463919145969770518),(867,1080950781652107297),(875,563003285842886688),(876,128653464657950),(881,8892253978219175354504),(884,125904685858849),(891,9335151511563211866284),(892,118209245339783),(894,837749804301860922),(895,396364600662482975),(896,80273610948686),(898,16980418748),(900,80273610948698),(901,1008886590141939808),(902,125903880405126),(903,4464548965584940433487),(905,3948067152569081397327),(906,128653464698910),(907,62126165450784),(908,309521584070639497802768932919),(910,1135006073687965820),(912,1139543212648308937),(914,132506252345520),(918,132506252083345),(919,544983388365709337),(922,941318849084186656),(929,4722911471757045719072),(932,126456051916854),(942,9150593984536695742522),(967,16108044399),(974,247715573772009494),(979,1058448728514551943),(983,71032878224385271357874344),(998,1035926881885814886),(1005,8412526041763293757582),(1012,563016480385064989),(1021,1026919683100868776),(1022,16108011631),(1023,8301958157414907936913),(1024,125359158403281),(1025,131956831797359),(1026,4612231014461949567038),(1027,3800470679781707800623),(1028,9150621011627119288416),(1029,1058442130840871051),(1030,1026940026482163865),(1031,132506252288153),(1032,100066228953142),(1033,68727195156542),(1034,576527830096863294),(1035,66524144877606),(1036,1026940026280878283),(1037,1058448728514674830),(1039,76473708761182573151494313),(1040,544997681010171936),(1041,1080949679992873053),(1042,1080949679992578107),(1044,614090803521236661190160408609),(1045,316945899096174978375140761625),(1046,15704998011),(1048,131957100691567),(1049,391843406298734606),(1050,508963939007725615),(1051,12483674175),(1052,1094477525801844870),(1053,123155906150433),(1055,544997684231733304),(1056,6899793937529641377825),(1057,1053965465220816927),(1059,76473450461725696653500592),(1060,1139543212648366288),(1061,1080987066475348001),(1062,123709018415257),(1063,1035914781552861214),(1064,118208171548814),(1065,118208171557017),(1067,963850593868234838),(1068,65289927305007554123473030),(1069,8302003194510626160776),(1070,76168193357941247314985006),(1072,8117274542246364078220),(1073,576493741612072992),(1074,132506252411081),(1075,788217356300263559),(1076,16912957563),(1078,4868323061665927315697924033347724),(1079,1085492869622636697),(1080,86871284777103),(1081,1134987379708313724),(1082,6862904954082770862138),(1083,1139536065151606984),(1084,123154966626337),(1085,1139547610225057937),(1086,819742001720664094),(1087,16980418780),(1089,7896026205551691227270),(1090,819735405792378934),(1091,792729753295634571),(1092,139103322112157),(1093,9150593984536427307062),(1094,1117015865104793657),(1095,4722929496602459209788),(1096,131951999442974),(1097,12483256440),(1098,96217939001483),(1099,87421510426771),(1100,102815008759955),(1101,842260551895662682),(1102,1058448728581857446),(1103,788217356300238987),(1104,842269348257251467),(1105,1499259),(1106,562999985160208413),(1107,123157785567328),(1108,792729753027223687),(1109,9187564041576979865757),(1110,1135035757279961163),(1111,7932928700348475007112),(1112,9335151509361906786461),(1113,1139536065151049873),(1114,103912103673888),(1115,8744526873552199966818),(1116,70729060245896936257798267),(1117,138548666654744),(1118,1040432130981970062),(1119,126454441304094),(1120,128653464559646),(1121,138550948626493),(1122,68916704736806203980669064),(1123,8633859947400709529754),(1125,1135035759427665981),(1126,837756400364691489),(1127,783706608773414975),(1128,74960116142580705794457630),(1129,4464634536726706446361),(1130,86865445584928),(1131,138544975421518),(1132,1008892084880662555),(1134,4058499894839288782862),(1135,9150670557827942449320),(1137,132505715417264),(1138,8187928623),(1139,972861642219094079),(1140,1053965469784858720),(1141,702630267453825052),(1142,129206173802669),(1143,1135039063399211180),(1144,1080950779504091151),(1145,562984042040131613),(1146,123709823836313),(1147,4243215057748501389391),(1148,79171347496993),(1149,136351858475181),(1150,7969817698090674757768),(1151,138553498493024),(1152,118211728793746),(1153,544969643799273504),(1154,1053965467771551777),(1155,1139544311152943261),(1156,87421711728787),(1157,65289669010057027776749704),(1158,86867928891425),(1159,1085496717645291693),(1161,102816753819802),(1163,123708548259985),(1164,136354877866095),(1165,9298275992726473170974),(1166,1094478076094660755),(1167,1761403),(1168,8053899350),(1169,9150548933144977547322),(1170,1117021357562339383),(1171,15705350267),(1174,1080990361923018823),(1175,8486322015905900060754),(1176,38690238436167345779466269),(1178,6862977020473640075402),(1179,1089973376619864118),(1181,1135009372893569078),(1183,15369453691),(1184,136349642858551),(1185,576490992094674969),(1186,123155772473377),(1187,1053965468711075873),(1188,16242229475),(1189,129207784136843),(1190,716158662683549838),(1191,76170997447705630625464474),(1192,1008924522420543584),(1193,8892393616199057277072),(1194,129207784038539),(1195,87421241860231),(1196,1139543212648317098),(1197,87421443186823),(1198,1058448728581857422),(1199,517946396499173414),(1200,7969682573058819367047),(1201,1139544862318485724),(1202,123153356161078),(1203,16710811702),(1204,4501523521823851372599),(1206,2039931),(1207,1859767),(1208,16913350779),(1209,1117027414004408500),(1210,544965794837291033),(1211,517946396499173398),(1212,139104060407989),(1213,70376126898235),(1217,8633913992245169840270),(1218,1139544862318485692),(1219,131953543487632),(1220,1085497268072218825),(1221,1116979579207491614),(1222,118210050646163),(1223,76168082564871418391527452),(1224,1135043461780512846),(1225,96218408665137),(1226,1040418383730794526),(1227,131951059410991),(1228,563012083009585200),(1229,9334903784441547784225),(1230,4464621029226963460151),(1232,5755947163080657977372),(1233,1026944424662982860),(1234,85772108251169),(1235,9150301219222755262584),(1236,4612235524110098907218),(1237,1026944424528707788),(1238,1049465718582927530),(1239,4280162589091381600311),(1241,563010433071145022),(1242,86871888314401),(1243,9150670557827942441133),(1244,86871888822305),(1245,68727060938811),(1246,1085492869623087313),(1247,87421510361227),(1248,1053965468308422689),(1249,8892357587952935305373),(1250,15101264077),(1251,1117016417008984216),(1252,1094477526070542490),(1253,1053921485226065969),(1254,15101296841),(1255,139104060383445),(1256,136904298914000),(1258,6899902026121131114550),(1260,6457072074813548388382),(1261,1135043453593067613),(1262,67623992098848),(1264,4538335941879778246681),(1265,4612235507613666000927),(1266,131957099815024),(1268,14832722058),(1269,544983387359035423),(1271,3800466176732373311510),(1272,4501523518525920698394),(1273,544969643799281696),(1275,8375664084311025746090),(1276,1026944424662892697),(1277,97314899681312),(1280,4464621029226963206169),(1281,139102986313901),(1282,783709904019308590),(1283,1035898291227181103),(1284,900821639964467334),(1286,563016481593212990),(1287,436896997308817433),(1288,716158662482206859),(1289,576519582283063358),(1290,2914864804417272725521),(1291,1121521666105114777),(1292,1089999761274945598),(1293,7896026202252887867535),(1294,842273747041992855),(1296,837749804301860987),(1298,129207784169611),(1299,1049399193229869126),(1300,4722803382616336891921),(1301,15704383578),(1304,1139513522210095258),(1305,544997684231807001),(1306,123155906248737),(1309,71031291808897980798419078),(1310,8389509179),(1312,4722911482202070376473),(1313,544997684231815238),(1316,1058449279075868826),(1317,4722875449008146145360),(1318,118208171483271),(1319,576529479162880062),(1320,7969961829224621981831),(1321,74959009283906837427200087),(1322,1085466478122246234),(1323,684613669787197518),(1324,8633918497494601515146),(1325,8855279415932480438384),(1328,544999334170386520),(1329,129758144512204),(1330,1139544312227045589),(1331,563003283695075360),(1332,3210089283434741751825),(1335,15101239504),(1336,8929070911221921120426),(1337,544988885387018265),(1338,1080980472493310064),(1340,8929066404873044705419),(1342,66498742214450520209424524),(1345,810743601982406719),(1346,1085463729074946190),(1347,129207784259722),(1348,626472622208523650349258932401),(1349,576523981604741182),(1350,508936997617008665),(1351,563016481593057309),(1352,6752292044734167334958),(1353,1139544860908806301),(1354,98414411309094),(1355,7969817691493336531089),(1356,797232803033186448),(1357,9335169527061367455956),(1358,792729753094414482),(1359,139100771573917),(1360,131953610055734),(1363,76473450479742294387597524),(1364,1117015867252736089),(1367,1139543212648267957),(1368,8892393620597372199057),(1373,76472823227382396752470203),(1374,1139536064882999453),(1375,6715177846115918069792),(1376,544965794635972625),(1377,1139544862318100653),(1378,138548934721597),(1381,1040428282691068039),(1382,64383048328715367900954771),(1383,563016481593065532),(1384,123160135016604),(1385,9335137998015148269772),(1386,1117015867454570701),(1388,4612185971318447603792),(1389,680106771759169623),(1391,100615985512595),(1394,1080947483117223969),(1395,100615985504398),(1396,4243142982560129671193),(1398,6715308475241841565725),(1399,138550679920694),(1401,1139544312226742453),(1403,57128644878783260614418486),(1404,128655075270710),(1405,128655075172406),(1406,9298240006262598221958),(1408,6715331001493094449206),(1411,68725987016733),(1413,136351656902713),(1414,1058448728716075162),(1416,37783433413509929778208818),(1417,4464630027627574779929),(1418,1058448728715944075),(1422,563016478035976224),(1423,1026944424931295389),(1426,102816485294234),(1427,14361845782),(1430,1040428282691272873),(1431,8486322025257252274310),(1436,1085463728604979342),(1437,102815008792718),(1438,103366643761299),(1439,1085497266528559277),(1441,481935743771074586),(1443,3357586662186302021646),(1445,103366643671197),(1447,66524144861216),(1448,1135011021960085660),(1449,71032878246906568029356166),(1450,98416425255046),(1451,544988887132012576),(1453,788210208669253766),(1456,70728027219216661935603818),(1457,968361341193633816),(1460,481939042305957930),(1461,3800385093794521276433),(1463,824246153117778006),(1464,963870386017198219),(1465,8486511180284925698087),(1466,716156463526002778),(1468,87421241958547),(1472,86871082909729),(1473,87421711663243),(1476,711647911263723535),(1479,837768498281513018),(1483,102815008792726),(1485,67707520536664406315245599),(1492,8412526042313250930856),(1494,98967590600794),(1495,96217938968711),(1496,96217938993287),(1497,1139543212648366256),(1500,123155906789409),(1501,128657893744736),(1502,846779546095444138),(1504,4612235524110098858013),(1505,69519950030899164897984651),(1506,4280162600086766542898),(1507,7969961800084342595720),(1508,810742502202261534),(1510,9150670557278186635437),(1511,9335169527061367193780),(1513,118208171581587),(1514,9298244509318241452204),(1516,842260551761551502),(1517,815247750492995727),(1518,8892118868581690892434),(1519,810742502202212376),(1520,576493191654801437),(1521,1134992876326101023),(1522,1058471269039947914),(1526,79170877267997),(1530,9335169526511208620205),(1531,1139539913509134509),(1534,842269349196808334),(1535,788217355763310608),(1536,76169041809058652980764698),(1538,8264857502583775559738),(1539,14429921343),(1542,1026944424327389329),(1543,1058470170803527855),(1544,433326771706860244160326934561),(1545,12214550591),(1547,6457076578413041164321),(1549,72846488431799445792153632),(1551,1135030815652741276),(1553,1139547611231781052),(1554,1053941280395296874),(1557,846779546028318867),(1559,6789108968389319221384),(1563,138550679928895),(1564,1026919682631098536),(1565,1058470169796796554),(1566,819754099772031039),(1567,1085496717980590253),(1569,138549069307934),(1571,8633913992795529773222),(1573,8892141388778314014750),(1574,7969898747490334834833),(1576,1121528814205984944),(1578,4722884455656772460606),(1580,508940846511816736),(1581,8892357587952868196564),(1582,824252750724522122),(1583,9335174030110702182621),(1584,557138306461838821665126088838),(1585,702640713217318928),(1586,127004197142558),(1588,1135009369000501275),(1589,56523849896095909200216214),(1590,6899911046515867771027),(1595,9298244509318174343337),(1596,7969822201690302128264),(1597,819741997224288271),(1599,716156463526002742),(1600,68723436552224),(1601,517963990832963606),(1602,87421443252359),(1603,563017031415988284),(1604,73450877460084016599351430),(1607,12483674158),(1608,968376734893449369),(1609,72846488431799445792161824),(1610,123709488234649),(1612,15435948079),(1613,98967590600782),(1614,14027415690),(1615,1925349),(1616,16175112368),(1617,1135033558256771143),(1618,1035927975088218151),(1619,100615985537171),(1621,1022419930287661190),(1622,96217939026059),(1623,100615985512601),(1626,4501523517975896342554),(1632,8486322025807343861928),(1633,1116991675178483832),(1635,8265105178570498179094),(1637,711654513434615946),(1638,1058442681200779430),(1639,711653962940539014),(1643,1139543211641249949),(1644,9335169527061702738093),(1646,8412728729038313152669),(1648,100616991866926),(1649,86871888846983),(1650,124806650757288),(1652,1026919682631073959),(1655,9298249016208954138736),(1659,1058449279075877039),(1662,1116946039942357079),(1666,128658296397871),(1674,842269349062525062),(1675,56523739193092021818949664),(1677,128655343706227),(1679,549505682375450686),(1680,8264843986837359870045),(1681,1008905284121591904),(1682,47153494062834282639663137),(1686,1085492319867273425),(1687,810742502202146832),(1688,9150620988537844391975),(1689,128653061906456),(1691,3800421135787424604191),(1693,95667712679960),(1694,4722875423716425531439),(1696,355810761995763743),(1698,1294399),(1699,114910240563337),(1700,15704383535),(1701,1080965627274182828),(1703,1035914785915191329),(1704,9150688561780017922200),(1705,1085463728873529489),(1706,463918595744325646),(1707,16242262139),(1708,1035914782559182865),(1709,3837386685927263756335),(1713,846779546430816403),(1714,87421711753363),(1715,96217939001489),(1716,6862837357200896417807),(1717,1058442681200525451),(1718,87421711687819),(1719,9335119941277587988510),(1722,68723436617760),(1729,1026944424595398801),(1730,1026944420635943057),(1733,72542264296171569928200206),(1734,15704481870),(1735,563016477834666016),(1736,1139543211641364653),(1738,16107036719),(1739,1116992772810154000),(1742,1085481872895901865),(1743,9335137998015349260457),(1745,9334863243797691490351),(1746,8929260055253136105518),(1747,8892344072202022518817),(1749,123155771932705),(1750,12483256398),(1751,1008927826593251472),(1754,1080987066341130273),(1755,74960116142588953004081182),(1757,1117015863494377505),(1758,4243192539750297198647),(1759,86869069840414),(1760,102265185591326),(1761,1008906382692761633),(1762,37783470306985980622995488),(1764,4612231007314721300512),(1765,128653062004760),(1770,9335043392731394293913),(1771,8264983604474263158880),(1773,69519064343934264601337886),(1774,85771571437601),(1775,136355146301551),(1776,138554169589871),(1778,995412625906122888),(1779,138554572234864),(1783,136351656296505),(1784,9150404814659709632569),(1785,810742502202245148),(1786,1080962878159519856),(1787,8486020236247892090902),(1788,544999333096521784),(1789,9297996781647895527547),(1790,9298244509318241558704),(1791,1135035756072149085),(1793,1026919682966642856),(1797,36573806509518714615291935),(1798,136355146326136),(1799,128658296496230),(1801,1089973375009251358),(1802,138554706968699),(1803,138548129783824),(1805,15368953979),(1806,1080947480969617441),(1807,529893348768790931806861123598),(1808,16241868923),(1809,86871619936289),(1810,102264782938136),(1812,102266796204086),(1816,9150422813660022513722),(1817,9298275991627162722397),(1818,9298122867041077305433),(1820,131953677680751),(1822,9297969755651815989363),(1825,4169428084752130891790),(1827,87421711728779),(1833,15704973435),(1834,463918595878543382),(1836,123157584068704),(1837,102264246067216),(1839,67705712670180088998838368),(1840,9150598488137800417432),(1841,74962256266689966742110352),(1842,4612231017210325721117),(1843,837755300987248698),(1845,1026944424058912921),(1850,4169428079254035374094),(1852,8634040080387332194393),(1853,1035913683047768091),(1855,842273747645841542),(1856,1035914782559707169),(1863,126458870489184),(1864,138553901154415),(1865,118208171499662),(1866,1053968769125048378),(1870,1035896640617848925),(1874,126456320450662),(1875,1080990366889271354),(1876,1080990369439408224),(1877,74961665921321318558793817),(1878,1116994970424639603),(1879,1116958684795871261),(1880,86871888060443),(1882,1139543210836074669),(1884,5829828728713110102049),(1888,544997680473178137),(1889,67077793103919),(1890,102816619421843),(1891,576527827814826031),(1895,4624936612328326437093035213947016),(1900,576527830096666686),(1902,131953073193023),(1903,68010047157495888950247560),(1907,1058448729051619487),(1908,644075225155715142),(1909,941312800562167878),(1914,842274847426166938),(1918,4464630029828477083673),(1920,1058464122482843786),(1924,1085464828317253678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c09681d31875 0x70c021819d00e2 0x2ac0e18d450156 0xce456f8754833b) (w 0x1dc03a81c30cce 0x284c3dd41c39a8a 0x6743ca81c30fd6 0x7cc30d41c383e6)) (q (w 0x272c147869083a7 0x14fc52741ed84b2 0x310c285427d83e6 0x7ac08942f39166) (w 0x351431b82f28823 0x26e45dc866f0dd2 0x268428542f383e6 0x7cc2e981710bb2))) (q (q (w 0xbcc4598be3136a 0x26e433786e91a8a 0x2942a942f39772 0x108633786e9101e) (w 0x142e5dc82f31372 0x15a413188eb0139 0x154c6d389f9075e 0x5c445986d5136a)) (q (w 0x26e43748d450a16 0x19bc5dc82f307be 0xebe0f98a4e85e7 0x3b1a285cb0d0139) (w 0x174435a451783e6 0x31c1a745ab8d5a 0x17d60f98d3c8b87 0x186e33881770cd9)))) (q (q (q (w 0x186c0c5817b0d29 0x187618a82e88c37 0xea312c1f31db1 0x156c74846298b5e) (w 0x18b63fe830d062a 0x692317c25d1999 0xd0c1b8463781b2 0x13560f984d48c97)) (q (w 0x281a331c5d30f2d 0x26446fc466d83e6 0x16be2d780b08cff 0x2c213dc27b0161) (w 0x12ec05845958b2a 0x167e2b7859e8977 0x12da346c8390161 0x161405844b78ade))) (q (q (w 0x161e2c380b08b0b 0xd521a9c1f306a5 0x7cc1a6435583e6 0xa162b78284869b) (w 0x12821f9c56f07e5 0x164c05844a183e6 0x16fe0f985be8b27 0x16f22e0c1f30b81)) (q (w 0x7cc2f645bd83e6 0x16de2b785b68bdb 0x223a358c1f310c5 0x15bc4a446c383e6) (w 0x1ba62b789728da3 0x2c2378c1f31495 0x15bc54d470394ca 0x1cde0f989308e57))))) (q (q (q (q (w 0x29023a9c1f31425 0x7cc545476d83e6 0x1e4e0f989428f1b 0xa423cfc56f14f1) (w 0x15bc2ce429183e6 0x1ea60f98c548b3b 0x33623dcc91d0161 0x15bc67747c78ade)) (q (w 0x1f7661180b08fab 0x2a223f0c56f179d 0x7cc4bd47ef8ade 0x1fde0f98db68feb) (w 0x20aa40ec56f1b49 0x15bc70a482783e6 0x20be2b78e129057 0x28a20f4c1f303d1))) (q (q (w 0x7cc68b483983e6 0x1c560f98714907b 0x2642422cc890161 0x15bc21948558ade) (w 0x217e4e480b08867 0x3882431c56f14e1 0x7cc5f0486b8ade 0x171e0f985c69103)) (q (w 0x9d2277c1f309dd 0x15bc22542758ade 0x6fe0f981be8897 0x9a3a1c1f30e85) (w 0x15bc32140278ade 0x7cc2b78a188c87 0x23262b78d56911f 0x15d2245c56f0915)))) (q (q (q (w 0x109405845758ade 0x236e48380b0884b 0x22a470c56f126d 0x15bc062408b83e6) (w 0x7cc31a40c583e6 0xbe617c80b08c6b 0x2c240ac1f31029 0x15bc14a46518ca2)) (q (w 0x7ce0f98412852b 0x2c2209caf30161 0xbcc05843ed87da 0x2c631480b085e7) (w 0x224a2b7c56f0cfd 0xdc2314ce290596 0x49c4a2467f9b2a 0x304c0f08c3691d7))) (q (q (w 0x244675787c8920f 0xdc248ac0cb06e1 0x3454184491d8672 0x1ff41b847b98f72) (w 0x1d140f087569253 0x1b62a2806c9257 0x151445c891d13a9 0x67c61d86690e02)) (q (w 0x16d409986f90262 0xce42a283708df3 0xdc42d880ca9263 0x61a499c3391e02) (w 0x24ce48f89330b6a 0x157445080750c3d 0x2a2aec6f91266 0x2cba30fc25f04b6)))))) (q (q (q (q (q (w 0x81e0018075040e 0x1da237cc129113d 0x1d0244fc75b0a8a 0x14ac2cd49338ea6) (w 0x14ae0d986010bfe 0x5422cdccfd0f59 0x35241b840bb8176 0x185c2a3809c926f)) (q (w 0x2740f087288a8f 0x24cc3a7473b8e76 0x24e60c7834e9267 0xdc249eca4d1cbd) (w 0x252627989438022 0x1e3231dcc7f0c75 0x25ae27987450022 0x17b24b9c47915a9))) (q (q (w 0x2384318497b8a32 0x22cc33b497d8e7a 0x260673a874c92ff 0xdc24c8cd1f0ea9) (w 0x60435e499f9c52 0x1a6c0c7874708fa 0x6144bf87469343 0x26844bfc74b0312)) (q (w 0x11f40c887469363 0x22124e4c9b10d7a 0x272e5088c4d0166 0x272c4e9cd6d18fd) (w 0x31324e5c74b157a 0x272c0b080d90286 0x31fa0a1c74b157a 0x272e0b18093009e)))) (q (q (q (w 0x50c00884451321 0x1d1c2798a9f1c52 0x50e3a58abd08fa 0x370a222c5b90e99) (w 0x11f44e486770286 0x50e4d089b10d7a 0x26463a588b31b85 0x1bc58088611109)) (q (w 0x2160b3808500d6 0x214430cc851601 0x17fc0f185ca810b 0x51463f89610212) (w 0x272c0278b01027e 0x21604280970126 0x214035806f0c75 0x53c6ea837e810b))) (q (q (w 0x214012802b1602 0x1af2042c1431322 0x1bc2042c08512fe 0x1464200874d09d6) (w 0x1d541e0896b0e06 0x12b421482890ea2 0x60c3a3822f10f6 0x1a6c0a1874b0d7a)) (q (w 0x10042224145810a 0x25ac3aa87511c52 0x9cc0e8822f153e 0x13cc3a5818f0e8e) (w 0x514042869b0286 0x50c0bb86da8287 0x1474042c0850d36 0x2a7c008899e8287))))) (q (q (q (q (w 0x50c0c8874704e6 0x50e042867709e6 0x19dc0a181850d79 0x2bbc1b84085810a) (w 0x5161d787568287 0x1d5c27983af0e89 0x60e0088085029f 0x1d12144c78d08c9)) (q (w 0x11163a0875104fa 0xb14279824b0699 0x1af404287570642 0x24402089be8a3b) (w 0x154c6f28c7f00d6 0x1d142e98949183e 0x1d5c0c0869b0e96 0x19dc0b886db010a))) (q (q (w 0x1af40c48747030a 0x17d438f451d8a3a 0x1d4428e81010416 0xb144a484af07be) (w 0x1d142e9832109e6 0x1b6c0c0869b0eae 0x61433b808502e2 0x40635e81890e8e)) (q (w 0x57e1b3840502bd 0xa243a685830ea9 0x1e3438f82510802 0x2bb4024853f048a) (w 0x23c6a38c7f0ea2 0x29bc0af83c107be 0x1d043a2855309e6 0x6243a381710db6)))) (q (q (q (w 0x19dc01581010e96 0x1af40c0869b030a 0x23c4a18c1e811f 0x1d1c3a285d309e6) (w 0x2143ab86bd0312 0x22145bc8108811f 0x1a6c035806f18fe 0x1b6c0c286770302)) (q (w 0x23c08086bd02e2 0x200426c8c0c82bf 0xa241d880928513 0x154c080808f02be) (w 0x6143a3869b0cee 0x1d2c35e81890302 0x370c4308166811f 0x406047874b1b0a))) (q (q (w 0x57e035806f1109 0x27e2144c0191109 0x22140538dc30ffe 0x44c047874b18fe) (w 0xec608081090032 0x1ac079896b03f9 0x42400c83b10012 0x370a1d8c1010226)) (q (w 0x23c3a584d99b0a 0x4041d880b302be 0x6d46a54101811e 0x88a1d8c0910126) (w 0x58c0a486150536 0x4140818b97024e 0x23c042874b09b2 0xa6c1bf41638202))))))) (q (q (q (q (q (q (w 0x2640a9822383c6 0x744606847b11f6 0x14761b3808f0e96 0xec4400821d0119) (w 0x82c0af80910126 0xd9c0b1851d1b86 0x414081808f0e96 0x24ec1b8408d8202)) (q (w 0x4164fc8dc3172e 0x214279874b011a 0x4040818011011e 0x23402b8104811b) (w 0x23c04284f30e96 0x23608081030022 0x2cc09f81611109 0x13c0468c7f0216))) (q (q (w 0x23c3a584d9011e 0x4bc14480908207 0xa6c1bf833303c6 0x23ec0a58153014e) (w 0x2143a581d108ee 0x274c6e14105811e 0x3f4081808f020a 0x88c04c41058202)) (q (w 0x744606814911f6 0x31fc4428dc3014e 0x41407e808f0e96 0x116a09fc1010206) (w 0x7440fe830d08c2 0x370c07981490296 0x4fc004806b0086 0x2143ab874b0032)))) (q (q (q (w 0x40408180fd011e 0x52410e83b0827f 0x31fc06c8b01195a 0x2440498c0d1b86) (w 0x1d2c07e8105027e 0x3f60818101011e 0x24c60681691b85 0x42c05c81030e96)) (q (w 0x416047808d01fa 0x303417281e30131 0x4140af8dc303a2 0xa7408181010e96) (w 0x3f408580b30172 0x7f2046c08f011a 0x2c0444b40fd959e 0x940478dc302be))) (q (q (w 0x23c3a58d85011a 0x40e14d82e48203 0x4163a58d85011d 0x23c6e18b0102cd) (w 0x414080808d004a 0x1d1413e8740811b 0x1d1c43784448203 0x1d5c279874b0322)) (q (w 0x23433b808f010a 0x4163a5850c811b 0x40209fc5d31291 0x406042875709e6) (w 0x23c3a589c30955 0x23c0808750811f 0x63c3a3408f8306 0x236046869b011e))))) (q (q (q (q (w 0x442798a930285 0x36141c38d511002 0x1d2c6c180b503a2 0x444dd8756811f) (w 0xe92080c73d0ea2 0x40417c830d1616 0x2341ef8c0d011e 0x25ac0e88d8509e6)) (q (w 0x1d5a047c74b1b06 0x12b43a2847d027e 0x23e3a58d83011e 0x25ac1b381fd0891) (w 0xf044d185ac8203 0x1d2c4e684ad0202 0x1a8a080c74d0e82 0x11f449587570ba6))) (q (q (w 0x10043a681010e8a 0x1b6a080c74112d6 0x18c030871f030e 0x23c33b87410202) (w 0x11dc4de844480c3 0x9cc25584af0eae 0x267a080c4f30e96 0x4141d680ff0256)) (q (w 0x1844fc844108f6 0x13cc3a581010022 0x1c7a07fc46500c3 0x1d043a8874d0276) (w 0x22ac4b385a5030e 0x18407f896b0956 0x1863a5808f0cee 0x1d3401386a30e81)))) (q (q (q (w 0x13cc06240ff89e6 0x3fe2d880fe8203 0x21bc07f81b91429 0x19dc279808d0e96) (w 0x1d0429f8751011e 0x3fe03086db0202 0x23403f808f08e1 0x1d1439e80610db6)) (q (w 0x22241d586008203 0x27e40a281058656 0x1d1427984ab0022 0x21ba008c1010e96) (w 0x18943a041018e96 0x1d5c2e981010ea2 0x1d14279801108fa 0x11c40fe8e1e8023))) (q (q (w 0x18427986db011a 0x4600880ff011e 0xdc4030cc1b1c19 0x4062008644811f) (w 0x92c12e8b6b091d 0xf74558413f8552 0x28ac4d7889e8287 0xce4013803b06e2)) (q (w 0xcbc56841458552 0xd8c29687c70e56 0x57e20486d282a7 0x18146a98937091d) (w 0x58619c80270552 0x58e6a48d1f0879 0x354c56580730431 0x58c24789b70be2)))))) (q (q (q (q (q (w 0x57c132816108c2 0x6a445889451772 0xce401382a90a5a 0x5142c581b105be) (w 0x5160d882df02a6 0x1f1a0a9c32f0f8d 0xdb41c6856d043a 0x6c440083fd12e6)) (q (w 0x51437486070a5a 0xca43f04145835e 0x145c6d54161835e 0x90c16f8163891e) (w 0xb041ce84e115a6 0x3ad45d986450a22 0xcbc10e821711da 0x6c415481450f8e))) (q (q (w 0x14b40b08339004e 0x123c2a6891c828b 0x396a0c1c2a904ba 0x21e210cc8a70322) (w 0x380c1ec82190306 0x4040d881a9035e 0x60e4a285e7028a 0x5140c182650201)) (q (w 0x88e23c836c8307 0x90e09a81811b95 0x46c40780cb06e2 0x11f44de82230e42) (w 0x17f42c983390306 0x51429681b10c02 0x40610e81008237 0x216208dc1450236)))) (q (q (q (w 0x43408883fb12b6 0x140c0da80dd101a 0x2ee459f83d707ba 0xcbc29681b1128a) (w 0x127c0d481af05ca 0x7f20a2c1b10552 0x46e08d81450f8e 0x51635f81890ec1)) (q (w 0x58a0c1c517091d 0xce415489451aa6 0x46c4b68217065e 0x9f662f82c682c7) (w 0xcbc13e81631771 0x24720b1c11b0362 0x32c3ee8289804e 0x2514132855b18a2))) (q (q (w 0x14b408d81630362 0x50e27a81428537 0x6c40a18abd19ad 0xfa415e41438a5a) (w 0x9c42fe858b0af6 0x9c15481910cf2 0x179c54f852d0fba 0xa6c0b1814311f2)) (q (w 0x16c429842bd8236 0x254c09f87c10af6 0x120425e85fd0b16 0x1eb43b0827119ae) (w 0x179c54f82bd0d06 0x9c154829b0286 0x46c29681630fba 0x46e0d8811b04fa))))) (q (q (q (q (w 0x9c36886731229 0x1694197852d0fba 0xdc209fccd70672 0x4fc0a941439bbe) (w 0xec16585cc82a7 0xdc4154891f0bbe 0x17f42c5860108fa 0x341419c852d065e)) (q (w 0xaa409f8bf5091e 0x2fd42478d0503a6 0x100419c813f0552 0x20e43ca415382a6) (w 0x2d3c3e481638d1e 0x54c2ad824b04ca 0x118409f811b0362 0x14b4197860108fa))) (q (q (w 0x54e44086c0827f 0x74e36688810ed1 0x330213ec4e90b81 0x123a14dc1a903f2) (w 0x2fdc1948d0509ae 0xa6c74a42bd8ece 0x152c247825d187e 0x1b441548289057a)) (q (w 0x123c25e89b6857b 0xb0629685490a96 0xb0473d83e10d95 0xa2415e813f0552) (w 0xb061de83a4857b 0xcbe19c83eb073d 0x223208ec11d0f75 0x211c154832f07d6)))) (q (q (q (w 0x87475a83c108c2 0x4fc2d281610f8e 0x6c4296811b057a 0x37bc2de879482c3) (w 0xcce75882e8865f 0xcbc2a689ad091d 0xa242b384e9042e 0xaf42d287c7043a)) (q (w 0x181c2c582a90a5a 0xb2c2de416182c2 0x47608e86d2842f 0xf04369891107d5) (w 0x13a409f811b042e 0xa2629685690ace 0x13a414482170f91 0x584232852d0ace))) (q (q (w 0xea42008626842f 0x120c0b08ad10fba 0x87430085fd0806 0x85e09f852d042e) (w 0x85c2c581011585 0x85e0b0846502c2 0xa2619c822706e1 0x18a464942bd842e)) (q (w 0xaa420082bd1126 0xbb40b083390236 0x1c0c0d889bd0a5a 0xaf60b082170a5a) (w 0x14b415e81010c01 0xb02080c16108ca 0x240a15ec4651b22 0x21344a042c18672)))))))) (q (q (q (q (q (q (q (w 0x21dc4de83a5065f 0x119429687030362 0x58410b8101057a 0x406154811b0672) (w 0x26f443b89890511 0x6c430085fd0806 0x85e2968101061a 0xa265e6824b06a5)) (q (w 0x9fc7068a95022d 0xce408d82170512 0x21dc4c48bf5091e 0x18042fe8403137a) (w 0x40418687dd0362 0xcbc15481610a5a 0x1f740d88877137a 0x18042fe840302c2))) (q (q (w 0x85e2968101061a 0x46c4928547011d 0x15a412e890f0672 0x17f420184830752) (w 0x1f7409f8601042e 0x5842968101061a 0x151c2e687ea811f 0x18401d891d11d2)) (q (w 0x23c19c82a903fa 0x243c1d4856904ba 0x162c20182170906 0xc3430085fd0fba) (w 0x46c09f81610202 0x28246f240618a5a 0xaaa047c405021a 0x2b6a009c2ad0026)))) (q (q (q (w 0x31e461781930832 0xb412a8413115e 0x1d4c4214101865a 0x404290883b0e2a) (w 0xbdc55e82831a8a 0x262080c10f0bce 0x367208dc26500aa 0x40408d800d04ce)) (q (w 0x43c55e81b5005a 0x2ee423f85e705ee 0x42c070870a8203 0x4e209fc147009e) (w 0xa740a480e11bae 0x99c691832d016e 0x46c09f8b9b0ca6 0x6d40bf810f005a))) (q (q (w 0x1204080836d0bce 0xe4a09ccbb908fe 0x31e412a80f30ac2 0x99c69188fd053a) (w 0x2ee4016811b0202 0x42c00c870a81e7 0x2e6c04b8147009e 0x43c016813901e6)) (q (w 0xdb42f381b502fe 0x2ee423f84810202 0x27447482ee81e7 0x19542ef88e304c6) (w 0x179c1b6817f01e6 0x2ee4240847f1a8a 0x2742a382ee81e7 0x1b642f38d4504c6))))) (q (q (q (q (w 0xdb447186550dda 0x3cc5dc847f0902 0x27642f980808237 0x26404b8147009e) (w 0x45c6b783708103 0xa7c1498255130a 0x312c04e832d18f2 0xb408d808104c6)) (q (w 0x35142f3810f036a 0x1204079836d0202 0xb617b8bb908fe 0x25dc22180f91905) (w 0x25e0c78cc68103 0x2060c985c30101 0x20420e841f12c9 0x25c23e8193069e))) (q (q (w 0x396204bc47d069e 0x63c3d6878911ee 0x204046809701ee 0x11f40c9834f049a) (w 0x20454f810e8103 0x32b40c1408188fa 0x293438540978552 0x63c013809717a6)) (q (w 0x16d40464097866e 0x2a7c1268789012e 0x43c1a7803d031e 0x1b22040c47d0102) (w 0x1e3204bc6a90302 0x1b0435d854d0676 0x1040b340f380e6 0x1e32020c05b0126)))) (q (q (q (w 0x1a8469d86990a9a 0x10403980f30302 0x25c214838f181a 0x26941a485031372) (w 0x11d423c809710ee 0x190a020c0810a06 0x4cc3cf8b15118e 0x213427c81a280b7)) (q (w 0x20623a81ad0446 0x25e69781851be5 0x4cc657828500b5 0x251402088990102) (w 0x19fc247405b812e 0xcc4079c6f71016 0x34c76f816481ef 0x167c07b808101f3))) (q (q (w 0xb6c0ef82e30a5e 0x203c01883c500b6 0x25c0d682230882 0x251401384750082) (w 0x73c5ed8d6a8063 0x40c37b80f300b7 0xce40d381ab04da 0x69c0d5805a8103)) (q (w 0x318415086f701e6 0x6ac13680270102 0x318202dc339034e 0x2060d5829f054a) (w 0x214069880f00b5 0xa7406c808101b6 0x88c220884d0716 0x251401884750366)))))) (q (q (q (q (q (w 0x36404082e10082 0x21341c4838b053a 0x11d40d982230882 0xc602089450062) (w 0x15d41fb81ff0c6d 0x21340d7821b1132 0x6bc07c81a480b7 0x21600284f88103)) (q (w 0x221a079c0270cfd 0xe640798c8f00ea 0x241fb80db11f6 0x14bc02d80850102) (w 0x2134407838b078a 0x6bc0d882230882 0x251423a80410062 0x61436940318cde))) (q (q (w 0x23455f405b8d1e 0x1d12040c7570e8e 0x1c2a042c73d0fea 0x3ce03a8077182e) (w 0x24aa07bc78f0189 0x16343b640f98686 0x1ef450687ba8203 0x1aca081c0c71906)) (q (w 0x46e35086b50c66 0x15343ca88550ed9 0x20608d80810206 0xfa422c83b515b1) (w 0x46e2c689ae8207 0x2f7209cc1330f3d 0x4fe0028007039a 0x58600781910e15)))) (q (q (q (w 0x60e5dd841b1bbd 0x30ea083c077020d 0x7de0fb81cf833e 0x123a10bc9db0f91) (w 0x8f421f421b8b66 0xdc2111c131167a 0x328453a82658a76 0xdac1b48365046e)) (q (w 0x8dc54a830a846f 0xc946748cc3184a 0x23240cc81310446 0x8de0db83390272) (w 0x133c0988b2519d1 0x8dc10283c70332 0x4e40e281cd09ca 0x8de2d981870b4a))) (q (q (w 0xce4136c2cb0699 0x8141258b3d061a 0x206c08381cf033a 0x169409c889d040a) (w 0x67611b85b3030e 0x1c020e7c5731935 0x226c65a8669072e 0xa0e46481150262)) (q (w 0x19a438087530e11 0xa26192830704f2 0x19a438087a90e11 0x7407b429380ee) (w 0xa7e25b8bad01ef 0xa8625b80f71849 0xa843a980f71935 0xa0c25b8289053e))))) (q (q (q (q (w 0xec09c833900ee 0x9843ed42898b66 0x91a14fc7050fde 0x61c0ce828913f6) (w 0x882150c5b3046e 0xd2428184e704c6 0xa7c06c80210356 0x5a409582ff0506)) (q (w 0x12dc2d9813902ce 0x50a010c2470492 0x232419c80210542 0x16940c3819d0512) (w 0x86c2d9803b046e 0x12dc19c80f68043 0x30943d487b081ef 0x1c2209ccc391936))) (q (q (w 0x50e464885d1622 0x50c13c80f70271 0xce4141830704de 0xec2d281870386) (w 0x8412082050b66 0x217207bc07500ee 0x4e644d85f7151e 0x16941848b3d0386)) (q (w 0x8407b823900ee 0xc2c173864281ef 0x50c09881388287 0x842d985a50386) (w 0x1d4149413980ee 0x19320a1c339040a 0x2b9401e8ca10096 0x59444c80a10692)))) (q (q (q (w 0x50c13681ed1206 0x16940c381c30672 0x81411c82ff0b66 0x8407b830d0272) (w 0x253a050c07300ea 0x14d43088ca1041e 0x3094147871c81ef 0xa0c5ea8b251bea)) (q (w 0x30ec14140f781ee 0x138c19c80f70612 0x1d403b818709ca 0x8f40e581c500e6) (w 0x2840e5803b0476 0x41c5ad40a18042 0x59c098813305fe 0x2324483837081ef))) (q (q (w 0x15dc1f48a2a8273 0x37842c685011192 0x163446485ed1bbe 0x60a0a1cddf1bc2) (w 0x16342df84190956 0x249456784611bbe 0x377c6f081430e9e 0x41c0cc41438272)) (q (w 0x81440d82b70446 0x41c0a1803a820f 0x41c09c414381ee 0x232c2a28ac48273) (w 0x41e08381391676 0x4e63c7801d039d 0x28407b81070285 0x16cc2d280f78042))))))) (q (q (q (q (q (q (w 0x1e2a083c0210e76 0x6b40d887cd0a92 0x38f41b881438366 0x67619c874a8307) (w 0x11940e5c78d0f61 0x16a40ce85a50286 0x32841ef8a98839f 0x133c0d683650c4e)) (q (w 0x14fc3c541ed839e 0x1c7470d8370841f 0x83c0d981b1035a 0x16bc2d98182841f) (w 0x60e0d881ad0366 0x1f4428883c703d9 0x37ec2e785d10802 0x6b438e84cf0996))) (q (q (w 0x83c3e981b30362 0xf1c260876483db 0x151413487d11be2 0x73c265818306e2) (w 0x6cc0d881ad0e3a 0x133c266856507be 0x1f4c3c58ca10496 0x1ec20c1c1ed041e)) (q (w 0x6cc38e818303c2 0x1f420c1c1b1035a 0x16d453186410872 0x6cc27b819d0b5e) (w 0xda40d881ad0996 0x1ec443f8461099e 0x1d4c3d841838306 0x298c3c587d10306)))) (q (q (q (w 0x60e26783690996 0x67664f892706e1 0x1f441b885450f15 0x17f455d893f193e) (w 0x21fc0c184cf09a2 0x1d920e7c36906d6 0x27412583c714ce 0x1ff42a587d11942)) (q (w 0x1efc26784cb0a86 0x1f340e7871d0306 0x7b60d981ad0362 0x73c2328e3d06e2) (w 0x6cc0d681b10b4a 0x3aac36b87b0841f 0x73c38e81cb03fa 0x83c0d981b1035a))) (q (q (w 0x1ec20e5c1830f7e 0x16c4755855108ce 0x1efc3e987fd0802 0x6c40d6871d0306) (w 0x2d5a10dc7d70366 0x6b40d881b31d56 0x133410d85650782 0x60c3df87d7099e)) (q (w 0x7b60f681ca8443 0x72c0f685b10441 0x1c320e5c1cf041e 0x2246428d6d129a) (w 0x64436486a91a5e 0x328417b8b07031e 0x133410d8eab0aca 0x1c740c187bf099e))))) (q (q (q (q (w 0x6cc0d881ad039e 0x50c2d285b10396 0x3aac47b4089833a 0x16d43e686410f62) (w 0x30f42d785b30b52 0x6cc0c1808909ee 0x1552044c1b1035a 0x1c2a0a1c2cb0836)) (q (w 0xffc3e041839d72 0x6b6257810e833b 0x1eca0d8cec30ed5 0x1f920d9c7b70a7a) (w 0x1ecc3f187c11b92 0x73e43483708397 0x20205ac0890169 0x2241b6408181f2))) (q (q (w 0x7b6044881881f3 0x2032107c08910ed 0x2244d1421b8112 0x88e04489bc8443) (w 0x2a006c0890019 0x224003400b8112 0x8de0448ad2800f 0x2a9a11dc0890cc1)) (q (w 0x22433a423d8112 0xa26044880084db 0x2af2149c089142d 0x2243fd429f8112) (w 0xa960448c0c8543 0x2f92155c08918b5 0x2245d442bd8112 0xb9e044834a85c3)))) (q (q (q (w 0xbd217bc0890aa5 0x2246c242f58112 0xcbe0448c3885ff 0x1262067c089019d) (w 0x22466e43318112 0xd2e0448b1e8687 0x3b3a0dac0890369 0x2243ed43638112)) (q (w 0xd9e044865e86cb 0x360a1b4c0890851 0x22416f436b8112 0xdb6044886e85bf) (w 0x22ca1c3c0891355 0x22405643898112 0xe4e044848a815b 0x20a0e8c08903a1))) (q (q (w 0x2241bd40838112 0x26e044809a86f7 0x127a163c089058d 0x22431643978112) (w 0xa5604482948733 0x156a025c0890095 0x224455439d8112 0xea60448e6a873f)) (q (w 0x23121d6c0890c3d 0x22409f43b18112 0x4fe2a58dbe8113 0x1dda1dac0870bcd) (w 0x34459343c58bba 0xd744d443d78eea 0x24c43b943d986b6 0xf5c36f43dd878a)))))) (q (q (q (q (q (w 0xfae131872487c3 0xe721ecc5cf07b1 0xd4c481824b061a 0x9c4b443f78596) (w 0x1de21ffc35b06ba 0xd5c206841b052a 0x1dd42d2878106b6 0xf743be84010b62)) (q (w 0xa541ec8782852b 0xa5620085a50f02 0x15241ac8ee902d1 0x1b7c59380c106ae) (w 0xa543bd877307ae 0xf661ff83d783fa 0x30ea1eec17b1079 0x19ec1ee86df040e))) (q (q (w 0xf1c0a6856b04c6 0x81414a83d70da2 0x53615483d90eb2 0xd5c3b985490771) (w 0x5341e0877b06b2 0x1974391414d852a 0x1dec1ae8357029a 0x204c232414d852a)) (q (w 0x21243c182cb0f02 0xd5c513414d829a 0xa543bd854906ba 0xf1c775814c878f) (w 0x1dec2a4835906ae 0x53619c8773052a 0x1dec19c83c50bf1 0x5360a6877d052a)))) (q (q (q (w 0x192a14aca430f01 0x9c0a6877f0a82 0xf5e23283c78e46 0x1dfc1ae83571485) (w 0x10043bd43d9829a 0xf1c1eb878107b2 0xf161e2877c878f 0x18c214ac96d0529)) (q (w 0x5343bf877b0a7a 0xd741ab8759052a 0xa560a6877f0ef6 0x5343bf88150ef5) (w 0xd64774881a87af 0x6dc14a8773078e 0x5343bf853d09ba 0xf143bd835706ba))) (q (q (w 0xa5614a84db07ae 0xa54115802107c1 0x16c41e382a90aea 0x8142e78783052a) (w 0xf1c2ed87591192 0x1d62010c2950802 0x1dca14ac33709b6 0x5343bf83710a7e)) (q (w 0x91a010c021052a 0x16bc39f414d84c2 0x16cc39f42958042 0x2f43bd43598042) (w 0xa54013872306b2 0x1dec2a4877286b3 0x2ec4450864886bb 0x1d641ac80db1132))))) (q (q (q (q (w 0x8439f8d45066e 0x1a7c20f840c86b3 0xdc42da877506b2 0x1cfc1ad835706ba) (w 0x1cfc2d987810042 0x8439f85a90042 0xf8a010c295004e 0xe2408284ad06da)) (q (w 0x358a082c47d139a 0x7140a642958646 0x716175876a829b 0xbae07580e710e5) (w 0x149c5fe8b2506c9 0x2d430d4357840a 0xd6e08783599372 0x1eba1aec3ef1599))) (q (q (w 0x3c243fe43c58352 0x328c39743c79932 0x16c420d803a87af 0x26cc2a788310aa2) (w 0x241c4b8851b0f6a 0xa3c6ff43d98b1a 0x1faa1ecc90707b2 0x241c4b883d904ca)) (q (w 0x25c413287ec87b3 0x572132c90707b2 0x183c03483bf08ae 0x247c1eb87aa877f) (w 0x2d434843d78ff2 0x5b40bc81750f96 0x7441eb416d8dea 0x6040c586d51c2e)))) (q (q (q (w 0x1f2a0bac0270802 0xbba0bac175031e 0x3b720bcc22b1006 0x17b20e2c337038a) (w 0xaec3b743d78b1a 0xcdc2d4873c87b3 0xfa426243dd8672 0x22f435c876687c3)) (q (w 0x39407486fd0092 0x2b9c0b489230182 0x1cf411f85b503ea 0x351419b88370672) (w 0x106447389228093 0x28c0aa84950b6a 0x12403b80750dfa 0x20dc19c873d047e))) (q (q (w 0x16ba024cd45066e 0x16cc3b3804911ee 0x1cf42da81f509ee 0x12619b875f0672) (w 0x12211fc673155d 0x1864393404987ba 0x32bc50284f70676 0x12419c8d450266)) (q (w 0x121c2d987310b6a 0x255c08843378676 0x1ca447b8419140a 0x121c19b8a91119e) (w 0x1c9c19c8d4509ee 0x16cc19d87310b6a 0xcde0248d451d8a 0xbf412080ad0fdd))))))))) (q (q (q (q (q (q (q (q (w 0xb0c43982770602 0x226c3158ee703c2 0x2284636807702ca 0x16bc02483371a8a) (w 0x2b66a281690b52 0x80c5b78a531bed 0x31b42d984f7143a 0x3a40608049066e)) (q (w 0x16a42d78d4501b6 0x294c47b42fd815a 0x226c5b783dd8cae 0x16bc2d482fd0266) (w 0x31b405680e901b6 0x351427b85b3066e 0x4cc14140ad8092 0x1faa141cd450092))) (q (q (w 0x14bc6038e790b52 0x4541f08341015a 0x134c3688c3b06de 0x13dc0248d450266) (w 0x351403b899285fb 0x22dc12a43378392 0xc843de83310492 0x185c309833706aa)) (q (w 0x72403b80ad058a 0x1ed425a8d450092 0xa0c17e86c5134a 0x2b429786d11876) (w 0x3514024812b0266 0x338212ac5af09a6 0x14bc69d833b083e 0x1ca42d788f7015a)))) (q (q (q (w 0x95619d84f704aa 0x351407485b30d25 0x4cc2d986568507 0xa0c6a280490262) (w 0x2dbc5d7425584aa 0x4c412a872710ae 0x301c024833b0266 0x351212ac0ad1a8a)) (q (w 0x5aa02fc25500be 0xc2a141cd4504aa 0xa0c07282b51a2a 0x1c9c02f82550092) (w 0x35140568c070676 0x13dc5b487988507 0x301c77a81f10f46 0x12d405682550092))) (q (q (w 0xa0c03a8a3b0f46 0xcec393805f04aa 0x35140568c070092 0x301c2d987a10b5e) (w 0x2da43844283815a 0x13dc3348657096a 0x2da427b42b583e2 0xf2c2b581c485fb)) (q (w 0x13dc3448d550782 0x12d417e43378506 0x188427b4337866e 0x7142c085668683) (w 0x1ed434084b50682 0xa0c1b786170c26 0x1cc02e833709ee 0x3514489800d03d6))))) (q (q (q (q (w 0x1a4c05682550092 0x8e405082b501ca 0x35140568c070676 0x80c0fc805f03e2) (w 0x2862d78049040a 0x39443981e10e11 0x351413b816b1462 0x28419882550092)) (q (w 0x2b4024805f0406 0xa0c40e85ae80bf 0xbf439440a18676 0x16bc0f88733096a) (w 0x1ce20e2c05f0676 0x284541841f05ba 0x12439881c50402 0x2b42978d3b0506))) (q (q (w 0x16cc489805f0676 0x3bd412a80ad0092 0x17e12a80ad0092 0xae41598c6b1a89) (w 0x95402480ad00be 0xcec30583068143 0xacc0ef82550092 0x1cec05080ad00be)) (q (w 0xce4408833b0142 0x17e35180499a8a 0x32c050c04906e1 0x71602483ae815b) (w 0x3120efc23f06f5 0x4541ab40c58092 0x786419866b00ba 0x2d1a12ac0490559)))) (q (q (q (w 0x80443142778092 0x1244944283864e 0xace0bb86ae855b 0x12437788f1092d) (w 0x1bbc4788d8a856b 0x18f42a6850a8573 0x1f543f842dd8092 0xcc641880a085fb)) (q (w 0x100219bc4011005 0xab4050878f0726 0x208c3f987c50956 0x15c43db846108d6) (w 0x49c367800514b6 0x27c43db4339912e 0xcec2d887a48677 0x15c408a87fd0802))) (q (q (w 0xce444b800514b6 0x21641c284168673 0xdc219dc43110b6 0x1452d85710672) (w 0x18c219cc049112e 0x1ff21a0c76b0ae2 0x12b21aac0a10b62 0x55a1b8c38708f2)) (q (w 0x1241a941578092 0xd46024835086a7 0x5621a6c0490699 0x1240ae41598092) (w 0xabe02482ae82bb 0xac21bdc0490749 0x12440942b18092 0xe9602489f2870b)))))) (q (q (q (q (q (w 0x28321d7c04911e5 0x1243a943cb8092 0xf8e0248c9287c3 0x29ca1ffc0490f19) (w 0x12404e44038092 0x10160248b1c813b 0x1272148c0210521 0x8400044098092)) (q (w 0x32601080c88003 0x209a04fc021013d 0x1242dc440d8092 0x10760248c588827) (w 0x182220fc0490aa9 0x12416644298092 0x10e60248d1e859b 0xa3a21ec0490b8d))) (q (q (w 0x124277428f8092 0x6fe02481be8883 0x2052221c049111d 0x12440244458092) (w 0x115e02484c88893 0x113222cc0491b89 0x12428f40218042 0x116e024866c889b)) (q (w 0x24ca0a1c0490285 0x124009446b8092 0x6c602481b08027 0x73a1fbc04907ed) (w 0x1241e341cf8092 0x12602483be878f 0x2821dfc91f0141 0x9bc12a44758f1e)))) (q (q (q (w 0x5fc64886ee88f3 0x11fe3e28db51c3a 0x24e208cc1550231 0x142442044838936) (w 0xfc648083f0890f 0xb1a245c1550b45 0x6bc14142c7873e 0x1f629e807c8507)) (q (w 0x32a1cfc6590c5d 0x157407b41398272 0x123e2a280a081ef 0x19ba24ac53f0141) (w 0x28224bc5e70d0a 0x25b405044999a36 0x127e13e856a893b 0x271225ace910141))) (q (q (w 0x12f60b686b50862 0x1bd425e817f0f95 0x5fc1b587ca897b 0x1ad410d86f517c6) (w 0x105a260c4bd02da 0xe2c1c08bc707e6 0x12ac1d4834b08ee 0x5bc0be86d50f96)) (q (w 0x1ad410d84c10d22 0x1bd40fe84bd02da 0x5be186837a82db 0x31c3d58e3513dd) (w 0x21ca0bec7ab0d6a 0x2740b38bb10266 0x355402e806317b2 0x18e3f2817d0f56))))) (q (q (q (q (w 0x18c3b887f50f79 0x18e2a484d30792 0x1eac0318a690de9 0xe5460788ac80c7) (w 0x1b4424483b9013a 0x152426983c90b5e 0x18c3ab87ab06de 0xd4a031c549039e)) (q (w 0xd7c050417d8496 0xea601388e4872b 0x2ce21dccc990189 0x25bc61d43f380e2) (w 0x16cc15644178006 0xe641d24477804e 0x186c062835f1232 0x6ac14382c505b6))) (q (q (w 0xe641eb42c58b52 0x9c748835f1232 0xb1446f8519018a 0xaf411c847703be) (w 0x1400186d10b52 0x16cc03b80710392 0x8e62d78019082e 0x91c14381e306c9)) (q (w 0x8c01289c6850f 0xaf618e836106f2 0xc49a8287130e 0x16a42d98247000a) (w 0x8e440d85b512de 0x89c05042c58392 0x9c162831905b7 0xa1c0d582c30b5e)))) (q (q (q (w 0x16cc0028003126a 0xb0e0e482391036 0x9c15e82db057d 0xb642da896f0b5e) (w 0x91c4c385b30586 0x206c0018935050e 0xaf600281c90472 0x8a15fc563094d)) (q (w 0x12bc730838f0706 0x91c2d986d1057e 0xaf42d785a90b6a 0xd7a011c1c90472) (w 0x19bc46180a10d62 0x92c011836d02d2 0x16cc123802707e6 0x72415e881b0b5e))) (q (q (w 0x24d4143823f0472 0x16bc2d986d10006 0x8e440d8005057a 0x16241ec40238392) (w 0x7d434e87710b52 0x8e40be8246847f 0xb543fc42878392 0xa1c2d48c810d6a)) (q (w 0x8c07780df047e 0x8e440d82470496 0x14fc15940ef8392 0x2ce405084931122) (w 0x3a441580ef0c36 0x8e440d802301be 0x21ac05040238392 0xf1c557836481bf))))))) (q (q (q (q (q (q (w 0x16cc06282270ffa 0x91c00189350046 0x16bc0e482391036 0x1f1417f86ae8047) (w 0x1764363817f02ee 0x16c40fa40ef8dde 0x326211fc66b0473 0x14fc32d42478802)) (q (w 0xace6b282878e02 0x32b45d88d65001d 0x12ea15ec9450bce 0x19f215fc4b31b7a) (w 0xd3c15e809d0a9a 0xaf60c8849b031e 0x1b02161c0d30415 0xb0c04e854d1212))) (q (q (w 0x1cc5ad42c581a6 0xb66380854d013a 0x2742a68d6d0d81 0xd3c16282d90be2) (w 0x63c1a78189190a 0x36aa162c2bd0936 0xa1a16ccdb50a7e 0xb0c16c8bb1195a)) (q (w 0xaf41628d95013a 0xa1e24d818f069e 0x1b7215ec0711821 0x119c08142c382fe) (w 0x5fc37a41038c1e 0xb8c1498112858b 0x126c2248dba8527 0xb6e0278eb885b3)))) (q (q (q (w 0xf2c41d81031219 0x64c16284010836 0xa4c6dd85b11b3e 0x155c01586e30172) (w 0x126c71185e704c2 0xb1416c890c8207 0x1b8c05c82931766 0x388c13085570056)) (q (w 0x126c2f3883b0a92 0x14e2081c1031d02 0x35444180a9161a 0x44c61783fd046e) (w 0x7ac08140a98172 0x6ac03882bd0152 0x155c711802b0dc6 0x2a624d85e704c2))) (q (q (w 0x2eca06ac5491479 0x20ea081c2370822 0xb144ae82c301aa 0x155c37180b90206) (w 0x388c24d85e70056 0x2a40a68e8104c2 0x38416d80908153 0x10ac1d8810b057a)) (q (w 0xac37180b90152 0x179c13085571c46 0x367407c40918936 0xac3718091036a) (w 0x9842f38e230aae 0x239438040918936 0x215429f82fc8153 0x1e1c29f87b681ab))))) (q (q (q (q (w 0x1fcc29f87968207 0x3a442a48e9c8227 0x37bc1a9414d91ae 0xaf6138897483d7) (w 0x1a7216cc3150749 0xb6e3b78e3111a6 0x7661a981d90b79 0xa7e196829f0a55)) (q (w 0xa72171c2670c8d 0x36ea17ec0e1004a 0x6f4157431d959e 0xd9645d80a086c3) (w 0x1c2a1bccbd31279 0xbb44c68c05137e 0x36540504383949a 0x109c1a18a7c871f))) (q (q (w 0xf1e08b80a08733 0xab21ebcb73055d 0x115c36743d9804e 0x38401443f38daa) (w 0x6443e04029886a 0xee404e43fd8d0e 0x3ac0b485b100ee 0xdd448540eb83fa)) (q (w 0x15c02a80f9000e 0x78c2da82e4800f 0xbf408880990b4e 0x179a1bac0e1004a) (w 0x6b40758375095e 0x3ac0d6437581d6 0xd2c0a38028835b 0x2e400340298962)))) (q (q (q (w 0x9417e81110216 0x6b407080290bce 0x2ee2003c0eb06ea 0x1e0758007095e) (w 0x1d82014ce810f81 0x8cc04641478586 0x2742d885b50052 0x26402e80710496)) (q (w 0x179c01280570126 0x3ac218821b1772 0x1e075835b000e 0x19bc218834b0955) (w 0xe2c075861b0bce 0x2d44dc41ad800e 0x6b4012810f0587 0x9c23a402581d6))) (q (q (w 0xd660758358835b 0x12ac1a583f114a1 0x38408580050172 0xdd601283590862) (w 0x42c1ba80bf0955 0xd640708431053a 0x27205fc025000a 0xb940f188a91052)) (q (w 0xbf41e085b50b4e 0x2e40da85b10222 0x43c01280e10216 0x3ac05f85e71772) (w 0x20b40504025800e 0x9944a88a608217 0x17ec014850f02da 0x16d42d881fd097e)))))) (q (q (q (q (q (w 0x36ec144841901c2 0x86c1d581ed086e 0x9421581b501de 0x1c05f85e7021e) (w 0x233445341ed81d6 0xa8c2cf81fc84cb 0x94215843703da 0x7b607580bf021e)) (q (w 0x104c14ec5b10051 0x18040b68a350ba6 0xeac21b8dbb01c2 0x179c21581b501de) (w 0x1c10d828903da 0x3ac05f810f004a 0x9616287ca800f 0x5146d5854d0c61))) (q (q (w 0x3744a2820b013a 0x37424140bf8a06 0x2540f2803481c3 0x1c05440358126) (w 0x28445e9820b013a 0x2fc1bc80bf01c2 0x1c5e98160812b 0x25401e80dd1c8e)) (q (w 0x62c33c4095817e 0x1a4418a80fc8153 0x2a4230818b0d1e 0x4a402983988153) (w 0x10c40ed821f0862 0x1c23d8bd30962 0x12bc218834880a7 0x2fc0298386817f)))) (q (q (q (w 0x21446a38ede80a7 0x5cc5b1843110a6 0x3c0d381a30316 0x21b205fcbd3000e) (w 0x2a2070c8530476 0xe6413980e10b4e 0x2e0c429803f02e6 0xfe02980bf0252)) (q (w 0x4dc05780a30675 0x37442881650086 0x254003803f0692 0x16d40d382e4807f) (w 0xfd41f7810d0056 0xf6c152885907f6 0x37421885a7000e 0x272029c431095e))) (q (q (w 0x263c36940a99aa6 0x11841a188c30302 0x7f42178371095a 0x2be0298173095e) (w 0x68c0c0836b1be5 0x3a4c00381a7034a 0x39c1f7837c817f 0x26642898c2481c3)) (q (w 0x21cc32d825111de 0x66c0d381a50346 0x1cc04e80e1033e 0x1c1528369017e) (w 0x5cc1ed83df0782 0x131c24a8a74817f 0xf6c64e80bf084e 0x14c05783df07aa))))) (q (q (q (q (w 0x2f0a057c03f012a 0x1ac1058d670b62 0xe3c04e40bf8b6a 0xfc1ef80af017e) (w 0x14401a40bf812a 0x3254257842d0442 0x2bc05f806b000e 0xb0c01ac095007e)) (q (w 0x1afc0b886dc807f 0x224429f859680a3 0x2341998050812b 0x2d417988c30b6a) (w 0xfe01a803f0712 0xdb4363853f077d 0xfc5c0861b0cde 0x14fc1ff403f806a))) (q (q (w 0x20ec2a4829c80a3 0xd61df8035007e 0xeb402e82330139 0x3ec04c80930496) (w 0x27201fc04f016e 0x125441d40938606 0x2fe131809c815f 0xac04c81e30221)) (q (w 0xd648f80348133 0x2de05b83230291 0x60c09781ff0611 0x1c02a832703ce) (w 0x179c5dc810f006a 0x386184803480ab 0xf2a073c2670dc5 0xa14073883b05ba)))) (q (q (q (w 0x10dc10d8dbb0b6a 0xac097800903fa 0x179c08780550016 0x2ee401a832b004a) (w 0x251c4bd833e81d7 0x36ea07dc58d051e 0x11fc0fe80fb0b4e 0x2c087802b01ce)) (q (w 0xd45dc85e700aa 0x38e0718a9681cf 0x7f401380e70049 0xa4c230831c81cf) (w 0x179c087802b0746 0x26401f802881f7 0x3e4046838106e6 0x9407180fb0172))) (q (q (w 0xc3419580eb01ce 0x7f402a800b01c2 0x2ee409780b70bce 0x28201fc035021e) (w 0x20ec01f802f05ba 0x39c07d80b901f2 0x9c07580e3050a 0x384186832b004a)) (q (w 0x2c00481fd0bce 0x43c5dc812f016e 0x56a005c055006a 0x82404e89471192) (w 0x7f401a800b0406 0x22bc0f183628017 0x2dc0a5800d0056 0x60c09680d70166)))))))) (q (q (q (q (q (q (q (w 0x43c01a80070016 0x2e02a85e71772 0x3e4006827906b9 0x35c0598c4d0056) (w 0x60c10d83b1025a 0x154005804f00ae 0x1c0878bb90bce 0x254050400b806a)) (q (w 0x7f40138da70bb2 0x96005835b0862 0x9c012836d06a9 0x2e005835b03fa) (w 0x157404e8d95077d 0x2f7a012c0350016 0x68c0d2818b10a2 0x1574007807b034e))) (q (q (w 0x1c01a800b131a 0xae029800a801f 0x199c5cb83cb05d5 0x2744327847d03fa) (w 0x15341ef802b045e 0x26340038701001e 0xd4005855d013a 0x3b40e3400f804a)) (q (w 0x4cc0b38165008a 0xd4005898d001e 0xe0c2438164801f 0x1c281894501ba) (w 0x1e00780350016 0xd3c01e818f06f1 0x2c00780071922 0xb241574007806a)))) (q (q (q (w 0x3e6a480c48017 0x960b280d316c1 0x9409481270cd1 0x24140c486cd190a) (w 0x9624d89471382 0x37e2015c479022d 0xb3c015402f8b1a 0xd4c125849e8057)) (q (w 0x107c3f384a10782 0x1eb201ac8c9004a 0xfe36287bd160e 0x272027c25d0139) (w 0x7143e5405383f2 0x15e293809c80ab 0x27204acd690945 0x17942e6409983c2))) (q (q (w 0x2ce05082d50806 0x28205bc5df0141 0x12ec0ef40b99126 0x37670680a081af) (w 0x272070c4410139 0x213c50740e386ae 0x3ae4c582ba81cf 0x1bcc3fc843d0f29)) (q (w 0xaba076c7bb0fd6 0xb246ba40f9836e 0x3f6542809c81f7 0xa52086caaf1791) (w 0x3a3c0504111825a 0x4a675380a0824f 0x52637584450ddd 0xa6a0a5c19d0141))))) (q (q (q (q (w 0x10f43a2415b84ba 0x4435e41618e9e 0x5b618a8e6505d2 0x5ce3a8853d0e99) (w 0xf120c1c4510e85 0x15243a6418984b6 0x16541968984833b 0x6d620d81f28347)) (q (w 0x4a0dbc9710141 0x91404e40138c7e 0x76e3318786838f 0x73a0f0c17b1c2d) (w 0x42e062810b01ae 0x73e02e8b390971 0xb9c2ce81ab04d1 0x14843e3839d130a))) (q (q (w 0x335c4bc8ce483c7 0x79e13280a083cb 0x7b63aa861d0ff1 0x1a920f9c36d0185) (w 0x5544da817706da 0x1f2410b845c83f3 0xfdc3b441ff8c1e 0x108c0ec42178a8a)) (q (w 0x321c6fc831b063e 0x85c3b8858d08ce 0x1bec3b7873d077a 0x183c2a784d30ec2) (w 0x1843068cc283b3 0x377c3aa845d0b42 0x153404e860f0f92 0x37cc03086bc842f)))) (q (q (q (w 0x11842348aaf03ca 0x796290860f08ba 0x7943a382bf0471 0x153404e81df0b42) (w 0x19403f41e5824a 0xd421180210192 0x117413882cb04aa 0x2eec38887cf15f6)) (q (w 0x4942a2860f03ca 0x16cc0ec8125042e 0x75c00940218216 0xc44187835312be) (w 0x1d5c13882cb05d2 0x1174233871b0fb2 0x4e092854d0c1e 0x4c3e5861d0e8d))) (q (q (w 0x49401081ff024a 0x42c26985b303b2 0x117c1db815c8027 0x4942d9808d01a2) (w 0x1c0c9814707d2 0x42c30781550026 0x10cc11b82de8027 0x7d405a80948043)) (q (w 0xdb434e80c30eda 0x1afc7338bc0806b 0x843b8858d006a 0x183c3b787690e7a) (w 0x16cc009810b0a8a 0x1960108dde806b 0xaf40e9836d0d59 0x1940108afb124a)))))) (q (q (q (q (q (w 0x7b2032c10b0a8a 0x5b43ab407f824a 0xdea04ac1250596 0x7cc12a40c39186) (w 0x254061801104e2 0x16cc01a806500fe 0xf7c1f540358026 0x5540098035092e)) (q (w 0x1004085854d013a 0xd616a8d748027 0x1ef2032c3f70e89 0x16cc3a280651b1e) (w 0x28d2032c7bb0ebe 0x28ac032815503f2 0x1d02009c10b0026 0x1e5a032c79507ee))) (q (q (w 0x1d6c3ca87411b1e 0x163c11f874080ff 0x1cf204ac01302aa 0x16cc04a40c387ee) (w 0x335c46d8b8e812b 0x576397869c8217 0x124c41d836d0b2d 0x254009816d82aa)) (q (w 0x1d6c028876a8027 0x1daa0e9c75f012b 0x1d420ebc75b092a 0x4c0ecc125047e) (w 0x50c11c41e580a2 0x7943c887950e82 0x4c01385b303ae 0x1e2424a87c48287)))) (q (q (q (w 0x50e01380130286 0x50c0ebc1030141 0x2520a1c0270026 0x14400985b303b2) (w 0x7d423e88f480a3 0x19ac18986a10f2e 0x1d0417482bd0c3a 0x25409280510f2a)) (q (w 0x75c0a180130b66 0x1d72028c0270026 0x9641a940958b62 0x4c0aa80ee8287) (w 0x55405740ef80a2 0x2be0778051004e 0x26ba0ebc4950eb5 0x124c5c0838910aa))) (q (q (w 0x5540eb80a10a7e 0x3120ebc0070326 0x16cc04681d70206 0x9c00980ef015e) (w 0x282009c40100a2 0x11643a140519056 0x3be3a181f4815f 0x2820ebc8c30581)) (q (w 0x77c05641d99542 0x79600986d1004e 0x77a0f6c3f70edd 0x4c1ec41f38da2) (w 0x18c34841e583ca 0x7e60f2805080c7 0x3a4418a8acf1231 0x3a3c0a681ff86be))))) (q (q (q (q (w 0x5360f2801303f2 0x3ab40f2c9190141 0xdb435542178026 0x129c254421b8d96) (w 0x10cc11b80a1044e 0x53400986d10a42 0x2b210fc013096a 0x4c156821f0026)) (q (w 0x4c1af421f804e 0x65c2bc422183f2 0xe8410881a1032a 0x173c64085ed0d86) (w 0xc542c684ff0a9e 0xb4c168821f0442 0x85c11082d9042e 0x32c0fc4195843e))) (q (q (w 0x7e20cac013032a 0x65600981950ffa 0x205a0cbc81f0849 0x273473041a18376) (w 0x11f41c480b5054a 0x6540fe80ee8377 0x65c08540ef9126 0x654077876108fa)) (q (w 0x3ba085c869105a 0x3be050875f08a2 0x96445183bd06a5 0x9ca05ac0b50cf2) (w 0x1cf4068840f0832 0x1d8405a81f50b5e 0x115408585d701de 0x21a40ca875f08a2)))) (q (q (q (w 0x277205ac0a10232 0x2d417885af0c52 0x1e5205ac0a1032a 0x7d2077c0d11caa) (w 0x1cf4085c1fd0cd6 0x65405a85af0233 0x55c0fe85ba83f3 0x7e405085e10b5e)) (q (w 0x27205ac0b5032a 0xa3412a407180e2 0x68431c4157859a 0x55c06680c9013e) (w 0x30a064c123023e 0x3a9c3b781950b5e 0x30e05a80131d2a 0xdec202831f0191))) (q (q (w 0x1cf437d87630ebe 0x4643b787670b5e 0x30c3b885af077a 0xaaa061c013032a) (w 0x37ba064c2270e06 0xf8a066c2cb033a 0x7f40fa80cd0e6a 0x16bc0658e8f0a42)) (q (w 0x4660098195016a 0x88c11e838d019d 0x32629087030192 0x65400981190196) (w 0x49408540cf816a 0x16bc06781b302e6 0x65405a80c31232 0x30040fa40cf8026))))))) (q (q (w 0x33c2d78c6903fa 0x152436040cf832a 0x16bc0668d748217 0x2d40ca80131232) (w 0x86a05ac0c3019e 0x5c43fe816d0a92 0x53406280c382ee 0x79a066c0b50026)) (w 0x4c74780b502aa 0x67c0b502fe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668461176812097617125410),(3,1761313),(5,30239120105494),(6,98967590600851),(7,15704416303),(8,123707273224246),(9,136354945515551),(13,74961887160650264221007992),(14,8892371099301103132841),(16,9335169526511544574067),(17,1058469619772547207),(18,128649974784033),(19,1007731),(20,1035951070201561121),(21,8633630235774381400086),(22,9335137991967364071457),(23,4612231017210728611896),(24,9335047882586253582369),(26,563016477834477593),(27,1035928528602734689),(29,14362787926),(30,123155504037921),(31,1135030261869396056),(32,1139532211961094177),(36,37177826616394118884220950),(37,1085491220086915229),(38,76473450479738993033724076),(39,132503030833198),(40,138550948290670),(41,102815948431406),(42,1135030258782437467),(43,1058448728111824942),(45,1116978479159509025),(47,8188125263),(48,139104395567159),(49,623986462644401837423509233696),(50,76473708761182570264772640),(54,563017030812000335),(56,79724190687278),(62,4464621029225151258671),(63,9298276008123997732896),(64,5111781306086267693323492535230511),(65,1085466478256726191),(66,102266796097590),(67,6899870500373311791134),(68,72846303838287613058605191),(69,711635818246692894),(70,12214255649),(71,547234787217611050929297162374),(72,72846451389718905391685665),(73,1085460978416574510),(74,9150625515231645474874),(75,6641602578040793202721),(76,71031291376486438624559135),(77,76473413581746696365514897),(78,1425454),(79,34456525915544701768908806),(80,999534),(82,1013431425616298014),(84,1085460979356147758),(85,9150643509288452178040),(86,15705358458),(87,37783470306988181323972640),(88,14362230870),(89,4612231014461949534233),(90,136351924355103),(91,128657893736544),(92,12483231854),(93,66498779238556251163148428),(94,8188125231),(95,132503030603822),(97,1035951616802693151),(98,942190),(100,626472622171607642007162208367),(101,15705358447),(102,136351925035039),(103,136354475753503),(106,9298276037806449909871),(107,1139543212648358002),(110,136355146301550),(111,12483190894),(112,1058448720527736864),(113,1058448727105191982),(115,69519064235865466065895449),(117,5030428816701821821678905138069529),(118,1135043461243977848),(119,74957828498603295002517535),(121,8264929562377642434593),(123,5030609566527761580877169369702446),(124,91812979466262),(125,562982392705581081),(126,1085462629361762350),(127,1013409982253522998),(128,4612231017210057252889),(129,16107036762),(130,1139534413333504153),(131,69823362131476081516896302),(133,85769356894236),(134,626470506329994801637519245342),(135,123155906756641),(136,102816485187731),(137,138554572243055),(139,15704932475),(141,37783396492986990186684471),(142,1116978477548396571),(144,129206173704365),(147,126458870579296),(148,1080990366889361466),(154,128653330440220),(156,70730499339646411486888047),(157,4169428079254035619857),(158,1040431573171953687),(159,711631420736790558),(161,62126165327889),(162,1008908581581832225),(163,1008908581716049953),(164,1080990365010313246),(165,1053968771675275360),(167,138550679814198),(169,702604426783162400),(172,17594266632206),(173,8892366574258851537069),(174,56220658967262052693262391),(175,1139547055636545569),(176,8633895950353030365215),(177,9150233644883486933024),(182,132496385908767),(183,12684034080),(185,1080990366620835894),(186,9297717527127064322073),(188,131956831371311),(190,11878727712),(193,37178933502114882306441243),(195,100067303481398),(196,8671005642625088069777),(198,702645114417979425),(201,14362001441),(203,76473708761182573151199346),(204,91819019944070),(205,94018043199622),(207,124804368777350),(209,9335137998011993661554),(210,95117554827398),(211,99515601338502),(214,16108044403),(216,1080966173338058799),(218,47153420172261449993478176),(219,16913350766),(220,963870386419859479),(221,9335169517713907490961),(223,8389484591),(224,131951596789784),(225,1116995523670302840),(226,8389509211),(227,96768432914478),(229,76171477256733264387432480),(231,74962292934971739143921679),(232,136904298438801),(233,131953878523962),(234,1135030263882932320),(235,9297996768450332516384),(236,131953610145846),(237,16912441422),(238,138555109105784),(239,139104396075234),(240,1134986279189225503),(241,5132063720829809807805935500107891),(242,136354877882488),(244,9150620989089882620001),(245,1116992768380895264),(246,626472622171607617806698733600),(247,126454038650904),(249,1139543212648349811),(250,14362820694),(251,71032915140390865211629706),(253,1085463729074856075),(254,1761394),(255,76171477256712374539116636),(259,8671005642625087955083),(261,96217938968721),(262,1053937981860438154),(263,139103322218696),(265,626468388938715869480406302854),(268,1008908580777058337),(269,8892366595144202551320),(273,132506252378321),(276,8486150840086859743246),(279,132506252443793),(280,4243160997508596293661),(281,463901001410535438),(282,463901001343385614),(285,132506252443863),(286,9335137998015416770772),(289,1053928084913217569),(291,7651319855),(294,1008908581313396769),(297,9335137998013403193519),(299,1139540460647653546),(309,1058470169796796585),(310,132506252443860),(313,139103322177693),(314,70727990168085481235136538),(315,409845160357371918),(317,102816485367922),(318,128101225529400),(319,1053968764896665639),(320,138549069201438),(321,8670811987840976789619),(322,819754100241612915),(323,87418624286753),(328,307045703955143722258691358792),(332,36574175471421786570547247),(335,1139543210299138205),(336,98968060395688),(339,76473708761182572614697112),(342,16108011642),(343,30790016876566),(344,30239925518358),(345,72541415948642453518598255),(346,72541378852456033413357600),(347,1058449279075737739),(348,72542264503350900373708832),(351,71032915320488666857955383),(352,66524480462880),(355,136905372737693),(364,563016477834674208),(365,74960263689513350329745463),(367,139104395993304),(368,810744701695393960),(369,1085494517749325969),(375,8188182575),(377,86871888511009),(378,136904298856605),(379,123709823328401),(380,1139527816330846322),(383,123705595469969),(395,37783396492986988374745143),(396,1139531664017686696),(407,98967590625448),(408,131957100691578),(411,131953073209455),(412,1080951332012187760),(414,15435948122),(416,131953878499438),(417,1013431426757615773),(418,2914833287466285522966),(419,355810211233259542),(420,85772108693537),(421,123709890822301),(422,4026990640),(423,123155503128600),(424,4026925088),(431,126456320352314),(432,463901551636111382),(434,138548666548248),(435,6899893026069574566044),(436,139103322177681),(438,132506251927705),(443,8560329705973458714759),(445,4026990624),(447,819754099772031030),(450,8389550190),(452,139103321661585),(455,16107126831),(456,4888645093211510583189242364878991),(457,9335110970919087186035),(458,126456320442426),(459,139104395993303),(461,1116992773749678110),(462,1139543212648005808),(463,1085496718316134573),(466,66524480471072),(467,9298194941127722131495),(468,7718166575),(471,68723235094557),(474,8264983614370068307998),(476,15435980847),(477,131956428898385),(478,1116994974383554617),(479,1761390),(481,15704473647),(482,8671005642625155195053),(483,15704932462),(488,4169401059852140388369),(491,569520124632220564871901995030),(492,16108011635),(494,41210733199919134771291974192627114063),(496,7181393999),(497,8892393607397393236000),(498,9335137963375833579550),(499,752164363649351735),(502,9335115480016474161266),(505,1135039057962623004),(507,9335137998007966294048),(508,76473450479738993235148974),(510,1035951069262037025),(512,1892466),(515,128653464649758),(516,37783101264015367736786991),(517,770202957992124550),(518,4058720595413574082585),(522,138553498763357),(526,62126165458976),(528,72846082378269090373705758),(532,8188272750),(540,67078330368097),(542,563008783400951839),(543,6936818032266620067982),(545,15704416366),(547,48060594305462168882036760),(549,71031291804385585078034547),(550,614087780985137541250898649135),(551,1117015862554853409),(557,15436038191),(562,2039922),(565,128655075008566),(566,1085463728873414798),(568,819734300642762767),(569,4612235521360111566877),(578,138553566240924),(579,842258351462817825),(581,8301854571868054609943),(582,67077592064031),(583,8188158031),(584,837755302798901281),(588,128655343640686),(590,2039918),(593,17594266599438),(594,1139543212648317132),(602,138553901154426),(603,15705333875),(609,1139513522008613021),(618,7718420539),(623,10671570967),(630,138553901146214),(637,1117020816129196200),(638,72544035688053640583184471),(641,123155772538913),(642,14832722075),(643,4464630029828476837910),(657,8855256894083166822423),(665,4612231017210728382493),(666,9298240006267967332527),(667,1135037413930401964),(675,11677851755),(684,1085494517279613073),(686,118210050777247),(687,396364601467789337),(695,623996737665277798685069656120),(696,131953878589552),(698,9334894774494520754291),(702,76166828186274406544891954),(703,16443531378),(706,134705409581170),(707,15235178610),(712,1139535512979595432),(716,72544035327731581707747375),(717,1117015858930720855),(720,9335137998015349252265),(725,1135035759159369752),(727,1499250),(731,1117019165787865203),(735,66528238829624),(736,66527433523256),(738,554009278647033888),(740,74962256289177171707748382),(742,544999333096513592),(751,128657893843040),(755,123155906691105),(757,8486322008206566809616),(759,7896026148918587023386),(760,1085463728135282833),(781,86871620321313),(782,563013179299782682),(784,508950193299922958),(785,4464621029226292305958),(787,9150670557827942711496),(788,102266796204089),(791,1085496714558021798),(792,8188182587),(794,123157785460832),(801,6899902032168378056819),(808,71031291772857637833588850),(811,1035908187906162790),(813,1080944184179867760),(818,1085494515534741673),(819,1116972981198831736),(820,1053922586415644778),(821,391843406298734618),(823,86871888756769),(838,842271545871089778),(843,684627416971264024),(872,15436898419),(876,128653464657950),(892,788217356501565579),(895,396364600662482975),(896,80273610948686),(897,1139540463198052466),(900,80273610948698),(901,1008886590141939808),(903,4464548965584940433487),(905,3948067152569081397327),(907,62126165450784),(908,309521584070639497802768932919),(912,1139543212648308937),(914,132506252345520),(918,132506252083345),(919,544983388365709337),(923,4612208499212188868637),(929,544988887400505376),(932,126456051916854),(950,544999332425162777),(967,16108044399),(969,30239791251481),(974,247715573772009494),(975,6899902034917157068915),(979,1058448728514551943),(988,6936818041062712983666),(1012,563016480385064989),(1019,9150404802557564420126),(1022,16108011631),(1025,131956831797359),(1027,3800470679781707800623),(1028,9150621011627119288416),(1031,132506252288153),(1037,1058448728514674830),(1040,544997681010171936),(1042,1080949679992578107),(1045,138550948356211),(1046,15704998011),(1047,837756400364838942),(1048,131957100691567),(1049,391843406298734606),(1050,508963939007725615),(1053,123155906150433),(1055,544997684231733304),(1058,70729060313450380912541810),(1061,1080987066475348001),(1063,1035914781552861214),(1065,118208171557017),(1071,842273747041992818),(1073,6936818044912748806259),(1074,132506252411081),(1075,788217356300263559),(1076,16912957563),(1080,86871284777103),(1081,1134987379708313724),(1082,6862904954082770862138),(1084,123154966626337),(1086,819742001720664094),(1088,32439351377949),(1093,9150593984536427307062),(1096,131951999442974),(1097,12483256440),(1098,96217939001483),(1099,87421510426771),(1100,102815008759955),(1101,842260551895662682),(1103,128655343607866),(1106,562999985160208413),(1114,103912103673888),(1116,70729060245896936257798267),(1117,138548666654744),(1119,126454441304094),(1120,128653464559646),(1121,138550948626493),(1124,15704481907),(1125,1135035759427665981),(1128,74960116142580705794457630),(1130,86865445584928),(1132,1008892084880662555),(1134,4058499894839288782862),(1135,9150670557827942449320),(1136,837769594504372278),(1138,8187928623),(1140,1053965469784858720),(1141,8264857502584648368161),(1151,138553498493024),(1163,123708548259985),(1164,136354877866095),(1165,9298275992726473170974),(1167,1761403),(1168,8053899350),(1174,1080990361923018823),(1175,8486322015905900060754),(1180,123155503652897),(1184,136349642858551),(1186,123155772473377),(1189,129207784136843),(1194,129207784038539),(1196,1139543212648317098),(1201,1139544862318485724),(1206,2039931),(1207,1859767),(1208,16913350779),(1211,517946396499173398),(1214,837769593967460406),(1216,569507428365423409341319487502),(1217,8633913992245169840270),(1218,1139544862318485692),(1219,131953543487632),(1222,118210050646163),(1226,1040418383730794526),(1227,131951059410991),(1229,9334903784441547784225),(1230,4464621029226963460151),(1234,85772108251169),(1235,9150301219222755262584),(1238,1049465718582927530),(1244,86871888822305),(1247,87421510361227),(1254,15101296841),(1255,139104060383445),(1264,4538335941879778246681),(1265,4612235507613666000927),(1266,131957099815024),(1268,14832722058),(1269,544983387359035423),(1272,4501523518525920698394),(1275,8375664084311025746090),(1280,4464621029226963206169),(1281,139102986313901),(1293,7896026202252887867535),(1294,842273747041992855),(1296,837749804301860987),(1298,129207784169611),(1301,15704383578),(1304,1139513522210095258),(1305,544997684231807001),(1316,1058449279075868826),(1322,1085466478122246234),(1323,684613669787197518),(1324,8633918497494601515146),(1325,8855279415932480438384),(1347,129207784259722),(1350,508936997617008665),(1351,563016481593057309),(1354,98414411309094),(1356,797232803033186448),(1358,792729753094414482),(1359,139100771573917),(1360,131953610055734),(1364,1117015867252736089),(1367,1139543212648267957),(1376,544965794635972625),(1378,138548934721597),(1381,1040428282691068039),(1384,123160135016604),(1395,100615985504398),(1396,4243142982560129671193),(1399,138550679920694),(1403,57128644878783260614418486),(1404,128655075270710),(1405,128655075172406),(1406,9298240006262598221958),(1413,136351656902713),(1414,1058448728716075162),(1417,4464630027627574779929),(1418,1058448728715944075),(1426,102816485294234),(1430,1040428282691272873),(1437,102815008792718),(1441,481935743771074586),(1445,103366643671197),(1447,66524144861216),(1448,1135011021960085660),(1449,71032878246906568029356166),(1450,98416425255046),(1453,788210208669253766),(1464,963870386017198219),(1466,716156463526002778),(1472,86871082909729),(1476,711647911263723535),(1483,102815008792726),(1495,96217938968711),(1496,96217938993287),(1497,1139543212648366256),(1500,123155906789409),(1502,846779546095444138),(1506,4280162600086766542898),(1510,9150670557278186635437),(1526,79170877267997),(1535,788217355763310608),(1538,8264857502583775559738),(1557,846779546028318867),(1565,1058470169796796554),(1569,138549069307934),(1571,8633913992795529773222),(1582,824252750724522122),(1585,702640713217318928),(1586,127004197142558),(1595,9298244509318174343337),(1597,819741997224288271),(1601,517963990832963606),(1602,87421443252359),(1612,15435948079),(1613,98967590600782),(1618,1035927975088218151),(1619,100615985537171),(1621,1022419930287661190),(1622,96217939026059),(1623,100615985512601),(1632,8486322025807343861928),(1633,1116991675178483832),(1637,711654513434615946),(1639,711653962940539014),(1649,86871888846983),(1650,124806650757288),(1659,1058449279075877039),(1666,128658296397871),(1674,842269349062525062),(1677,128655343706227),(1680,8264843986837359870045),(1681,1008905284121591904),(1682,47153494062834282639663137),(1686,1085492319867273425),(1688,9150620988537844391975),(1689,128653061906456),(1691,3800421135787424604191),(1696,355810761995763743),(1700,15704383535),(1703,1035914785915191329),(1706,463918595744325646),(1708,1035914782559182865),(1709,3837386685927263756335),(1714,87421711753363),(1715,96217939001489),(1722,68723436617760),(1734,15704481870),(1735,563016477834666016),(1738,16107036719),(1739,1116992772810154000),(1745,9334863243797691490351),(1749,123155771932705),(1750,12483256398),(1751,1008927826593251472),(1757,1117015863494377505),(1760,102265185591326),(1765,128653062004760),(1771,8264983604474263158880),(1773,69519064343934264601337886),(1774,85771571437601),(1775,136355146301551),(1776,138554169589871),(1779,138554572234864),(1783,136351656296505),(1790,9298244509318241558704),(1797,36573806509518714615291935),(1798,136355146326136),(1799,128658296496230),(1803,138548129783824),(1810,102264782938136),(1812,102266796204086),(1817,9298275991627162722397),(1820,131953677680751),(1825,4169428084752130891790),(1833,15704973435),(1837,102264246067216),(1840,9150598488137800417432),(1841,74962256266689966742110352),(1842,4612231017210325721117),(1855,842273747645841542),(1863,126458870489184),(1864,138553901154415),(1874,126456320450662),(1876,1080990369439408224),(1888,544997680473178137),(1907,1058448729051619487),(1918,4464630029828477083673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc208cc36d0d69 0x47e33c869d0712 0x48e72d82ff1c49 0x33c09180c30141) (w 0x4c0aa80cd05e6 0x2d605a817702f6 0x30e3b785d50ff1 0x1dc2066c49d0169)) (q (w 0xe72067c75f038a 0xfe44ac804d042a 0x1e2429f87c4809b 0x53652b8794824b) (w 0x5563f8853f0f29 0x962a3802511d1 0x27a02fc05f0e81 0x19c15882af0516))) (q (q (w 0x1dba01cc039037a 0x1b2a033c1f502ba 0x27e3d98767114a 0x2b20abcd650cad) (w 0x3704050415d9192 0x65639786a682f7 0x15340c3c1870139 0x6861b7872e833b)) (q (w 0x1fe2085c10b0d95 0x1cba0d9c6b51626 0x1740b341e7909e 0xd0c432834a83f3) (w 0x81404e42118476 0x7260e4809c840b 0x2720e6c1cd0139 0x8ac03d407780ee)))) (q (q (q (w 0x856120809c80f7 0x83210bc2610139 0x8ac134420d8456 0x886124809c843f) (w 0x200a101c2030139 0x1d404e42278456 0x1ce039809c80eb 0x27211bc25f0139)) (q (w 0x2d6c04e4239935a 0x8fe3cf809c8477 0x272120cb2d0139 0x2ef404e42459762) (w 0x95654e809c8493 0x27212dcc3b0139 0xb8404e425d9036 0x9865ff809c84bf))) (q (q (w 0x272131c46d0139 0x30ac04e420b8416 0x9a64fb809c84cb 0x84a144c8950139) (w 0x8ac02642138456 0xa2e1158a58809b 0x272146c22b1089 0x156404e428f9596)) (q (w 0xa561158a988527 0x27214dcd670139 0x292404e429d9dce 0xa96586809c8547) (w 0x2720fdc1fb0139 0x33dc04e401d803a 0xaee660809c8557 0x272129c2530139))))) (q (q (q (q (w 0x219c04e42bd8cca 0x21e043809c8587 0x272135c26b0139 0xe7c04e40838106) (w 0xb362f8809c858b 0x272167c6510139 0x14d404e42d1995a 0xb563d3809c85a7)) (q (w 0x27216ec22b09f9 0x6c04e40ab8156 0x70e0e1809c8037 0x272170c62f0139) (w 0x4e404e42e59a2a 0x56e0ad809c8273 0x2720fbc1f70139 0x81c04e42e78f72))) (q (q (w 0x226044809c840f 0x272174c55d0139 0x1be404e40f781ee 0x3ce079809c85d7) (w 0x272178c9830139 0xed404e42fd988e 0xc0e5a9809c85ff 0x38e2187c3c50139)) (q (w 0x8ac19b43118456 0xc6e5d7809c8627 0x272011c0230139 0x168404e40918122) (w 0x961158024863b 0x2720f1c22b03c5 0x62404e41cf839e 0x6260038192813b)))) (q (q (q (w 0x6360c682451a49 0x1c0b28a1b02cd 0x8ae23587448327 0x2d40bdc8bf02f5) (w 0xc5418b86e4863f 0x9c09443158dea 0xfda094c7fd09aa 0x4a415485b7000e)) (q (w 0x16dc00381ec862f 0x18c2094c1290552 0x4a42ed83171232 0x7b60fe803a8253) (w 0x82c64280d30475 0x50c34e867900e6 0x396a18bc7671466 0x38940a18b750416))) (q (q (w 0xc5c2f08ea51402 0x81c16587fd0142 0x1e6a18bc31f0552 0xc5c31a4195832a) (w 0xc5e3fe83410ffa 0x862196c0f30475 0xab419680d30416 0x8660c7834f048a)) (q (w 0x34c0b2820b11d5 0xdbc0ca82450e16 0x62410c87c10f12 0xaa41038317000e) (w 0x1ff405c4195863e 0x15c438b8195832a 0x8660ca81790596 0x5e4752899d0ae1)))))) (q (q (q (q (q (w 0xc5e0ca82190312 0x1f143c488091ab5 0x8640c483170f82 0x224c0bc4219832a) (w 0xfdc0cac1950432 0x37746b2832c8433 0x63c1a782cd048a 0x63c7478634831f)) (q (w 0xc7c0ca82070432 0x246405c43178552 0x201c3c440b9862e 0x224c05e43178f82) (w 0x86605c82190fc6 0x21e40d182671935 0x62403088071b56 0x68c13e8bb28347))) (q (q (w 0xb2c22d841b1d4a 0xc5c02684b30312 0x2e402684b30252 0x4a610c8189032a) (w 0x4a43f188070f29 0x13425982190312 0xab205cc1950172 0x2e425a412990d2)) (q (w 0x2e443483951b1e 0x866103818e8347 0xc7c0ca81a308b6 0x65605c88690552) (w 0x1c2c0d1cd651289 0x49a13ec245059a 0x49e05c819503aa 0x7920cacd750ff1)))) (q (q (q (w 0x2e609380b90186 0xa9a061cd8f0de9 0x49e139821106da 0x2843fe81f30191) (w 0x363c74840c98172 0x32606480a106be 0x1cbc20e82590245 0x3a94314803b06de)) (q (w 0x9c0fe8dad0ae2 0x50c08f41238552 0xec1b7806701ea 0x1dac3ad802703fa) (w 0xb2c2f182a90ece 0x48c44086c480cf 0x32403385e10596 0x88c1f140678172))) (q (q (w 0x148401386290e06 0x32405c82a900ce 0x8f2033c0c910d2 0x65c390870309f6) (w 0x16dc15680c98a42 0x2e403380070552 0x188402e8168823f 0x91472d8a2101a6)) (q (w 0xdbc0d08e250712 0x6242b88dad1d4a 0xc7c0338207023e 0x16dc06482a90172) (w 0x2e403380070552 0x396c20c83688193 0x36b4275813b0b82 0x62475285710596))))) (q (q (q (q (w 0x2e4033811f0192 0x273c11186268193 0x324290872105be 0x34e09480c98172) (w 0x47e36081850cf9 0x12a091c36d059a 0x1b04025c22f017e 0x1a840c581810cfa)) (q (w 0x48e05085490246 0xb3410d81850d0d 0x12c36540f581ea 0x1aac0c581810d0e) (w 0x19c069812301ea 0x32443480b9063e 0x12e064886908b6 0x12e025889303ca))) (q (q (w 0xb245744067893a 0x3263fe80668173 0x91433c88750535 0x1d8412681450322) (w 0x1b741af80cc81a7 0xcf44f18e9081eb 0x3d413880a1117e 0x1b440ef804b12da)) (q (w 0xd7c06740f58192 0x33e06486d103be 0x1b041228d650e01 0x3ec3504123914a) (w 0x55a091c2710246 0x3ec3554129848a 0x48c2a4809f0252 0x9c4050833d1d22)))) (q (q (q (w 0x12c4b681df019e 0x3d410380c90da2 0x864747409f8552 0xaa407a809f0142) (w 0x1194064804b12da 0x12c4b6845b0096 0x1b041b686a0813f 0xcf4452821b0a92)) (q (w 0x3a442d3803b0172 0x19c1af827103be 0x27c064804b0552 0x12e02584650da2) (w 0x12a033c4d503a5 0x2244050409f8b62 0x12c009882f0193 0x3d61658152819f))) (q (q (w 0x3ee16882450565 0x48e0a6855f0d41 0x14fc35785230a0d 0x40c1f480fb0246) (w 0x48e26a82a902aa 0x14fc41282310d9d 0x48c0aa810301ea 0xec06781d309aa)) (q (w 0x1bca04fc2a9013e 0xa1c09240f5862a 0x27c06780d309aa 0x320c060820a81a7) (w 0x11f44e684191cc6 0x1db40e0412384e6 0x3ec081812301aa 0xc425540fb82aa))))))) (q (q (q (q (q (q (w 0x4da091c3930712 0x82c14d8b71014e 0xfca092c0070692 0x48c06a81130e6e) (w 0x19c07d8103024a 0xaa406780d303a6 0x19e04f8189000e 0x21f416c83f70de9)) (q (w 0x1ada04fc2a90de6 0xb408640cf9102 0x246c2df40d380c2 0x24420d80d301ab) (w 0x21f4373809f0312 0x432048c2a90de6 0x30c030847d063a 0x398204fc0cf0de6))) (q (q (w 0x1c30d83df0526 0x30c1b684208187 0x21f436e8091013e 0x12c00982a90de6) (w 0x91443a409180ce 0x27e3b082db10a6 0x1d8404f85cd0075 0x27e15483bd0ede)) (q (w 0x20ac46184730d7d 0xfdc3b8858d013e 0x27e03387610ede 0xb441228d6510e5) (w 0xec16582d90366 0x30e15483f70b62 0x12c06183f703ad 0x30e048809f00ce)))) (q (q (q (w 0x12043dd82bf0949 0xc746618921155e 0x199a067c4d300c2 0xb4412289a7112e) (w 0x33e06781951282 0x11843dd811d13e1 0xc746618921155e 0x34e2ed84d300c2)) (q (w 0x35d44a082cd02c5 0x33c06987f91c66 0x12c04f80c30f92 0x102a04fc09100ce) (w 0x2fc054829b051e 0xb440c7827d007a 0x251416685028153 0x12c04f80a90187))) (q (q (w 0xea04fc09100ce 0x8443b8869d0202 0x19c154812706da 0x19a054c76f013e) (w 0xe92067c76f07ee 0xef405480cf1186 0x1ef2067c2a90ede 0x137a069c1191dfa)) (q (w 0x34c30e8977022a 0x34c05c86b281a7 0xdb41088b0b0076 0x75a05cc2a9024e) (w 0x27c06780b90042 0x1eea069c0670122 0x1b4c01087f9114a 0x33c13880b901a6))))) (q (q (q (q (w 0x2e604f809100ce 0x1afc16681850cf1 0x24403380a90922 0xc6c22340a98172) (w 0xb4406080c702ca 0xdb45858977019f 0x61434840d38552 0x2fb436240fb8daa)) (q (w 0x16c07d811b0203 0x840698125059a 0x27c05c81890152 0x19e03382a90122) (w 0x365426a40918362 0x24603380270122 0x13543b783f700a1 0xaa403f409f8122))) (q (q (w 0x15343ad407f8a9a 0x19c1fb807e8153 0x15343ca809f0122 0x31203fc067013e) (w 0x27e0a38761050e 0x20ec14382bf0f59 0x19c02684d50a9a 0x24403f809f0312)) (q (w 0x1c643d640b98096 0x62407a82870f96 0x1fc04f80b909aa 0x1f2205cc04b0026) (w 0x135405c86f3050e 0x1fc0258013013e 0x19c05480c48027 0x1e1a054c4d5013f)))) (q (q (q (w 0x6243cb858d178a 0x1e54010854d04e2 0x4c04f80a90a9a 0x4e033809100fe) (w 0x169400984010095 0x1e3c06f40138096 0x68c01e404b8026 0xbc201ec07301e6)) (q (w 0xcc2033c0c101f2 0x1fe009882d0026 0x12e03f804b0801 0x59a03fc0131059) (w 0x4c01e816900ce 0x1a240c286cc80cf 0x398c23e89cc8123 0x1b3a04fc0070692))) (q (q (w 0x1262054c6af0302 0x4c44f80b98026 0x2d446080b881a7 0x4c06540f38026) (w 0x1841f382fc81eb 0xb2c06980130096 0x4c6ef82cb02fa 0xb344a240b98172)) (q (w 0x7c0cc80f105a2 0x5a40b380a705e2 0x3cc05c8007007a 0x7e02580130552) (w 0x28ac01d80cf1905 0xdb413983970832 0xc413640a78552 0x29c09283890876)))))) (q (q (q (q (q (w 0x3cc05c80a105be 0x4c1548d1b003e 0x1fc050401f8096 0x100403fc0cb0063) (w 0x7e00f80a78026 0x4c00f8d490061 0x169407a849d003f 0x4c03f401f803e)) (q (w 0x2504166844e80ff 0x1c92033c0670596 0x19ba05cc3df017e 0x19c02540cf86da) (w 0x1d8404a802e80cf 0xaa43b8876f077a 0x377a017c07f003e 0x7c6f08d750596))) (q (q (w 0xbc0188013003f 0x9403388c0805f 0x2d40188013005e 0x4c44f402f814e) (w 0xc4009801f0062 0x2442a2811e803f 0x1a240c586ac80cf 0x19f40c586a08123)) (q (w 0x19c1b680910a8a 0xc4017804b0172 0x4c6a4801f0026 0x4e03f85a50062) (w 0x2d400985b30db5 0xbe0098186803f 0x16cc04640318b66 0x19e05e86ea8097)))) (q (q (q (w 0x76203fc0130109 0x1fa042c0131c52 0x29417b40918ffa 0xf642d74095922e) (w 0x3a418d40918122 0x2442d98084814b 0x7e00f831e810b 0x16a4048c0130e91)) (q (w 0x5ec00f80cd014f 0x2d42d2801e816b 0x4c048897c803f 0x2d606584988123) (w 0x1c2a066c1df0109 0x329c4d38037806e 0x36c1758caf048a 0x10540ff805081a7))) (q (q (w 0x7ba028c09101a6 0xd7c48c8e91006a 0x334028882b0142 0xd605a801f0da2) (w 0x214026882b05dd 0x13601a8c990da2 0x32640268d1b05dd 0xc400f4035806a)) (q (w 0x23844724031806a 0x16cc01880130e82 0xf743804031806a 0x29416881f50e12) (w 0x2141b68211194e 0x12aa01ac031003e 0x1c94111843b011e 0xd2026c0db101e))))) (q (q (q (q (w 0xc400980ff0b66 0x77c7328e908063 0x32c1af833d0216 0xbc2d980850da2) (w 0xbe01880c5003e 0xbc3aa85b31231 0x1d02017c0c50026 0xbc64c854d0b66)) (q (w 0x1a5a017c013018a 0xcb4130836d0316 0x21465382d10476 0x7c009808d014a) (w 0x7c06180848063 0xb5c08440358062 0x4dc04b80330146 0x13403a804f042e))) (q (q (w 0x36c657880f15ce 0xc401a80b90692 0x23400f8085014a 0xbba018c013005e) (w 0x12c0174033804e 0xbe01883b90026 0x37a018c4851cc1 0x16bc01785a5014e)) (q (w 0x1d040ce801e805f 0x4e017807f0026 0x4a00fc0630fc9 0x2643d2402f85da) (w 0x4c3a881fd0dde 0x12e13c8012806b 0x4a026c27b0025 0xc8c009404f864a)))) (q (q (q (w 0x18e100801280a3 0x4a03ac2090025 0x1a34009407f840a 0x23e0998012810b) (w 0x4a048c3010025 0x4ac0094097825e 0x29609880128147 0x4a053c12d0025)) (q (w 0xc2400940b5860a 0x33618380128187 0x4a069c32b0025 0x14c00940db8616) (w 0x37e101801280a7 0x4a078c2fb0025 0xc9c00940f38652 0x3e644c801281eb))) (q (q (w 0x4a07fc89b0025 0x2bdc00941039676 0x44e11f8012821b 0x4a08cc02f1809) (w 0x96c009411b8492 0x47e12e8012823b 0x4a091c98d0025 0x99400941259462)) (q (w 0x4a61348012824f 0x4a095cdd70025 0x32ac009412d8426 0x4c65a58012825f) (w 0x4a099ca5b0025 0xa3400941378516 0x51614e80128287 0x4a0a3c85f0025)))))))) (q (q (q (q (q (q (q (w 0x218c009414d86ce 0x55e151801282a7 0x4a0b1cb150025 0x2874009417b854a) (w 0x61e12b801282fb 0x4a0c7c2ab0025 0x15c009419184a6 0x386070801280af)) (q (w 0x4a0cac44b0025 0x16440094199856e 0x68e21f8012833b 0x4a0d8c6430025) (w 0x22e400941b38986 0x74e2ba80128383 0x4a043c0870025 0x266c00941d584d6))) (q (q (w 0x766167801283af 0x4a0f7c2d30025 0x2ac00941f385aa 0x6e00d80128157) (w 0x4a0facb250025 0x2a7c00941c38386 0x806243801283ff 0x4a101c2e50025)) (q (w 0x7dc009415b82b6 0x816173801283ef 0x4a104c2e90025 0x41c00940f781ee) (w 0x82e5cb8012820f 0x4a108c2ff0025 0x41400942139cfe 0x4460888012820b)))) (q (q (q (w 0x4a10cc3030025 0x26400940e381c6 0x4e14180128133 0x1f8a017c02f0071) (w 0x222c20d86f301de 0x1e5a01cc03b125e 0x28200fc7cb003e 0xdc33340ef9ca6)) (q (w 0x383c4ce80b0806f 0xcc44f28af9123e 0x1fc41880dd00fe 0xf6403f8831016e) (w 0x383c70580b081bb 0x1b647068d8d123e 0x1fc1ec82ad15f2 0x1f0c1f087ac8163))) (q (q (w 0x2c603f80b10f12 0x2be210dc58703a9 0x28410d82318b8a 0x36c186801b0ffa) (w 0x7d4069814d1772 0xf6405880c301e6 0x5362c381ee8163 0x1ff405880a112e2)) (q (w 0x2c61ec80dd01b6 0x47206ec2cb01c1 0x2d3c36d40e19296 0x7b604c81ec8477) (w 0x6741bf804d0169 0x1742388057013a 0x4540f6815900fe 0x92c0c7423d81c2))))) (q (q (q (q (w 0xe6c160841d061a 0xd601a823d0db6 0xd437981ed0ea9 0x53c0fe85ee806b) (w 0x45415680351886 0xd61ec87fd0162 0x2be436c891f0bdd 0x45401a823d8142)) (q (w 0x21a01ac7fd0162 0x179c20d836f0dfe 0x6246dd80291076 0xea014c035011a) (w 0x1b440f640358132 0x2da0f6c74701c2 0x348a0f6c1ed1d52 0x15c05a86d1009a))) (q (q (w 0x2dc03f80e1013a 0x179c09580d300e2 0x1eb40f680551772 0x2c401486e71d52) (w 0x31404c81728053 0xcc401381490076 0x15623285a7004e 0x26607081130239)) (q (w 0x4ba02ac0550051 0x842058cccb03e6 0xa202ac05502fe 0xa602a8ea9093a) (w 0x161c1f6850502f5 0x256429081910da2 0x1b4404c405580fe 0x4ae06e81e48133)))) (q (q (q (w 0x17e095805f0e99 0x4ae3ab80dd0ff1 0x174c3a280dd0f75 0xa402a805f0256) (w 0x1f2c74781c480ab 0x119402a405f8f5a 0x4bc0ec40558132 0x24c131811d00e2)) (q (w 0x26402a8bb90bce 0x574014c02900fe 0x383c7058e0c80ab 0xec0568af91b1a) (w 0x1b64214407183fa 0x32c02a80710de6 0x177c0a540558052 0x32c24e802900aa))) (q (q (w 0x255407140298052 0x16bc368811d01c2 0x394c05640558052 0x49a014c02900aa) (w 0x16da02ac00d01e6 0x24e01480718412 0x81c0ec807701c5 0x4844f48602824f)) (q (w 0x1342c28ce50a52 0x42a090c19d016a 0x12d405089190fd2 0x42c3a181dc8217) (w 0x15c090841500be 0x954070819f00ee 0x81c09380a3014a 0xa4104803b00fe)))))) (q (q (q (q (q (w 0x4ae056810b8126 0x52616188b50409 0x11bc1e487070001 0x32143a18c6308d2) (w 0x28c04781c1026a 0x106c3978dcb0292 0x383c70682cb06de 0xec0958af91b1a)) (q (w 0xa408580930412 0x608580cb016e 0x91405bc2010231 0x7fc01e850302ce) (w 0x32c21c81c2807b 0x24c093816712e2 0x24e0148001007a 0x1c02085c1f30431))) (q (q (w 0x29404780ff00da 0x42c06581b68233 0x2940c6807302d2 0xf404980a3011e) (w 0xf402f80290002 0x5aa000c0290002 0xf60f480e900ee 0x7242d7811f02b9)) (q (w 0x23c052803700ee 0x5140774037807a 0x401480371d1e 0x404c84648003) (w 0x16a4000896d015a 0x32c1e340018002 0xde04c815c8053 0xec01ec26f13d5)))) (q (q (q (w 0x1d5c190835080bf 0x1bca039c0110d7a 0xf457c40938476 0x1fc0508e0d022e) (w 0x22a01ec1fd0076 0xf437586e10db2 0xf601b807f0196 0x7d4079821b0541)) (q (w 0x36c0a680c301b6 0x282045c037007a 0x30c18680e98462 0xf400d808b1062) (w 0x75409c80e88117 0x20c15d81fd0b0e 0x30c186808b02b6 0xf400d81f501b6))) (q (q (w 0x8dc150401b806e 0x19ac238403d813a 0x2c2c46a408b82b2 0x15c02180790712) (w 0xc34069819d19c6 0xdc0008587016a 0x10e00d80e100fe 0xcd202bc03703f9)) (q (w 0x95415d80a70356 0x27603f830f031e 0x92c03980350125 0x40218057013a) (w 0x5c08f40358036 0x32c11e4015802a 0x5e00d8115006a 0x5ec2c389550239))))) (q (q (q (q (w 0x186a00dc09901c6 0x4840828035846e 0xd2021c2f300fe 0x3d40948ce50212) (w 0x28201ac0510282 0x6243fe85c903c2 0xf404180e10966 0x10c01a80b5009a)) (q (w 0x25c0f9801504aa 0x384179812f014e 0x403f80990036 0x33c30d401b802e) (w 0x6c0ae403d8172 0x34c04d861a8087 0xbcc01e81b7020a 0x6c06580170002))) (q (q (w 0xdc23240178086 0x1c400bc0170037 0x1dc0f98168806f 0x4740528043833e) (w 0xdc00b8207024e 0x15e0d08dca809b 0x363457c82cb0292 0xec0508e0d1c1e)) (q (w 0x32c01b80170412 0x1340564037809a 0x11841e084ac80e3 0x1c0432b8b430e26) (w 0x412280ff0cd2 0x23c08a82090076 0x372a04cc017014a 0x70457c81a1048a)))) (q (q (q (w 0x1c47068e0f1b1a 0x23c02682090076 0xa201bc017006e 0x59c03b8b5502f6) (w 0xa600b828902ca 0x264021c0430239 0x5c014808f014a 0x29402180ac809b)) (q (w 0x90c00b8029011e 0x23c0528043009a 0x5c01b80290146 0x1b43ab40178036) (w 0x6e3a2874f0e82 0x51c10986d112a9 0x401180e302f6 0x16ba000c07f002e))) (q (q (w 0x400b80e10da2 0x32c07780168003 0x1e3c1e340018002 0x100403f81ac802f) (w 0x8dc43840238002 0x38c00080550482 0xa601181b103ea 0x87401bc4e50429)) (q (w 0x7d40ab800d0087 0x8c01481ef0362 0x8dc12040298002 0x6c400280790052) (w 0x8c00080e30226 0x74c0fa82a0800b 0x1600281ac8047 0x1002014c17107e5))))))) (q (q (q (q (q (q (w 0x1d1a002c001000a 0x1d543ab86bd0a66 0xfe2cd803e809b 0xcba02ac21718ed) (w 0x14c09285b1003a 0x1d5c0b0874080e3 0x1e5421e87ba80ef 0x1dc16087f90fd6)) (q (w 0x1c4066830d0fee 0x4002807f096e 0x1e5403687ba80e3 0x1f2a036c7f90fd6) (w 0x232437a8de1091a 0x88c02c80ba80ef 0x2c2c11783e307a6 0x2b1202cc36d0696))) (q (q (w 0xdda03cc8cb091e 0x1d0c46c409989e2 0x1d0c373409b8cd6 0x73c419409b8136) (w 0xa7c115809b0de6 0x80c0e68099041e 0xcbc18c804b08c2 0x42d8803b003a)) (q (w 0x1fc25b8053000a 0x2f14515409b80e2 0x1dc2c688c90142 0x5441d9853680ef) (w 0x37c03b834b00b2 0x26414b80f104de 0x16c401d80ed039a 0x154197804b0406)))) (q (q (q (w 0x14c0008005096e 0x12e03f809b00e2 0x12c00d80790581 0x1fc464809b01da) (w 0x80c088832e8097 0x179c05f828f003a 0x12c003803d1772 0x403f8053096e)) (q (w 0x8c06d401d800a 0x2ee4160804c8047 0x4c17085250722 0x7d418682a10106) (w 0x2ac071817b02ae 0x400282bd0046 0x7406d4013803a 0x20c11c8dfc8097))) (q (q (w 0xaf401180c303ea 0x1362d880008047 0x12c000801d0045 0x420080050026) (w 0x140488016800b 0x19ac57d401380fe 0x24401d81170142 0x1fc00085b1022a)) (q (w 0x16c401d8275000a 0x24408b81150002 0x80a00bc07f000a 0x179c05380bf051e) (w 0x4c00b803d1772 0x420080050002 0x2bf406981528027 0x5e0538097034e))))) (q (q (q (q (w 0x28455080dd02a9 0x139408f401d804e 0x7600e81ac8047 0x2564290818719c9) (w 0x38202ac1d30097 0x40028013006e 0x2fc6678022806f 0x400280e1006e)) (q (w 0x9c2be4023803a 0xec02880b504de 0xb840e185b119ca 0x8c0e68ce30442) (w 0x1407084b300aa 0x4009801d057a 0x46c027825e8047 0xec0458092806f))) (q (q (w 0xdc2d8824b017e 0xaf4002811503a6 0x760008013003a 0x13401d8833080d) (w 0x4c0e3805d0036 0xde00e80231192 0x232400d8b4f00d9 0x8c00e80370496)) (q (w 0x261c01a81528037 0x9540fb80b1002a 0x29c04b801701c2 0xa404340158002) (w 0x2ee44dc866f0712 0x6c0098005002a 0xf42f34015835a 0x2fc0538254802f)))) (q (q (q (w 0x5401e80171772 0x100400980050036 0x1600085b30002 0x12009c5a50001) (w 0x1002002c0010b4a 0x4029801581ee 0x10c0a94017800a 0x82408381d303de)) (q (w 0x40028017035a 0x5200bc0010802 0x140008017035e 0x41a00ac0010b4a) (w 0x34ca00bc209058a 0x37842c6876d01f2 0xec00b844315f6 0x14c07e81c303a6))) (q (q (w 0x2240d28209020e 0x6bc0d481fb0026 0x141048001020e 0x16cc0008401002a) (w 0x35043ca40018002 0x116c00040059a62 0x5605e80008027 0x200bc0270025)) (q (w 0x4f4251401b801e 0x8e13b86bc803b 0x9c00088e500c9 0xa600b85a50036) (w 0xd6013838f0001 0x169400b40298052 0xf61a38000806f 0x10e37a89950141)))))) (q (q (q (q (q (w 0x10a00ec01d002d 0x1b842a680170052 0x1e5a00ec001003a 0x740148069070a) (w 0x8b40f540438002 0x7403480370086 0x2654472401d8002 0x400e86f50dc2)) (q (w 0x200bc029002e 0x173c472401d8786 0x5c00087410eae 0x200bc5b30052) (w 0x77c3cb40298752 0x5c36880350052 0x5c0008c990886 0x400b8c99070a))) (q (q (w 0xd41d4816c802f 0x282014c0170002 0x34c0f14043804a 0xa401380c8809b) (w 0x9402680d4809f 0x1bcc20d839b0142 0x2ee400080270b4a 0x1b9c00b8189009e)) (q (w 0x403385b30052 0x19ba012c0270052 0x1a52026c9b9012a 0x10437a86f301d6) (w 0xb1c1b6861b045e 0x624012804f009a 0x6c200bc029002e 0x6403d40258336)))) (q (q (q (w 0x4b2014c16702ca 0x106000816700d6 0x6c414281af0419 0x3e4012404d826e) (w 0x7fc4a28503137e 0x5c0b281670032 0x329400586a0809f 0x5c0ca80248017)) (q (w 0xec5548080804b 0x1564b781de80a7 0x1d046f783f70add 0x106c2d985a50f2a) (w 0x16943ca85b10f0a 0x1e2464c80351a92 0xd600080c50a9a 0x16600b81230049))) (q (q (w 0x13c01280f900a5 0x59c00c80070002 0x5c2d2803502ca 0x13e00083b90b66) (w 0x10a029c0450361 0xd4000804f1192 0x3142a68daa8087 0x5c00080430146)) (q (w 0x1bc0b34035806a 0x136029804c8087 0x282027c5b500b1 0x9c00081251b46) (w 0xf7c2d2803080a7 0x14c0628d951932 0x5945aa80db00c6 0x65402780350002))))) (q (q (q (q (w 0xe943ca404f802e 0x153464c85a51bde 0x1ec0d1830d018a 0x40128195009e) (w 0x317406d404f802e 0x5c4df81650426 0x15418880a080b3 0x36a02ac0270002)) (q (w 0x19e10980658336 0x1454023817d02d5 0x58c0cc8b51044a 0x5c02a806700ea) (w 0x39403d816a808f 0x13c02c80470012 0xb8a004c0170002 0x2846ca8c9907be))) (q (q (w 0x654006807b004e 0x3d40818001004a 0xd400b813100a2 0x1d40be40478012) (w 0x11c6538067009f 0x6c00b80090416 0xc01480008013 0xe00b80090086)) (q (w 0x59406c80250099 0x5c657816701f2 0xe00180098002 0x8d435581810d95) (w 0x17400081d10b4a 0x7c402c808d0012 0xd44df8b5501b6 0xc0b281670032)))) (q (q (q (w 0x18c0294025802e 0x644df8b5501b6 0x10e00b816502ce 0x99c00681110061) (w 0x9c1c783df0e4a 0x64c03180250086 0x1c000805901b6 0xd44df8b550012)) (q (w 0xc0b281670032 0xe000800f002e 0x403d804f0329 0xc0b281670032) (w 0x2a1a001c01b002e 0x26047819f0336 0xd40008021071d 0x1e1a006c037004e))) (q (q (w 0x1b043ca8797151e 0x19a408c88728033 0xcc2a680188037 0x28c0008037001a) (w 0x400780170006 0x294047801a8007 0x3e0018464801b 0x7f200bc0030b5d)) (q (w 0xc20040198006 0x2c2c38b82b88037 0x6401d810f0043 0x1e22012c00f0002) (w 0xd1c3508787081a 0xc600180d6804f 0x1a5437380e70db5 0x6e40188c99004e))))))))) (q (q (q (q (q (q (q (w 0x43c01280190076 0xbe40dd40258002 0xc179861b03ae 0x8415382de804f) (w 0x9400c803b004e 0xc2d7800f0002 0x1a8416487408043 0x1a5416486da804b)) (q (w 0xc2328b0a8063 0xdec2f489e08067 0x1e24350879705de 0xd60008c99068e) (w 0xd436d83610dd5 0xf401840358002 0xec0dc8035004a 0x6c010810f0032))) (q (q (w 0x441d786bc804b 0x128c24580318eae 0xaba01ac00100d2 0xd43a08ca50916) (w 0x6c01280010042 0x464c80210502 0x353a010c0330036 0x6e40e88b0b06c2)) (q (w 0x1c179808d0c36 0x400d80250042 0x8600185af0006 0x960008d49077d) (w 0x92015c02b0851 0x16ac05040338042 0xde0dc803c806b 0x6e401b800b0e81)))) (q (q (q (w 0x2e000801b0032 0x6fc37a4037821e 0xac1f2403d8dda 0x2a3401e86ef00c2) (w 0x1a5436d80330372 0x846a4810f006e 0x5dc01a402b8002 0xbcc30d81d1004e)) (q (w 0x846a480030016 0x79a005c02b0002 0xec23286f30802 0x1b6c34a8003004a) (w 0x72005c0210016 0x2e010800b1ca6 0x76496872f0fe1 0x438b87510d5e))) (q (q (w 0x400d844d1272 0x6401d800f1616 0x2614281816e8043 0x77c2c3857f0366) (w 0xaba013c00b0006 0x9c1d388bb018e 0x6c01d8b0b0002 0x9e010800f0032)) (q (w 0xf044c2810d0e1d 0x14840ef83e30afe 0x1d543a280b30eae 0x2343a0869b0e8e) (w 0xec5858003004e 0x3c00c801b1932 0x326405080010042 0x3632010c0010036))))) (q (q (q (q (w 0x9e7078e0d00ae 0x352400184010142 0x1004009402b8002 0xec010802b15f2) (w 0x86001800f0032 0x7600087170039 0x400e87170d5d 0x237c1b48294803b)) (q (w 0x65c15380610096 0xae00180010a42 0x92c127872d1c2d 0xd9405080010f26) (w 0x6401d801d0056 0xc00084011932 0x760078b0b0042 0x60436582990d81))) (q (q (w 0x20fc35540338312 0x2a40af84190066 0x2c04f81ff06d2 0x6843dd40338002) (w 0x5d427685d30f0e 0x464c80a10312 0x2c2c010803306ca 0x2952019c0011932)) (q (w 0x2694392813100a2 0x5d470b85d307be 0x2c01080a10316 0xd9401980011932) (w 0x100464c80330056 0xc000801d000e 0x2005c00f0042 0x1d5434d808d1d82)))) (q (q (q (w 0x1c0c69683e2803b 0x1d44018852103be 0x2c0468755003a 0x84001800f1616) (w 0x764b883c28017 0x2be2010c00b0049 0x8401d80a1004e 0x1004000800b1a92)) (q (w 0xc2d7800f0006 0x1b6c1fb86f28017 0x9609f80a08043 0x2013c13f0501) (w 0x966218003004a 0x4e009834503b5 0x2015c26f0561 0xbc3354031856a))) (q (q (w 0xbe06880030002 0x2084002403391ba 0x34c4019400584a2 0x208400082510fc6) (w 0x6c11380190076 0xa42019c001001e 0xf3c1e6874308c6 0x6401d888b106a)) (q (w 0x1d143a6875509d6 0x400180330e8e 0x23442f1800f0036 0x20ca019c001001e) (w 0x1d443ef803b005e 0xbe00186ef03fa 0x20843f181dd0029 0x4113814f0002)))))) (q (q (q (q (q (w 0x3c00d802f0066 0xdbc024402f802e 0x1eec3ca80d1017a 0xec00087550fc6) (w 0xce00d800f0032 0xec69b84530071 0x1d343a3800f0032 0x1d0447280010e82)) (q (w 0x401983f70e8a 0x3c010802f0036 0x3440094021805e 0x60c3de40138076) (w 0x344165879d015e 0xbe47f81dd15de 0xec01780150395 0x3c010801b0032))) (q (q (w 0x5600b8021004a 0x14840cb821f11bd 0x2c1c480030002 0x1401840218036) (w 0x18401040058002 0x100400c803b000a 0x1600780150006 0x400280190025)) (q (w 0x8a002c0030802 0x143a2801118f6 0x24a002c0150002 0xe24338824f001e) (w 0x400280150016 0x4002813f0502 0x1600185af0006 0x46290802d0c01)))) (q (q (q (w 0x5fc165801b07ad 0x36ec0c4808d01a2 0x4e0008005001e 0x3194373899d0dd5) (w 0x36ec008884b0026 0xc17980d3001e 0x460028189011a 0x40088013004d)) (q (w 0x35546ac40118006 0x2e045c483c10452 0x400d81d105ea 0xbcc00b80110312) (w 0x282009c003000a 0x1004000831309da 0x44005836d020a 0x1400182f3002e))) (q (q (w 0x77403e8de6802b 0x8e0c4836f0142 0x5401181db0141 0x41400980010626) (w 0x234008800b06da 0x1400182f3002e 0x4657c80a0800b 0x383448f805f022d)) (q (w 0x140008d050142 0x3414008800f0036 0x4600d80050002 0x45c137801b1bb5) (w 0x1405086db0002 0x1bcc0018001027e 0x1600b800f0022 0x196a008c1050015))))) (q (q (q (q (w 0xce46428133137e 0x344df81428027 0xc0008c85001b 0x17472140158016) (w 0x26fc0b386570e02 0xec00580f9190a 0x2400bc9bf0e16 0x321407c80190026)) (q (w 0x8e00d80050016 0x1b4c3dd83d10d1d 0x6401d82dd036a 0x6c0118001001e) (w 0xeec00c803b0b32 0x7fc00d80010046 0x365c38b4023800a 0x9fc54a8af8804b))) (q (q (w 0x5e4013c1171c1a 0x6c000800f0046 0x4e009800a8047 0x7740a782cb0839) (w 0x14009817904a2 0x6c0118001044e 0x166c2048786805b 0x7c16e85990ba6)) (q (w 0xeec00c81790076 0xb44cb801b0046 0x5a011c001001e 0x4c05b800b190a) (w 0x3e4003801b190a 0x1e002800b0046 0xeec6aa80a303f1 0x1c1fe894510f2)))) (q (q (q (w 0x6c00280230312 0x26fc0428064800f 0x321400180138012 0x2d0a00bc00b01f2) (w 0x3fc33487011a42 0x7fc0208115011e 0x1400580f9190a 0x8c4b8800c8047)) (q (w 0x32140018001002e 0x189a006c0050016 0x15fc4b18ad11b5e 0x11940ff852103be) (w 0x282011c0050006 0x71401f402d9c2e 0x161c0b1402f9932 0xbc0518029144a))) (q (q (w 0x8c00c803b003e 0x1c002800308ca 0x9c00d8001001a 0x284000801b001e) (w 0x1e00d80011932 0x304022802b01b5 0x6f40b2802902ce 0xff44a2808d0146)) (q (w 0x400d800d000e 0x943454007800a 0x1fc409d8794801b 0x364004401f8fc6) (w 0x2c07c816902ce 0x4560801e8013 0x1d044c087508047 0x41c4800d0046))))))) (q (q (q (q (w 0xec0018401001e 0x2c00c800900ba 0x2f32006c005000e 0x203c010820f1406) (w 0x3c0018401001a 0x9b2006c0070016 0x203c16f820f0876 0x6c01381790033)) (q (w 0x1c000800f001a 0x8cc3f1400d8016 0xb41278073169e 0x3c00b800900ba) (w 0x1c000801b1932 0x400e800d000a 0xc341a6400d801a 0x5e000807b0332))) (q (q (w 0x17ac33e86230d0d 0x4ec360401d8d16 0x6240c286cf0d96 0xe240c4801d803a) (w 0x57c000801b0016 0x34003800f0022 0x4600580070032 0x321400989710029)) (q (w 0x4e00580f90006 0x560c4801d00b5 0x5c6cb82cb003d 0x3c00a820b01b2) (w 0x2c04681890012 0x4400989970036 0x6dc0008005001a 0x2600880011b2a)))) (q (w 0x4c07d81c50201 0x2c1b6800d0022 0x140038009048e 0xc2d780030002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h80 h95 h96 h97 h103 h109 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1058,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z352 u103 103),Z1280,Z2375,(R Z3908 u109 109)⟩,⟨Z599,Z1490,Z2701,(R Z3994 u103 103)⟩,⟨(R u32 Z789 32),(R u98 Z1826 98),(R u123 Z2941 123),Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2235,(R u63 Z3267 63)⟩,⟨(R u65 Z434 65),(R u82 Z1331 82),(R Z2459 u176 176),(R Z3928 u103 103)⟩,⟨Z632,(R u32 Z1516 32),Z2781,Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3017,Z4118⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),Z2267,Z3493⟩,⟨Z512,(R u123 Z1383 123),(R Z2539 u97 97),(R Z3949 u103 103)⟩,⟨Z703,(R u63 Z1569 63),(R u63 Z2815 63),(R Z4038 u103 103)⟩,⟨Z948,Z2011,(R (R Z3096 u59 59) u188 188),Z4135⟩⟩,⟨⟨Z309,Z1215,Z2329,Z3813⟩,⟨Z547,Z1436,Z2624,(R Z3969 u103 103)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1735 98),Z2898,Z4056⟩,⟨(R u82 Z1000 82),(R Z2059 u103 103),(R u63 Z3140 63),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,Z2166,(R u63 Z3234 63)⟩,⟨Z389,Z1287,(R u63 Z2388 63),Z3913⟩,⟨(R Z612 u80 80),(R (R Z1497 u95 95) u125 125),(R Z2726 u181 181),(R Z3998 u109 109)⟩,⟨(R u32 Z793 32),(R u98 Z1837 98),(R Z2963 u125 125),(R Z4105 u103 103)⟩⟩,⟨⟨Z176,Z1126,Z2252,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u65 Z446 65),Z1341,(R (R Z2482 u111 111) u128 128),Z3933⟩,⟨Z646,Z1535,Z2788,(R Z4024 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R u127 (R u123 Z3051 123) 127),Z4122⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2273,Z3613⟩,⟨Z524,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3954⟩,⟨(R Z718 u80 80),(R u32 Z1607 32),(R u63 Z2823 63),Z4042⟩,⟨Z960,Z2020,Z3111,Z4139⟩⟩,⟨⟨Z320,(R Z1229 u96 96),Z2333,Z3866⟩,⟨Z555,(R Z1445 u96 96),Z2647,Z3974⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),Z4060⟩,⟨(R u82 Z1010 82),Z2076,Z3187,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),(R (R Z2195 u59 59) u171 171),(R u63 Z3239 63)⟩,⟨(R Z400 u80 80),(R u18 Z1303 18),(R u63 Z2396 63),Z3917⟩,⟨(R Z616 u80 80),(R u32 Z1502 32),(R (R Z2748 u119 119) u125 125),Z4007⟩,⟨(R u32 Z797 32),(R u98 Z1841 98),Z2992,(R Z4110 u103 103)⟩⟩,⟨⟨Z187,(R Z1153 u151 151),Z2256,Z3317⟩,⟨Z455,(R (R Z1367 u59 59) u155 155),(R (R Z2487 u80 80) u128 128),Z3937⟩,⟨Z656,(R Z1547 u96 96),Z2800,Z4028⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R u127 (R u123 Z3061 123) 127),(R Z4126 u109 109)⟩⟩,⟨⟨Z277,(R u32 Z1191 32),Z2286,Z3639⟩,⟨Z531,(R u32 Z1407 32),(R u98 (R u82 Z2587 82) 98),Z3958⟩,⟨Z722,(R (R u32 Z1630 32) u160 160),Z2862,Z4046⟩,⟨Z965,Z2031,(R u63 Z3126 63),Z4144⟩⟩,⟨⟨Z332,Z1248,Z2343,Z3897⟩,⟨Z562,Z1457,Z2679,Z3978⟩,⟨(R u32 Z780 32),Z1765,Z2919,Z4064⟩,⟨Z1023,(R (R Z2112 u97 97) u109 109),(R Z3201 u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2223,(R u63 Z3246 63)⟩,⟨(R Z405 u80 80),(R u82 Z1323 82),(R u63 Z2402 63),Z3922⟩,⟨Z621,(R u32 Z1512 32),Z2753,Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z3004,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1158,Z2261,Z3327⟩,⟨Z498,Z1375,Z2513,Z3942⟩,⟨(R Z670 u109 109),(R u63 (R u32 Z1560 32) 63),Z2805,Z4032⟩,⟨Z922,(R Z1979 u167 167),Z3071,(R Z4130 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1202 32),(R Z2297 u173 173),Z3765⟩,⟨Z543,Z1424,(R (R Z2616 u59 59) u179 179),Z3963⟩,⟨(R Z748 u143 143),(R u34 (R u1 Z1666 1) 34),(R Z2881 u184 184),Z4051⟩,⟨(R u18 Z983 18),Z2054,(R u63 Z3136 63),Z4151⟩⟩,⟨⟨(R Z348 u103 103),Z1267,Z2369,Z3902⟩,⟨Z584,(R Z1473 u157 157),Z2692,Z3984⟩,⟨Z784,(R (R Z1793 u97 97) u103 103),(R (R Z2934 u59 59) u185 185),Z4085⟩,⟨Z1051,(R u98 Z2151 98),Z3223,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨Z353,Z1282,(R Z2377 u109 109),Z3909⟩,⟨Z601,(R Z1494 u95 95),Z2713,Z3995⟩,⟨Z790,(R u98 Z1827 98),(R u123 Z2942 123),Z4101⟩⟩,⟨⟨Z139,(R u82 Z1119 82),Z2240,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R Z2460 u176 176),Z3929⟩,⟨Z633,Z1532,Z2782,Z4020⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u127 (R u123 Z3045 123) 127),Z4119⟩⟩,⟨⟨(R u65 Z231 65),(R Z1178 u119 119),Z2268,Z3498⟩,⟨Z518,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3950⟩,⟨Z704,(R u63 Z1571 63),(R u63 Z2817 63),Z4039⟩,⟨Z949,Z2013,(R u123 Z3099 123),Z4136⟩⟩,⟨⟨Z310,Z1218,Z2330,Z3823⟩,⟨Z548,Z1440,(R u123 Z2629 123),Z3970⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1736 98),Z2901,Z4057⟩,⟨(R u82 Z1007 82),(R Z2060 u103 103),Z3177,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1070,Z2170,(R u63 Z3235 63)⟩,⟨Z391,(R u18 Z1290 18),(R u63 Z2390 63),Z3914⟩,⟨(R Z613 u80 80),(R (R Z1499 u95 95) u125 125),Z2732,Z4000⟩,⟨(R u32 Z794 32),(R u98 Z1838 98),Z2965,(R Z4107 u103 103)⟩⟩,⟨⟨Z184,Z1129,Z2253,(R u63 Z3272 63)⟩,⟨(R u65 Z447 65),(R (R Z1363 u59 59) u155 155),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3934⟩,⟨Z647,Z1536,Z2793,Z4025⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R u127 (R u123 Z3055 123) 127),Z4123⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2282,Z3632⟩,⟨Z525,(R u32 Z1401 32),(R u98 (R u82 Z2577 82) 98),Z3955⟩,⟨(R Z719 u80 80),(R (R u32 Z1627 32) u160 160),(R u63 Z2824 63),Z4043⟩,⟨Z961,Z2021,Z3113,Z4140⟩⟩,⟨⟨Z328,(R Z1230 u96 96),Z2339,Z3868⟩,⟨Z556,(R Z1446 u96 96),Z2652,Z3975⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),Z4061⟩,⟨(R u82 Z1011 82),Z2083,(R Z3198 u190 190),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1094 18),(R (R Z2196 u59 59) u171 171),(R u63 Z3240 63)⟩,⟨(R Z401 u80 80),(R u82 Z1316 82),(R u63 Z2398 63),Z3918⟩,⟨(R Z617 u80 80),(R u32 Z1503 32),(R Z2749 u119 119),Z4008⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2997,(R Z4111 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1154 u151 151),Z2257,Z3318⟩,⟨Z486,Z1369,Z2488,Z3938⟩,⟨Z658,(R Z1548 u96 96),Z2801,Z4029⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R u127 (R u123 Z3062 123) 127),(R Z4127 u109 109)⟩⟩,⟨⟨Z282,(R u32 Z1197 32),Z2293,Z3670⟩,⟨Z539,(R u32 Z1412 32),Z2594,Z3959⟩,⟨(R Z723 u80 80),(R (R u32 Z1631 32) u160 160),Z2866,Z4047⟩,⟨Z967,Z2051,(R u63 Z3127 63),Z4146⟩⟩,⟨⟨Z334,Z1254,Z2345,Z3899⟩,⟨Z564,(R Z1469 u157 157),Z2680,Z3979⟩,⟨Z781,Z1780,Z2920,(R Z4079 u103 103)⟩,⟨Z1032,(R (R Z2115 u97 97) u109 109),Z3220,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1109 82),Z2229,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),Z2435,Z3923⟩,⟨Z622,(R u32 Z1513 32),Z2755,Z4015⟩,⟨(R u82 (R u65 Z862 65) 82),Z1888,Z3010,Z4115⟩⟩,⟨⟨(R u1 Z206 1),Z1161,Z2262,Z3488⟩,⟨Z504,(R u123 Z1376 123),Z2525,Z3943⟩,⟨Z671,(R u63 (R u32 Z1562 32) 63),(R u63 Z2808 63),Z4033⟩,⟨Z926,(R Z1982 u167 167),(R (R Z3092 u59 59) u188 188),(R Z4131 u109 109)⟩⟩,⟨⟨(R Z298 u66 66),Z1211,(R Z2299 u173 173),Z3771⟩,⟨Z544,Z1428,(R (R Z2619 u59 59) u179 179),Z3964⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1668 1) 34),(R Z2883 u184 184),(R Z4053 u103 103)⟩,⟨(R u18 Z985 18),Z2055,(R u63 Z3137 63),Z4152⟩⟩,⟨⟨(R Z349 u103 103),Z1268,Z2370,Z3904⟩,⟨Z593,Z1478,Z2697,Z3985⟩,⟨(R u32 Z785 32),(R (R Z1794 u97 97) u103 103),(R (R Z2935 u59 59) u185 185),Z4091⟩,⟨Z1052,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128),Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1064,(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨Z383,Z1285,(R Z2380 u109 109),Z3911⟩,⟨Z607,(R (R Z1495 u95 95) u125 125),(R Z2721 u181 181),Z3996⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),Z2947,(R Z4103 u103 103)⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2242,(R u63 Z3269 63)⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R Z2461 u176 176),(R Z3930 u109 109)⟩,⟨Z634,Z1533,Z2783,(R Z4022 u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u127 (R u123 Z3049 123) 127),Z4120⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2269,Z3559⟩,⟨Z519,Z1394,(R u34 (R u18 Z2557 18) 34),(R Z3951 u109 109)⟩,⟨Z705,(R u63 Z1572 63),(R u63 Z2820 63),(R Z4040 u109 109)⟩,⟨Z950,Z2016,(R u123 Z3100 123),Z4137⟩⟩,⟨⟨Z315,Z1224,Z2331,Z3848⟩,⟨Z550,(R Z1442 u96 96),(R u123 Z2635 123),(R Z3971 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1737 98),(R (R Z2906 u119 119) u128 128),Z4058⟩,⟨(R u82 Z1008 82),Z2064,Z3184,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1072,(R (R Z2191 u59 59) u171 171),(R u63 Z3236 63)⟩,⟨Z395,(R u18 Z1293 18),(R u63 Z2392 63),Z3915⟩,⟨(R Z614 u80 80),Z1500,Z2733,Z4004⟩,⟨Z795,(R u98 Z1839 98),Z2966,(R Z4108 u103 103)⟩⟩,⟨⟨Z185,Z1139,Z2254,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z449 65),(R (R Z1364 u59 59) u155 155),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3935⟩,⟨Z650,Z1545,Z2794,Z4026⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),(R u127 (R u123 Z3056 123) 127),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1187 32),Z2283,Z3633⟩,⟨Z529,Z1403,(R u98 (R u82 Z2583 82) 98),Z3956⟩,⟨(R Z720 u80 80),(R (R u32 Z1628 32) u160 160),(R u63 Z2826 63),Z4044⟩,⟨Z962,Z2025,(R Z3123 u128 128),Z4142⟩⟩,⟨⟨Z329,(R Z1234 u96 96),Z2341,Z3895⟩,⟨Z557,Z1447,Z2670,Z3976⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2911 u128 128),Z4062⟩,⟨(R u82 Z1012 82),Z2089,(R Z3199 u190 190),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1103 82),(R u123 Z2206 123),(R u63 Z3244 63)⟩,⟨(R Z403 u80 80),(R u82 Z1319 82),(R u63 Z2399 63),Z3919⟩,⟨Z618,(R u32 Z1504 32),(R (R Z2750 u119 119) u125 125),Z4010⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2998,(R Z4112 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1155 u151 151),Z2258,Z3324⟩,⟨Z489,Z1370,Z2499,Z3939⟩,⟨(R Z666 u109 109),(R Z1552 u96 96),Z2802,Z4030⟩,⟨(R u82 (R Z916 u66 66) 82),Z1961,(R u127 (R u123 Z3063 123) 127),(R Z4128 u109 109)⟩⟩,⟨⟨Z287,(R u32 Z1199 32),Z2295,Z3706⟩,⟨Z541,(R u32 Z1413 32),Z2607,Z3960⟩,⟨Z724,(R (R u32 Z1632 32) u160 160),Z2869,Z4048⟩,⟨Z970,Z2052,(R u63 Z3128 63),Z4148⟩⟩,⟨⟨Z340,Z1260,Z2367,Z3900⟩,⟨Z565,(R Z1470 u157 157),Z2690,Z3980⟩,⟨Z782,Z1781,Z2930,Z4081⟩,⟨Z1038,(R u98 Z2145 98),Z3221,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1113 82),Z2230,(R u63 Z3265 63)⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),(R Z2456 u176 176),Z3924⟩,⟨Z628,(R u32 Z1514 32),Z2776,Z4016⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3013,Z4116⟩⟩,⟨⟨(R u1 Z207 1),Z1167,Z2265,Z3489⟩,⟨(R Z509 u66 66),Z1381,(R Z2537 u97 97),Z3944⟩,⟨Z674,(R u63 (R u32 Z1563 32) 63),(R u63 Z2811 63),Z4034⟩,⟨Z935,(R Z1983 u167 167),(R (R Z3093 u59 59) u188 188),(R Z4132 u109 109)⟩⟩,⟨⟨Z300,Z1212,(R Z2300 u173 173),Z3794⟩,⟨Z545,Z1429,(R (R Z2620 u59 59) u179 179),Z3965⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1669 1) 34),(R Z2884 u184 184),Z4054⟩,⟨(R u82 Z997 82),Z2056,(R u63 Z3138 63),Z4153⟩⟩,⟨⟨(R Z350 u103 103),Z1273,Z2371,(R Z3906 u103 103)⟩,⟨Z594,Z1479,Z2699,Z3986⟩,⟨Z786,(R (R Z1795 u97 97) u103 103),(R (R Z2938 u59 59) u185 185),Z4093⟩,⟨Z1053,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128),Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1065,(R u98 Z2163 98),(R u63 Z3232 63)⟩,⟨Z386,Z1286,(R u63 Z2385 63),Z3912⟩,⟨Z611,(R (R Z1496 u95 95) u125 125),(R Z2722 u181 181),(R Z3997 u109 109)⟩,⟨Z792,(R u98 Z1836 98),(R u123 Z2953 123),(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z175,(R u82 Z1121 82),Z2250,(R u63 Z3270 63)⟩,⟨(R u65 Z443 65),Z1337,Z2472,Z3931⟩,⟨Z645,Z1534,Z2787,Z4023⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u127 (R u123 Z3050 123) 127),Z4121⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),Z2270,Z3560⟩,⟨Z522,(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z3952⟩,⟨Z715,(R u63 Z1573 63),(R u63 Z2821 63),Z4041⟩,⟨Z951,Z2019,(R u123 Z3105 123),Z4138⟩⟩,⟨⟨Z317,Z1227,Z2332,Z3854⟩,⟨Z551,(R Z1443 u96 96),(R Z2643 u119 119),Z3972⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨(R u82 Z1009 82),Z2070,Z3185,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1074,(R (R Z2193 u59 59) u171 171),(R u63 Z3238 63)⟩,⟨Z398,(R u18 Z1297 18),(R u63 Z2394 63),Z3916⟩,⟨Z615,(R u32 Z1501 32),(R (R Z2747 u119 119) u125 125),Z4006⟩,⟨(R u32 Z796 32),(R u98 Z1840 98),Z2990,(R Z4109 u103 103)⟩⟩,⟨⟨Z186,(R Z1151 u151 151),Z2255,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z450 65),(R (R Z1366 u59 59) u155 155),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3936⟩,⟨Z652,Z1546,Z2799,Z4027⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u127 (R u123 Z3057 123) 127),(R Z4125 u109 109)⟩⟩,⟨⟨Z275,(R u32 Z1190 32),Z2284,Z3635⟩,⟨Z530,Z1404,(R u98 (R u82 Z2586 82) 98),Z3957⟩,⟨(R Z721 u80 80),(R (R u32 Z1629 32) u160 160),Z2859,Z4045⟩,⟨Z964,Z2028,(R u63 Z3125 63),Z4143⟩⟩,⟨⟨Z331,Z1235,Z2342,Z3896⟩,⟨Z558,Z1452,Z2678,Z3977⟩,⟨Z779,Z1763,Z2912,Z4063⟩,⟨Z1021,Z2094,(R Z3200 u190 190),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1107 82),(R Z2218 u111 111),(R u63 Z3245 63)⟩,⟨(R Z404 u80 80),(R u82 Z1322 82),(R u63 Z2401 63),Z3921⟩,⟨Z619,Z1510,(R (R Z2752 u119 119) u125 125),Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z3003,(R Z4113 u103 103)⟩⟩,⟨⟨Z194,Z1156,Z2259,Z3325⟩,⟨Z497,(R u123 Z1371 123),Z2511,Z3940⟩,⟨(R Z669 u109 109),(R u63 (R u32 Z1557 32) 63),Z2804,Z4031⟩,⟨Z917,Z1974,(R u123 Z3068 123),(R Z4129 u109 109)⟩⟩,⟨⟨Z288,(R u32 Z1200 32),Z2296,Z3756⟩,⟨Z542,Z1423,(R (R Z2615 u59 59) u179 179),Z3962⟩,⟨(R Z747 u143 143),(R u34 (R u1 Z1663 1) 34),(R Z2880 u184 184),Z4049⟩,⟨(R u18 Z971 18),Z2053,(R u63 Z3135 63),Z4150⟩⟩,⟨⟨Z343,Z1262,Z2368,Z3901⟩,⟨Z572,(R Z1471 u157 157),Z2691,Z3982⟩,⟨(R u32 Z783 32),Z1782,(R (R Z2933 u59 59) u185 185),(R Z4083 u109 109)⟩,⟨Z1043,(R u98 Z2148 98),Z3222,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1114 82),Z2233,(R u63 Z3266 63)⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R Z2458 u176 176),Z3926⟩,⟨Z631,(R u32 Z1515 32),Z2779,Z4017⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z3015,Z4117⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),Z2266,Z3491⟩,⟨(R Z510 u66 66),(R u123 Z1382 123),(R Z2538 u97 97),Z3945⟩,⟨Z702,(R u63 Z1566 63),(R u63 Z2814 63),Z4036⟩,⟨Z940,(R Z1984 u167 167),(R (R Z3094 u59 59) u188 188),Z4134⟩⟩,⟨⟨Z308,Z1214,(R Z2302 u173 173),Z3810⟩,⟨Z546,Z1430,(R u123 Z2622 123),Z3967⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2897,(R Z4055 u109 109)⟩,⟨(R u82 Z998 82),Z2057,(R u63 Z3139 63),Z4154⟩⟩,⟨⟨(R Z351 u103 103),Z1274,Z2374,Z3907⟩,⟨Z595,Z1481,Z2700,Z3991⟩,⟨(R u32 Z787 32),Z1799,(R u123 Z2940 123),Z4095⟩,⟨Z1057,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128),Z1057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
