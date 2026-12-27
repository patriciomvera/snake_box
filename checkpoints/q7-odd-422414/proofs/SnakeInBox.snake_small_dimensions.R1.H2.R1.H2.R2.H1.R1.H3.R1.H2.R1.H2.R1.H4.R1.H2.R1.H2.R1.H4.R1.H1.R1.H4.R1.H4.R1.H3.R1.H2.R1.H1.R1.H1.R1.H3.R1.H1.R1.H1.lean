import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 155659) (lf 103916399583387) (lf 2039991) (lf 155659)) (node (lf 99516339658901) (lf 495447641426575430) (lf 95667712540696) (lf 99516339658901)) (node (lf 34636696870935) (lf 136903761928345) (lf 136354877866086) (lf 34636696870935)) (node (lf 4058562945234340462606) (lf 66528037642343) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 92919001391241) (lf 4228309039) (lf 1007707) (lf 92919001391241)) (node (lf 118207768879239) (lf 132506252353681) (lf 117658348077086) (lf 118207768879239)) (node (lf 1417385) (lf 53332555816989) (lf 1417385) (lf 1417385)) (node (lf 132503030849681) (lf 1062978719843958954) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1171471) (lf 14027399367) (lf 778303) (lf 1171471)) (node (lf 32437673631771) (lf 14832836821) (lf 126456051843126) (lf 32437673631771)) (node (lf 3825606697) (lf 778331) (lf 3825606697) (lf 3825606697)) (node (lf 3825639475) (lf 7449960495) (lf 3825639475) (lf 3825639475))) (node (node (lf 936845489248239752) (lf 128656552321162) (lf 3162411) (lf 936845489248239752)) (node (lf 102815008776331) (lf 66526426882121) (lf 123159664394326) (lf 102815008776331)) (node (lf 129205167038635) (lf 63229100089443) (lf 129205167038635) (lf 129205167038635)) (node (lf 12282388631) (lf 64329148424243) (lf 12282388631) (lf 12282388631)))) (node (node (node (lf 1204363) (lf 103366643826842) (lf 1892567) (lf 1204363)) (node (lf 30238650343447) (lf 1712209) (lf 119856968712216) (lf 30238650343447)) (node (lf 87421510402190) (lf 4501428942933745811482) (lf 133057014022256) (lf 87421510402190)) (node (lf 96218744414351) (lf 132506789404873) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 1138699) (lf 1679561) (lf 8255266907) (lf 1138699)) (node (lf 100615985488007) (lf 50033618214931) (lf 131951999451166) (lf 100615985488007)) (node (lf 1368103) (lf 6241820701) (lf 1368103) (lf 1368103)) (node (lf 63225878454323) (lf 7584194637) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 3154370575) (lf 15638143177) (lf 1056865) (lf 3154370575)) (node (lf 50031738740763) (lf 423386749323591750) (lf 128655343566906) (lf 50031738740763)) (node (lf 15637749927) (lf 778271) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 1974385) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403094675) (lf 6241787981) (lf 3342661) (lf 10403094675)) (node (lf 120409073868939) (lf 119311441764505) (lf 136353804124246) (lf 120409073868939)) (node (lf 129205167022219) (lf 16242229475) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524279136309) (lf 549502383035138098) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 9597689991) (lf 4094124061) (lf 66528306077785) (lf 9597689991)) (node (lf 47830836371463) (lf 6510223377) (lf 136349643374616) (lf 47830836371463)) (node (lf 18144022437905) (lf 121510733373595) (lf 18144022437905) (lf 18144022437905)) (node (lf 96218677297294) (lf 1925227) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624270987) (lf 5839069255) (lf 576527830298099772) (lf 13624270987)) (node (lf 84122774184073) (lf 120410953375891) (lf 1425454) (lf 84122774184073)) (node (lf 96218610196615) (lf 121510733455517) (lf 96218610196615) (lf 96218610196615)) (node (lf 100617462112403) (lf 130307833036972) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 96216999387271) (lf 6107537483) (lf 3162371) (lf 96216999387271)) (node (lf 120407194837147) (lf 14564384979) (lf 1753174) (lf 120407194837147)) (node (lf 15637881001) (lf 4722803383716452892704) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 132507057660081) (lf 1499191) (lf 1499191))) (node (node (lf 12013756563) (lf 14832771277) (lf 3187075) (lf 12013756563)) (node (lf 121508719730837) (lf 119311441666201) (lf 133055537627226) (lf 121508719730837)) (node (lf 12684992683) (lf 495453140528414758) (lf 12684992683) (lf 12684992683)) (node (lf 136901614297241) (lf 16309313715) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355835527) (lf 103915929829532) (lf 576527280542253112) (lf 13355835527)) (node (lf 118207768879251) (lf 132505178579089) (lf 128653330300956) (lf 118207768879251)) (node (lf 53328528777233) (lf 120960977551514) (lf 53328528777233) (lf 53328528777233)) (node (lf 97318524526737) (lf 129207851638955) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 86321394720907) (lf 118210990497927) (lf 1007727) (lf 86321394720907)) (node (lf 7969822186296669536392) (lf 1089990970819895442) (lf 136351119769646) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 6510338139) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213631667) (lf 925807) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 711647915559436422) (lf 129207314784459) (lf 3178785) (lf 711647915559436422)) (node (lf 120407060603019) (lf 972895731106496662) (lf 1917034) (lf 120407060603019)) (node (lf 102816082665643) (lf 15101296848) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107957927) (lf 132506990543024) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 86321931657363) (lf 5436432455) (lf 1179664) (lf 86321931657363)) (node (lf 990895282651873428) (lf 136903762026649) (lf 136354475212896) (lf 990895282651873428)) (node (lf 15906349229) (lf 15638257831) (lf 15906349229) (lf 15906349229)) (node (lf 1116994424628740248) (lf 136355885252788) (lf 1116994424628740248) (lf 1116994424628740248))))) (node (node (node (node (lf 141838208024582) (lf 102816351084699) (lf 1990887) (lf 141838208024582)) (node (lf 117108525703317) (lf 495447641426575374) (lf 100065759117336) (lf 117108525703317)) (node (lf 10671571094) (lf 1794139) (lf 131957099724906) (lf 10671571094)) (node (lf 97318524510375) (lf 66528037642313) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 4228309023) (lf 1007675) (lf 110511187435657)) (node (lf 118209782161559) (lf 1728595) (lf 123155906297886) (lf 118209782161559)) (node (lf 1482921) (lf 6241869853) (lf 1482921) (lf 1482921)) (node (lf 132503030800529) (lf 129207784521898) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 25840603766799) (lf 14564335817) (lf 576527829895462974) (lf 25840603766799)) (node (lf 50029859676187) (lf 16443482325) (lf 128655075131446) (lf 50029859676187)) (node (lf 11879653543) (lf 6376087583) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 909415) (lf 12416622771) (lf 12416622771))) (node (node (lf 5570224147) (lf 1679437) (lf 3277107) (lf 5570224147)) (node (lf 120407194820747) (lf 66526426882073) (lf 126458199326806) (lf 120407194820747)) (node (lf 102816082649227) (lf 194621209395299) (lf 102816082649227) (lf 102816082649227)) (node (lf 12282290327) (lf 549502933931933778) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 9799024774) (lf 103366643761306) (lf 1892535) (lf 9799024774)) (node (lf 47830836387863) (lf 6510223433) (lf 123155503644696) (lf 47830836387863)) (node (lf 18144022470681) (lf 4501428942383386017818) (lf 136355548954736) (lf 18144022470681)) (node (lf 96768768688294) (lf 132506789404841) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476770955) (lf 1745097) (lf 8255135803) (lf 11476770955)) (node (lf 118208171532423) (lf 12470512453668838203410) (lf 133051511095326) (lf 118208171532423)) (node (lf 30239724216359) (lf 123709890978005) (lf 30239724216359) (lf 30239724216359)) (node (lf 63225878470707) (lf 7584194605) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 87420906365067) (lf 14564270217) (lf 8658034801) (lf 87420906365067)) (node (lf 87421711769747) (lf 423386749323591702) (lf 131953878499386) (lf 87421711769747)) (node (lf 12416589993) (lf 1843297) (lf 12416589993) (lf 12416589993)) (node (lf 12416622741) (lf 4722875450107926020144) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403111059) (lf 14027432139) (lf 3342667) (lf 10403111059)) (node (lf 8043492070650799079562) (lf 123709622509769) (lf 123159932829786) (lf 8043492070650799079562)) (node (lf 1053944578930204810) (lf 16242262243) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 66524279136281) (lf 16443662547) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208302727) (lf 103916399665309) (lf 66528305946681) (lf 11208302727)) (node (lf 47832447049751) (lf 7583965201) (lf 1277980) (lf 47832447049751)) (node (lf 53328528793625) (lf 120960977617098) (lf 53328528793625) (lf 53328528793625)) (node (lf 1450033) (lf 67627280850987) (lf 1450033) (lf 1450033))) (node (node (lf 11476885643) (lf 6912925767) (lf 1056879) (lf 11476885643)) (node (lf 828746454143238280) (lf 133605361344659) (lf 117659421818926) (lf 828746454143238280)) (node (lf 127005338443943) (lf 121510733389981) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816485367955) (lf 131957301805228) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 96217938927759) (lf 7181393995) (lf 3285391) (lf 96217938927759)) (node (lf 102814874558611) (lf 14564384967) (lf 1785946) (lf 102814874558611)) (node (lf 8560118009301034123400) (lf 123709823844560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 279253966913945622) (lf 132506990739664) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 14161240211) (lf 15906513101) (lf 83572547584016) (lf 14161240211)) (node (lf 121508719730829) (lf 136903762043033) (lf 136354072559706) (lf 121508719730829)) (node (lf 12685025453) (lf 495453140528185382) (lf 12685025453) (lf 12685025453)) (node (lf 136901614280857) (lf 133605898215603) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 11208417415) (lf 4228341815) (lf 576527279736946744) (lf 11208417415)) (node (lf 87421443301511) (lf 132506252353737) (lf 136349911810076) (lf 87421443301511)) (node (lf 53328528744465) (lf 120410617757850) (lf 53328528744465) (lf 53328528744465)) (node (lf 132503030849709) (lf 129758144512202) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 95118293082253) (lf 117661167575174) (lf 1007711) (lf 95118293082253)) (node (lf 972878684850667656) (lf 5973385299) (lf 1490998) (lf 972878684850667656)) (node (lf 127005875298439) (lf 6510338135) (lf 127005875298439) (lf 127005875298439)) (node (lf 133602945163411) (lf 7584210991) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 792713258540826760) (lf 129206375243915) (lf 3178789) (lf 792713258540826760)) (node (lf 120409073885339) (lf 1777753) (lf 1966192) (lf 120409073885339)) (node (lf 96218878664843) (lf 15101264080) (lf 96218878664843) (lf 96218878664843)) (node (lf 12416639155) (lf 132506722107568) (lf 12416639155) (lf 12416639155))) (node (node (lf 99516071190675) (lf 7449747531) (lf 136349106503696) (lf 99516071190675)) (node (lf 990895282651873420) (lf 136904298930377) (lf 128658296356966) (lf 990895282651873420)) (node (lf 1433647) (lf 15504007335) (lf 1433647) (lf 1433647)) (node (lf 1116994424628641944) (lf 2040051) (lf 1116994424628641944) (lf 1116994424628641944))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 1990871) (lf 1138823)) (node (lf 954862087519248530) (lf 495447641426542606) (lf 1245208) (lf 954862087519248530)) (node (lf 10671571086) (lf 4501428942933745877066) (lf 133056611369066) (lf 10671571086)) (node (lf 97318524510351) (lf 66528037642281) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 110512261177481) (lf 4228243487) (lf 8255332443) (lf 110512261177481)) (node (lf 100615985488019) (lf 50033618231379) (lf 126454441230366) (lf 100615985488019)) (node (lf 1482925) (lf 6510321749) (lf 1482925) (lf 1482925)) (node (lf 1080961228892078224) (lf 1941613) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 2080514063) (lf 15638077641) (lf 1056889) (lf 2080514063)) (node (lf 50031738724379) (lf 14832803989) (lf 136351656640566) (lf 50031738724379)) (node (lf 12416524455) (lf 778327) (lf 12416524455) (lf 12416524455)) (node (lf 12685058227) (lf 7449927727) (lf 12685058227) (lf 12685058227))) (node (node (lf 5570453523) (lf 5436448843) (lf 3350935) (lf 5570453523)) (node (lf 120409073901723) (lf 66526963769369) (lf 128657222615126) (lf 120409073901723)) (node (lf 129205167055019) (lf 133606435250403) (lf 129205167055019) (lf 129205167055019)) (node (lf 828762948696850582) (lf 549502933931933746) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1105927) (lf 102816283967642) (lf 1761463) (lf 1105927)) (node (lf 47832447000599) (lf 5436416017) (lf 126454038577176) (lf 47832447000599)) (node (lf 18144022470673) (lf 121510733439179) (lf 18144022470673) (lf 18144022470673)) (node (lf 96768768688270) (lf 132506789159081) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10403045515) (lf 1745101) (lf 576527830298230876) (lf 10403045515)) (node (lf 118209782210711) (lf 118211795902611) (lf 136350046027806) (lf 118209782210711)) (node (lf 56628540203047) (lf 123709890977997) (lf 56628540203047) (lf 56628540203047)) (node (lf 11289920815357093109778) (lf 132507057873101) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 96216999387275) (lf 8560262142083443769480) (lf 8658034785) (lf 96216999387275)) (node (lf 87421711769739) (lf 423386749323493398) (lf 133053390143546) (lf 87421711769739)) (node (lf 15637815465) (lf 4722803383716721393696) (lf 15637815465) (lf 15637815465)) (node (lf 12685058197) (lf 4722875450107657584688) (lf 12685058197) (lf 12685058197))) (node (node (lf 12013723795) (lf 14832738507) (lf 3162451) (lf 12013723795)) (node (lf 1286173) (lf 136904298930391) (lf 126458467762266) (lf 1286173)) (node (lf 3288703019) (lf 1892455) (lf 3288703019) (lf 3288703019)) (node (lf 101717107974297) (lf 16443662515) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 10134610055) (lf 103916399599773) (lf 576527280542384216) (lf 10134610055)) (node (lf 87421443301523) (lf 132506252353741) (lf 119857237147676) (lf 87421443301523)) (node (lf 53328528793617) (lf 990912328639266970) (lf 53328528793617) (lf 53328528793617)) (node (lf 26941189365777) (lf 4501501008774590709802) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 13624369291) (lf 5839052807) (lf 1056863) (lf 13624369291)) (node (lf 972861642219094152) (lf 981902380739747986) (lf 126455514972206) (lf 972861642219094152)) (node (lf 100617059360903) (lf 123709890928797) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213615283) (lf 7584211051) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 96217938911371) (lf 6107521035) (lf 3326211) (lf 96217938911371)) (node (lf 120407060603027) (lf 14430134471) (lf 1835104) (lf 120407060603027)) (node (lf 1400875) (lf 123709823844560) (lf 1400875) (lf 1400875)) (node (lf 279253966913847318) (lf 132506990739632) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 14161436819) (lf 14027432077) (lf 85771570872336) (lf 14161436819)) (node (lf 846763051944411276) (lf 136904298930389) (lf 126458870415456) (lf 846763051944411276)) (node (lf 15906250925) (lf 495452590436827174) (lf 15906250925) (lf 15906250925)) (node (lf 136901614182553) (lf 1099011914909499570) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 84122371432583) (lf 4228341807) (lf 1007731) (lf 84122371432583)) (node (lf 100615985504407) (lf 123709085524113) (lf 100066161770526) (lf 100615985504407)) (node (lf 10625756950164750401552) (lf 1810525) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97318524493969) (lf 129758144512170) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 112710479126669) (lf 126457260597382) (lf 1007679) (lf 112710479126669)) (node (lf 972878684850651272) (lf 14564368595) (lf 117659958689846) (lf 972878684850651272)) (node (lf 1035923583082487942) (lf 794719) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133603213598867) (lf 7449960551) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936828446616682632) (lf 129207314768011) (lf 3260709) (lf 936828446616682632)) (node (lf 102815008776339) (lf 66526963769431) (lf 1982578) (lf 102815008776339)) (node (lf 129204361732267) (lf 123709823844560) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416639143) (lf 1990771) (lf 12416639143) (lf 12416639143))) (node (node (lf 117108257235091) (lf 7449747527) (lf 85772107743256) (lf 117108257235091)) (node (lf 1302559) (lf 123709622395033) (lf 131956831289446) (lf 1302559)) (node (lf 4058562945784431853582) (lf 1044962122311188646) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 1531963) (lf 2040039) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 103366643826858) (lf 1990839) (lf 1204359)) (node (lf 1237015) (lf 495447641023889422) (lf 117657945423896) (lf 1237015)) (node (lf 10671538318) (lf 4501428942933745877018) (lf 136355146301546) (lf 10671538318)) (node (lf 97318524477583) (lf 136905372803303) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 900812294115631238) (lf 178126521466952) (lf 8255332411) (lf 900812294115631238)) (node (lf 118208171532435) (lf 63228026216531) (lf 128653464518686) (lf 118208171532435)) (node (lf 12081004712) (lf 6510321693) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 7584194667) (lf 1466419) (lf 1466419))) (node (node (lf 3154255887) (lf 14027399305) (lf 1056881) (lf 3154255887)) (node (lf 50029859659787) (lf 1761367) (lf 1523770) (lf 50029859659787)) (node (lf 11342766217) (lf 6376054815) (lf 11342766217) (lf 11342766217)) (node (lf 12148170901) (lf 909359) (lf 12148170901) (lf 12148170901))) (node (node (lf 10134659219) (lf 6241755211) (lf 3178821) (lf 10134659219)) (node (lf 120409073868947) (lf 123709622509781) (lf 133055269191766) (lf 120409073868947)) (node (lf 129204361715851) (lf 15705358563) (lf 129204361715851) (lf 129204361715851)) (node (lf 1515577) (lf 549502933931802674) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 1117025763931635894) (lf 1543626759)) (node (lf 47830836371475) (lf 7584096337) (lf 128653061865496) (lf 47830836371475)) (node (lf 53328528793629) (lf 121510733439131) (lf 53328528793629) (lf 53328528793629)) (node (lf 96768768655502) (lf 1117020816129196200) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476787339) (lf 14228750536) (lf 576527830298230844) (lf 11476787339)) (node (lf 1253401) (lf 120410819158163) (lf 100067235512366) (lf 1253401)) (node (lf 100617059377319) (lf 123709890977949) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816619602099) (lf 132507057873069) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 87420906365063) (lf 1663051) (lf 8657969249) (lf 87420906365063)) (node (lf 102815008792731) (lf 423386199232135190) (lf 136351925076026) (lf 102815008792731)) (node (lf 12416524425) (lf 4722803383716721328160) (lf 12416524425) (lf 12416524425)) (node (lf 16443220149) (lf 132507057856689) (lf 16443220149) (lf 16443220149))) (node (node (lf 14161207443) (lf 15906480331) (lf 3162467) (lf 14161207443)) (node (lf 121506572181645) (lf 123709622509721) (lf 128657491050586) (lf 121506572181645)) (node (lf 11879686315) (lf 495453140528414790) (lf 11879686315) (lf 11879686315)) (node (lf 101717107875993) (lf 16309313747) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11208351879) (lf 103916332548268) (lf 576527280542384184) (lf 11208351879)) (node (lf 100615582834835) (lf 123709085556881) (lf 123155772080156) (lf 100615582834835)) (node (lf 53328528777241) (lf 120960977617050) (lf 53328528777241) (lf 53328528777241)) (node (lf 62125695688721) (lf 130307900137643) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624500363) (lf 127008023060679) (lf 1056831) (lf 13624500363)) (node (lf 972878684850667668) (lf 1089988771796639890) (lf 131953073193006) (lf 972878684850667668)) (node (lf 127005875364007) (lf 123709890863261) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619585683) (lf 7584211047) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96217938911367) (lf 12175328519691929477130) (lf 3350935) (lf 96217938911367)) (node (lf 102814874558603) (lf 14430134423) (lf 1884262) (lf 102814874558603)) (node (lf 10994736881380184383498) (lf 15101296856) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 279253416822489110) (lf 1085497268139327664) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 7748434236364146507923) (lf 15906611405) (lf 86871082516496) (lf 7748434236364146507923)) (node (lf 990878240020267148) (lf 123709622493337) (lf 128657893703776) (lf 990878240020267148)) (node (lf 12684992653) (lf 128108608643239) (lf 12684992653) (lf 12684992653)) (node (lf 1116994424628740264) (lf 8121131123) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 110511187370119) (lf 4228341791) (lf 1007723) (lf 110511187370119)) (node (lf 100615582834823) (lf 132505178546321) (lf 1294366) (lf 100615582834823)) (node (lf 160532187676712) (lf 6510321755) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030849705) (lf 129758144315562) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 918828891648401546) (lf 5973352521) (lf 909375) (lf 918828891648401546)) (node (lf 1269787) (lf 14832804051) (lf 123157516910646) (lf 1269787)) (node (lf 1035927981128999046) (lf 6376087639) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089971177462849682) (lf 909419) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 936845489248256140) (lf 119860459298954) (lf 3326245) (lf 936845489248256140)) (node (lf 120407194820755) (lf 53332287348761) (lf 2031736) (lf 120407194820755)) (node (lf 102815948431499) (lf 1859683) (lf 102815948431499) (lf 102815948431499)) (node (lf 12282388647) (lf 64329148555347) (lf 12282388647) (lf 12282388647))) (node (node (lf 99516339626131) (lf 7449698375) (lf 86871619387416) (lf 99516339626131)) (node (lf 18144022454287) (lf 136904298930329) (lf 133056342933606) (lf 18144022454287)) (node (lf 4058562945784431820814) (lf 1908841) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 4501284810151336230938) (lf 2040023) (lf 4501284810151336230938) (lf 4501284810151336230938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143623c81970961 0x12d2287c243045d 0x12da1ddc4fd0776 0xeee1dd83b7078a) (w 0x8ba1bac12d06e9 0x9ac28744b585e2 0x14460b28190896f 0x12c2289c09b020d)) (q (w 0x88c24f4515843a 0x13f228cc4bb0a2f 0xd4228dc3b5077a 0x6f4005451d85ba) (w 0x148605681088a3f 0xe7a291c38106e5 0x12da292c18d0062 0xc5c1ab8359057a))) (q (q (w 0xa6c1ad42bd8632 0x35406c800a8a4f 0x32c066800a8a53 0x89c22b84688a57) (w 0xba425a445788be 0x127c1a384d088bf 0x12d6071800a88d3 0x87c24f452d81be)) (q (w 0x12f416e84c48a5f 0x10742184531897e 0x6b422984628a67 0x119c11341ad88ba) (w 0x11761dc84da88a7 0x118e25880550209 0x12ec005822101c2 0x2540814535898e)))) (q (q (q (w 0x131c29a853781ba 0x14e629b800a8a6b 0x374005453b898e 0x62a29fc0e10a7b) (w 0x154084454182ca 0x884258454381c2 0x151e19d834e8a8b 0xc1a2a4c44509bd)) (q (w 0x3c4042454b854e 0x12c22a6c1cd058a 0x894258454f878e 0xb342684225893e) (w 0xf54122838e8aa3 0xedc281455387b2 0x9241ed4555877a 0xc8c27542438486))) (q (q (w 0xfdc20c4497892e 0x7ec09181f88aaf 0x7ee171841883f3 0x16a2acc1ab03fd) (w 0x7da015c02b005e 0x98202dc121024a 0x156e18b831b04da 0xf8a2aec0a70205)) (q (w 0x6ac1f2455f8546 0x69c1f245618876 0x5460a8824c8ac7 0x29e05580a70015) (w 0x41403580ab0969 0x72410444b5820e 0x11c422845658386 0x159e1fb84ac88a3))))) (q (q (q (q (w 0x40a2b4c2b10ab5 0x15b606f856b814a 0x13522b7c2110a65 0x5bc0b54571867a) (w 0x15ce00d810682d7 0x5ae0c8816b031d 0x10d4104820f0861 0xc5c18e85630876)) (q (w 0x7ac20c44358876 0x60609681808833 0x40a21dc2110861 0xd41d1456380de) (w 0xc41d145758066 0x5940c64577805e 0xff41fd83688af3 0x15f620583688af7))) (q (q (w 0x10441f1457f880e 0x8e4296831a8823 0x4b40bf42d585aa 0x7ac04481d28b03) (w 0x161607383168b07 0x161e0b881730319 0x4fa2c4c1430319 0x6340c881430036)) (q (w 0x163601981908b17 0x11c4236458f82d6 0x1646091821888db 0x7ac26f4593834a) (w 0x16561d383ca83d7 0xc4a2cbc32d045d 0xe0420b4599865a 0x1676160822e8b37)))) (q (q (q (w 0x127a0d2c1250349 0x10ea25ac4b50692 0x41c24f443b87ee 0x12d625a84d30686) (w 0xf4c1ec814d071d 0x12d40838468829b 0x12d61a084d288d3 0xbae17382eb045d)) (q (w 0xf8a2cfc2fb045d 0xbac1ad45a187ee 0x169617582d88b47 0x11a400c852d0205) (w 0xd042698349093e 0x9b418685a488d3 0x16941358358861b 0xb441ab426b861a))) (q (q (w 0x11a4186826b0b4f 0xd1426a84d309a2 0xc4a135c33d0682 0x1342186c26b0b4e) (w 0x15c41868469868a 0xc3c081430d896a 0x1354269832d0b4a 0xd2419e8341093e)) (q (w 0x165a2d2c469061a 0x134416a85978656 0xd041a2849f09a6 0x9ae2d2826b0692) (w 0x11a216ac209098d 0x1694135835305a6 0x8bc19584b484d7 0x9ac120830d04e2)))))) (q (q (q (q (q (w 0xf9a135c5710b4a 0x59c0c842d38356 0x14b412e831a861b 0x127c26980a70156) (w 0x9ac16b83490682 0x10d42b084c6814f 0x9ac16b831107ee 0xffc26f840d0976)) (q (w 0x137420484d706c2 0xc5c18d84d3080a 0x127c26980ab0a5a 0x29c26c83490682) (w 0x29e234826b05ae 0x89c001845108cd 0x9ae0e783f8844f 0x41216bc29b045d))) (q (q (w 0x6e410643e78096 0x10d622b811e87f3 0x47a012c025045d 0xa5c1ac41ad835a) (w 0x1014204836888a3 0xc6c1cc820c88af 0xe1c1ed439981ca 0xaa4152822688cf)) (q (w 0xbf417b822e844f 0xaa617a859e854b 0x64216bc29505ad 0x21c16644698b12) (w 0x158604982cc896b 0xd322b8c4210885 0x50c09e4589863e 0x1696193834c8b3f)))) (q (q (q (w 0xdba2d3c3c30885 0xd042b845a98702 0x16ae11982808ae3 0x16b610880c503fd) (w 0xc2220cc2e30831 0x8cc16445af8646 0x166612c85988b63 0x16ce1c0844b0829)) (q (w 0xc6a022c0450505 0xdc12f45b581d2 0x40a2dbc39d0736 0xe1c1e945b980da) (w 0x9ae161826a8b77 0x1462161c0550619 0x86c0eb430d8a6a 0x160e11185828a6b))) (q (q (w 0xb320e9c22303a5 0xcf41a845bd8676 0xce619c830686a3 0xa2a8c0a70aa1) (w 0x116c08f400388aa 0x1156238846e823f 0xa22dc47108c1 0xd1c2b0400388ca)) (q (w 0xef412985aa868f 0x1196129830a88c3 0xec20e9c09303a5 0x11be1e983db02ea) (w 0x1142022c2930089 0x8c41134451866e 0xf861f083068463 0x16b2238c0c5060d))))) (q (q (q (q (w 0x844212843107c2 0x5c00540c5818a 0x15861dc844287c3 0x41a2d5c2a70b61) (w 0xfdc2d945ad809e 0x16fe15182c88b63 0xa022e0c0a9020d 0x15ba2e1c3bf04a6)) (q (w 0xea421a456f8646 0xc8c06243a98756 0x30c1918306818b 0xf340a08416860f) (w 0x9141ea43ab870a 0x3c143443587b2 0xe6a007c235059a 0x99c140423586ca))) (q (q (w 0x18c155426784d2 0xe6a031c2c9059a 0xc62134c3ad04b2 0x16da140c0e904ba) (w 0x8d61b2823504da 0x83410581c5037d 0xc6403982b684db 0xcb412c85990557)) (q (w 0xb5c1ac45c5845a 0x171c17383568b8f 0x986130831885cf 0xa0a20dc1e70835) (w 0xcc411745c984a6 0xa3c1a743338666 0xc0417c822e851f 0xb04138850e85f3)))) (q (q (q (w 0x143e1d683d28603 0x6fa155c2ab0625 0x172e103820b00e2 0xf6a2e6c0210175) (w 0xb5c28745cf8512 0x174615382c88a1f 0x14ca03ec07d00ed 0x9bc1e9453387ee)) (q (w 0x6f410643d388de 0x174e1fb841488df 0xb2a2eac0cb00ed 0xcb415542cb854e) (w 0x14d2196c2a905da 0xd7c1b845358356 0x17661df84c28baf 0x2a2edc1630415))) (q (q (w 0x59410645dd8196 0x1786019800a8bbf 0xea22f1c3650745 0x16521c1c383070a) (w 0x5a41064385876a 0xcdc19a822e8b2b 0x82c0e2820c8bcb 0xde61bc818a8bcf)) (q (w 0x6322f4c051031d 0x59410545eb8342 0x17be0cd818c8bdb 0x17c6234813f0321) (w 0xaa22f9c1c90165 0x4122fac2f50a1e 0x9bc12f45f7819e 0x4fa12fc3a3073a))))))) (q (q (q (q (q (q (w 0x4cc0c541498292 0x82c03882068bf3 0x3e40bb803e8bf7 0x94c184403f81ee) (w 0x17fe0e282188bfb 0x1b4005460182e6 0x18160b1826c8c07 0xeca303c0ab020d)) (q (w 0x4b41b9460984ee 0x182e0bc83b286e7 0x183606f806f0211 0x16d415b82bf0631) (w 0x184615f82b68c1f 0xe8a309c0cd0209 0x11da30ac39d04de 0xa1223bc0470092))) (q (q (w 0x151425d46178466 0x127c08a84788a8b 0xebc1ce411589aa 0xe74305820a8c33) (w 0x12424f460b8c2a 0x26c02b81068c37 0x110421e83088c3b 0x18861fb856e8c3f)) (q (w 0x5c01685fb0015 0x188e105818d0316 0x6340c5802d07c1 0xce6153833887c3) (w 0xae2312c0e10415 0xe12187c30f057e 0x76c10343858526 0x18a622a83628c4f)))) (q (q (q (w 0x49a315c1dd0315 0x10dc2cd462d82b2 0x7bc31686268b37 0x14bc263822503da) (w 0x10dc1c246278a32 0x189c0b9862a870b 0x7bc263862d024e 0x14bc112851903da)) (q (w 0x18ae02b800a8c4f 0xfdc2cd855309b5 0x137c26b840709ba 0x7bc093817902e6) (w 0xec20f3c1c903ce 0x166e1ea83db04e6 0x63c0b180570a75 0x52c0a282170316))) (q (q (w 0x12ec0fb805b0436 0x72431381e70a8a 0x79e02b858680b7 0x5cc0f3813f0315) (w 0x7d42a2812702e2 0x189c0e4805b03e2 0x11e41c284da80b7 0x62c0c981990336)) (q (w 0x131c2a281270c5a 0x14e20f3c4bb0436 0x62c0c7816300ae 0x86c26385450c4e) (w 0x4221c2c14b0976 0x189a29cc09501ba 0x6440b1800b0a26 0x151425d821b098e))))) (q (q (q (q (w 0x18c602a862a8c5f 0x18be31385450c5e 0x70c31780dd0411 0x86c263838503ce) (w 0x16e02d86270976 0x189c0f3c09d0205 0x188426e438580b6 0x131c24984d3080e)) (q (w 0xe1406e80cb01be 0x7c426f8627086e 0x18c42c740cb80b6 0xe16263821d0962) (w 0x39426982a707c5 0xd84081843d070a 0x101c26884dd07ee 0xe1604e8391081a))) (q (q (w 0x62c0c7815b0c55 0x32c1c243e38336 0x189c02d81f109be 0x187409f405b89ae) (w 0x16c0a286270a8a 0x134202dc05b03ba 0x72416a40cb85ba 0x12ec0fb821b0386)) (q (w 0x8340b8820883bb 0x49c258821d098e 0x7740f681d9026e 0x7640fb42d5828a) (w 0xc320ecc1450386 0x151425d81390436 0x14fc10e84c6870b 0x4ee09b813b0962)))) (q (q (q (w 0x4e410d853f098d 0x4ee09d85450976 0x17221c2c38500b5 0x1726220843f0522) (w 0x4ec1c281f105a9 0x131a16ac05b0c4e 0x102c25d43858a2a 0x102c02d46218436)) (q (w 0x17262e484d28c57 0x18ac2a280570619 0x16e02d86210c4e 0x64410d8163098d) (w 0x2542a284bb0016 0x16c083809d0136 0x81a02dc62705aa 0x15fc0ed839d02f2))) (q (q (w 0x49c02d84d902c2 0x131c2a281ef03da 0x189a0b0c4b1043a 0x8cc26841db8206) (w 0x100c20282d589ae 0x161c10584c6861b 0x12ec093821b02ba 0x18ae0f881f303ea)) (q (w 0x49c10d81ed0975 0x5740a5862f898e 0x18ce0c8818f02ca 0x136c1ce83810bad) (w 0x7b4093819b02ea 0x4a402d84d9087e 0x76c09d84d7028a 0x4ee0b081830c4e)))))) (q (q (q (q (q (w 0x86c0e48207098d 0x60c09d84bb03ee 0x76426f814502c2 0x5940ae862e8277) (w 0x134c2d7849283b3 0xe7c07280cf049e 0x49c10d8175098e 0x4ec0f881f30976)) (q (w 0x76c05f8441087a 0x5140ec818d0c4e 0x58402d84d90c66 0x7642bf825e8277) (w 0x14ec10d84bb03de 0x15c02a863101be 0x189c0b081db0276 0x77209dc05b09b2))) (q (q (w 0x131c0a2853f0c56 0x12ec318821b0c66 0x27404d80950a8a 0x189c02d84d90276) (w 0x4ee0e4820680b7 0x5160a581450315 0xad20b0c43d0671 0x7c05a41d9857e)) (q (w 0x134423084d2803f 0x5642c3820a83b7 0x4ee0e1813a83bb 0xf6a0b0c32102c1) (w 0x86c25d41c385ae 0x4120f8c4c703db 0x3742ae41f38b1e 0x57e0af820a856b)))) (q (q (q (w 0xb5e18f83270929 0x11c1424321869a 0x10fc21b83cc8673 0x9541288226879b) (w 0x5942fe848e844f 0x11f400d83230322 0x41c05f80e50912 0x110421e81050c3a)) (q (w 0x94628c854500ae 0x14e400580e10209 0x14dc318854484ab 0x94428c848504aa) (w 0x95606e810484a3 0x151431885370909 0x17dc28c44618a32 0x412128c25108c2))) (q (q (w 0x33c230c5450c62 0x97e0b2825e8913 0xc8c12980bf0c3d 0x144224ac0e509a6) (w 0x2c24a84d90ae6 0x12242a286310926 0x954230c46101c2 0x92c0fc815284ab)) (q (w 0x8bc1ad82fb0492 0x2bc1ac8335066e 0x135c22081da8493 0x9140a981f907fa) (w 0xcd419b822f048e 0xfa0a9c289015e 0x9240a980f704ea 0xfc2e484d4807f))))) (q (q (q (q (w 0x40c03780670ab6 0x6140c4812709b2 0x83410a821302ca 0x37400482510412) (w 0x11e40208461056a 0xfe2a2825500a6 0x19e00485630ab5 0xd7c1ef83f509b9)) (q (w 0x10dc18283950862 0xc8c220843f087a 0x134c0e7806f04a6 0x136403382190206) (w 0x83c0aa816502b2 0x118406e8209041a 0x16e401f84930a8a 0x125a01fc46101ba))) (q (q (w 0x10dc217415385ae 0x166a0e7c3a7087a 0x17a20edc18b02ca 0xfc28c41f98262) (w 0xa5c14e822e807f 0x9260cd8126848b 0x57430c4251833e 0x97406c831884ab)) (q (w 0xa5e01180b484eb 0x8ba16bc42b08e1 0x36c18b4395853e 0x10c622484d487bf) (w 0x12ca230c05b016d 0x100420684b905c6 0x1402238c4af0902 0x102c02082890c2e)))) (q (q (q (w 0x1314256810706b6 0xb6c16f82e309f2 0x8cc14482848903 0x104246848b06b6) (w 0x1244083840b05ba 0xb6c240847f0906 0x7ca240c21b043e 0x1342161c2c300aa)) (q (w 0x123625d8489881a 0x125626282e30905 0x2a40f182c30015 0x12b4161c481014a) (w 0x1254220843f05c6 0x87c10e8471091a 0x11fa240c21b03fa 0x123424a84810586))) (q (q (w 0x87c220843f03fa 0x87610e821b08e2 0x874161c4010975 0xb8c245421b8436) (w 0xb7c27c421d85ba 0x121a10ec21d0922 0x134a16fc4e105ca 0xb7c27442e58ade)) (q (w 0x32c26f421d843a 0x9a16fc401081a 0x1a43184027848e 0x27408384610206) (w 0x7f416d838503e2 0x1492034c52f0436 0xa9429341f182ce 0x100c255421b8452)))))))) (q (q (q (q (q (q (q (w 0xaf619782bc88c3 0x11c610880c103fd 0x120604a809b0015 0x14ca187c073061d) (w 0xcfc165448b888a 0x123604d85ac8597 0x16aa183c343060d 0x113c14743438682)) (q (w 0x12462228556851f 0x110a033c0df00cd 0xd140074495888a 0x113e2278560801f) (w 0xeaa022c3490089 0xd1416443ab8896 0xcb617a832c8897 0x1742183c421060d))) (q (q (w 0xcf4147433f867e 0x125e0048604851f 0x113a24ac41d0929 0xee4022433d867a) (w 0x8cc1488338808b 0xedc2d443398676 0x12be191848a889f 0xec2259c29108e9)) (q (w 0xd0c26843b18452 0x1a4203840d09ba 0x1316108848a8973 0x10dc20385d309b9) (w 0x137c1bf81ed00d2 0x13a60f685cf0802 0xb9203fc07f0ba9 0x1fc249856b01be)))) (q (q (q (w 0x4bc0ef812707ee 0x95429780a5086e 0x13740fe83850afe 0x7b420084df080e) (w 0x77e020861680ff 0x110421f807f031e 0x135c0fe838509d2 0x7b420684d10816)) (q (w 0x1cc0ef810880ff 0x135c268807f00e7 0x110421f840b081a 0x7b429780a509d2) (w 0x110421f807280ff 0x102c26b852f014a 0x1ce0f6840d09a2 0x156c0efc34309a5))) (q (q (w 0xb9406f81de85cb 0x135c26e84d100e6 0x1a42058407081a 0x7b4297800909d2) (w 0x424297407380fe 0x1a42208233096a 0x1484268813709ae 0x63c09a800b0066)) (q (w 0x1cc31881ed031a 0x1ce29781fd070a 0x4f203fc4410599 0xe3a09ec1230816) (w 0x185c26842e58762 0xec620081ec871f 0x63c0c681350bc1 0x77a038c0710c62))))) (q (q (q (q (w 0x134403481350a5a 0x14bc0fe8385081a 0x102c26b840709ba 0x106c0f241df83da) (w 0x102c26b838103be 0x1c426f8069086e 0xe141d8807309b6 0x1c60f6852f03fa)) (q (w 0x294005803307c1 0x14bc0f680710152 0x1fa019c1fd070a 0x63c09b84d70466) (w 0x2b405284d10c62 0x14bc0f68069010e 0xcc08481fd070a 0x10341c740338a5e))) (q (q (w 0x7b4220843f09ae 0x14c23c86210526 0x136c1c280330082 0xce03981fd0a5e) (w 0xf32038c0550c25 0x41a039c0330326 0x100426f40ad80a6 0x4140f1858c83bf)) (q (w 0x14540f68055020e 0x18c42e0800a870b 0xec61498478871f 0xe141c780a5015a) (w 0x16ca056c51503da 0x102c25280690ace 0x100425684070956 0x2b610f80ad03da)))) (q (q (q (w 0x87e1ce86150765 0x78e08381e303e5 0x29405485750015 0x15fc083810503c6) (w 0xe04056807283c7 0x137c0f6840b09ae 0x1fa039c1ed0802 0x1484268823300d2)) (q (w 0x1fe31084d703da 0x1fe03f80870211 0x1372056c069067d 0x8cc05681f3880e) (w 0x103406f84d109a6 0x188426b81ed0016 0x8cc056438580fe 0x38c25c84d2815b))) (q (q (w 0x188426b81ed070a 0x2b4269407f80fe 0x16fc03b40ad81be 0x101c11984dd015a) (w 0x10340f284d10396 0x18c40c380a50362 0x7b4034844100fe 0x66c093862109ae)) (q (w 0x145403984db033e 0x15c0f140338066 0x14540f681fd0066 0x5740c540338a5e) (w 0x1ce016805880d3 0xbaa03fc06b0411 0x6bc09340ad866e 0x6c61fb8508830f)))))) (q (q (q (q (q (w 0x188a0f1c441059d 0x9742da41ed82ca 0x61c10a820a870b 0x6bc102438f841a) (w 0x1440c843b38426 0x87610e834c879b 0x73a1d9c0d70765 0x5d41ce41cf87ee)) (q (w 0xb942cd441b843e 0x10de171849085cb 0x1052220c0e707c1 0x11141d4838305c2) (w 0x111c1fb842e85c3 0x5140934383874e 0x109c2ac41458276 0xea614c822e874f))) (q (q (w 0x10560498089090d 0x11ca226c44d0885 0x12f2239c119022e 0x105620a84830116) (w 0xa1a1a4c349050d 0x1261e282330092 0x7fa241c09303a9 0xf1422141ff8066)) (q (w 0xb4e15382d2890f 0xa12255c50d09b5 0xe8a25ac2330786 0x59c0c644b984ba) (w 0x13a62af83de897b 0xe7a280c0330885 0x9121d6c3ad04b2 0x11c219ac357066a)))) (q (q (q (w 0x522238c4230066 0x10ac2804149802e 0x138e1de84e28a03 0x9121d3c033074d) (w 0x14261ab835905ee 0x8ba1e5c3b90795 0x90e1ec824304ee 0xd641ad83370551)) (q (w 0x14361508358866f 0x90a28ac4150941 0x5d41cf42438582 0xa641ca416f82de) (w 0xe561c6822e82eb 0x13ea292c2a906ad 0x13ba28dc51b0aaa 0x151a277c41f0842))) (q (q (w 0x1074278452f8522 0x107428244f18842 0x8cc1ba4505883e 0x82c2ff820c86eb) (w 0x5941e6453382ca 0xd3416e847a879b 0x12cc28e447b8a5e 0x11ee23d83270936)) (q (w 0x11fa0f5c1eb0909 0x126e1638415011a 0xb2a247c3bf091d 0xf142c044b38126) (w 0x14be02384788a3b 0xdca273c41d09cd 0x1c07543738466 0x20c07b40eb800a))))) (q (q (q (q (w 0x7bc2e645398662 0xb0416280b483df 0xf540bc859a8583 0x85c0bb80f68a77) (w 0x85e16584d282ef 0x131a087c10f0925 0x8cc1a34427884e 0xb742de454585ba)) (q (w 0x108c26445478466 0x155620f84a68993 0x1336211841d0999 0x12122abc25d0015) (w 0x10a42fe41138226 0x11f408d84748853 0x107c264447388e6 0x11f60b483a288eb))) (q (q (w 0x16b2264c4cd0885 0x5ec25545598152 0x126e0e8849a8957 0x170a25ac3450969) (w 0x1b403f455d8682 0x1fe1e3833880db 0xdd2024c3450091 0x109416943398786)) (q (w 0xd16110851c85a7 0x5f21b9c3c306e5 0x111420b4375878e 0x31601980c4882f) (w 0x120a19dc33b08f5 0xd0421444258446 0xe0e20f83828683 0x982214c0310c1d)))) (q (q (q (w 0x156c15b82bf045a 0x54214800a84c3 0x39408281030ad6 0x10a611984fe857f) (w 0x12ba222c2330949 0x4f40f2447b8422 0xbdc2e3413d838a 0xa2425a41c586ae)) (q (w 0x13fe14984b48907 0x150210fc179043d 0x6dc005451d825e 0xee41e184fc8a83) (w 0x138e27184e489fb 0x13d2172c2e50aa5 0x13425e44e58786 0x154e089849e897b))) (q (q (w 0x11e22afc5b109b9 0x157c26d411b8236 0x784106455f89ae 0x81610a82048ac3) (w 0xc822b1c0e90015 0xb7c2af456781ae 0xcc263455f880e 0x15ce16e84888adf)) (q (w 0x12122c0c5410411 0x79e0f383e70236 0x12122c3c0790165 0x41c249809d022e) (w 0x127a066c02d019a 0x59c25c410f821e 0x5940db820c8b1b 0x136423284d28b1f))))))) (q (q (q (q (q (q (w 0x148602a852088cb 0x112a2afc55f09bd 0xb7426882a705aa 0x101c26e84d309a2) (w 0x30c0b0459b881a 0x30e26e84d10926 0x13620b0c3610b41 0x17aa2d0c4d7077a)) (q (w 0x15cc1a645a9809a 0x4f62b2813c8b57 0x2a2d5c31f0b55 0x138c22145ad8b1e) (w 0x11e2271c58905ba 0xb742c4407f80fe 0x4bc0c5458989a2 0x16ac26945af833e))) (q (q (w 0x16c62ed85808b57 0xd34249831d09d1 0x135c26c83610b4a 0xafc11244e989ba) (w 0x16b412e860e857f 0xafc243425d8b1e 0x13a4206825d0962 0x13741fb84d70b56)) (q (w 0x59425c425d85be 0x169c26b42bf8b5a 0x101c12e84c70066 0x167c0a581e484bb) (w 0xe5c093822f086a 0xabc106813d02e2 0x160400581b700de 0x133418b83190502)))) (q (q (q (w 0x9a61b4850504d2 0x1dc09e80f10431 0x3c60db820d02e2 0x2c07880970439) (w 0x14141c28581081a 0x974134831d099a 0x3c61a5855f0b56 0xb74164841d0851)) (q (w 0x3c4151840d09ce 0x133428282bf04ba 0x3c61b4825d0b56 0x961c680250499) (w 0xc82078c40701e1 0x30c269413d81a6 0x159c07840c3893e 0x37406980c282e3))) (q (q (w 0x138c26940c38016 0x5c420685050186 0x138a061c57301e2 0x1034061856f0a0a) (w 0x39c2b140c389a6 0x876193849282e3 0x14142b785a10885 0x30e07880c302e2)) (q (w 0xda42ba813d0015 0x3c4061840d0196 0x4f6073800a8197 0xda407885750196) (w 0x15bc26440cb8186 0x16241e184ec82e3 0x5c620680cb02e2 0x1374249821d0875))))) (q (q (q (q (w 0x2c06a84cd098e 0x32c0b883690aea 0x30e20380f10186 0x32e2b581e70015) (w 0x15b406580cd0015 0xf1424a84dc8197 0x32c11284b109ae 0x33620380c30b36)) (q (w 0x141426e816109b1 0x16b40db80770546 0x2c03c809709ae 0x11e2078c10f0aa6) (w 0xea208cc4930232 0xac29c805f0046 0x6842d48039009a 0xac20380f08057))) (q (q (w 0x154c1a58115021e 0x30c066859b0196 0xf0c24a404d8abe 0x1342b784d709ba) (w 0xacc0dd8076809b 0x2c04b8079009a 0x154c066855f0056 0x32c087834b022a)) (q (w 0x43c29480c30b36 0x137c061859b0196 0x17e0e481e4809b 0x1de00480e90c1d) (w 0xaaa04bc361089d 0x1612061c22d04de 0x126c28a40cb8562 0x3c62cb8358819b)))) (q (q (q (w 0x2120b0c23905b1 0x5c605a80bb0396 0x12ea0ddc0a70885 0xee428141c983d6) (w 0x42c24f41e7877e 0xd32085c493090a 0xefc26c41eb814e 0x9a61e184d684bb)) (q (w 0x53613882770299 0xd12137c29d06b5 0x111c26d4197832e 0x43e08784d484e3) (w 0xa0603c80990169 0x1292158c0a70a01 0x12ac0be42bf889e 0xc1c253417d88ee))) (q (q (w 0x29c18282530932 0xb7e09c85e88593 0xc1626b83450975 0xbbc1ad43078c36) (w 0xd360aa83748643 0x11321c6c1630015 0x9ec1a74397814e 0x9ee0538309014e)) (q (w 0xb3a166c0a70599 0x29c18542cf814e 0xa0e05382828613 0xa1a142c0a70509) (w 0x29c24a4287814e 0x18e05380628617 0x99a062c0a70189 0x29c16b4267814e)))))) (q (q (q (q (q (w 0xd3e053854a85af 0x1321d4c0a708c9 0xdbc26b404d814e 0x1272053c43305aa) (w 0x112a066c415019a 0x23416643bf8546 0x10a61fd84dc882b 0x4fa21ac24f0505)) (q (w 0x63209fc18d002e 0x3da0a4c18b0292 0x90c1ad443b8072 0x110e06d838e8487) (w 0xdca223c5dd0205 0x254005437386fe 0x2d41808060812b 0x3ce07980608897))) (q (q (w 0x6ea226c0550bdd 0x3842ca44658772 0x97c2a181e108ef 0x4041d441e18afe) (w 0x78a080c2cf087a 0x2fc1d441e38466 0x21c181843d0212 0x10414343a9893e)) (q (w 0xc0c080843f0752 0x78c119839104a6 0xea6072831883c7 0xb52243c4ff09b5) (w 0xb5416644958816 0x126e08884848933 0x136a253c2e30599 0x14742d7819d0762)))) (q (q (q (w 0xa1412984d902ca 0xcc263843f050e 0x4021d8c519044a 0x12541d880410a22) (w 0x13441538303093e 0x894097840709ba 0x40601984c70a32 0x80e0db820304c1)) (q (w 0x27c24282e30aa1 0x98604384d10a32 0xec6073806f0ab5 0x137c1d882610015) (w 0x125410181e50802 0x894097840702c6 0x134c01984c70a32 0xb8c0ef41018202))) (q (q (w 0x135c04b84de8407 0x136c24a840b0802 0x137426c81010b5e 0x25e28c8225080e) (w 0x11e4080c2930509 0x1040ce84db092a 0x594288851d0b5e 0xcc263843f012e)) (q (w 0x103428c8225025e 0x81409340978a32 0xcc26383b301ae 0x3a425784d2825f) (w 0x81c10684df041e 0x131c09784010926 0xa9c244412f8066 0xe8c26c836107d2))))) (q (q (q (q (w 0x10f4074803509a6 0x69c205836909ae 0x131c0b184dd025e 0x146404b82250066) (w 0xf941fb81de806b 0x5e40f884d906c2 0xd41c785b10c02 0x102c26b8005087a)) (q (w 0x13740978187034e 0x25c28c822502c6 0x14642038033098e 0x4be15381e2806b) (w 0x103412f84d109b2 0x4dc26b81df86d2 0x14641128033098e 0x4de26e8303006a))) (q (q (w 0x4bc0f1c40b09ad 0x131c00a851109b2 0x137428c82250066 0x4bc2d684d883e3) (w 0x2c035840b09ae 0x4dc20684d103e2 0xcc263840709ba 0x1ae01a8519044a)) (q (w 0x14640f28407026d 0x77c26e406b80d6 0x102c26b806b0372 0x89401984c70606) (w 0x11e2035c0350a32 0x104028819b090e 0x134431681910316 0x6bc0db81870016)))) (q (q (q (w 0xd404b81e5081a 0x102c26b8033098e 0x136a097c519044a 0x136426f82e5039e) (w 0x10040ac8183041e 0x39c10685b10b1e 0x4bc09a800b036e 0x134c01a809709ba)) (q (w 0x102c01984c700d6 0x14642038519044a 0x39c2c783b0812f 0xb5425384de825f) (w 0x27c242840b0802 0x1034268812f0016 0x1ac2698097010e 0x89401984c7006a))) (q (q (w 0x22c24c40358a32 0x137c171849f00d7 0x134402d84850802 0xd428c840b081a) (w 0x16e0b285f0806b 0xcc26380a5007d 0xfc2634097806a 0x296203809f8066)) (q (w 0x27c04e82030909 0x1dc10b409d806a 0x2c04382c7013a 0x131c04f80970152) (w 0x29426e80350066 0x1dc01b856080ef 0x25c054800b0a7e 0xd401984c7013e))))))))) (q (q (q (q (q (q (q (q (w 0x1de1278286806f 0x131c07280370205 0x21e26980350066 0xd204bc43f0505) (w 0x135204ec0370206 0x25c144829106b2 0xd4c16d833e812f 0xa2413c829109aa)) (q (w 0x12d426b409f810e 0x131c01f840b025f 0x25e04b809f0066 0x131c08185590a7d) (w 0xfc01b80350066 0xd204fc033098e 0x25c0208037020e 0x135a01ac09f08f2))) (q (q (w 0x29426e40378806 0xd3c26e4035806a 0xc7404e80bf014a 0xd621e8087006a) (w 0xfa043c40509a1 0xebc305403f881a 0xfc2684097873a 0xce01984c7006a)) (q (w 0x135a01ac1ab03a5 0x17d426983870686 0xb6c21483dd0b8a 0x152415482ed09a2) (w 0xb0a01fc43104e2 0x121416d82cb011a 0x10a417684d105fe 0x1aa04ec4310a92)))) (q (q (q (w 0xbfc24282950b76 0x152415482ed09a2 0x30c218827105b6 0x165c21483dd05da) (w 0xaa417d809d09a6 0xada035c4310a92 0x23429a409f8c1a 0x2c09481350976)) (q (w 0xc5407180df02d6 0x29a052c3a9098e 0x27c05283d306fe 0xf74020852f0962) (w 0x121417684d105ea 0x1ac24f850d05fe 0xbec04e84d30b2e 0x135c1b082a9052a))) (q (q (w 0x9c4214803f09b2 0x1da01fc4310a92 0xf74196406b8866 0x274269842900d6) (w 0x152417682d5007e 0xfe2a483fd0862 0x10a415382d70925 0x1ae26384d30a92)) (q (w 0x1de01f835b0861 0x13442a483fd025d 0x4bc268409d8512 0x15241fe80410512) (w 0x594035409f80ee 0x27429784b1031a 0x165c1b485b707a2 0xf7418e83fd0bca))))) (q (q (q (q (w 0xa8426885490852 0x9c403b829b052a 0xfc1ab809f0862 0xff426b406b8862) (w 0x1574269409d8466 0x2962cb8356813f 0x9c403b829b007e 0x1dc144809f0862)) (q (w 0x152404e806b09b2 0xfe2a483ff09a2 0x12ea035c13f0315 0x6ea03bc485011a) (w 0xcc0dd408d807e 0x17940e2409d807e 0xe2c1ed409f8436 0xf414c8060814f))) (q (q (w 0x30e01f81ea817f 0x8ea042c2c50109 0x1d40df40df8032 0x4be17e826e81c7) (w 0x63c1be824101bd 0x29e1c58133014e 0x135a06fc3c10375 0x100c2c54137889e)) (q (w 0xd4209fc163092e 0x15c303416b8892 0x63e1b1836e8307 0x13520dbc51b0139) (w 0x9ac18b41138226 0xfec1f683eb0412 0x73e0cf85f88373 0x65a0efc2e30829)))) (q (q (q (w 0xb740f540438086 0x7ae04982ce832f 0x5940c681430a21 0x2dc125859c8287) (w 0x34c07a418d8166 0x80e0b4862483e3 0x62a036c06d0211 0x6be0d785af0492)) (q (w 0x44e2a981130945 0x8162f284510a49 0x10ea112c25b073d 0x8ee087811501ae) (w 0xcc25883c702f9 0x9261e3809c82fb 0x6ea125c1650739 0x121212dc0fd0a2e))) (q (q (w 0x7ee01f84df03f6 0x70a130c2010881 0x8cc1df41c3872a 0x9be203850484d7) (w 0x11e2138c3fb0a09 0x436249849f021a 0x143a13cc41f09b1 0x56c2264283845a)) (q (w 0x4061dc810082b7 0x60214ac3b70a45 0x88c0ea4181878a 0x536114814c8447) (w 0x92026c03f0099 0x67c05340258456 0x8a6219827a814f 0x92110c2210301)))))) (q (q (q (q (q (w 0x3640154025853e 0x25e0b280968057 0xfd2115c41f0985 0x108c0dd41b98372) (w 0x1294222829484f7 0xa5625084ad0952 0x50a023c04709fd 0x3e214cc25f0aee)) (q (w 0x574035417782ee 0x1c00480588537 0xade04c85868553 0xc6a161c45f0501) (w 0x15f2165c3190c22 0x101415c42d787ba 0x46608c84d48573 0xb960cc819d024d))) (q (q (w 0x81619b829d0409 0x642078c12f01e1 0x1e40f841918272 0x168c175833483e3) (w 0x72c05a429d88a2 0x9fc16741cb8176 0x111415f427f8612 0xbaa15fc4a9095a)) (q (w 0xdcc1ed42838506 0x136c14483450326 0x8cc1e38101050a 0xbae1fd84de8203) (w 0xc3414242ed832e 0x11e414884390082 0xe640dc428589aa 0x108c26342f58a3e)))) (q (q (q (w 0xbd615982f505f7 0x13c025800b0a5a 0xb541434285850a 0x93c02084030613) (w 0xc562018268861b 0x88425d430d861a 0x1041d18155080e 0x100c26b86310962)) (q (w 0x886186831b0566 0x135c20383390975 0xd7c1b280570962 0x272186c4d10442) (w 0x14b402b832d8a9e 0x8861b28220866b 0xcd411082690375 0xe82110c033007e))) (q (q (w 0x80c1f985ff02f2 0xcbc21184c708ee 0xc418d8319050a 0x5e62028221005e) (w 0xc340bc82f50015 0xbea0bcc4050442 0x1014110817901ca 0x406080847882f3)) (q (w 0x404110c4070975 0x13c258840509a2 0x100c26b804100ae 0x116c00081568203) (w 0x5040b6811f035a 0x75c0ea817f0382 0x12ec049812d0302 0xf74020842b080e))))) (q (q (q (q (w 0x40424f80330722 0x135c1e284d109a6 0x12c41e281bb0806 0x100c26b8033007e) (w 0xa3411382ce8003 0x12ec04984b5050e 0x11e413482d5080e 0x104268800100a2)) (q (w 0x127c20184d7001a 0x620284d30202 0xbb2006c4b5010d 0x47e01f8313063a) (w 0xa8c0abc1eb0441 0x12c4024824f023e 0x34148847900a2 0x1344080849f0082))) (q (q (w 0x420282d509ae 0x93c184400d8806 0x47e1a382208093 0x5b620284d1093e) (w 0x114c1bf8455031d 0x99411f8597049a 0x93c25a83130512 0x10415182bb0692)) (q (w 0x127c008839107ba 0x135426b84d104d2 0xb54006816d05b6 0x100c0808001080a) (w 0x127c16a81570032 0x100c20284d10202 0x42c17e8170801b 0x66195832f0b2e)))) (q (q (q (w 0x16620abc48306a9 0x22c24282a504d6 0x640ab82db059a 0x135c268849f05aa) (w 0xb7408f40198806 0xb5426a84d105d6 0x42028019093e 0x1c00a80110806)) (q (w 0x3600681010082 0x12d200cc51f0bbd 0x11ac1a4825704ca 0xb3c04780910006) (w 0x165a001c49f0606 0x7ac25d408b825e 0x9a416a8002811f 0xa4018831b0546))) (q (q (w 0xb1c0bc83910082 0x9a4024400386da 0xc00582b30636 0xdb4163800d0082) (w 0xa601f827a8007 0x9a426380498066 0x2c073836d0123 0xe0068003005a)) (q (w 0xda016c2690139 0x1372001c0870006 0xfc0dd8405083a 0x102426b83c50066) (w 0x11e404f849a806f 0x4062bc8278810f 0xf9208fc40b09f9 0x66c0c5415787ee))))))) (q (q (q (q (q (q (w 0x2920b6c13502b2 0x48c0d240a5825e 0x4be10f839c8247 0x594097841b03d9) (w 0x5c6282808c825f 0x5e610d85970389 0x111a0c0c24306b1 0x63e30e80710902)) (q (w 0x6e00d80150a21 0x6960c5837b04a9 0x6920ddc1390799 0xe720aec15d0336) (w 0x5220d2c3d506ee 0xf441ac4149879e 0xf2408f41c18622 0x71620284dc823f))) (q (q (w 0x5fa0eac40309b9 0x4ae09584250282 0x103a044c0890909 0xfec278414187ba) (w 0x86e21084f282ff 0x136a10fc46f09b9 0x136a110c4d90706 0xbfc052422788ca)) (q (w 0x12618a8048847f 0x684233847b09bd 0xa415082690a9e 0x434019817909a6) (w 0xa6249810f0216 0xb841aa82890755 0x10bc18e8329054a 0x8841fb848b0b8a)))) (q (q (q (w 0x134c268823f09be 0x6a425d80c5081a 0x136c1dc81ff074e 0x127c06084dd0052) (w 0x42c08682110846 0x12401f8493021e 0x108401982268053 0x43408580a509a6)) (q (w 0x89a024c03f021e 0x91407884d30842 0x434019804905ee 0x12601f810f0216) (w 0x31c0078231050d 0xb241a0825301fe 0x532007c42109b2 0x6842a7800f046a))) (q (q (w 0xa94131827707b2 0x14241ad82db05fe 0xc8c20284d10542 0x124c024817909a6) (w 0x127c087810b021a 0x12601f8570801f 0x13ea052c5df0961 0x131a060c233083e)) (q (w 0xfc12d40298052 0x31e09b84da818b 0x1372034c19b00d1 0x147c26e40f1836a) (w 0x4de1ee836a81ff 0x13720a6c3f309b9 0xfc426e41a987de 0x6fe1ee81be836b))))) (q (q (q (q (w 0x10b20ffc2b309b9 0xfc2174211807e 0x6f60de84dc844f 0x1062118c3dd06d1) (w 0xf741554235807e 0x90e1ee8496847f 0x6c2126c3dd061d 0xfc15841b187ba)) (q (w 0x9562f184dc84a7 0x172a12bc03f0675 0xfe426e425b87ba 0x99601f83ca84c7) (w 0x9b20cbc03f032d 0xf74278426b87ba 0x9de1ee850484db 0xb2a0dcc1b909b9))) (q (q (w 0xc26e427b87ba 0x600084dc8007 0x38a00cc01909b9 0x3426e40e387ba) (w 0xfe01f80de801b 0x137206fc3dd02e1 0x22c284400f801e 0x5c60f3808c8117)) (q (w 0xa1607081830a79 0x60e15a81830015 0x14842a18055027d 0x17c209fc2850306) (w 0x59e002805502ce 0x60e16c824d0389 0x1312113c3a5044d 0xb140c6424d864e)))) (q (q (q (w 0x34415e418d845a 0x8461d2821081a3 0x1aa142c35f0671 0x13ba0acc12102b2) (w 0x9ea000c26d0002 0x9b4072840d086a 0xf1c02081f3065a 0x11e414986310962)) (q (w 0xd34135427b809e 0x992143c0e50066 0x3426c83750726 0x1040198001050e) (w 0x18c425883c90956 0x23402784790526 0x18c425883c70066 0x13fc0f1400184f6))) (q (q (w 0x9e2027c40d09a2 0xbc018826b04aa 0x11e4027853f065a 0x18c4000800b0096) (w 0xd1426b402f8082 0x12ac02784bb005e 0x4005804b08f2 0x1041e486310962)) (q (w 0xbe16e84908003 0x1c093813907c5 0x13e02b81908097 0x1b20c8c26d0139) (w 0x1b606e85fb0312 0x5c20f1c3b50119 0x4dc01980a704ee 0x82400581b3024e)))))) (q (q (q (q (q (w 0x15c0c581650a7e 0x14fc105405580aa 0x15602a818500ae 0x14fc10685b904d5) (w 0x72209bc0570816 0x76c1bf84170a6e 0x18c4107822107ee 0x61420583fd09be)) (q (w 0x15602a813702ca 0x14fc09bc5e7024d 0x1540c4813300ae 0x13e027800a80ab) (w 0x41406e80e10402 0x37e01980de8267 0x1444101806d009d 0x97406f804f82ca))) (q (q (w 0x29c093404f809e 0x4cc027406d83ce 0x156258804f80aa 0xf7a053c20f0705) (w 0xd6c0894133865e 0x61620f808c82e3 0x8fa046c4270119 0x16b20c4c22d04b2)) (q (w 0x4f609a858d027a 0x4da02fc05f040d 0x4de0b2814303ba 0xa6a03ec2ad00f9) (w 0x44424f41db8242 0xc2a088c48508f2 0x80601983c903ce 0x13bc10081e30a0d)))) (q (q (q (w 0xcc02441e38066 0x61601981848093 0xbbc140814f016d 0xf1c052414f80f2) (w 0x6c4285420183ce 0x624157822e8363 0xb320c4c333062e 0x80e049816b04fa)) (q (w 0x12c2104c1d50775 0xcc0eb4137826e 0x886019830a83af 0xe5a116c0330679) (w 0xcc01f423f8066 0x4ae019812a807f 0x272019c0330119 0xae40ec408d83ce))) (q (q (w 0x1b603685a083b3 0x432027c13f009d 0x8aa0f3c115010e 0xee404e41eb83d6) (w 0x102c13480328457 0x49a12cc1f304ab 0x5b42d781af00be 0xb5c097405f826a)) (q (w 0x59400a805f03e6 0x144412a401584b2 0x560f98135002a 0x9a416f852b0209) (w 0x136a02fc11b00a6 0x17c249416d8342 0x46c08b83b902da 0x153c057834b0226))))) (q (q (q (q (w 0x4640c7811480bf 0xd2c02f84850a9e 0x45e30e844680bf 0x136c0d084bd0015) (w 0xf1c258805f0772 0x12c426d81a105be 0x17e02f83c70772 0x2f60fa82f90179)) (q (w 0x466258841d0491 0x160a08dc3b90361 0x740e5416d8356 0x122c26f418f8142) (w 0x7d60fe80328363 0x133a12ac3e70015 0xcc0e242598442 0x9a62d0809c84cb))) (q (q (w 0x7e17880a1003d 0x2ac08380570231 0x8e40a840ab838a 0xf401d822f024e) (w 0x52c20681f68233 0x63c05d806107fe 0x4520a8c0a1003a 0x5c4055815106b6)) (q (w 0x2ac0b841518156 0x1794077801e82e3 0x20c08c401f86ba 0x740c780bb016a) (w 0x5c4050801f022a 0x43a00fc0ab02a2 0x7e055801f06b6 0x12c4204840d0609)))) (q (q (q (w 0x18402080510326 0x45400e803d00ba 0x2ac177845f021e 0xa74088401f803e) (w 0x7c08980ef8216 0x17941ab401f8156 0x44408a810d05de 0x46600f82470156)) (q (w 0x74089829d0215 0x3ba00ec0ab0232 0x7640b0410b8156 0x20c1ab832f0bca) (w 0xbbc05080b5000e 0xd5a08cc01d0216 0x72c05a8119010a 0x1c08580a105de))) (q (q (w 0xdc2584085803a 0x7dc0a581f9006f 0x2ec0c7840d07fe 0x454089801d0142) (w 0x78a00ec0ab010a 0x71422b83130736 0x9cc25b82f30602 0xba40ba84db08be)) (q (w 0x21408a8113003a 0x7416880ab003e 0x7e11584da803b 0x3ea042c40909ad) (w 0x9d406c84d9014e 0x28608a810f0072 0x9a053c2a1003d 0x7404c8281029e)))))))) (q (q (q (q (q (q (q (w 0xee4019402785de 0x9941e180848067 0x17e02f825c810b 0xb9402083450961) (w 0x2c4030805d0326 0x12c202ec0390102 0x52c05d40ab8342 0x3d2030c02100c2)) (q (w 0x57a040c0810426 0x8540f8800b01ae 0x44c042801d0076 0x21201dc115021e) (w 0x68c05f40b18416 0x2d41008220816b 0x117c26f840d037e 0x35c00481c505e6))) (q (q (w 0x44c01d81270042 0x2ee0878085022a 0xe0c26c82270449 0xffc26f40bf87ee) (w 0x136c0e280bf01b3 0x49c0898021016a 0x2d608781150076 0x2d2051c0a303dd)) (q (w 0x6c205ac1c5083a 0x8411d80bd063a 0x135a05ec1150226 0x90411b806100ba) (w 0x2f4041822f0976 0x83c05d80b50146 0x71401d81270162 0x43c06b8081022a)))) (q (q (q (w 0x135202ec0850226 0x28424584d3063e 0x9406c84db038a 0x20c2a6822f00ba) (w 0x83c05d80b5017a 0x240e281150162 0x43c06b8081024e 0x9601d80850226)) (q (w 0x12c426c8277007d 0x214012816302d2 0x52c2254025838a 0x3dc0938021056e) (w 0x34c04c80790102 0x21400e80250016 0xec08a810f0226 0x49c0d9807c804b))) (q (q (w 0x1e414b8021045e 0x117c16180d30132 0x9401c803d0016 0x44c08781150076) (w 0x60a012c085003a 0x10242b28357047a 0x2dc0118085003a 0x2c04c807b0396)) (q (w 0xe601282ef003a 0x2c04c818d0489 0xffc1ab835b03ee 0x94177801d081a) (w 0xb0412240398072 0xd5c1ad800b0132 0xbbc01c8021003a 0x9c1ad4021804a))))) (q (q (q (q (w 0xbbc010810d0016 0x940778025003a 0x9405780ee803b 0x9e14e80248043) (w 0x9401083210909 0x9c007841d014e 0x58c0be4021804a 0x1034135402782aa)) (q (w 0x21c0048027038a 0x8408680d7093e 0x26042801d004a 0x214004813f006d) (w 0x76277809c8013 0x12c2010c4750139 0x77425840258336 0xde0a184b0804f))) (q (q (w 0x114a01cc1c903a5 0xc94145806308da 0xee061816b04ce 0x76a01ec19b02b1) (w 0x6440ea403f8332 0x135418f822880bb 0x17421c84c70192 0x12ec049827e80c3)) (q (w 0x131c15380c90816 0x10e4030800909a2 0x27c249405d80ba 0x12ec0b6847b090a) (w 0x17420584c709be 0x94a02ec4d303aa 0xb4a030c4c7023e 0x134425981d30826)))) (q (q (q (w 0x18425d81ab0812 0x137c26d84c709a6 0x121202ec1d500ba 0xcc265406183be) (w 0xb74101809c8067 0x102c25d840909a2 0x75421384d509be 0xd60e4803480c7)) (q (w 0x12ea03dc4710925 0x27c03d4035806a 0x7c26384bb0356 0x102c20484d1006a) (w 0x7542638063084e 0x3f428681e6806b 0x68410883d680c7 0xe2414f823f0a9e))) (q (q (w 0xccc11684db07ee 0x135407e8115063a 0x1bc01185f280f7 0xc5c0c4817701f2) (w 0x27402f80d500f2 0x135408a81130012 0x3f4014842700f6 0x75402e803509be)) (q (w 0xcbc031801e8047 0x109c02e80230052 0x8e0ea803501fa 0x9dc014c25d0139) (w 0x17613b808c806b 0x37a02fc27704d1 0xa9405c40638a36 0x14602884b080df)))))) (q (q (q (q (q (w 0x96203cc54709ad 0x149c2f2407b83ea 0x12c203ec2e7015a 0x4d4258408182ca) (w 0x21609c84b08107 0x12c2043c1310961 0x62c258405780ae 0x2660cf84b0811b)) (q (w 0x12c2050c1630961 0x674258405380a6 0x29e23484b08147 0x12c2056c3790961) (w 0x17e425840b18486 0x2de30e84b0816b 0x12c205cc3e10961 0x144425840bb84be))) (q (q (w 0x2fe2f584b0817b 0x12c2061c1450961 0xf3425840c98882 0x35e2d784b081ab) (w 0x12c206cc58d0961 0x784258402b8056 0x3d62f684b081df 0x12c204bc0970961)) (q (w 0x92c25840f782b6 0x3ee0f684b081f3 0x12c2035c06b0961 0x98425840fd839e) (w 0x4660d784b08217 0x12c208fc2990961 0x574258413184a2 0x6600c84b0826b)))) (q (q (q (w 0x12c2038c0710961 0x14cc258412f825e 0x40608084b08273 0x12c200dc01b0961) (w 0x6ec25841438292 0x1a603484b0828b 0x12c20a4c38d0961 0xf4258406d80da)) (q (w 0x52e0b384b0807b 0x12c2025c04b0961 0x13c258413f827e 0x53e31884b0809f) (w 0x12c209ec13d0961 0x76c258405b80b6 0x5560bd820882a3 0x12c208bc1170961))) (q (q (w 0xfc2584015802a 0x56600484d0807f 0x56e22c862906e1 0x57623980b70015) (w 0x45a0afc3af0349 0x18204ac0b7012a 0x1dc268406185aa 0x25203bc07d013e)) (q (w 0xb8c10b407180e2 0xcc22e81f4812b 0x244011849e8067 0x102401784d08047) (w 0xbc03881c8805f 0x124a017c4df03a2 0x137c26a802f049a 0xbe01184c70122))))) (q (q (q (q (w 0x137c03b80950909 0x27c03e80d109a2 0x10dc242407183a2 0x134426981790392) (w 0x744249840908f6 0xbc26380710122 0x8e26f80330046 0x75401183c700f5)) (q (w 0x8e04883fd0122 0x2ac0c040218042 0x27c086402f8542 0x84011825c8067) (w 0x1352010c40b0976 0x8cc01d402384ae 0x8601080908077 0x8c4097407183fa))) (q (q (w 0x87414740778042 0xc09b80db021e 0x8403b84db09aa 0x2c4071855a80f7) (w 0x1f601085e7041a 0x82048c0f10041 0x20401040958426 0x2de07f80208103)) (q (w 0x82068c0e90041 0x36c01040e381ce 0x396072802081b7 0x82070c0e10041) (w 0x37401040cf819e 0x34e069802081bb 0x82073c2070041 0x83401040e98416)))) (q (q (q (w 0x286050802081e3 0x8207fc1bd0041 0x14fc010410d8a6e 0x5862c28020822f) (w 0x820b1c21f0041 0x2ec01040b18162 0x2f605e80208177 0x82013c0270041)) (q (w 0x61c010413b8276 0x59e1c2802082cb 0x82061c0c30041 0x35401040c98192) (w 0x3be077802081ab 0x820b4c47d0041 0x96c010416b84c6 0x3d607a802082db))) (q (q (w 0x82052c0a50041 0x110c0104097812e 0x3e607c802082e3 0x8207dc0fb0041) (w 0x32c0104037806e 0x42e08580208197 0x8208cc1190041 0x1c40d6417784d6)) (q (w 0x5ee0dc802080e3 0x8208fc11f0041 0x4bc01040198032 0x4e609c8020825f) (w 0x82080c1010041 0x514010401b8036 0x5f62f38020828b 0x820a4c1490041))))))) (q (q (q (q (q (q (w 0x4cc010403d807a 0x4fe09f80208267 0x82027c04f0041 0x4010405580aa) (w 0x4f609e80208003 0x820c0c5410041 0x4dc010405b80b6 0x9c05381268043)) (q (w 0x2dc0ff817a804f 0x146c0c240a78292 0x9a203dc07b09b2 0x2de04082790102) (w 0x37a09bc27904d1 0x5ee04085a10102 0x8620c1c41d0059 0xcc409c40f381e6))) (q (q (w 0x2340a380f302ea 0x1d4098812702c2 0x3d40bb817d0552 0x8c26840758042) (w 0x36c08580ab038a 0x5a2011c0e701e2 0x642ab81670352 0x49c04680b9010e)) (q (w 0x8c04880ff0262 0x2dc03d803d0306 0x1d400c4023826e 0xac05f8051014a) (w 0x44c087811501b6 0x21e03d803d0102 0x40205bc0090281 0x7fc04e800b00a2)))) (q (q (q (w 0x2ac1de80b70ab6 0x45426b80db0056 0x21c26c8113021e 0x292011c07b0046) (w 0x10a2015c08100ea 0x4f2011c0230306 0x2940b581190462 0x20c0f240518102)) (q (w 0x86409d800b0036 0x324012816501ce 0x5c402880d101c6 0x272028c08101ae) (w 0x1442d0807584de 0x8e011807b00a3 0x4ba03dc4ef036d 0x1dc0314087836a))) (q (q (w 0x1de2ba80ba80c7 0x20400d813b0165 0x1dc05880ba8167 0x108426940b78462) (w 0x8e01180bb805a 0x12627584e50091 0x137c25d854509ad 0x35e2d0801c817f)) (q (w 0x502079c5a10321 0x40601180ff827e 0x52c00c80570041 0x414033814e8217) (w 0x40401180e50216 0xb40cb821a80cf 0x42c067815309aa 0x404011813f09a2))))) (q (q (q (q (w 0x13bc134802d80ce 0x137a016c02d00ce 0x42c27785a1047e 0x40601180670202) (w 0x41c06b801b00b5 0x38406e815d00a6 0xb40338101019e 0xb603380490046)) (q (w 0xb4028855f09a9 0x2a402b81088093 0x2f4079404d809a 0x2c02b808303e6) (w 0x13602680e101ba 0xa9c1a1841106dd 0x9bc27b81f306c2 0x138427a823309d6))) (q (q (w 0x13427c84e501de 0xb4011813f0092 0x2942dc8176805b 0x394024c0810216) (w 0x9c413480238046 0x10a2011c023005a 0x9a4011802d016e 0x8e011802d02fe)) (q (w 0x8a026c0b701e5 0x522011c02d0802 0x70a016c0810ad2 0x16419586090146) (w 0x3e404b80cb024e 0x5dc0be80210c2a 0x504058802d00fa 0x5da016c2310046)))) (q (q (q (w 0xb6016800702f6 0x1460b381a901b1 0x4e4097814d0265 0x5c04681730262) (w 0x3d40be80510032 0x8c0408021014a 0x6605080a6802f 0x7aa013c17d004d)) (q (w 0x274028c5550182 0x16840e284d10546 0x9a029c02d002e 0x2c029831b0062) (w 0x5c1b3801902c6 0x1441344019805a 0x64002855b0546 0xb40e284d1002e))) (q (q (w 0x35a00cc04d000b 0x3c2013c0050102 0x1ec00c8027010e 0x1b400e402d800a) (w 0x1ac0e281b5023e 0x3c4016803d0262 0x1400c802702fa 0x5041418352800b)) (q (w 0xc44097814307a2 0x8c1d180f90192 0x140bd805f0462 0x88c25d4019809a) (w 0x4c05980cd0392 0x48c0e680d50252 0x49a013c1730432 0x11e2016c03f0146)))))) (q (q (q (q (q (w 0xc01b4031808a 0x31a001c091024e 0xc201bc4df05aa 0xb4001816f049e) (w 0x20401380e70122 0x134415f81c509b6 0x4bc005835f038a 0x36c06880e30192)) (q (w 0xe0408019000a 0x88c094800d0179 0x712013c1c90112 0x34c2c8402d8032) (w 0x54407d80b900d6 0xb401b40318102 0x14001807706be 0xe8c0e080f88007))) (q (q (w 0x2f2016c0810192 0x12ea008c0110026 0x77c23f4013804e 0x4c24e84ad088a) (w 0x6c0e6801100de 0x6d4005812701ce 0xeb404c802d0186 0x1406880e30192)) (q (w 0x714268803d0102 0x4e00c80230006 0x254075807300b5 0x39c0558099024e) (w 0x4c03b81b50062 0x140408003007a 0x442001c1370032 0xaa002c02f0066)))) (q (q (q (w 0x4e031805f007a 0x4c031802d00bd 0x10a402682310046 0x4e07f80038006) (w 0x4c072801704d1 0x4c00b82790006 0x41a00bc00301ca 0x37400580570036)) (q (w 0x4c001814b0216 0x168400b801c8027 0x18426f40138026 0x180c0528136802f) (w 0x118c081810500ae 0x12400140198006 0x8c07280768047 0x8e00980030af6))) (q (q (w 0x64072817f04d1 0xe00180130046 0x5ac0c082310aed 0xc00a8021014a) (w 0x34400540138102 0xc00a801981c6 0x8c40f940158026 0x4c001801500ee)) (q (w 0x168403a80028027 0x20402e40038026 0x232009c00303aa 0x8e0b9801586f6) (w 0x4bc0be80f5024e 0x2d2013c0030026 0x1c02c80270146 0xc01080b102ee))))) (q (q (q (q (w 0xc0ea805d0026 0x135410e848a800f 0x8604080348027 0x49c098815f00d1) (w 0xc00380fd02fa 0x2b429d40278042 0x1c074817d0262 0x75401380210006)) (q (w 0x9e401440078006 0x6400340218102 0x9e0b985928033 0x107404e811b07c9) (w 0xd7c01380e7034e 0x32400c8145025e 0x84003800301b6 0x64136801e8033))) (q (q (w 0x7e1bd80bc8033 0x7ea00cc01900b9 0x4c1fb806f0392 0xe2009c20f039a) (w 0x71c26a84bb00de 0x95c00980e7034e 0x1024268849f0276 0x6c008812709be)) (q (w 0x32405580250016 0x36c07180d1075a 0x8400c80fd000e 0x5403b40118006) (w 0xc00380210022 0x2ac039801e8027 0x1c00880770026 0x55a009c0190006)))) (q (q (q (w 0x25407381a704da 0x3ac03484df024e 0x1dc1af8013010a 0x6407e80070022) (w 0x4601a80030042 0x127c20e845d0189 0x1408a40138976 0x2ac06980b8802b)) (q (w 0x4c0028015021e 0x75401080070022 0xff4001840b0006 0xff400140058006) (w 0x4602781d4800f 0x154097802302d9 0x14010805d027e 0x4e00181d50006))) (q (q (w 0xc00981250021 0x4d402a4011800a 0x4342474013827e 0x37c2ec83f7046a) (w 0x4fc26f84d10026 0x3dc003804b0016 0xc02a81250242 0x7540088005027e)) (q (w 0xe001840b0006 0x134416a808f093d 0x10741248002800b 0x600084da800f) (w 0x136a008c0e10015 0x4e26b8479008e 0x7ca00ac0070851 0x1c0e24019800e)))))))))) (w 0x7e00381d48037 0x8600081170209 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,131952066838671),(1,46),(2,1035945574254493778),(3,115),(4,1761313),(6,129202213937266),(7,86871888511009),(8,87421577478278),(9,1080990364070502447),(10,249),(11,9150621006132178247735),(12,183),(13,215),(14,15705260142),(15,231),(16,131952066838662),(29,282283578217572282811256856608),(33,4169428061659701960721),(56,4206091864026900660242),(60,1035894441258967062),(63,648574977700454447),(69,123709756219537),(79,132506251927705),(93,1884378),(95,9150620988536301215775),(134,10671562899),(149,33248670020594948546748430),(155,1917158),(170,131949046652975),(172,704545),(173,87349096820260003757482022),(180,129207784521867),(188,132506252435609),(226,1761394),(234,1892466),(235,30239925518358),(249,1499250),(258,136904298438801),(298,716157012946329734),(322,1022373746100854831),(330,74962256289207962059456542),(387,1035927980456935471),(388,1035945569421967374),(530,391843957598109727),(560,127004197142558),(582,87421443252359),(649,87421443227783),(664,9150593984536427307062),(781,10603585551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x7540e2801709a1 0x7cc00a84bb000e 0x1e426f4017800e 0x5400d84d10126) (w 0x8e24f84d5003e 0x12fc298803b0981 0xf1c00d84d10046 0x7c18180070006)) (q (w 0x8e00381f3002a 0x8e011801f0175 0x7a40ca806500e1 0x109418381d70256) (w 0x134400284790126 0x1c30d801b0116 0x5426f8023002e 0x7c26b812d078a))) (q (q (w 0x2ea002c0030976 0x127c003800503aa 0x562002c00703e6 0x7c00a8005017e) (w 0x4a00ac49f09aa 0x564001801f040a 0x5c00c8015013e 0x4e0038005001e)) (q (w 0x4b41c0815b0239 0x136c26b84df0086 0x5c05780070006 0x4c0ea800302aa) (w 0x541a58017013e 0x3c07680190976 0x8e1c88005000e 0x1184252812d0529)))) (q (q (q (w 0x5404f80130046 0x2400780190976 0x5c0038003000a 0x952002c01f026e) (w 0x5c086848d0022 0x1fc26b4009800a 0x2400d84d109aa 0x42004c003003e)) (q (w 0x43408381050136 0x4289400f802e 0x1400b810d0042 0x2c14281688003) (w 0x135c184800d049e 0x5c08680070976 0x1344001801f078e 0x714002800f0082))) (q (w 0x5e400e4005800e 0xc00283c70002 0x1c0f980170012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h80 h95 h96 h103 h123 h125 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1481,(R u127 (R u123 Z3051 123) 127),(R u1 Z12 1)⟩,⟨Z497,(R (R u39 Z1979 39) u167 167),Z3922,Z497⟩,⟨Z736,Z2269,Z4156,Z736⟩,⟨(R Z1155 u151 151),Z2652,(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨Z184,(R u63 Z1571 63),(R u63 (R u62 Z3127 62) 63),Z184⟩,⟨Z547,Z2057,Z3970,Z547⟩,⟨(R u82 Z906 82),Z2333,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1218,(R Z2751 u125 125),Z1218,Z1218⟩⟩,⟨⟨Z300,(R u98 Z1826 98),(R u63 Z3246 63),Z300⟩,⟨Z621,(R u98 Z2154 98),Z4044,Z621⟩,⟨(R u18 Z981 18),(R u63 (R u39 Z2396 39) 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),(R u63 Z2821 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1901 u97 97) u103 103),Z3517,(R Z405 u80 80)⟩,⟨Z658,Z2231,Z4115,Z658⟩,⟨Z1058,Z2499,Z1058,Z1058⟩,⟨(R u123 Z1383 123),Z2922,(R u123 Z1383 123),(R u123 Z1383 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1496 u95 95) u125 125),(R u127 (R u123 Z3061 123) 127),(R u65 Z28 65)⟩,⟨Z518,Z2011,Z3930,Z518⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2300 u173 173),Z4162,(R (R Z776 u95 95) u111 111)⟩,⟨Z1167,Z2679,Z1167,Z1167⟩⟩,⟨⟨Z194,(R u98 Z1735 98),(R u63 Z3138 63),Z194⟩,⟨Z555,Z2077,Z3977,Z555⟩,⟨Z917,(R u62 Z2348 62),Z917,Z917⟩,⟨Z1242,(R u62 Z2767 62),Z1242,Z1242⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z1839 98),(R u63 (R u62 Z3267 62) 63),(R u39 Z320 39)⟩,⟨Z634,(R (R Z2191 u59 59) u171 171),Z4060,Z634⟩,⟨(R u82 Z1000 82),(R u63 (R u39 Z2402 39) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2859,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1916 34),Z3641,(R u65 Z437 65)⟩,⟨Z664,Z2253,Z4122,Z664⟩,⟨Z1069,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1069,Z1069⟩,⟨Z1398,(R (R Z2938 u59 59) u185 185),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u62 Z1510 62),Z3085,(R u65 Z115 65)⟩,⟨Z530,(R u39 Z2020 39),Z3938,Z530⟩,⟨Z782,Z2311,Z782,Z782⟩,⟨(R (R Z1181 u95 95) u119 119),Z2700,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z1751 39),(R (R u62 Z3200 62) u190 190),(R u65 Z233 65)⟩,⟨Z593,Z2103,(R (R Z4019 u32 32) u96 96),Z593⟩,⟨Z949,Z2362,Z949,Z949⟩,⟨Z1264,(R (R Z2804 u114 114) u126 126),Z1264,Z1264⟩⟩,⟨⟨Z332,(R u39 Z1854 39),Z3317,Z332⟩,⟨Z648,(R u123 Z2199 123),(R (R Z4068 u32 32) u96 96),Z648⟩,⟨(R u82 Z1011 82),(R Z2460 u176 176),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,Z2901,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1942 98),Z3866,(R u65 Z449 65)⟩,⟨Z716,Z2258,Z4130,Z716⟩,⟨(R u82 Z1107 82),(R (R Z2616 u59 59) u179 179),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1430,(R u123 Z2953 123),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1552 u96 96) u126 126),(R (R Z3094 u59 59) u188 188),(R u65 Z127 65)⟩,⟨Z542,Z2053,Z3956,Z542⟩,⟨Z792,(R (R Z2326 u111 111) u125 125),Z792,Z792⟩,⟨Z1211,Z2745,Z1211,Z1211⟩⟩,⟨⟨Z275,Z1781,(R u63 Z3238 63),Z275⟩,⟨Z615,(R Z2115 u97 97),Z4032,Z615⟩,⟨Z962,(R u63 Z2385 63),Z962,Z962⟩,⟨Z1274,(R u63 (R u39 Z2814 39) 63),Z1274,Z1274⟩⟩,⟨⟨(R Z348 u103 103),Z1886,Z3469,(R Z348 u103 103)⟩,⟨Z653,(R Z2218 u111 111),(R (R Z4074 u32 32) u96 96),Z653⟩,⟨Z1051,(R (R (R Z2485 u80 80) u111 111) u128 128),Z1051,Z1051⟩,⟨Z1369,(R (R Z2909 u119 119) u128 128),Z1369,Z1369⟩⟩,⟨⟨Z486,(R u39 Z1959 39),(R (R Z3903 u32 32) u96 96),Z486⟩,⟨(R Z720 u80 80),Z2265,Z4139,(R Z720 u80 80)⟩,⟨(R u82 Z1120 82),(R u123 Z2629 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1443 u96 96),(R (R Z3017 u114 114) u126 126),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1490,(R u127 (R u123 Z3055 123) 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z498,(R (R u39 Z1982 39) u167 167),Z3923,Z498⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2276,Z4158,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1156,Z2664,Z1156,Z1156⟩⟩,⟨⟨Z185,(R u63 Z1572 63),(R u63 (R u62 Z3128 62) 63),Z185⟩,⟨Z548,Z2064,Z3972,Z548⟩,⟨(R u82 Z907 82),(R u62 Z2339 62),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1227,(R (R Z2752 u119 119) u125 125),Z1227,Z1227⟩⟩,⟨⟨Z308,(R u98 Z1836 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z308⟩,⟨Z622,(R u98 Z2160 98),Z4045,Z622⟩,⟨(R u82 Z997 82),(R u63 Z2398 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R u63 (R u39 Z2823 39) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1905,Z3559,(R u1 Z421 1)⟩,⟨Z659,Z2233,Z4118,Z659⟩,⟨Z1063,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1063,Z1063⟩,⟨(R u123 Z1387 123),(R (R Z2933 u59 59) u185 185),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1497 u95 95) u125 125),(R u127 (R u123 Z3062 123) 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z519,(R u39 Z2016 39),Z3931,Z519⟩,⟨Z778,(R Z2302 u173 173),Z4163,Z778⟩,⟨(R (R Z1177 u95 95) u119 119),Z2680,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),(R u63 Z3140 63),(R u65 Z226 65)⟩,⟨Z556,(R Z2089 u33 33),Z3978,Z556⟩,⟨Z922,Z2356,Z922,Z922⟩,⟨Z1248,(R u62 Z2768 62),Z1248,Z1248⟩⟩,⟨⟨Z328,(R u98 Z1840 98),(R u63 Z3269 63),Z328⟩,⟨Z645,(R (R Z2193 u59 59) u171 171),Z4061,Z645⟩,⟨(R u82 Z1007 82),Z2435,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),(R Z2883 u184 184),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1932 98),Z3670,(R u65 Z443 65)⟩,⟨Z666,Z2254,Z4124,Z666⟩,⟨(R Z1074 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1404,(R u123 Z2941 123),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1532,Z3087,(R u65 Z117 65)⟩,⟨Z531,(R u39 Z2021 39),(R (R Z3946 u32 32) u96 96),Z531⟩,⟨Z784,(R (R Z2323 u111 111) u125 125),Z784,Z784⟩,⟨Z1182,Z2709,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1763 39),(R u63 Z3234 63),(R u65 Z237 65)⟩,⟨(R Z612 u80 80),Z2109,Z4023,(R Z612 u80 80)⟩,⟨Z950,Z2364,Z950,Z950⟩,⟨Z1267,(R (R Z2805 u114 114) u126 126),Z1267,Z1267⟩⟩,⟨⟨Z334,(R u39 Z1866 39),Z3324,Z334⟩,⟨Z650,(R u123 Z2204 123),(R (R Z4069 u32 32) u96 96),Z650⟩,⟨Z1021,(R (R Z2482 u111 111) u128 128),Z1021,Z1021⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2906 u119 119) u128 128),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1943 98),Z3895,(R u65 Z450 65)⟩,⟨Z717,Z2259,Z4131,Z717⟩,⟨(R u82 Z1113 82),(R (R Z2619 u59 59) u179 179),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1436,Z2958,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1566 63),(R (R Z3096 u59 59) u188 188),(R u65 Z128 65)⟩,⟨Z543,Z2054,Z3959,Z543⟩,⟨Z795,(R (R Z2328 u111 111) u125 125),Z795,Z795⟩,⟨Z1212,(R (R Z2747 u119 119) u125 125),Z1212,Z1212⟩⟩,⟨⟨Z287,(R (R Z1794 u97 97) u103 103),(R u63 Z3239 63),Z287⟩,⟨(R Z616 u80 80),(R u34 Z2119 34),(R (R Z4035 u32 32) u96 96),(R Z616 u80 80)⟩,⟨Z963,(R u63 Z2388 63),Z963,Z963⟩,⟨Z1277,(R u63 Z2815 63),Z1277,Z1277⟩⟩,⟨⟨(R Z400 u80 80),Z1888,Z3488,(R Z400 u80 80)⟩,⟨Z654,Z2223,(R (R Z4075 u32 32) u96 96),Z654⟩,⟨Z1052,(R (R (R Z2486 u80 80) u111 111) u128 128),Z1052,Z1052⟩,⟨(R u123 Z1371 123),(R (R Z2910 u119 119) u128 128),(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩,⟨⟨Z488,(R u39 Z1961 39),Z3916,Z488⟩,⟨(R Z721 u80 80),Z2266,Z4153,(R Z721 u80 80)⟩,⟨Z1129,(R u123 Z2635 123),Z1129,Z1129⟩,⟨(R Z1445 u96 96),(R u127 (R u123 Z3045 123) 127),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1494 u95 95),(R u127 (R u123 Z3056 123) 127),(R u65 Z24 65)⟩,⟨(R Z510 u66 66),(R (R u39 Z1983 39) u167 167),(R (R Z3925 u32 32) u96 96),(R Z510 u66 66)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z2297 u173 173),Z4159,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1158,Z2665,Z1158,Z1158⟩⟩,⟨⟨Z186,(R u63 Z1573 63),(R u63 Z3136 63),Z186⟩,⟨Z550,Z2065,Z3975,Z550⟩,⟨(R u82 Z910 82),(R u62 Z2341 62),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1234 u96 96),Z2753,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u39 Z309 39),(R u98 Z1837 98),(R u63 (R u62 Z3265 62) 63),(R u39 Z309 39)⟩,⟨Z628,(R u98 Z2161 98),Z4048,Z628⟩,⟨(R u82 Z998 82),(R u63 (R u39 Z2399 39) 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2824 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1906 34),Z3613,(R u1 Z426 1)⟩,⟨Z660,Z2242,Z4119,Z660⟩,⟨Z1064,Z2525,Z1064,Z1064⟩,⟨(R Z1388 u95 95),(R (R Z2934 u59 59) u185 185),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1499 u95 95) u125 125),(R u127 (R u123 Z3063 123) 127),Z88⟩,⟨Z522,(R u39 Z2018 39),Z3934,Z522⟩,⟨Z779,Z2307,Z779,Z779⟩,⟨(R (R Z1179 u95 95) u119 119),Z2692,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),(R (R u62 Z3198 62) u190 190),(R u65 Z231 65)⟩,⟨Z557,Z2094,Z3979,Z557⟩,⟨Z935,Z2357,Z935,Z935⟩,⟨(R Z1260 u17 17),Z2782,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z329,Z1850,(R u63 Z3270 63),Z329⟩,⟨Z646,(R (R Z2195 u59 59) u171 171),Z4062,Z646⟩,⟨(R u82 Z1009 82),(R Z2458 u176 176),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),(R Z2884 u184 184),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1936 98),Z3697,(R u65 Z446 65)⟩,⟨Z671,Z2255,Z4127,Z671⟩,⟨(R u18 Z1077 18),Z2594,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1423,(R u123 Z2942 123),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1534,(R (R Z3092 u59 59) u188 188),(R u65 Z125 65)⟩,⟨Z539,Z2051,Z3951,Z539⟩,⟨Z786,(R Z2324 u111 111),Z786,Z786⟩,⟨Z1185,(R Z2726 u181 181),Z1185,Z1185⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1764 39),(R u63 Z3235 63),(R u65 Z238 65)⟩,⟨(R Z613 u80 80),(R Z2112 u97 97),Z4028,(R Z613 u80 80)⟩,⟨Z960,Z2368,Z960,Z960⟩,⟨Z1268,(R u63 Z2808 63),Z1268,Z1268⟩⟩,⟨⟨Z340,(R u39 Z1867 39),Z3327,Z340⟩,⟨Z651,(R u123 Z2210 123),(R (R Z4070 u32 32) u96 96),Z651⟩,⟨Z1023,(R (R Z2483 u80 80) u111 111),Z1023,Z1023⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2907 u119 119) u128 128),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1944 98),Z3896,(R u65 Z452 65)⟩,⟨(R Z718 u80 80),Z2261,Z4135,(R Z718 u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z2620 u59 59) u179 179),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1440,(R Z2963 u125 125),Z1440,Z1440⟩⟩⟩,⟨⟨⟨Z172,(R u63 Z1568 63),(R u63 (R u62 Z3125 62) 63),Z172⟩,⟨Z544,Z2055,Z3964,Z544⟩,⟨(R Z803 u32 32),Z2329,(R Z803 u32 32),(R Z803 u32 32)⟩,⟨Z1214,(R (R Z2748 u119 119) u125 125),Z1214,Z1214⟩⟩,⟨⟨Z288,(R (R Z1795 u97 97) u103 103),(R u63 Z3240 63),Z288⟩,⟨(R Z617 u80 80),(R u98 Z2145 98),Z4039,(R Z617 u80 80)⟩,⟨(R Z966 u81 81),(R u63 (R u39 Z2390 39) 63),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1280,(R u63 Z2817 63),Z1280,Z1280⟩⟩,⟨⟨(R Z401 u80 80),Z1898,Z3493,(R Z401 u80 80)⟩,⟨Z656,Z2229,(R (R Z4076 u32 32) u96 96),Z656⟩,⟨Z1053,(R (R Z2487 u80 80) u128 128),Z1053,Z1053⟩,⟨(R u123 Z1376 123),Z2912,(R u123 Z1376 123),(R u123 Z1376 123)⟩⟩,⟨⟨Z489,(R u39 Z1964 39),Z3918,Z489⟩,⟨Z724,Z2267,Z4154,Z724⟩,⟨(R Z1153 u151 151),(R Z2643 u119 119),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1447,(R u127 (R u123 Z3049 123) 127),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u95 95) u125 125),(R u127 (R u123 Z3057 123) 127),(R u65 Z25 65)⟩,⟨Z512,(R (R u39 Z1984 39) u167 167),Z3929,Z512⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z2299 u173 173),Z4160,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1161,Z2678,Z1161,Z1161⟩⟩,⟨⟨(R Z190 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3137 63),(R Z190 u66 66)⟩,⟨Z551,Z2076,Z3976,Z551⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u62 Z2345 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R u62 Z2755 62),Z1235,Z1235⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1838 98),(R u63 (R u62 Z3266 62) 63),(R u39 Z310 39)⟩,⟨Z633,Z2170,(R (R Z4050 u32 32) u96 96),Z633⟩,⟨(R u82 Z999 82),(R u63 Z2401 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),(R u63 (R u39 Z2826 39) 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1910 34),Z3632,(R u65 Z434 65)⟩,⟨Z663,Z2250,Z4121,Z663⟩,⟨Z1065,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1065,Z1065⟩,⟨Z1394,(R (R Z2935 u59 59) u185 185),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,(R u123 Z3068 123),(R u1 Z99 1)⟩,⟨Z525,(R u39 Z2019 39),Z3935,Z525⟩,⟨Z781,Z2309,Z781,Z781⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2697 u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u62 Z3199 62) u190 190),(R u65 Z232 65)⟩,⟨Z565,Z2097,Z4017,Z565⟩,⟨Z948,Z2359,Z948,Z948⟩,⟨Z1262,Z2783,Z1262,Z1262⟩⟩,⟨⟨Z331,Z1852,(R u63 Z3272 63),Z331⟩,⟨Z647,(R (R Z2196 u59 59) u171 171),Z4063,Z647⟩,⟨(R u82 Z1010 82),(R Z2459 u176 176),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),Z2898,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1937 98),Z3765,(R u65 Z447 65)⟩,⟨Z715,Z2256,Z4128,Z715⟩,⟨(R u82 Z1103 82),(R (R Z2615 u59 59) u179 179),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1428,(R u123 Z2952 123),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1548 u96 96) u126 126),(R (R Z3093 u59 59) u188 188),(R u65 Z126 65)⟩,⟨Z541,Z2052,Z3952,Z541⟩,⟨Z790,(R (R Z2325 u111 111) u125 125),Z790,Z790⟩,⟨Z1192,Z2736,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z239 65),Z1780,(R u63 Z3236 63),(R u65 Z239 65)⟩,⟨(R Z614 u80 80),(R Z2114 u97 97),Z4030,(R Z614 u80 80)⟩,⟨Z961,Z2370,Z961,Z961⟩,⟨Z1273,(R u63 Z2811 63),Z1273,Z1273⟩⟩,⟨⟨Z343,(R Z1877 u33 33),Z3328,Z343⟩,⟨Z652,(R u123 Z2212 123),(R (R Z4073 u32 32) u96 96),Z652⟩,⟨(R Z1048 u17 17),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2908 u119 119),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨Z455,(R u98 Z1948 98),Z3897,Z455⟩,⟨(R Z719 u80 80),Z2262,Z4136,(R Z719 u80 80)⟩,⟨(R u82 Z1119 82),Z2624,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z1442 u96 96),(R u62 Z2966 62),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨Z176,(R u63 Z1569 63),(R u63 (R u62 Z3126 62) 63),Z176⟩,⟨Z546,Z2056,(R (R Z3966 u32 32) u96 96),Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 Z2332 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1215,(R (R Z2750 u119 119) u125 125),Z1215,Z1215⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1810 34),(R u63 Z3245 63),(R Z296 u66 66)⟩,⟨Z618,(R u98 Z2148 98),Z4041,Z618⟩,⟨(R Z967 u81 81),(R u63 Z2394 63),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1285 u81 81),(R u63 (R u39 Z2820 39) 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1900 u97 97) u103 103),Z3496,(R Z403 u80 80)⟩,⟨Z657,Z2230,(R (R Z4077 u32 32) u96 96),Z657⟩,⟨Z1057,Z2488,Z1057,Z1057⟩,⟨(R u123 Z1382 123),Z2920,(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩,⟨⟨Z491,(R u39 Z1970 39),Z3919,Z491⟩,⟨Z726,Z2268,Z4155,Z726⟩,⟨(R Z1154 u151 151),Z2647,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1470 u157 157),(R u127 (R u123 Z3050 123) 127),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
