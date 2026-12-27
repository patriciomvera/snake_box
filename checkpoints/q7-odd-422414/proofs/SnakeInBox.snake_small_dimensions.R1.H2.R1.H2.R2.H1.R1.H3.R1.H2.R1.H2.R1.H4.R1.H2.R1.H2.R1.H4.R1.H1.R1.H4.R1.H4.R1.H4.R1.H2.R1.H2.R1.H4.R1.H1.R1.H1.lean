import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 7852171315) (lf 1925227) (lf 138548129792016)) (node (lf 88520417992841) (lf 47834058006599) (lf 139104664576213) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 1728595) (lf 3391773) (lf 131955220676686)) (node (lf 7046897705) (lf 139103053766861) (lf 3490139) (lf 7046897705))) (node (node (lf 2617434119) (lf 1515577) (lf 68726792478765) (lf 10469228572)) (node (lf 10403111059) (lf 1663051) (lf 843863) (lf 15704342574)) (node (lf 35736342749201) (lf 14832804051) (lf 3244331) (lf 15369715802)) (node (lf 129204227498123) (lf 6510321697) (lf 3359083) (lf 129204227498123))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 1974385) (lf 376862)) (node (lf 10268893319) (lf 1053955576194228362) (lf 1711436585663037532) (lf 16241279034)) (node (lf 417827) (lf 66526963769417) (lf 3277117) (lf 15704342629)) (node (lf 11879686285) (lf 860261) (lf 3309941) (lf 11879686285))) (node (node (lf 95118293082253) (lf 1441187618913452080) (lf 134706483716307) (lf 1335342)) (node (lf 32437673615371) (lf 1504245711217672206) (lf 3260675) (lf 704579)) (node (lf 1876149) (lf 53332555816989) (lf 3162443) (lf 136355146301546)) (node (lf 62125695688721) (lf 127558852591782) (lf 83572547584016) (lf 62125695688721)))) (node (node (node (lf 9518817198302440800262) (lf 4094074901) (lf 1630362445917274154) (lf 10201022488)) (node (lf 792721505079378060) (lf 113812943986823) (lf 139104933028021) (lf 16644333688)) (node (lf 17044242358287) (lf 102158438002440724053245970) (lf 3473695) (lf 14630469718)) (node (lf 15637749927) (lf 123709890928797) (lf 3375457) (lf 15637749927))) (node (node (lf 10134610055) (lf 66524816023593) (lf 132507057873101) (lf 113260167282716)) (node (lf 7748434236364146507923) (lf 99740291179273090748661770) (lf 8121131097) (lf 16912449582)) (node (lf 35736342732817) (lf 5973401683) (lf 3506479) (lf 133055537627226)) (node (lf 4094009387) (lf 15101296800) (lf 3539307) (lf 4094009387))) (node (node (lf 5033385995) (lf 35738222026781) (lf 132506990739632) (lf 13825064990)) (node (lf 6789122479188201341064) (lf 6241755211) (lf 14020088509751603462204) (lf 13825065024)) (node (lf 1466531) (lf 1558296054712582170) (lf 3408193) (lf 16242221170)) (node (lf 15906218125) (lf 1908965) (lf 3309943) (lf 15906218125))) (node (node (lf 25840603766799) (lf 581699) (lf 134156727894226) (lf 1335363)) (node (lf 85232590957988797898440714) (lf 113813011087502) (lf 3482023) (lf 15704342595)) (node (lf 56628003266567) (lf 68725987057749) (lf 3359055) (lf 138554572243056)) (node (lf 97318323159184) (lf 108807456308923179341512744) (lf 9664151568) (lf 97318323159184)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 129758144512202) (lf 119856968712216)) (node (lf 1812127763) (lf 126457260597382) (lf 9150688575524852891828) (lf 524334)) (node (lf 1288046537603203086) (lf 119860996235410) (lf 3195173) (lf 15435874390)) (node (lf 15637749897) (lf 139103053717661) (lf 3514795) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 12416524441) (lf 130307900154029) (lf 126454307012636)) (node (lf 1237015) (lf 113813212455051) (lf 13872496542763149099064) (lf 704570)) (node (lf 88521223381137) (lf 12617969311018801217558) (lf 3309875) (lf 126458870415456)) (node (lf 7315267629) (lf 15101296800) (lf 3285391) (lf 7315267629))) (node (node (lf 13624270987) (lf 68723839311917) (lf 1990771) (lf 827422)) (node (lf 1269787) (lf 14832738507) (lf 139104597409980) (lf 1876032)) (node (lf 10773348927599370633250) (lf 120960977617098) (lf 3522881) (lf 16913309820)) (node (lf 1360113478899384334) (lf 7047274535) (lf 3187075) (lf 1360113478899384334))) (node (node (lf 43433863667727) (lf 11953940565911115726914) (lf 133605831098546) (lf 15033172003)) (node (lf 119857170497674) (lf 7583948873) (lf 3211535) (lf 16912449603)) (node (lf 15503515783) (lf 68725987057693) (lf 3342675) (lf 15503515783)) (node (lf 11289920812058490978322) (lf 132506789404841) (lf 119856431841296) (lf 11289920812058490978322)))) (node (node (node (lf 1105927) (lf 1515687) (lf 1941613) (lf 131951596797976)) (node (lf 5570256915) (lf 15638012103) (lf 991335) (lf 14630469678)) (node (lf 35736342749213) (lf 7852433491) (lf 3326245) (lf 16643981398)) (node (lf 32438747488267) (lf 9298154428528259072156) (lf 3178857) (lf 32438747488267))) (node (node (lf 92919001391241) (lf 33539064422427) (lf 139104127393965) (lf 136349911810076)) (node (lf 47830836371475) (lf 120410416439435) (lf 16712106168) (lf 1876026)) (node (lf 88521156264080) (lf 66526963769431) (lf 3391803) (lf 136354475212896)) (node (lf 12684992683) (lf 1053968771944571042) (lf 3482023) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 139100905906333) (lf 7718330451) (lf 16107044894)) (node (lf 32437539397651) (lf 14832738445) (lf 3162371) (lf 16241279040)) (node (lf 1482921) (lf 1810525) (lf 3227973) (lf 136354877866086)) (node (lf 35737416622121) (lf 128108608643239) (lf 3416479) (lf 35737416622121))) (node (node (lf 79174434898054) (lf 1745101) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 85837127663781805736280076) (lf 7584096333) (lf 3522841) (lf 13825253454)) (node (lf 3825541159) (lf 139103322218715) (lf 3539287) (lf 3825541159)) (node (lf 1089970077883973778) (lf 136905372803241) (lf 128652524994576) (lf 1089970077883973778))))) (node (node (node (node (lf 155655) (lf 4094107701) (lf 59930564976683) (lf 85772107743256)) (node (lf 97317584773263) (lf 47834057990151) (lf 139104664576181) (lf 16241279011)) (node (lf 8117414157133615939724) (lf 50033618231379) (lf 3359007) (lf 133054732320846)) (node (lf 11879653543) (lf 121510733389981) (lf 3539291) (lf 11879653543))) (node (node (lf 9597689991) (lf 35737953542169) (lf 110016824868412175078228012) (lf 10469359644)) (node (lf 12013756563) (lf 58829979639883) (lf 1684412238985478230) (lf 16107044910)) (node (lf 53328528793617) (lf 16443416787) (lf 3359023) (lf 126458467762266)) (node (lf 94569476931722) (lf 6510288929) (lf 3391851) (lf 94569476931722))) (node (node (lf 1812062219) (lf 1548349) (lf 1657386792527921200) (lf 475166)) (node (lf 84628054252200188107210772) (lf 1053962173263995018) (lf 1711436585663037500) (lf 16643981370)) (node (lf 811043) (lf 1794139) (lf 3309885) (lf 16107044965)) (node (lf 15906250925) (lf 893029) (lf 3342709) (lf 15906250925))) (node (node (lf 112710479126669) (lf 1441187618913452064) (lf 134706483716275) (lf 475171)) (node (lf 50031738740763) (lf 13893189830) (lf 3293443) (lf 14630469699)) (node (lf 1026919682631073954) (lf 68725718605909) (lf 3195211) (lf 138554169589866)) (node (lf 62126769446929) (lf 127008761233574) (lf 85771570872336) (lf 62126769446929)))) (node (node (node (lf 1138823) (lf 12685058227) (lf 1630361895557480490) (lf 10201071640)) (node (lf 792721505079361672) (lf 127007083520135) (lf 136905641074869) (lf 16912449571)) (node (lf 1288047087694594070) (lf 133605361361107) (lf 3490079) (lf 15033172054)) (node (lf 12416589993) (lf 139103322218701) (lf 3408225) (lf 12416589993))) (node (node (lf 11208351879) (lf 66524816023577) (lf 132507057873069) (lf 10469687324)) (node (lf 86321931657363) (lf 99740291233316286277107722) (lf 8121131065) (lf 524346)) (node (lf 53330676293661) (lf 5973401623) (lf 3522863) (lf 136354072559706)) (node (lf 7315234859) (lf 15101296800) (lf 3244397) (lf 7315234859))) (node (node (lf 11476770955) (lf 68723839311931) (lf 16175169712) (lf 704542)) (node (lf 828750302635278484) (lf 7315497035) (lf 139104664527069) (lf 704576)) (node (lf 1859747) (lf 1558295504352788506) (lf 3440961) (lf 16643981413)) (node (lf 26941189349391) (lf 1941733) (lf 3342711) (lf 26941189349391))) (node (node (lf 43433863553039) (lf 614467) (lf 134156727894194) (lf 13825761358)) (node (lf 120407060603027) (lf 6510207053) (lf 3514795) (lf 16107044931)) (node (lf 10847144904496058220550) (lf 53332555767837) (lf 3408207) (lf 136355683172466)) (node (lf 131953275011216) (lf 108807751456828358694338600) (lf 9664200720) (lf 131953275011216)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 129758144512170) (lf 123155503644696)) (node (lf 3422740499) (lf 1646665) (lf 9298262528114529304756) (lf 548910)) (node (lf 1318945) (lf 133055135768722) (lf 3227941) (lf 15704342614)) (node (lf 8560118009301034123400) (lf 139103053652125) (lf 3539297) (lf 8560118009301034123400))) (node (node (lf 13745036271623) (lf 16711622825) (lf 139104396091597) (lf 128653330300956)) (node (lf 17044108140563) (lf 129207314784459) (lf 136905641238713) (lf 14630469690)) (node (lf 123705863938201) (lf 53332287348821) (lf 3326259) (lf 128657893703776)) (node (lf 7315365933) (lf 1859683) (lf 3375473) (lf 7315365933))) (node (node (lf 11476885643) (lf 68723839311901) (lf 7852679251) (lf 1875998)) (node (lf 17044376608779) (lf 15906480331) (lf 139104597278908) (lf 15435874368)) (node (lf 1417379) (lf 120960977617050) (lf 3547567) (lf 128658296356966)) (node (lf 1360112928808026126) (lf 6913024039) (lf 3219847) (lf 1360112928808026126))) (node (node (lf 81605370651179753903570950) (lf 1679561) (lf 2007157) (lf 15033720928)) (node (lf 1286173) (lf 7584096335) (lf 3244303) (lf 13825130574)) (node (lf 1035920284480454790) (lf 105180088500219139439820828) (lf 3359063) (lf 1035920284480454790)) (node (lf 16308936883) (lf 136904835915977) (lf 123154966773776) (lf 16308936883)))) (node (node (node (lf 1006706695) (lf 1466535) (lf 68727060930667) (lf 133051108442136)) (node (lf 5570453523) (lf 13490512009) (lf 991319) (lf 15033172014)) (node (lf 53328528793629) (lf 5973385237) (lf 3162407) (lf 16912449622)) (node (lf 58827831894059) (lf 9298167940976408625308) (lf 3211625) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 47830836371463) (lf 129206509461643) (lf 16712007864) (lf 15435874362)) (node (lf 123156108083344) (lf 53332287348761) (lf 3473723) (lf 138553498501216)) (node (lf 11611234445) (lf 1089997568963535010) (lf 3506545) (lf 11611234445))) (node (node (lf 9887797121271134789642) (lf 103915929829532) (lf 7718330419) (lf 16241279006)) (node (lf 50031738724379) (lf 1062970472097464460) (lf 3187075) (lf 16643981376)) (node (lf 1876137) (lf 53332555817045) (lf 3293509) (lf 138553901154406)) (node (lf 62125695688745) (lf 127008828350631) (lf 3506557) (lf 62125695688745))) (node (node (lf 113259295359110) (lf 1876181) (lf 139104933028083) (lf 15436374118)) (node (lf 88521223397525) (lf 7583932433) (lf 3244315) (lf 15369617486)) (node (lf 7046766631) (lf 123709890977949) (lf 3359067) (lf 7046766631)) (node (lf 1482805) (lf 132506789159081) (lf 131951059927056) (lf 1482805))))) (node (node (node (node (lf 548871) (lf 3825639445) (lf 1630362445917470794) (lf 10200793112)) (node (lf 720655664502898824) (lf 98531217785703672605851654) (lf 134706483601589) (lf 16241680498)) (node (lf 8117414155484147122316) (lf 47834460741651) (lf 3408159) (lf 136353267253326)) (node (lf 12416524455) (lf 139103053766813) (lf 3244381) (lf 12416524455))) (node (node (lf 11208302727) (lf 66524816023605) (lf 110016824881924623227781164) (lf 10469457948)) (node (lf 14161240211) (lf 58829174300683) (lf 2039929) (lf 16241279022)) (node (lf 53330676293663) (lf 14295916693) (lf 3408175) (lf 128657491050586)) (node (lf 1417261) (lf 1585320401323098144) (lf 3457387) (lf 1417261))) (node (node (lf 2885804043) (lf 35738222026805) (lf 16175169768) (lf 524318)) (node (lf 84628054252200188107210760) (lf 1679437) (lf 1711436585662906428) (lf 16912449594)) (node (lf 1368227) (lf 1558296054712647754) (lf 3350935) (lf 16108003440)) (node (lf 12684992653) (lf 958565) (lf 3252619) (lf 12684992653))) (node (node (lf 112711552966797) (lf 1441187618913386528) (lf 134706483585203) (lf 1335354)) (node (lf 50031738707987) (lf 13893189774) (lf 3326211) (lf 15033172035)) (node (lf 1368103) (lf 68725718605901) (lf 3244363) (lf 133057014022256)) (node (lf 132503030833297) (lf 1908841) (lf 9663922192) (lf 132503030833297)))) (node (node (node (lf 1204359) (lf 16443154611) (lf 130307900334283) (lf 113259898847256)) (node (lf 1204243) (lf 127007486173319) (lf 139104664330421) (lf 16912769148)) (node (lf 1288047087694594062) (lf 133604958691475) (lf 3522847) (lf 827478)) (node (lf 15637815465) (lf 123709890863261) (lf 3473761) (lf 15637815465))) (node (node (lf 13355835527) (lf 11511308765289616048152) (lf 139104127639757) (lf 119857237147676)) (node (lf 117108525703317) (lf 120410416455883) (lf 8121032761) (lf 548922)) (node (lf 53330676293657) (lf 5839151127) (lf 3162419) (lf 138553095848026)) (node (lf 4094042157) (lf 15101296800) (lf 3309933) (lf 4094042157))) (node (node (lf 10403045515) (lf 68723570860061) (lf 16175136944) (lf 14630469662)) (node (lf 828746454143238280) (lf 630797) (lf 139104664527037) (lf 14630469696)) (node (lf 368681) (lf 121510733439179) (lf 3473729) (lf 16644874360)) (node (lf 1360113478899417126) (lf 2007269) (lf 3424633) (lf 1360113478899417126))) (node (node (lf 25840603750411) (lf 680003) (lf 134156727763122) (lf 704547)) (node (lf 120407060603019) (lf 7583948877) (lf 3547567) (lf 16241279043)) (node (lf 11342766215) (lf 68725987057741) (lf 3457359) (lf 138554706460786)) (node (lf 131953274978448) (lf 136905372803303) (lf 113259361976336) (lf 131953274978448)))) (node (node (node (lf 1335443) (lf 1515699) (lf 129758144315562) (lf 15369175064)) (node (lf 5570224147) (lf 729161) (lf 9298276040562678857908) (lf 13825065006)) (node (lf 18144022470681) (lf 1744981) (lf 3260709) (lf 16107044950)) (node (lf 1400875) (lf 9298167940976811344076) (lf 3309923) (lf 1400875))) (node (node (lf 84122371432583) (lf 16711622809) (lf 139104396091565) (lf 131951865233436)) (node (lf 17044108140551) (lf 120410282221707) (lf 16712106216) (lf 15033172026)) (node (lf 123705863938193) (lf 48934106603545) (lf 3211577) (lf 131956428636256)) (node (lf 7315234829) (lf 106994141352965631956762658) (lf 3408241) (lf 7315234829))) (node (node (lf 13624369291) (lf 95509714816837451367415836) (lf 7852679219) (lf 15435874334)) (node (lf 32437673631771) (lf 13758980237) (lf 139104060407996) (lf 15704342592)) (node (lf 1482915) (lf 120960977551514) (lf 3178821) (lf 131956831289446)) (node (lf 1450033) (lf 6912794663) (lf 3375485) (lf 1450033))) (node (node (lf 113809185431691) (lf 1745097) (lf 68727597867123) (lf 1335397)) (node (lf 51131384569883) (lf 6510206993) (lf 3457297) (lf 119860592590926)) (node (lf 1384489) (lf 123709890978005) (lf 3424599) (lf 1384489)) (node (lf 133602810945683) (lf 136904835915945) (lf 15369109520) (lf 133602810945683)))) (node (node (node (lf 1543626759) (lf 1466519) (lf 62129722712141) (lf 136349643374616)) (node (lf 10403094675) (lf 15638012041) (lf 942183) (lf 1876014)) (node (lf 35736342749209) (lf 7852499029) (lf 3211559) (lf 123159932829786)) (node (lf 58827831861259) (lf 1843297) (lf 3309929) (lf 58827831861259))) (node (node (lf 756688309946753158) (lf 1414163272303001626) (lf 9298226494919463764140) (lf 286750)) (node (lf 10256777027746147745798) (lf 129207314768011) (lf 2072701) (lf 15704342586)) (node (lf 319523) (lf 48934106505241) (lf 3506491) (lf 15435874405)) (node (lf 15906218155) (lf 1089999767986790562) (lf 3539313) (lf 15906218155))) (node (node (lf 86321394720907) (lf 138551150149804) (lf 7718199347) (lf 16643981342)) (node (lf 32437673615379) (lf 1695823) (lf 3195139) (lf 16912449600)) (node (lf 1482925) (lf 53332555817037) (lf 3342661) (lf 131957099724906)) (node (lf 35737416622097) (lf 127558852821190) (lf 3539325) (lf 35737416622097))) (node (node (lf 1187857) (lf 125358554317000) (lf 136905641320661) (lf 15704809578)) (node (lf 121506840682645) (lf 7584096329) (lf 3277083) (lf 126457662455886)) (node (lf 3825606697) (lf 139103053766869) (lf 3391835) (lf 3825606697)) (node (lf 3825639475) (lf 8855486620552901755048) (lf 133050571571216) (lf 3825639475))))) (node (node (node (node (lf 155659) (lf 7852204085) (lf 1630362445917470762) (lf 10200924184)) (node (lf 792713258540826760) (lf 127007486189767) (lf 139104933028053) (lf 16643981347)) (node (lf 8117414157133615890572) (lf 50033618214931) (lf 3440927) (lf 138552290541646)) (node (lf 11342766217) (lf 139103322218709) (lf 3318163) (lf 11342766217))) (node (node (lf 13355786375) (lf 35737953443865) (lf 139104396091627) (lf 10469507100)) (node (lf 14161436819) (lf 99739700883462732043010058) (lf 8121131113) (lf 16643981358)) (node (lf 35736342732825) (lf 16443482325) (lf 3457327) (lf 131956025983066)) (node (lf 3288703019) (lf 1843420) (lf 3506539) (lf 3288703019))) (node (node (lf 2885902347) (lf 35738222026797) (lf 132506990739632) (lf 548894)) (node (lf 101715631349897) (lf 630859) (lf 1711436585126035516) (lf 548928)) (node (lf 1400995) (lf 1558296054712647706) (lf 3375425) (lf 16241279077)) (node (lf 15906349229) (lf 1876195) (lf 3277175) (lf 15906349229))) (node (node (lf 1171471) (lf 1441187618644951072) (lf 133605898215603) (lf 1335360)) (node (lf 50031738707979) (lf 13893157006) (lf 3350935) (lf 15435874371)) (node (lf 56628003282983) (lf 68725718605853) (lf 3342667) (lf 136355548954736)) (node (lf 132503030800529) (lf 66528037642281) (lf 9664053264) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 130307900137643) (lf 10201251864)) (node (lf 1812111379) (lf 113263121064070) (lf 9298276040563618513076) (lf 475182)) (node (lf 1288047087694561294) (lf 133605361344659) (lf 3178789) (lf 1876054)) (node (lf 15637881001) (lf 139103322218653) (lf 3490145) (lf 15637881001))) (node (node (lf 13356032135) (lf 16711622837) (lf 139104127639725) (lf 123155772080156)) (node (lf 954862087519248530) (lf 129206509478091) (lf 8120901689) (lf 13825065018)) (node (lf 53330676293649) (lf 5839052823) (lf 3195187) (lf 15033213024)) (node (lf 3288702989) (lf 1843360) (lf 3342701) (lf 3288702989))) (node (node (lf 11476787339) (lf 68723839311925) (lf 132506990739632) (lf 15033171998)) (node (lf 828750302635278472) (lf 7315628109) (lf 139104597410012) (lf 15033172032)) (node (lf 434217) (lf 120410684874907) (lf 3506497) (lf 16912449637)) (node (lf 1360113478899417102) (lf 1892455) (lf 3449251) (lf 1360113478899417102))) (node (node (lf 25840603750407) (lf 811075) (lf 1099011914909499570) (lf 1335382)) (node (lf 85772310036618) (lf 6510207049) (lf 3293453) (lf 16643981379)) (node (lf 15503532199) (lf 53332555702301) (lf 3539279) (lf 138555109113976)) (node (lf 1466419) (lf 132506789404873) (lf 9664380944) (lf 1466419)))) (node (node (node (lf 89070240874630) (lf 12416606375) (lf 129207784521898) (lf 126454038577176)) (node (lf 3422773267) (lf 860233) (lf 991347) (lf 704558)) (node (lf 18144022470673) (lf 6241820755) (lf 3309861) (lf 16241279062)) (node (lf 32438747504683) (lf 8265136760400524181660) (lf 3342691) (lf 32438747504683))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 132507057627309) (lf 133051376877596)) (node (lf 47830836387863) (lf 129207314800843) (lf 136905574121656) (lf 827450)) (node (lf 123705863905425) (lf 53332287348809) (lf 3359035) (lf 133055940280416)) (node (lf 11879686315) (lf 133606435250403) (lf 3457393) (lf 11879686315))) (node (node (lf 13624500363) (lf 139100905971869) (lf 64329148424243) (lf 15704342558)) (node (lf 50029859676187) (lf 15906611405) (lf 1139544861982818492) (lf 16107044928)) (node (lf 1417385) (lf 120410617757850) (lf 3195205) (lf 133056342933606)) (node (lf 35737416622125) (lf 128108608643271) (lf 3391869) (lf 35737416622125))) (node (node (lf 113809185431687) (lf 1876169) (lf 68727597867061) (lf 1876131)) (node (lf 85837127663781805736280084) (lf 7583948817) (lf 3277079) (lf 123159127523406)) (node (lf 3288670247) (lf 123709890977997) (lf 3473751) (lf 3288670247)) (node (lf 16308920467) (lf 136905372803273) (lf 126453501706256) (lf 16308920467)))) (node (node (node (lf 2617368583) (lf 101167016493206) (lf 62129722712109) (lf 138548666662936)) (node (lf 14161191059) (lf 127556839325832) (lf 942167) (lf 15435874350)) (node (lf 53328528793625) (lf 7852433429) (lf 3309863) (lf 14630559834)) (node (lf 90068884532266470469812234) (lf 6510321753) (lf 3342697) (lf 90068884532266470469812234))) (node (node (lf 900812294652502150) (lf 1414163272302936090) (lf 9298240007367613317292) (lf 1335326)) (node (lf 10268893331) (lf 981897982156300426) (lf 68726792364093) (lf 16107044922)) (node (lf 352291) (lf 66526963769429) (lf 3522875) (lf 15436914790)) (node (lf 12685025453) (lf 827491) (lf 3277173) (lf 12685025453))) (node (node (lf 112709673787531) (lf 35738222010417) (lf 63228563054643) (lf 16912449566)) (node (lf 50029859659795) (lf 5302214671) (lf 3227907) (lf 13825065027)) (node (lf 1876141) (lf 68725987057755) (lf 3293511) (lf 133056611369066)) (node (lf 62126769446959) (lf 127558852821158) (lf 3383707) (lf 62126769446959))) (node (node (lf 82208726765350394861289480) (lf 1630279) (lf 136905641320629) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 7584096273) (lf 3375389) (lf 128656685744206)) (node (lf 3288670217) (lf 121510733455517) (lf 3473755) (lf 3288670217)) (node (lf 4094074931) (lf 9150666052578913616040) (lf 136349106503696) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a423b8c3c30845 0x17aa3b9c1e103c6 0x1dce3b985e703be 0x1d9c39c82f30e09) (w 0x140e2ef85028eeb 0x13c17247778a8e 0x1dee0dd82da8ef3 0x9923bec5df0a8d)) (q (w 0x38c085477f8eee 0x197436181250f03 0x13b42a847838e56 0x99c275854e8aa3) (w 0x173c2e647858a16 0x1e1e07186b48b9b 0x148a3c4c3b707b9 0x140c2c4478b8bbe))) (q (q (w 0x1e3e03382e48f1b 0x17da29bc5df0a6d 0x145a3c8c75505fe 0x1e4e0a8855b0b0e) (w 0xd42291c77d0a45 0x1441734795856e 0x1e6602682e48f2f 0x14323cdc2b906aa)) (q (w 0x17142d5450d89da 0x108e13884230ab2 0xb9a3cec78b0b65 0x77c133479f8056) (w 0x149c2dc85088f43 0x1e9612486348f47 0x18b23d3c27f05cd 0x17aa3d4c2630492)))) (q (q (q (w 0x126c38847ab85fe 0x128438c47ad8932 0x4323d6c7ad0eb2 0x1ec609287af81c6) (w 0x1a9c3d9c49b0d2d 0x1ede02683548f6b 0x190c3dcc19b039d 0x4842f947bb8c82)) (q (w 0x174429647bd824a 0x14b60a881f10a1e 0x110a3dfc24b04c1 0x4320edc1db07ce) (w 0x14dc2a343e78f46 0x1f0e131823b0f83 0x11123e2c1250496 0x17142ac47c7884e))) (q (q (w 0xdce1b982710b0a 0x43a2c2c47b08d9 0x12d23e4c2650eee 0x19bc00b47cb87ee) (w 0x163e2c8858e8f9b 0x16e42b647cf8a9e 0x175c2ec85488adb 0x3ac07680168fa3)) (q (w 0x1f562ef857a8fa7 0x13ac29e47d78b12 0x1f6e2ec85388fb3 0x1f642c047dd8a0a) (w 0x19943e986b28fb3 0x1f7e3ea85d48fa7 0x5a3f0c68d002d 0x19cc00b46678cce))))) (q (q (q (q (w 0x199633280168ce7 0x1f8e1c5838704f9 0x1f961c082ad06a9 0x744293c4e90a4d) (w 0x96c26847e78a9a 0x57c0b083cb079a 0x9f433b80168fd3 0x1fae0f7823c8cef)) (q (w 0x1fb61e583cd099d 0x15ca2bac5cf0ae9 0x126c3b745738bbe 0x13b429545cf8e36) (w 0xe061c0827c8a57 0x142a2ebc5d90bad 0x174c28844eb89d6 0x1ce2285c1510a6a))) (q (q (w 0x58a3f7c70b0936 0x9c2337c70f0cde 0x1a340b147f18aaa 0x126c361468d8ea2) (w 0x126c32e47518d62 0x139c28c47f38c96 0x8143c944e782a2 0x11ec25c420584e2)) (q (w 0xf1c1e6846a8a33 0x1fd63e782648f27 0x1fde36d84970db1 0x1fe6365849f0db1) (w 0x104a3fdc47b08d5 0x1f9c13247fd876e 0x15a62ef85688fcf 0x17642be47ff8b12)))) (q (q (q (w 0xfdc3f183a69003 0x11ec25a48038976 0x201e2b68508900b 0x202638a83ed0e21) (w 0xf82405c4330895 0x14403c480d87e2 0x1c3a407c2e705c6 0xd42408c74d0936)) (q (w 0x92431d48138572 0x92431848158496 0x92436048178d76 0x94c35448198c6e) (w 0x1e14087481b8c46 0x142e285822c903b 0x5a40fc661002d 0x1e8c087466b8cd6))) (q (q (w 0x5140b9482183a2 0x60c0c4844c82e7 0x128424e87169047 0x195406a8630904b) (w 0xf3425b48278d76 0x13a42db48298792 0x1a5c19c86a69057 0x1cec1b3871c8673)) (q (w 0x71c20a482d8c5e 0x177c2d0482f8372 0x177e14682e68b43 0x20c6126819b047d) (w 0x112a3cec79d0885 0x62c0f448338832 0x20de3e88262906b 0x10f241cc5a10ba9)))))) (q (q (q (q (q (w 0x174426c483b8796 0x544004850f107b 0x21060ea844a907f 0x1112421c19b03a5) (w 0x148c13248458832 0x21261258847839e 0x136626d84d90011 0x149226dc2b905c9)) (q (w 0x213629c884b8bb2 0x8fa427c3210735 0x66c35347c18f82 0x13b429f48518d86) (w 0x14fe20c84c689db 0xeee0a583c70775 0x105a429c5370ba9 0xb9242ac05300aa))) (q (q (w 0x14420b4857856e 0x109c2094859809e 0x16dc274854c90b7 0x16de21384ce89d3) (w 0x73a1c0c37d0701 0x16e42d2485d8f3a 0x133a430c53b10bf 0x1022431c4d50426)) (q (w 0x218411f48658336 0x17642d148618812 0x21a614382e690cf 0x1112435c41909a9) (w 0x212c2d1486d87de 0x212e0ea844c8b47 0x1582437c32709a9 0xa9c2aa85618ba2)))) (q (q (q (w 0xde41d3487184e2 0x21d615b835690e7 0x17ea43bc48709a5 0x77c43cc6a303ba) (w 0x21e63b9887890f7 0xe9a43ec41b098d 0x220613e887f8642 0x9f23cec79d03a1)) (q (w 0xddc1a8488386ee 0x221e1268626910b 0x1aaa444c375074d 0xc8413e488b8336) (w 0x12ec1088492911b 0xdd44414211896a 0x7b40ab81ea8927 0x14e42ec856a83d7))) (q (q (w 0x14e61f284ba83db 0x12d425c818f07f9 0x2441e85548ad7 0xf9425b455584e2) (w 0x1c2406d862a907b 0xee61e383b89107 0x11a23fac7f50749 0xc2c1a9888f864e)) (q (w 0x224e15b82e29123 0x12e244ac37909a5 0x21a0c7c4b5031e 0x103421d42d985b2) (w 0x133c23482d3038e 0x1e341d2489789a6 0x2dc08548998216 0x22762ec85049137))))) (q (q (q (q (w 0x8fa44fc3b708d1 0x35444d88a18fba 0xd4402a82c09147 0x94c13142c186a6) (w 0x10f616b843c914b 0xfa453c41b0809 0x1132013c0270536 0x22742be403f87da)) (q (w 0xc1c18185548afb 0xa8c06b8348913b 0x11140e1843c9153 0x16e42bf443d889a) (w 0x35408545a58b4a 0x12d41eb846e9157 0x22be1af8348915b 0x22c6173802b101d))) (q (q (w 0xe923ccc0550f31 0x159a3ebc3470fae 0x2415484e50a8a 0x22d617986a29167) (w 0x22de0b783f107bd 0x5ca45cc05d0109 0x157413848bb8306 0x1a9c24c869e8abb)) (q (w 0x22fe3e884c6917b 0x43a460c07505c9 0x1a3a461c2e500ce 0x231e34888c58496) (w 0x1a5a464c4a10d3d 0x4dc1d748cb8942 0x232e465869e919b 0x42a467c327074d)))) (q (q (q (w 0xbcc34a478d8f1a 0x234e126862291a3 0x2356172802d05c5 0x1ed246bc24d0479) (w 0x232c1db846908fa 0xb8c46a829091b3 0x1904092869091b7 0x234246fc3a511bb)) (q (w 0x10a435182d311b6 0x234634e88d904fa 0x9f4470c2d7074d 0x234434d869d11b2) (w 0xfd40b783de91a3 0x8340b1849511c7 0x23441db846908e2 0x236413e842d0862))) (q (q (w 0x181a468c69d0cc2 0x1a7444048e5846a 0x38c09287d691cf 0x23a634786410d22) (w 0x105c1aa80530345 0x9f416982d70862 0x12e2475c3b70616 0x23be23588ed842a)) (q (w 0x10c40b148f188f6 0x12e4191847f04fa 0x23aa479c3b711c6 0x232c468869d0cc2) (w 0x440d1841691d7 0x9f418882d30862 0x23cc10a846a91eb 0x198447588f50646))))))) (q (q (q (q (q (q (w 0x232c1db88d10d3a 0x23ae0f9846a91a3 0xcec47248f388fe 0x15662ac827091cb) (w 0x23d623580a70621 0x23de1ef802f051d 0x23443da48f987ba 0x23ee1f684b491a3)) (q (w 0x23f6146879f07c5 0x133a47fc0e30c81 0x1de420a490188f6 0x65415084149207) (w 0x241e4528690920b 0x1a3c484c0e30481 0x243615788da9217 0xacc442490f84fa))) (q (q (w 0x11fc0f9846c910b 0x244e07183489223 0x12522adc55b04e1 0x24562348471041a) (w 0x160248bc1b70895 0x245c20a49198b22 0x98c3be857a922f 0x7bc0ca890a8af7)) (q (w 0x36c347477d8c82 0x246e1be84ce9217 0x104c2088057057d 0x240e15d8902923b) (w 0x120448fc387099d 0x248e0f7823a9243 0x68a492c7e3099d 0x233c23449278372)))) (q (q (q (w 0x24ae16883a69253 0x104434e892904fa 0x24a646888cb076e 0x16442c088ff115d) (w 0x16063be868f0a7a 0x1aa22c8c8530989 0xb4434c84d50b02 0x1a6c46c827d0566)) (q (w 0x249c150869d1252 0xedc238841100ae 0x198446888cb0ffa 0x19861f684448b03) (w 0xee23bec8e70b01 0x5240fc43b98296 0x12461e6849083f3 0x68a1dec14b0779))) (q (q (w 0xf3424741a3828e 0x12561e68494891f 0xff221dc3cb0875 0xf241ff43fd8792) (w 0x10fe1e5843e87ff 0xaaa1f4c3c107d1 0x9ac15442ab84d6 0xa9e13582a68553)) (q (w 0xfaa0cfc13f033d 0xf1423c43eb8782 0x7c60a081f088f3 0xc22212c3c30849) (w 0x4f40b5430984da 0xa16134828482d7 0x14b20a1c1430769 0x9ac45943b58282))))) (q (q (q (q (w 0x2276136889c8a5b 0x22401c8291005 0x139400444e389c6 0x137626e800889cb) (w 0x2226fc4df0011 0x143c0a8400989c2 0x143e288815089c3 0x542288c51302a1)) (q (w 0x145c0a845138a2a 0x9c62ab827082a3 0x128a28ac5c70945 0x172c25145178b92) (w 0x14062ec85008947 0x13e227ac5b909e9 0x174428d44f98aa6 0x14be2e9852e8a37))) (q (q (w 0x13722a9c5d30ac5 0x174c28744dd8ba6 0x9c62e982708a1f 0x144226fc5c509bd) (w 0x17142ac45118b8a 0x262d880088aaf 0x13ba289c5b10a25 0x161c2af44ef8b0e)) (q (w 0x138e2c384e28ab3 0x14ca2adc5870ab5 0x151427245338a8a 0x5160a2801689cb) (w 0x5a0aac155002d 0x51c00b414b8296 0x5260a48016828f 0x5a0a9c153002d)))) (q (q (q (w 0x19d400b45458cd2 0x158e31f80168abf 0x5a2c3c67b002d 0x1a0400b45b18d0a) (w 0x171634480168b73 0x58a00bc67d002d 0x4c0b1400f801e 0x5600a81628027)) (q (w 0x50e1df826f0285 0x228a0b1c3c70779 0x88448343bd822a 0x154424c86a70972) (w 0x242c08983470b06 0xd641c68623075e 0x249435485c7874e 0x1a7c18088d10d3a))) (q (q (w 0x10422e4c5810efa 0x1df446884611256 0x172634c85c90b02 0xd54029877b0345) (w 0x1724159841506ee 0x22022e4c77d11a2 0x104434e85811256 0x17262e488d1076e)) (q (w 0x11a22e5c0db11ad 0x174e2e485d18772 0x21fc34e827d119e 0x5ca2ecc69d04fa) (w 0x3c0a44025804a 0x924131463f8026 0xd1c06d86228cd3 0x171a33ac359071a)))))) (q (q (q (q (q (w 0xe9c3f186a90602 0x174c2ec869f0d3a 0x172c34745c78d32 0x1aa434c85dd09da) (w 0xee423881ef08f6 0x174e2e485c7117a 0x131433dc2530d21 0xd641c686230ba6)) (q (w 0x22f423d86a908e6 0x174e1d385d90b8e 0xd641c688d30989 0x1a062a882648cfb) (w 0x19f42ea87d50ce9 0x1aa418086990d1e 0x176445e847b074e 0x171e2e385d308e6))) (q (q (w 0x14c22e9c57d0219 0xe9a33ac1f109c6 0xad41aa467d86ee 0x171c33e85d88d0b) (w 0x176606a823c8b8f 0xab446d46898492 0x1df6190888e8ef7 0x21fe235832308e1)) (q (w 0x201e17088070219 0x1902440c8ed0f69 0x144161488f821a 0x11b2451c2e705c6) (w 0xe9c19083271102 0x20ea440c69d04fa 0x20ee222844d0386 0x22ce26981c70875)))) (q (q (q (w 0x2e427248bd923e 0x139a467c10f0176 0x1f7c1a4425184a2 0x9341b380db098e) (w 0x235e23e88fa91a7 0x1f542ea867b098d 0xd6420d86411152 0x160a33dc38d0c46)) (q (w 0x1a441a4881b0d02 0x1a8c22581d51216 0xb5c1c686230cf6 0x44c15184bd06b2) (w 0x1a8444083a7075e 0x854456467b8b92 0x1ed423986818972 0x1a84351841b0982))) (q (q (w 0xfb41eb8914915b 0xd1c18088ad088a 0x43428288010bae 0x188c033890b0c82) (w 0xb441c682e505c6 0xe9c089835905ae 0x12f413c869d075e 0x236645f8264915b)) (q (w 0x171c33d88ad0d29 0xeb22e3c5c91102 0x92c3bf45c9826a 0x54007881e8cf7) (w 0xc04236477f8026 0x1aa41c583a6915b 0x10f22e3c8810b8e 0x75446c48e787da))))) (q (q (q (q (w 0xfb4222844d0832 0xfc40df81e891b3 0x10cc222844b09aa 0x171c33e869891ff) (w 0x1f7c1a345c79102 0x1f7e2be83468cfb 0x93406d867d0989 0x2c14882e68cfb)) (q (w 0x1ddc131405180a2 0x241e0de843e9103 0x235440f490b882e 0x19f21a7c34f0f32) (w 0x16442e5467d86ce 0x114e1b3845d08a6 0x121c459c8b3099d 0xa840688354923f))) (q (q (w 0x35c1b38346924f 0x24ae10984d49253 0x133c26a82130921 0x24b616884108427) (w 0x24be20281ab0849 0x1fd23bfc69d0efd 0x75434889318256 0xe4c121844b0c46)) (q (w 0x24ce21984cf09a2 0xe4e1c8839304f9 0x106c260493589aa 0x24e61f783dc926f) (w 0x245249dc2990889 0xedc2084915876e 0x9f41858580927b 0xacc208493f8d3a)))) (q (q (q (w 0x139c2cf49418852 0x24fe159893e9287 0x1f3e13187cf0749 0x10fa0c9c0390325) (w 0x105c46881bd04e6 0xf8a4a2c3b7127a 0x11cc23549478516 0xd5402984169293)) (q (w 0x5c44a34053857a 0x7dc4a5c81f128f 0xa641ef494d876e 0x924498494f87c6) (w 0x24f4168891c9263 0x2ac0544951876e 0xd54052831292a7 0xafc00883108627))) (q (q (w 0x9cc1f7883a92ab 0x25261d9894892af 0x170a3efc7df0215 0x127c352495989ce) (w 0xe0c1bf827c92b7 0x105c16b89068707 0x109c33049078822 0xf7c10c84ba92bb)) (q (w 0x2586214844492bf 0x9f24b1c4290821 0xfcc1ee496587ee 0x23ec193821092cf) (w 0xfdc108496987da 0xc4c1a8421184ea 0x25ae12582628627 0x9924b6c0eb06a5)))))))) (q (q (q (q (q (q (q (w 0xfb44af496f8496 0x122411784b692e3 0x25d6271851e92e7 0x11324bbc49f0d2d) (w 0x10ac3bf89798316 0x8bc25c497b888a 0x1352245c48b12fb 0x2606217897f84b2)) (q (w 0xfd44c1c2330975 0x111c0c584ba930b 0x33a4c3c42707f2 0xd641d340398072) (w 0x256e4ad86969313 0x1a7c4c5c3ed1169 0x95c12c877e931b 0x262e4c587b4931f))) (q (q (w 0x25f24c8c24b0fe9 0x7942f3499388fe 0x1dfc4cac2f50896 0x264c17986a307f2) (w 0x23441fb88b4932f 0x22d63da895b132e 0x231441bc8370989 0x8d43488607025a)) (q (w 0x12d425d84730442 0x1ed41af88b5118b 0x24fc4a248b58d52 0x128434f83ed07e6) (w 0xc3c23848d18d2e 0x257e1db895e927f 0x234434b84a10d3e 0x1a6c3da88b50d32)))) (q (q (q (w 0x10bc4cb48b592b6 0x63c25a89930efe 0x2402468c47b0d36 0x234445a49978702) (w 0x265245ac7b512b6 0x92c2bd48d1886e 0x1a441a2868f025a 0x10dc0f2844e8af7)) (q (w 0x265612588d8889f 0xd84269898f0c45 0x12844c6498f86b2 0x26660e384d2931b) (w 0x8d4180857b0c0d 0x256c25c84690442 0x9f22bdc35f0f6a 0x1dfc2bd847d11a2))) (q (q (w 0xfe41fb83b91326 0x1a7417986a307da 0x1a8415187b512b6 0x20ec22785e68af7) (w 0x1ed2227c77f05ea 0x1aa42bd835f118a 0x12d44c686968af7 0x1ed44ad857b08f6)) (q (w 0x11b22bdc8b50d36 0xb4c1a848d1842a 0x262c34f498d85ae 0x26144c9844e9317) (w 0x1a7c4c582f30d46 0x1ed44ad86970942 0xe044cc8900889f 0x1a7c4c983f30efe))))) (q (q (q (q (w 0x12d40c786970942 0x15ec34c844f08f6 0x1ed44ad869d116a 0x10d4268444f8d36) (w 0x9f421989008af7 0x262e1858381116b 0x232a47ac8f508d1 0x113c2e3899987e6)) (q (w 0x20da4cdc7b512b6 0x44c09a86911036 0x1aa417b85e7075e 0x12ec11084b508e6) (w 0x206e3da844f1336 0x12ec23f897b1075 0x206c35183f7096a 0x113c4ad85c704e6))) (q (q (w 0x206e22789890f6a 0x171c23d89990969 0x206c22787b512b6 0x206e15782e2889f) (w 0x9f24bdc2a105c5 0x19c44749998852 0xc4a447c50d05ce 0x6f40d1499b855a)) (q (w 0x9d4243856a933b 0x1fc42b082a8933f 0x268611a84ba8ac3 0x266a48fc91f04f9) (w 0xe0c1aa499b84f2 0x26963bc84169347 0xa1c17149a78576 0x258e15789629353)))) (q (q (q (w 0xd541a7c0a5069d 0xed23cac2b70f2a 0x253423849ab83fa 0x1a641a283010b02) (w 0x251415082b70576 0x1a5c250869f076e 0x1f544ad844f0d2a 0xc3413e494d8b12)) (q (w 0xa1c40f8581135b 0x237a4d7c69d051a 0x131a4a6c69b129a 0x106c2c585d7118e) (w 0x11e22c5c6a10d52 0x237a2e0c55b0b82 0x1a8c34d894d0b16 0x23a419687808b17))) (q (q (w 0xd42474c6410d1e 0x12dc1f98381112e 0x225e23d846d042a 0xa1c1f08219096d) (w 0xd3c3f2494d87e6 0x225c185894d04fa 0x11ec34e88e90d32 0x113c34a85930a1a)) (q (w 0x1a5c46f88c911ba 0x256c34d86a70b16 0x5c440f458b8f66 0xfcc2c0827d061a) (w 0xaec4d7878907c6 0x1a741db8945055e 0x1774286878091bf 0x231c34784c70c82)))))) (q (q (q (q (q (w 0x230a347c41b0746 0x177413e850d055a 0x131c23e83f30c82 0x1a7446384b90976) (w 0x1a6446e844f0d2a 0x181c19582350d1e 0x1aa420d86970676 0x1a9c35188df0d42)) (q (w 0x11e2347c44f0d2a 0xa6417148c392b2 0x237615d82e4918f 0x232a46fc47d08d1) (w 0x162c4ad869b0d1e 0x1a6c47286968d1f 0x256c347847b0972 0xce2347c6a70b16))) (q (q (w 0x1a3c34d858b094a 0x162e16984448673 0x1a3e13e83f71075 0x128434f83ed1189) (w 0xfb44af48c58d52 0x23a6139890c91cb 0x1a5a486c30b08d1 0x1a9c19c869b118a)) (q (w 0x16dc1908580918b 0xb0c4c584688b03 0x9f402885810772 0x11ec34e893311b6) (w 0x11ec25a83f711f6 0x1342028c44f0d2a 0x1dfc21a844b037e 0x1a5c19d8607046e)))) (q (q (q (w 0x11ec25c818f00a2 0x256c34d86a7118a 0x162c41d40518672 0xce615082e88587) (w 0x11b2028c7b300a1 0x1dfc40f848303ea 0xf8421a88230056 0x112a0fac3ef088a)) (q (w 0xb444464581884e 0x101615384048b17 0x1a5402883590f29 0x6742054607889e) (w 0xd7c3038698833b 0x181e34d80510d52 0xab4187894b04f9 0xd541a988910572))) (q (q (w 0x23f440f47958d3a 0x1e563ca80ed01d6 0xfcc144817107c1 0xc2c187827d103e) (w 0xd541a982b9055a 0x223c2d447b38d3a 0x2352447c44f0d2a 0xa3444788a70542)) (q (w 0x34407680eb103e 0x1a7c3ca83b30f66 0x188c1ac87b50942 0x1aa41af869906e2) (w 0x113c34a869b00a2 0x1a84351869712b6 0xc3c4b646078c0e 0x5c414683e08d43))))) (q (q (q (q (w 0x1ecc076881f0d47 0x1a843da860707da 0xd7c34c83710c46 0x1441ac869b0d52) (w 0x181e4ad844f0d2a 0xa341f7879f07c1 0xab4185881f04fa 0x1a741aa83530572)) (q (w 0x1a5c30388c88c47 0x1aa615d81a28c0f 0x12da3cac28712cd 0x263c447c3f50466) (w 0x14434d87b508f6 0x231634c860712b6 0x1a9c23d818f131d 0x256c462869f0932))) (q (q (w 0x1a6434d80510c0e 0x1ecc1a788968d33 0xd423d9c69d0f6a 0x225e15687e5069e) (w 0x181c02883590f65 0x113c34a869912b6 0xa340b8880c8f67 0x82c40f877f101b)) (q (w 0x204c1a9846d0146 0xc3c1a786228eff 0x133c26984350efe 0xae423081f4869f) (w 0xfbc17182e707ba 0x1a7444b827d050e 0xd643d9834f0902 0x1a5434c860700a2)))) (q (q (q (w 0x7d6465895b089e 0x7d21a7c28905cd 0x14634d80510742 0x8fa0fac135075d) (w 0x8641f043a18fb2 0xfcc14384bb0c0f 0x1a5c25087b50d3e 0x1a544bb86a50b8e)) (q (w 0x9f2028c051089e 0xbe42ae444f864e 0x188e06d83468b8f 0x81234ac35f1321) (w 0x5f40d782cd0636 0x105a0d7c0f901ee 0x9342634205876e 0xc6e45f896e859b))) (q (q (w 0x13921f4c3e90961 0x98a258c0dd01c2 0x131234cc225049e 0x1a6e1278263040e) (w 0x1a760eb81d909c1 0x1a7e12587c112dd 0x1dfe1c6838904f9 0xd8449847b3874e)) (q (w 0x91411182628f6b 0x75c0ec8150903f 0x231611484e6912f 0x23261aa80a506a1) (w 0xe92465c25709a5 0x274083493186b2 0xedc485409d8206 0x35c0864107927a))))))) (q (q (q (q (q (q (w 0x24ce143827c9217 0x1e417247e58fca 0x20c4429887c80f3 0xe041a94831849a) (w 0x252e3e08264928b 0x10424a6c1a9107d 0x10224acc417133a 0x59c41f495b8b46)) (q (w 0x83425b416782d2 0x148c0e6416983f2 0x259e150840a92bf 0x25b6015802d07c5) (w 0x25ba4bbc3e50885 0xc2c4a2498b83ba 0xa64173494584fa 0xfb41ef498f9076))) (q (q (w 0x26be14387e29323 0x11124d8c2990521 0xb4c20b49b387ee 0xbdc2f449b58826) (w 0x21760ef885c936f 0x26e636782f30d91 0x26ee03580710bc9 0x26ec32480690bd9)) (q (w 0x26e64dc86d69377 0x1b3c32281230bd5 0x26f6179864e8247 0x35431449bf8c92) (w 0x18d24e0c6af0c92 0x270e35f865901aa 0x19624e2c42b0825 0x12843aa49bf937e)))) (q (q (q (w 0xbcc37949c78e2a 0x1b2403886449393 0x4c00785b09397 0x3c33249cd8e92) (w 0x17a24e7c6b90026 0x544e749d185ea 0x3c0098562939f 0x274e32980150ca6)) (q (w 0x199a4eac2f70bc9 0x1b440078013002a 0xc6146803093af 0xf7a4ecc3b707c5) (w 0xc8418849db876e 0x123c437849093bb 0xd7c1b0863a891f 0x1bd417987268923))) (q (q (w 0x1ad41b086248c77 0x277e213844690df 0x278627385970285 0x124431683710e59) (w 0x278e17f85fc8923 0x16624f2c47b09a1 0xb5c21d49e78a36 0x22b623988ac8877)) (q (w 0x195a248c4911059 0x10ec269482d8836 0x6f44e9443b89a2 0x27ae08983ae93d3) (w 0x13142ee855104ca 0x27b6320864503be 0x274a4f7c77d074d 0xeea4f8c1e503ce))))) (q (q (q (q (w 0x24ac2db49f388c6 0xfb422345b7884e 0x25e61fc89789257 0x25f24c1c3f91305) (w 0x260c4e9897d8912 0x27de250864a93eb 0xd224fcc2a30c99 0x103447749fb8546)) (q (w 0x5ac0a781f093fb 0x25c271851f0a62 0x73c11d823f003e 0x151c3c58537039a) (w 0x8fa28fc19b04c2 0x1e2c29b81cf0086 0x98428f854713ff 0x66c4ff451f8336))) (q (q (w 0x28060cd840693ff 0x280e23583b70ad5 0x4bc02782d90bc9 0x193c0d1858f074a) (w 0x13144f684150bb6 0x1914125835905a2 0x12c16d42d98c86 0x10541fe81570346)) (q (w 0xe9c4de4a05927a 0x196450282af0c92 0xb641d1896e937b 0x15440ab8191031a) (w 0x24f42ee864f07fa 0xd6416884c513da 0x197c13e824b137a 0x280c239847b08fa)))) (q (q (q (w 0x19040ef86430ca6 0x19320c8c6590c8a 0x5bc4e942d986be 0xe8e1db846908fe) (w 0x11fc4f6c8e313a5 0xedc4d34a03876e 0x280c23580a70ac6 0x26b2501c28d076e)) (q (w 0x68449e8563055e 0xa343298a03037a 0xc342b149ad850e 0x105c4da82bb04fa) (w 0xa341db8653135a 0xfd41ef49ad850e 0x10c41d1c3a313a6 0x11fc13e82af127a))) (q (q (w 0x194c4d6846908fa 0x1882218c287076e 0x234c0e481c7020a 0x26b632f8419087e) (w 0xc42218c4310fe5 0x9f4159828f001a 0xc3c15e85629407 0x113432c495592aa)) (q (w 0x281604385e505ee 0x24f420b81bd13d9 0xedc139828b12aa 0x1fcc23f847d0862) (w 0x24f41fa89e893db 0x9f450188f9136a 0x10c41db865313da 0x27a63f9847f08fa)))))) (q (q (q (q (q (w 0xedc49e81bd0745 0x7dc2b143a38fe6 0x26f41ef802f13db 0xe8c16882d30cc2) (w 0x11f4329827d136a 0xedc23887f308fe 0xe8c14589ec8747 0xa2e1db89e908e2)) (q (w 0x1fcc14583b711dd 0x104c4fe84168517 0xedc3f9828b0342 0x253c10b84ba8747) (w 0xe8c23e827d07e6 0x238c4e981a1136a 0x1fcc145865303e6 0x61c50243a3876e))) (q (q (w 0x6f402589d30306 0x26d44aa404b8c92 0xa2c0058431082e 0xedc1d1887f08e2) (w 0x2164218804a91df 0xfd41ef8057127a 0xa2c47781a113a6 0x1fcc1d1846b08fe)) (q (w 0xfbc13e404b876e 0x9cc083428b8852 0x11fc241828b07fe 0x274c0f9846b10fe) (w 0x194c02b81a1127a 0x1e241db83e30312 0x10c64ce83a38096 0xe8c477c15d0345)))) (q (q (q (w 0xfcc1f6819092ab 0x10c41918465092a 0x646025878912aa 0x29c191c1710ac5) (w 0x10c40c8846a8863 0xedc1f184bd0746 0x7dc19141918096 0x11ec3f9432387c6)) (q (w 0x11c423581910cbe 0x12c1db83a30646 0xe8e24188ea8323 0xf8c0c4842f13a6) (w 0x644209804b0f12 0x7843ce4431876e 0xaec04385e51376 0x1e241f2832310b2))) (q (q (w 0x105c02583e302ca 0xedc0c884130832 0xa7424a846b0c82 0xf8c0c483ff04ea) (w 0x57432c804b0f12 0x26d421f81c90386 0xedc0c884130862 0xc8c02a89ac83c3)) (q (w 0xc2c192864d0c86 0x11f43be887f08d2 0x194c0f083f304fa 0x26d4209804b0f12) (w 0xedc0c884170542 0x7cc43f41e18862 0x7844e2828b13a6 0x1e241f181890ca6))))) (q (q (q (q (w 0xedc0c884130096 0x15602a80f08097 0x6461c9825909ad 0x83423280a703f1) (w 0x183419d86f2814f 0x186c19d873683c3 0x10c6025865a8647 0x1132232c273131d)) (q (w 0x140b5464187f2 0x16642cd851b04e2 0x161e0817b07d6 0x1ef42f2812f0c9d) (w 0x16661bd83ac825f 0x9f23cec2871125 0x4bc091448d891a 0x1ef6240891a8247))) (q (q (w 0x84231fc0150c7d 0xf2c145421184ee 0xa2e13d899e84ef 0x15822e0c3c50b81) (w 0x57c0c8456184d6 0x1dee139877a8323 0x114a0b3c13d02cd 0x1ae44e74453849a)) (q (w 0x21fc24a846a91d7 0x246e25086ba892b 0x23de3c483b711ed 0xffa4aac58f0749) (w 0x1a124c7c3df129e 0x68a342c9450702 0x2516209841100ae 0x24f402b81b70345)))) (q (q (q (w 0x250c1f5499d8ffa 0x104c4da843e9287 0x4c00a85c4933f 0xd2a3a6c74d001e) (w 0xa8c20549ad8546 0x11be242846e937b 0x112a4e7c2b711a9 0x169420549d3886a)) (q (w 0x10d4247857a8b4b 0x4c00a814a891f 0x5124f4c3c7001e 0x144c2a049ed802a) (w 0xff646383fc93fb 0x1312463c4190885 0x1132456c347115a 0xadc46d4a0387e2))) (q (q (w 0x281e0258656940b 0x8cc4f44a098cb6 0x148c1304a0b845e 0x3c0a34a0d839e) (w 0x3c3354a0f802a 0x19ae37d80150026 0x1ebc508c0d50c59 0x256c3dc4a13821a)) (q (w 0xf2c222495b8336 0x11ec25b4a158792 0x21860cd8860942f 0x1ac2508c0e31421) (w 0x28663048643016e 0x286e0e787a30f5d 0x4c00a800f0b0d 0x544e64a1d8e7e))))))))) (q (q (q (q (q (q (q (q (w 0x287e1508408939b 0xe9a510c0691435 0x77c1324a23871e 0xf440bd83ea944b) (w 0x28a64368392944f 0x2082515c0710ded 0x18c1ca4a2d80e2 0x207207fc10101fe)) (q (w 0x170a080c1dd00d2 0x8040f884790a66 0xf341e484b4872b 0x22fe45f87be8a67) (w 0xd22517c41b1401 0x89428f43a18742 0x28c624b8499048a 0x7340ab8165131d))) (q (q (w 0x1ff402b81950346 0x432519c3b7127a 0x1b2a51ac0e300d2 0x7540898a3792de) (w 0xb8c14c844d075e 0x192c28187ae9473 0xdec51c87090a8e 0xebc08982e500ce)) (q (w 0x17742a88a369473 0x28e4315824d098e 0xd640ea893b0832 0x11341d78113074e) (w 0x1c3c171827d0532 0x28e60cd8a20946f 0x156a51dc2b70de5 0x93c1284a3d86d2)))) (q (q (q (w 0xcfc1a085c684a3 0xdb41b4855c867f 0x171e1b68a3c8683 0x130c23a847713c1) (w 0xbf40c0894288eb 0x7c0b549e18886 0x28ea51ec1cd039e 0x9144624a3b85e6)) (q (w 0x77c13287a1048e 0xda41798870918b 0x1c22438c35f06da 0xbf44384a3f9476) (w 0x9942a485d710fa 0x2906033885690e3 0x28f2521c94f04f9 0x1c5a522c4e10a36))) (q (q (w 0x1c643d68497076e 0x230615c88c0948f 0x108a524c0770bbd 0x1a8431542cf859e) (w 0xd641af83710e12 0x292e15b88c88847 0xd5407688d50f99 0x176c2578954949b)) (q (w 0x1f3a2edc4c5106e 0x12a62ed84ab0952 0x168411f89270815 0x38426c45db8a6e) (w 0x25561f684b68f9f 0x293e38a88090899 0x4cc1d64a51879e 0x1c2407188ae94a7))))) (q (q (q (q (w 0x2932457c2a1056e 0xd7c38483590846 0x131c1b8862b149b 0x175c45784150832) (w 0x98c2a385490faa 0x28da457c24b024a 0x1efa51bc8db04ea 0x17742a8844d03aa)) (q (w 0x21fc23982770986 0x1ff41db841908d6 0xd641d542778496 0x29564b483a68f7f) (w 0x20ea52bc4190cc1 0x12f4526866105a6 0x23641b8862b07da 0xbcc38a483b824a))) (q (q (w 0x292415c87cc91b3 0x4941d7870a94b3 0x21fc1884a5b8226 0x20044564a5d88e2) (w 0x215c37948ad8bae 0x8fc3ee811094bf 0x29861f7844c8223 0x298e12b82590cdd)) (q (w 0x22a24efc3f113bd 0xe3c52948a98afa 0x38c1aa870894a7 0xd843114a6581a2) (w 0xec609b83b094cf 0x134a534c3f70899 0x295c2614a6b88f6 0x1c4438a895508e6)))) (q (q (q (w 0xadc4d2895894db 0x28044a484c2934b 0x29be4b382e49293 0x1c523e7c0dd0f9d) (w 0x29c60ea81df0b02 0x2676213899d0895 0x12d2539c43304f9 0x11ec535839307e6)) (q (w 0x29de388870f14eb 0x1a5c033807114bd 0x9e43be891e94bf 0xe042694a7984ea) (w 0x25de20c897694f7 0x29f6037806d09c5 0xfaa53fc48109a5 0x6b40d98443052e))) (q (q (w 0x7742e485ee9503 0xedc2408a429507 0x29ac1c7862a9487 0xeb2542c2430492) (w 0x1e8c0e74a87871e 0xd7c07188ac8f47 0x9f44a387cc9513 0x299444882b3057a)) (q (w 0x291c52f810d01a2 0x1f363d686b10e1e 0xecc24a81fb0769 0x7640eb81ef01ba) (w 0x147c3e2823f0bb6 0x1c243e687130336 0x12a41ac835f0846 0x19b438686e10932)))))) (q (q (q (q (q (w 0x140c34b84510e32 0x49413185470a6e 0x1c2c358871b0496 0x125c38b47c58c96) (w 0x1f1638c87c5128f 0x7742f78a591499 0xd7c38483710c56 0x66c5224a478846)) (q (w 0x1f3426187130842 0x1524281878b0bae 0x291c13284ab0a8e 0x19b438687ad079e) (w 0xd6434b82250452 0x12a4211835f0e12 0x92c38c864b024a 0x1c6c3e2870b0d62))) (q (q (w 0x291e2e388968957 0x29362a3896f05de 0x1ee411d81d70769 0x43438980910336) (w 0x1e2c29b87cd021e 0x1bcc0388a4d0a06 0x1c3437084230956 0x114411282290cda)) (q (w 0xd7c38483590d2e 0x192c09287c50952 0x1c2c358824b0e32 0x125c38c44238e36) (w 0x108e21184ab8e2e 0x1f1607187eb1511 0x1f362a385490a6e 0x1fae11782330cdd)))) (q (q (q (w 0x9f4337830b1221 0x10ac21483f907ee 0x2936387844b089a 0x244a52cc47d0971) (w 0x131c15085d50faa 0x112c1fb841911b6 0x26544b781d5089a 0x494125835f0f9a)) (q (w 0x6dc45748db8e16 0x12ea457c6b10fd6 0x29b41e78a0507ee 0x8844574a058882) (w 0x9942a485d7140a 0x494358824b03aa 0x19c1e98a6e915f 0x66c3dc8711039a))) (q (q (w 0x168445787131076 0x75413285470f16 0x1c2438581250496 0x108c325869711b6) (w 0x252241dc6b10e36 0x20ce2d085d71066 0x9f4457c47d1219 0xee4226877b07ee)) (q (w 0x20ec5268a4f079e 0x1c3c22088db0e12 0x192c211871b0d62 0x27fc43884089077) (w 0x151c2d0819b0836 0x21c612581df04ca 0x10541ac8419117d 0x2834086819514ca))))) (q (q (q (q (w 0x92c13285470a06 0x21d245fc70b024a 0x88420b821f08ce 0x5940ca80b101a2) (w 0x211c087810d117e 0x1c4c15b8a4103a2 0x140c3c5870910e2 0x77c13285470f9a)) (q (w 0x1c34370883b0e2a 0x494358871b0496 0x119e34b870b0c96 0x131418c809b0729) (w 0x20042eb823d068e 0x38c3d785050fb6 0xa8445f409b86be 0x59c1ea822305c2))) (q (q (w 0x2427b8515017a 0x4340e880dd0042 0x65c281878b0ad2 0x211c3e485470332) (w 0x19b438686e104ca 0x1a5c23386f300e2 0x1294228864b024a 0x1c2c38d824b0846)) (q (w 0x75452640bd8d62 0x1c404d8709017a 0x49434b84670de6 0x108c25284510c96) (w 0x1ac4385871b0496 0x151c41985488137 0x754110821504c6 0x26c389819b108e)))) (q (q (q (w 0x1a5c23386f300e2 0x1c6c125864b024a 0x259205ec6b10e16 0x376225844d086e) (w 0xee4479866f14b2 0x190405e8a4f079e 0x75422084230e1e 0x66c092824b108e)) (q (w 0x1c2c38d809b0e26 0x119c37980710d62 0x1bcc46c86970c96 0x8ea04dc70b08ce) (w 0x25c4d540bd8336 0x293a0b3c23f0476 0x1840444199893a 0xeec1ac89948447))) (q (q (w 0x35431589c50206 0x4ec034810d01a2 0x6dc0df81c10bde 0x108c11a87eb03ca) (w 0x140c32586970136 0x92c0ea82650a8e 0x4ee36586b10e36 0x175c09d849d14d9)) (q (w 0x92c0ea82650a92 0x1c5c21186b10e36 0x4ee38a86cb0136 0x4ec1cac825149d) (w 0x4ee365809b0846 0x1b404982f90a59 0x244c179823d00de 0xd7c07187af0f02))))))) (q (q (q (q (q (q (w 0x151c3ea85370a06 0x10de12581df04ca 0xbcc3798a41117d 0x10dc3848a3b0442) (w 0x1c6c0ef866d0802 0x119e38586970d62 0x87c43a80a70971 0x74405880d102ca)) (q (w 0x108c520810f021a 0x9942a3878b0a06 0x100421b87090496 0x19b4358870b0e36) (w 0x4ec23389c903be 0x192c36586970e16 0x1ee403485ee8277 0x6643c581d503ca))) (q (q (w 0x8843f582630a8e 0x108c358871b0496 0x66638a809b0e2e 0x152441285d714d9) (w 0x2992200c24b04ca 0x7541ca44378542 0x108c38d81990802 0x1a5c35887130136)) (q (w 0x192c09d871310e2 0x1c2c358870d0dc2 0x26e36586970e36 0x26c09dc1250c95) (w 0x123a04dc70b0d96 0x3320ccc66f037e 0xedc1d144018076 0x8fc48283488847)))) (q (q (q (w 0x9942a385370faa 0x1c24441862b0492 0xd6438783810726 0x1b2c0ea886d08cf) (w 0x1ac42db8581084e 0xfc43e3448f8136 0x123c2c0899d0332 0x24f20ccc09b0f5a)) (q (w 0x106437987fd0d52 0x1534415844305e6 0x134c2168a42891f 0x924315839309aa) (w 0xf9424782650486 0x19bc0b783df129e 0xedc0ef86b10e1e 0x231419f448f8846))) (q (q (w 0xd642c78547074a 0x73426a85290f16 0x1ff40b281950372 0x123c0ab842f131e) (w 0x19b438686e1076e 0x1c540ef87190d62 0x1c2c0cc87ad128e 0x1c6434b809b0d96)) (q (w 0xb7c2a982a68333 0x1ed4205851d058e 0x1e2c2d089ff147a 0x18ac2a38229095e) (w 0x298c13288470a3e 0x66c33686e10486 0x12bc1d242c78d62 0x169c2a8858f04ce))))) (q (q (q (q (w 0x10641ac8a010b52 0xecc16384d109a6 0x1ac40ac84830746 0x2114500415988a2) (w 0xb1e13285470b42 0x280420582cb0849 0x28f429288670597 0x139c28785af0a3a)) (q (w 0xf7c1d982c7048e 0x19bc0ba83f102de 0x1c343708a3102b2 0x1c6425e870b0cda) (w 0x11041e786b10336 0x8a429b816682b3 0x66c132851f0a8e 0x1354514862a858f))) (q (q (w 0x10d416382430492 0x1b842288159034a 0x1c64336870f0e1a 0x1c644a383cf0d62) (w 0x8fc06c83b482b3 0x217c16540d98476 0x18ac2d780d90a76 0xe8c12b84e70766)) (q (w 0x12f4336870d03f6 0x36622886b10336 0x134426984331119 0x7cc24180d908da) (w 0x11043878a030cde 0x120413e40d994c2 0xe4c26a84d30866 0x1c3c12182490c56)))) (q (q (q (w 0xb2c4e980d88597 0x192a06cca610d62 0xb2e358862b01aa 0x7640eb80d9128d) (w 0x1c4c38c815903aa 0x12b422141598f5a 0x20ac163851f083e 0x77c132854d092e)) (q (w 0x12bc49884d485bf 0x151c50082670832 0x14a43c588670b1e 0x14740a18a3d0a4a) (w 0x66c273850f0b2e 0xa1c19c433f88a2 0x13541d983930816 0x19c0b28419131e))) (q (q (w 0x1ee40e681db0de6 0x1e2c2d0882b05e6 0x8a413385470a9a 0x66c387833f02ea) (w 0x914123824303be 0xf3c16f82490c56 0x19b435887190e2a 0x5644a386e10e1a)) (q (w 0x1c640cc87130f5a 0x1a5c04d870b0d96 0x1fac0df858082b3 0x66621389e50a32) (w 0x15c0d181b713a5 0x6641dd885b0822 0x248c3fd4199884e 0x9942a388250a6e)))))) (q (q (q (q (q (w 0x14642bd87ea83b7 0xcfe121882508f6 0x14640f782210f85 0x66c41286b10ff6) (w 0xee419f841f8d62 0x66638881990e26 0x1144251433f92ba 0x25c1ef84e502c6)) (q (w 0x8fc11d8165003e 0x1e2c29b89ff039a 0xf3c13288470a8e 0x280c33744258336) (w 0x10940ea892b086a 0x1294358866d0dc2 0x123e38983ed12e6 0x19bc251c4350cc1))) (q (q (w 0x18ac53b816311c6 0xcfc24782430492 0x6641e783ed12e6 0xa2c1cb41998d62) (w 0xb4417986f3056e 0x298c217882f1202 0x1c5c28c82330fd6 0x1c2c38a8711093a)) (q (w 0x10bc0dc87fc867f 0x133a1cbc5190fd6 0x25cc24483f308ce 0x77c19f89850cde) (w 0x26c34b81990e2a 0x12b60ac86b10d96 0x1064266883d0885 0x153441587eb095a)))) (q (q (q (w 0x1c540ef824304ca 0x1a5c04d81590332 0x299c51f44ad8d96 0x18ac165823d08ba) (w 0x1c5c2568259105e 0x14dc3ea833f072e 0x1ac412182650a8e 0x66438a81df0e16)) (q (w 0x26c34b86cb02b2 0x127428c8716867f 0x20921cbc7110fd6 0x1c441cb842f13ca) (w 0x12244c2866e872f 0x14e422144ad89a2 0x153441584ad0832 0x1fac25d44af8fd6))) (q (q (w 0x9f41c9887689ef 0x10b427b83f30a2b 0x994124862b095a 0x10b6358870f095e) (w 0x12ec37982870c0d 0x135423383f305e6 0xcfc1cb842d085e 0x1c540ef870b0d62)) (q (w 0x1b2c04d81590332 0xee40ed433f8d2e 0x36c15341db8e22 0x102c20e82f30c56) (w 0xfd422d844314c6 0xf3c212851707ca 0x138c26f856503b6 0x8fc11d801f012e))))) (q (q (q (q (w 0x16844ff882b039a 0x151c2a6878b0a6e 0x1b841218265108e 0x66c0ef84a50cda) (w 0x23d21cbc6b10e26 0x11ec53c8a6b070a 0x76c124862b104a 0x77c38787110772)) (q (w 0x76e389819b0e2a 0x20ac22184190959 0x994212854d07ca 0x77c252866d0dc2) (w 0x10b61cb86b10e26 0x238c33784890875 0x9243158a7702c6 0xe5c0ed83cf085a))) (q (q (w 0x1ac438581990e2a 0x102c07182a6885b 0x13cc2b2845b00e6 0xbfc27184df0a2e) (w 0x7c04b841d05e6 0x73411f823b0886 0x14dc2d089ff1056 0x151c2a683e50f16)) (q (w 0x77c1328847084a 0x12ea21dc3cf0336 0x1e2c2a382670442 0x77c1ef8165039a) (w 0x24d2233c1990e2a 0x119e387846707e6 0x151c2d989e104cd 0x253c28a44ad8f16)))) (q (q (q (w 0x10e425681cd02ca 0x29dc0b184670832 0x10ec12482450c56 0x76c1e7842d034a) (w 0xcfc389819b072e 0x12940cc871503be 0x1c34370869702b2 0x1c2c358866d0e1e)) (q (w 0x24d204dc09b0d96 0xfcc25d415990da 0x4ec04d4199846a 0x7c204dc6cb0e16) (w 0x7bc2988277044a 0x8f40498a7d032a 0x38c3c087af047e 0x14dc28184510496))) (q (q (w 0x76e1bd83a68277 0x297c08680d50c56 0x1b84281813b0e12 0x26c36586b10cda) (w 0x2664225413b8c96 0x25bc0ea8a6113de 0x1ac4387813b0a8e 0x4ee1db809b0d96)) (q (w 0x106426184a70885 0x1e2c2eb882b1466 0x25bc2a385490a9a 0x92c09d871503be) (w 0x1eb438c86cb0d62 0x108442082c68277 0x19b438686e10832 0x9de36586b10496)))))))) (q (q (q (q (q (q (q (w 0x217c2ea84751401 0x14ec29b81d903ae 0x66c125823f0d3e 0x18ac1c183a6858f) (w 0x192c07180d50e12 0x1c544ab8277058e 0x114409d871305be 0x19b4387870d0dc2)) (q (w 0x1b2c358824b0136 0x1a5c3d683cf0e32 0x4ee38c89470e36 0x1eba13bc37b0b91) (w 0x7d42f742c780e2 0x72c08642df946a 0x160c2a8850d12de 0x1c2407189130742))) (q (q (w 0xe9c15082b706b2 0xcfe12588e9146e 0x20940f789891159 0x1ebc28287db047a) (w 0x1c4388824b01c6 0xb821cbc33f0de6 0xb2c1ea837b086e 0x1e2c2b4810d03a2)) (q (w 0x1ac44b785470a06 0x1c438d809b0d96 0x9f2210c6970c96 0x112c1fb84291112) (w 0x1c2421081d5089a 0x1c4419f86f3072e 0x26c36586b10e1e 0x192c34b813b0e36)))) (q (q (q (w 0xcfc4728a54867f 0xcfe09d809b0e1e 0x18ac0f783671159 0xe5e07182df047a) (w 0x19c1bd82cb0219 0x188a210c857074e 0x18ac38b845d06ce 0x38c16f8397047a)) (q (w 0x4340ed82ca872f 0x1c2421086f300e2 0x140c29b87d5072e 0x77c4b785470a92) (w 0x26c325833f0e2a 0x1b2c358871b0496 0xd9c29f42cb8d2e 0x1c5416f862b0896))) (q (q (w 0x7540ef84eb0baa 0x8fc34f853d0a6e 0x66c325824b01c6 0x1b2c35887090d2e) (w 0xb2c389871b0136 0x2a0c03487b8867f 0xdec1d681350bde 0x14dc11f80d50c56)) (q (w 0x19ba1cbc19b0f16 0xee447989ef01ba 0x293c38a83cf0c82 0x151c4b781d503be) (w 0x92c04d870f072e 0x4ec36586b10e36 0x10921cbc2cb0e26 0x1c54404892b03aa))))) (q (q (q (q (w 0x116c2618a2f0832 0x175c11d871108aa 0x152429b85a1093a 0x92c33686e10a8e) (w 0x1c4c358819b094a 0x7540ef83948843 0x1c6c38b842112de 0xb2c09d86cb0d62)) (q (w 0x4ec1cb864a8277 0x183a09dc33f0d2e 0x924115862b14a6 0xc22165c26504ce) (w 0x2542728571092e 0xa841a58913062e 0x1c403786f305ca 0x1ebc3c0806700da))) (q (q (w 0x140c33686e101c6 0xb2c2a3864b0faa 0x1c6409d809b14e2 0x25635886970d96) (w 0x1bc12280930ce9 0x1e0411f824100da 0x125c32580e30f5e 0x19b437085030a6e)) (q (w 0x18aa049c6b10336 0x9942f7824903ea 0xfec13e42cb9442 0xee41d189ef0cde) (w 0x113440580d9086a 0x7640eb87150896 0x1c5c16581d503be 0x66c04d870f092e)))) (q (q (q (w 0x1c4c04985470d62 0x4ec38c8697012a 0x24fa049c64b0d96 0x21cc384409583ee) (w 0x24e09d809b0126 0xa841d383591225 0x19c03886f305ca 0x1ac432587af0d2e)) (q (w 0x26c38487d50a06 0x106450f831281b3 0xde444a84d5090e 0x26c43980d88597) (w 0x288c31540d98276 0x1a5c53882650492 0x4ec04d86cb0d62 0x107c24787108613))) (q (q (w 0x1c4c13281df0e2a 0x19bc03282da867f 0x135c243848904fa 0x1bcc3ca838f0e1e) (w 0x238c15082a30832 0x116c388834b1402 0x219c120882508ba 0x38c28287db1002)) (q (w 0x924315864b05be 0x1c5c0b1833f0486 0x4ec384809b0d96 0x1c4c35886970336) (w 0x24c06c85470612 0xee44aa871480cb 0x98c19f81df0442 0x19423d8a8504ca)))))) (q (q (q (q (q (w 0x4ec04d86cb0d62 0x24c06c85470612 0x1fac40140658d2e 0x29441dc42df886a) (w 0x99419f81d503be 0x3642a383090d96 0xcfe049813b0d2e 0x110c0bc82971285)) (q (w 0x1c541338825039a 0x106416f8a830a56 0xb2c26a862b0b52 0x91c1248245150a) (w 0x19b4386833f0486 0xde42d984a50d96 0x19434b819b0136 0xc2438986b10276))) (q (q (w 0x19604980d90a8e 0x192a049c2a310c9 0x196365806514b6 0x66c3dc884d047d) (w 0x126c24f876a8137 0x4ee17c85c081b3 0xb2e26f84fb01d1 0x1f5c1d2832d0f19)) (q (w 0xca419587de85bf 0x27f412a42df85be 0xca61af84c48613 0x26d219fc0690f91) (w 0x79c3204395876e 0xcfe0ee833e872f 0x43a1fdc0d71131 0x108605b841f80e2)))) (q (q (q (w 0x12e2212c013141d 0x23d211bc489046e 0x13a4221442d88f6 0xfee1b083fa886f) (w 0x273221cc2f90aa9 0x1ac423443b8e92 0xbcc3b3406b83ba 0x11760ef89ca88b7)) (q (w 0x12ea16cc2d90cbd 0x22a44854467906a 0xdbc1b5855c88eb 0xb7e07182de891f) (w 0x129e37a80db0c51 0x8fa256c1fd0a15 0x153c29e82650396 0x12be1f684ba8397))) (q (q (w 0xc2111c1e50445 0xd4060807702e2 0x135e03081028063 0x3c226fc20d0c7d) (w 0x135a274c00b001a 0x77451c44d784b2 0x13de428876089e7 0xd0201cc2310071)) (q (w 0x79c50144fb85de 0x145e0fd88968a2b 0x1afa294c2070985 0x364255452d85e6) (w 0x1bfc20d87008957 0x14b629686ae8a63 0x2094388849f0ead 0x2b605680ca8a73))))) (q (q (q (q (w 0x92065c03b1171 0xd7c3924025830e 0x6fc4e941878ec6 0x154e33083ba8a7f) (w 0x24222b4c11b0c4d 0xd8431345718336 0x16be11a84ae8b2f 0x6342e4c1b70849)) (q (w 0x18fc00a8a5c8c0f 0x195c51a85f88c1f 0x18fc52e46418d7a 0x1afc0cd875c8cdb) (w 0x1abc03886428d2f 0x1bd624e87528d53 0x1c92386c49b0e09 0x47c30546418c82))) (q (q (w 0x4b4302411f824a 0x27a4336412d824a 0x2dc30e466d802a 0x6f449e470f8936) (w 0x270444d4719840a 0xdc431a478d8c1a 0x126c33747c38ed2 0x1bce38686f28f8f)) (q (w 0x1c3638484a10e45 0x1c6e38d84a10eb5 0x1c223e6c33b0c2d 0x18aa384c72b0936) (w 0x1d9a3efc6390936 0x131a3f5c7150936 0x2562401c7070a62 0x18fc3fd4809856e)))) (q (q (q (w 0x1b14071872c9017 0x125c24c87569067 0x20ee24e876a8933 0x20f6362819b0ec5) (w 0x1d6624c883b0eb1 0x20ee37e849d0e05 0x2106009800f13d9 0x1aca422c20d03f1)) (q (w 0x35c359484d90de 0xbc0b948518c4a 0x5bc0c683de90cb 0x21b60a38416831b) (w 0x192a1f3c3e7039d 0x1284389486f893e 0xcec38a47138ea6 0x128431548778c32))) (q (q (w 0xcec358462b8c62 0xe1c45e46b18c12 0xf061e08942870f 0xb3a441c131075d) (w 0x48419f42cf8786 0x4060908100867f 0x372444c14d1501 0x12041c340dd82be)) (q (w 0x3760f280dc870f 0x109208dc11b07f5 0x126c2ff43fb837a 0x1f1c3a644818bde) (w 0x223620d87328f8f 0x22aa44ac37911e9 0xfb44254899816e 0x1a408b890a9097))))))) (q (q (q (q (q (q (w 0x196c2fe87290c6e 0x20c606d88309153 0xf3413d88950fd9 0x18c444c865484f7) (w 0x1c4638886bb0c2e 0x1cca153c567054d 0x176244ac5f905fe 0xd9c41845d9849a)) (q (w 0x190c32b86210c9a 0xc0b548318cb2 0x50428783b50a3a 0xefc1e18a008007) (w 0x6b40ff81770006 0x1ee42b8823f03a6 0x219c29380038336 0x38c28285090fb6))) (q (q (w 0x5de3dd86568283 0xb1a0ffc78d0c91 0x267a1dfc0710282 0x18404543c3828e) (w 0x47c096864480c3 0x73422e81d2825b 0x1e3603a88dc88bb 0x9923ddc0ed1345)) (q (w 0x4c406448ab92be 0x15a432240c98156 0xd1c18c85608ad3 0x165c36643198692) (w 0x4ac09286208ac3 0x494324412b8ad2 0x49432a45698d92 0x4942b145978da6)))) (q (q (q (w 0x13dc11f45638cce 0x14a62948262915b 0x1de245cc1250cb9 0x216c24a405780ae) (w 0x52c0a381550292 0x1de603887b882ab 0x33234cc699148d 0x11c2148c2910536)) (q (w 0x58a14dc0a3014a 0xab446a48939126 0x22fe15788d4917b 0x11ba3cbc79705c5) (w 0x77c221446f83e6 0xb0415e8350918b 0x9e418582c091b3 0x52c0a983c28583))) (q (q (w 0x88423988368787 0x1a3a41bc4bb096a 0xadc189468f942a 0x1d163a2827c8627) (w 0x178a46dc4271239 0xd1a46ec1210232 0x15a437b48e981c6 0x1ccc09286d48ad3)) (q (w 0x193409286cc920b 0x241648286569213 0x242e32681190c59 0x189c30581150c89) (w 0x24360cd8050822b 0xe82489c11d0c05 0xa8c06dc0db049a 0x11fe23f88fa8743))))) (q (q (q (q (w 0x14248ec57d13f5 0x160c2868923858e 0x1c722c1c0e313f6 0x140c16349099212) (w 0x142495c0510a8e 0x14cc2b5493180e2 0x1f163ed87c48ad7 0x20b432c49358a0a)) (q (w 0x244e08c8912905b 0x24a446c88d0e69 0xa8c45340938836 0x18bc08c864e927f) (w 0x982095c12b0d9e 0x1e9436b426183be 0x181409386208c5f 0x289208ac1151226))) (q (q (w 0x285413e47a58fa2 0xe261c4838d12ae 0x4321c6c53311cd 0x79c47548e7923a) (w 0x494321491383ca 0x21f248ec6ab0d6a 0x223439d48399072 0x1e963d2887c911b)) (q (w 0x250e31384750da9 0x4a631081290bc9 0x195a45cc8b90e71 0x27a4405494793f2) (w 0x4a646e81289017 0x26ea3f6c7ed1169 0x36a45ac06705ce 0x10ac48b40db86ce)))) (q (q (q (w 0x12d41fb87e291bb 0x189248bc47b0a66 0x1acc35786bd08ea 0x252624983a688eb) (w 0x1aec32a83bd0c61 0x1f64311495d8c2e 0x1f6612984c48c47 0x7a24afc74914a9)) (q (w 0x7a617283ad0106 0x25cc4c184a30875 0x128e29c83ed12be 0x1424afc54712dd) (w 0x22643604965944a 0x4dc4a488a89133 0x140c44c861b0332 0x44c35287490a8e))) (q (q (w 0x196c29c8717075e 0x1b6440c89650c6e 0xebc08984a30eca 0xcfe19f8050826f) (w 0xcc03f82fb00b5 0x146c277816b0002 0x73c0d484e102a2 0x89c28484f50a4e)) (q (w 0x40408788210406 0x78c19f86a500d2 0x1b6430d85fd016e 0x4dc0798133026a) (w 0x1c5c41283af0226 0x128c3b286830e8e 0xc0c15540338cb6 0x110c19a84030662)))))) (q (q (q (q (w 0xbc417683eb0aba 0x5ac000828305c2 0x13842b3859f0a36 0x15b40e781a909ce) (w 0x80c2ba882b0a4e 0x2074283850902f2 0x2dc2108a2d0f92 0x142a02dc1df00e2)) (q (w 0x99c0d981790406 0x151c22181d104ca 0x1424281882b0a4e 0x1ddc086407f83be) (w 0xce01984aa81e7 0x16c209bc1df0db1 0x78e17285df0572 0x278c39b42ab8a72))) (q (q (w 0x24c438142fb8066 0x4941cf82de866b 0xcc39b86d90d82 0xaae32d82ab0e52) (w 0xcc39b81250db1 0x1fc17c8004867f 0x43c35281371042 0x12bc3b286830e8e)) (q (w 0x1cdc36c833f046a 0xaac19a40058066 0x128432d800500ce 0xccc19d83370936) (w 0xc8c29c832b0e6e 0x10e203fc0d90066 0x1d1c002806f00da 0x1d9404686830dda)))) (q (q (q (w 0x1cdc11a86a5095e 0xcac29c807f0066 0x364191833b0666 0x1cdc250849b066e) (w 0x87a002c65b0066 0x43203fc4b9014e 0x1e8c08740d981aa 0x196a191c0690557)) (q (w 0xcc39b8335824a 0x8bc257433b8db2 0x7940f3843b067f 0x12ac29c83ed089a) (w 0xa1418283308873 0x1bc2ac855b14fa 0x1ca444e8330850b 0x2fc17381e304fe))) (q (q (w 0x22240a882270c36 0xbf417c82850b3a 0x80c033806f00da 0x20ac1338265021e) (w 0x16342a8850d0ae6 0x1bb43a385930b12 0x4dc24d86d90d06 0x196c00282f30e06)) (w 0x1cdc35280b10676 0x3058066 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4036862325767564787853464871448045751810342926),(2,133048558100567),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(18,15436406921),(19,109412682498185),(24,1040445323644903559),(25,16242188402),(28,761196308224721041),(31,136905372786864),(37,133606435250206),(40,46),(41,1058470172011749515),(42,119860391796882),(43,13892935819),(45,10962522410937311685190587548499393725944396242969),(48,6494033124652764766344),(50,86),(53,23878683284360327426474001),(60,932356183204905094),(63,1121512318041374870),(73,896306371543924372040243961903),(74,133605831172243),(77,32340979549718945017839630),(78,8117414157133615882380),(83,16443400371),(86,7859141725703172726934),(94,11585037196439035723823),(100,55616380669045303061651592),(101,60754426100887966954143883),(108,10551803340134145040398),(109,4612095886679368613917),(110,1121528812594897041),(121,1445673074652561422),(127,41875225666782005104206695762565955729),(128,2398328957001978265617),(131,76171292834334579537576138),(136,18136064199188363872485390),(138,10470228001),(141,3579078226246335963158),(143,83569393541151),(145,15033565217),(148,85771571175457),(149,15033663521),(150,10201341985),(151,123154966519841),(155,1089933789570146351),(157,2434178864865948489930934562865204),(160,5821333838919515698717910129434638),(161,194621209362531),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(168,14905419600110310195234),(169,95117554827398),(170,74962367019223544285446278),(172,76473450484245344258850973),(177,16242262243),(179,6368958896100940945220405467365416),(180,9187568547372878684306),(181,1324114368224616454),(185,126455112851590),(187,1360215733547810830),(195,9298212975316300472413),(198,127008761061545),(199,16712106153),(200,9335151509361906786461),(201,70124486732194071539032209),(204,136904701452441),(206,13355924648406880313355),(207,10994736881380184383498),(209,11544125578),(215,25942769225122153478127861994331950864809295323162),(229,1059696320886729280101571313679),(237,15101288605),(240,927825092632322126),(241,73148535468849246529241202),(244,68010194853071508699709608),(245,16107577488),(246,2744635),(248,1378164161628233746),(250,15100780689),(252,133052988022930),(255,86445796863649464919375904),(258,1094503917571096746),(264,1135044011537342665),(265,9335169527061367455956),(273,8892109854235006476430),(283,139104932503705),(296,123617277192009961460531234),(304,11806425149670160793647),(312,14499591248083033849922),(315,123709756252305),(317,1139544311757291745),(322,2482898700303631236003394049558654257091464435095606312975),(325,1139547611030405333),(328,69520577260728968090386566),(333,133605830647955),(339,15052948530999511834634),(340,12175328513094859710474),(341,14508844018487257410486286),(352,8966171583096624423118),(353,1135039612953886923),(355,86441553765684210439553055),(357,1825580289944514897476308764278790),(358,14020088505352482938909),(359,307042076882487431396084695084),(364,1135026959375114270),(367,29319845736439718850330655),(381,133050571571313),(386,874058816270641027421144137815),(388,2515266397298923014271456770277404),(393,8929282598548832682191),(396,470970237928200221631537325737655631298570),(397,309517654212968340240143351840),(401,14508844018487257410486289),(404,14020088509750865256508),(410,1089933788496535585),(412,113812742193227),(413,16241279009),(415,136905372786869),(416,123315045737123898500644930),(423,113812943519879),(441,2028478672963555933725056765018140),(448,1139536064883155144),(449,1026942225773822109),(451,76473524289237686672859340),(452,76171219020334487509377181),(454,9298280541963685781725),(457,1139536064882999453),(458,1094503917571121322),(459,136905372278929),(464,309517351981630540618521722909),(465,139104530219189),(472,123709823328401),(474,34458075442046894512341010),(476,15705358563),(477,16242229475),(478,26296350451642499535708185),(479,2312459644815663563120083462258719),(480,297137347494716228791800496162),(481,9298240006262598221958),(499,14508844018487257410519054),(500,62481017768964913116192491671568973864),(501,13282196222757367775272),(509,1067478468093370536),(510,8855486620551492485288),(511,1117024664621220008),(512,7416419864085382987921),(514,7343049349592778218679346689310730),(527,10551893420373096783894),(528,86441406191725022686732313),(529,1139544312159985845),(530,1026919682631098536),(534,9335174031210079535316),(536,129208119345182),(539,1445717610041507888),(540,133057081385074),(541,1089970077414260850),(542,9298244509318241878237),(543,1135039063399170220),(551,1103507267864068296),(553,4612203982417885093917),(557,1117024657037074511),(558,11142761224169368928294),(562,9298244509316563935374),(563,1121523862443753616),(567,1094498968560877749),(570,4746623651377054813670966399590414),(572,13724918087124272185396),(575,1121529914053157045),(576,16644177936),(581,16711852213),(582,9335156008563756302517),(583,123314123386407213708361757),(584,1135030266030686301),(585,1026944424931451080),(586,9298276039463032750258),(588,16242229369),(595,8043708243427744768027),(596,37783396411922745173442592),(597,2031858),(598,297135834677140163880982691864),(599,136905372786872),(600,123615100291544634567647238),(619,76472675437228434505547921),(620,14351864145614343323654),(621,120410415939723),(622,14499438098204019736582),(623,1103507265045233832),(624,14315123789751604543522),(625,14942159955973048975366),(626,15089733908562725388294),(627,15089887040847405711394),(628,14631002247),(629,3514655),(630,3547451),(633,264946673867810079443064709137),(635,136355146301483),(636,3547417),(637,123315045737123898500702274),(640,3416349),(641,3383583),(646,3547423),(647,14499591230488700059682),(648,14647165183078376472610),(649,14794739135668052885538),(650,132506654679185),(651,122108185952827929656680482),(652,139104933011640),(653,3186983),(655,155186539809360769894013406616960666820642),(657,2629935),(659,3481903),(660,940931148534630622182609690656),(661,3547439),(662,131955220553786),(663,3219763),(664,8855491110951476633678),(665,2040037),(667,3383611),(668,1982694),(671,139104395698349),(674,80273610948675),(680,3547457),(681,1121529364297384163),(682,2028448957264014187361744988487686),(683,14647165200672710262850),(685,14942313105852063088706),(686,15052993570294320398402),(687,80273610948709),(688,981870487184056384),(689,657601420891791393),(692,123159127375905),(693,1121530463741853896),(694,3481935),(696,94904624852840169098043423),(697,3383639),(698,3449175),(701,1139544862318100653),(702,2842911),(704,139104396075184),(705,32342160285471893740584991),(706,1139547611231568050),(707,1035908187906162790),(709,1026942225236975816),(711,3514721),(712,1418702609883824188),(715,126450683093025),(716,123709756276893),(720,3383659),(721,2973999),(722,1562807901146923050),(727,136905372786841),(731,1139543212648267957),(732,1080944184179867760),(736,297140974714950986839901093940),(738,1116972981198831736),(739,122408351372412926619615298),(740,1026919682966642856),(741,11585118278274758623261),(742,3449209),(743,16913465468),(744,1099011915446534354),(745,1562766664964194318),(747,3416445),(748,11585118260681968443421),(749,1022604971449958754996294475818),(751,127007485706375),(771,1049464069583937707),(775,73450656274819708553101480),(785,11621863147636018077725),(789,15436316700),(791,1080949679992578107),(797,1080983771161567322),(799,1026919683100868776),(800,86446830160536372779540512),(816,136905372827879),(818,80273610948666),(819,80273610948672),(820,11806208973589243494429),(821,927840490828922958),(822,8966144560396730990760),(823,98967590600790),(825,1008886590141939808),(826,282270278151781429998077952006),(827,7822338331537795268742),(829,10588994084000791658528),(830,4612208486017445355549),(832,9187577560622601748679),(834,76473524235186243129000075),(836,11584848044704326213661),(838,1135006073687965820),(839,9298280541963685626060),(842,309514329630174497402702397472),(843,1080992560945946667),(844,29231426707906249435325580566021436396928479019040),(845,114859759342597481028821024),(846,117269494144196338226946082),(847,37781330205425513064038426),(848,1094495670428213395),(849,127558852665479),(852,113253590360079),(856,83569393999930),(889,16644685902),(890,128658296430698),(900,16644784218),(902,15436824666),(903,1116976276310319127),(904,10552573523848267087904),(905,15705358442),(908,1094503917571096749),(909,16913318012),(930,1080980472493310064),(934,1116991675178483832),(936,2031674),(940,16644980966),(952,13429788191944845393964),(953,9664602161),(954,1117024664017289336),(955,2629919),(956,91277847339953085911261215),(957,126458535731405),(958,133605831188693),(959,1026944424931295389),(960,10551947470165694996502),(961,86447346669357241903620118),(962,1292568830941724704),(963,1008859099196284955),(964,1094503917638443206),(965,3383599),(966,129206508986507),(967,13893189647),(968,1080990364070625377),(969,16309330098),(970,1121523315976560841),(971,13893157003),(972,13892804747),(973,120960977592459),(974,1058472920723611849),(975,113812742398087),(976,11806425149669892284448),(978,309519165923766780676683456544),(979,13892698183),(980,792347517355601883927392223264),(981,79172421296192),(982,2031846),(983,10551947470165694996494),(984,86441775180659589822799886),(985,125359426699421),(986,29319808829428677921341469),(987,990912328101912715),(988,11142315338119512449038),(989,8412701696994047139979),(990,1139544312226996437),(991,15100805213),(992,1445688469694529562),(993,9298239962829606887517),(994,1032515439619671655611281924127),(995,136351522848936),(996,19647258394216945615552526),(997,136905574195401),(998,8486186877131357364311),(999,117570471193471488694116358),(1000,3121473),(1001,707150362641645626),(1002,3383643),(1003,29319845736440270149648410),(1004,14020088509750529499165),(1005,3416379),(1006,2580767),(1007,16644276252),(1008,1134987379708313724),(1009,1139536065151606984),(1010,626467483757186866425871523994),(1011,19647258394225192422604814),(1012,16980418716),(1013,16644964464),(1014,76473745663681218024734920),(1015,16644833376),(1016,14315123807345938333762),(1017,2031646),(1018,29319845722916825407553568),(1019,16644980800),(1020,1982528),(1021,1139547611231699122),(1022,1094504467595583658),(1023,2892111),(1024,3416411),(1025,940910601039015841510602686524),(1026,139104933011688),(1027,23879015370781403396653070),(1028,1058470171944542346),(1029,76473745663674068514472104),(1030,1085494517682217095),(1031,113812742209670),(1032,2031845),(1033,990912328639307915),(1034,1134992872366907451),(1035,1035913683047817277),(1036,1089956879381569597),(1037,129206509478086),(1038,19647110820264355939139598),(1039,11806208973589042167833),(1040,14508844000472858901004302),(1041,16174620839),(1042,1982567),(1043,126454307012635),(1044,16711983288),(1045,3481969),(1046,1080992561818869790),(1047,129206173802669),(1048,72544183234974735615254558),(1049,1135026961186545691),(1050,101716705247376),(1051,75264192123261402676166688),(1052,13392899209596144156732),(1053,133056343687246),(1054,1135035757279698987),(1055,2028404384168011861222355525255174),(1056,1026919682631073959),(1057,11142315338119445266446),(1058,134706416214162),(1059,19647258394225192691040270),(1060,309504657042845805770052993038),(1061,136905372786737),(1062,1008926173768163386),(1063,9298167940976341516444),(1064,981870484566302747),(1065,3121467),(1066,129207784136843),(1067,129207314800782),(1068,129207784038539),(1069,1139543212648317098),(1070,34156139369243293977493518),(1071,3481963),(1072,32644945066126123295170586),(1073,139104060407989),(1074,126457193234599),(1075,3416427),(1076,127007486189710),(1077,139102986403949),(1078,8670987639219748421766),(1079,942110),(1080,20771479611373918284407259527203119136),(1081,16980386011),(1082,1058466323049865370),(1083,1080947480969617497),(1084,131951059542065),(1085,1080943079768596527),(1086,14020088508102268911676),(1087,133605831123122),(1088,1292568831210225696),(1089,123705595469969),(1090,1058469622188753101),(1091,702630265642000443),(1092,111234457600773039487164461),(1093,58828167438379),(1094,9298240005718076661856),(1095,136905574113449),(1096,1094498968963555482),(1097,1089995919091949766),(1098,1053965467771609194),(1099,122105197422654854925770786),(1101,10551929440923711389721),(1102,2028466291749516060052333485178886),(1103,1099011915513651410),(1104,1292566082363932698),(1105,1053962173465329862),(1106,11806479192865420607517),(1107,13356005721448725102666),(1109,19647258394225192691089440),(1110,94909827478717237681414170),(1111,1121529913046425813),(1112,113812742398096),(1113,9335151511563212128460),(1114,108861315211279),(1115,132506655146153),(1116,1117015860943790113),(1117,126455716831366),(1118,120410416455815),(1119,129206509478023),(1120,120410415964299),(1121,2434178864865468816020628893401122),(1122,13577312604388730609711),(1123,1657454962584387632),(1124,120960977551507),(1125,1139544860908757149),(1126,15100747921),(1127,8296213655892576140887563882840074),(1128,134156727763129),(1129,4612172457219889520669),(1130,13893189767),(1131,1121529914053157077),(1132,8117553796213143863435),(1133,76473450479738995181469900),(1134,132506923385005),(1135,1121529913046376658),(1136,15906644173),(1137,136904701657257),(1138,1121529914053189863),(1139,264946977058585738679398121486),(1140,12765561280206010277919),(1141,98967590600762),(1142,16712106163),(1143,12148105354),(1144,139104933011682),(1145,136905506963637),(1146,1099011914909565140),(1147,8966176093294126809288),(1148,1044962122311254216),(1149,136905574195431),(1150,127008761307271),(1151,9335137995815588044944),(1152,1139547611231781084),(1153,129758144356491),(1154,128657893703713),(1155,9298240006267967611082),(1156,123159932780577),(1157,981870486714064929),(1158,7181131819),(1159,8671005667916338815176),(1160,136905506832565),(1161,1085466478122246202),(1162,623996742166823858302160109778),(1163,9335174031211086225629),(1164,3514715),(1165,15435751482),(1166,15032860705),(1167,626472924366164552817562976456),(1168,1139544312227045589),(1169,10551947481162623221791),(1170,9335151509363786260680),(1171,120960976511003),(1172,12765709898993713274909),(1173,11843219566322291834911),(1174,1062978719844114637),(1175,7383693401798483610300883088785451),(1176,5301854223),(1177,8523422699330979070151),(1178,710651029405472784137509625887),(1179,14020088509751939129436),(1180,1085494518957547718),(1181,132506990485703),(1182,1094504467595583690),(1183,109412398870107956041179215),(1184,1085496717980950733),(1185,4746470112355399432226868566417422),(1186,129758144512172),(1187,1053962164874338334),(1188,125359426855112),(1189,19647258443765338347929626),(1190,16616688737389691836617105506075492358),(1191,127008761258150),(1192,73450951463264434129682638),(1193,63475173277808086433841299),(1194,1121530463808970936),(1195,1135039612953878729),(1196,129207784521866),(1197,32644945066125572801159182),(1198,69518990696595399218004010),(1199,15200680102428179562528),(1200,132506923630797),(1201,1085496717980852429),(1202,1441214007528095776),(1203,1630414672719790122),(1204,76171514204273961842016477),(1205,11806479192865622130720),(1206,127008760782983),(1207,11806479192865622065184),(1208,136905372786914),(1209,139104932921525),(1210,10883876259756947619846),(1211,1657454970637525040),(1212,136905372410025),(1213,13893156939),(1214,16980582581),(1215,1139540462862180509),(1216,1139539913106366621),(1217,16712081577),(1218,16711999657),(1219,1139547611097555113),(1220,1843293),(1221,96718677547955175890878481),(1222,130306826453197),(1223,9150666051479267508390),(1224,1121528813870399654),(1225,16712097973),(1226,616566985867709920896671506464),(1227,76473745663678469782593736),(1229,1089992070801252557),(1232,16712007833),(1233,8412701696994047139994),(1234,129207784661199),(1235,129207784562827),(1236,127007486197961),(1238,12765628834200420999194),(1239,76473081513331774044364999),(1240,128108541304966),(1241,136905372827849),(1242,129207784546474),(1243,79172421148730),(1244,131956429406272),(1245,113259361722383),(1246,13355924648408021327914),(1247,131956429406238),(1249,131951865233435),(1250,1085496717980573866),(1251,16108011632),(1253,113253993013263),(1255,129207314800775),(1256,79171347406906),(1258,79172421148702),(1259,98967590600768),(1260,1094503917571063974),(1261,1094503917638443174),(1262,121510666330258),(1263,9335137998015349260457),(1266,1139547611231781052),(1267,2957607),(1268,124806650757288),(1269,1843233),(1271,133605831221461),(1272,1085466478122246174),(1273,134705611301043),(1274,1139547611097038878),(1275,843806),(1280,13355929156955920621615),(1281,132506654736553),(1283,133606165790750),(1284,127001244287006),(1285,136904432885932),(1288,981870484633411611),(1289,86446239585456102966550542),(1290,1974501),(1291,1139547611231748280),(1292,10201022487),(1293,225322920576877649162462814222),(1294,1035926881885814886),(1298,11806425149670160719904),(1299,1621361843598065703),(1301,8265069139324829949967),(1303,109412398870107956040917039),(1306,86441553675605619815735313),(1308,264946673646399610962649014289),(1310,91284746525813397331984424),(1314,50180425894263872336332128754988285986),(1316,127007485730951),(1317,1058466873409659027),(1323,136905372786797),(1326,1094498968896159890),(1328,132506654941360),(1332,136905372541104),(1333,1139547611231649980),(1337,9335137999114659856584),(1338,76473745663675721003270301),(1341,9335151504965135564988),(1342,122406174417886809864421391),(1343,1139544311153205436),(1347,139103321718941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26618b80990aa9 0x1ca218bc7a70e05 0x37e04680df03c6 0x8e4251c1790399) (w 0xd04444825502a2 0x139453e85410b36 0x3d406f800909ba 0x20ac13382650406)) (q (w 0x15e42bb85510a56 0x1b404c83170662 0x42c087806700de 0x1b6434186ed0e8e) (w 0xbcc38181370936 0xbf41d286a50162 0x196c002830505f2 0x26601987370676))) (q (q (w 0x66c394811b04a9 0x2fc25f877103c6 0x5e430d8443039a 0x22240a882270302) (w 0xa142a1859d0b5a 0x1a0c376874700ce 0x2c417987030936 0xc1417c82fd074a)) (q (w 0xcc39b865b000a 0x149c41585070aea 0x99413382030a12 0x4dc04c85030a8e) (w 0x37e36c833b0d4a 0x123c3b8819b04a9 0x15042d584430b8e 0x14441e0815109ce)))) (q (q (q (w 0xaac0bc81a90a26 0x99410180df1042 0x140c415854704ce 0xbf417c80990a12) (w 0x1bb43a38305074a 0x1b6401987370d06 0x1424d833b0162 0x1d9435281370cb6)) (q (w 0x1c5c41285390872 0x37e12386c08133 0x88429c84af0955 0x196c04c85fd0202) (w 0x3d635280b10db2 0x1d9204cc09905f5 0x253204cc09901ea 0x244023802102f2))) (q (q (w 0x43c08681d1039e 0x3d6101850d0a56 0x138426c80b90e2d 0x46e34186ed0e8e) (w 0xeea06fc0df0db1 0x1db43af885b0b5e 0x1a9436c896f0336 0x7343b586c1032a)) (q (w 0x89c0bc82290c36 0x1544133852b0d4a 0xfc25541e38db2 0x1b0212ac1d50a72) (w 0xb82142c6d9048a 0xd041ea83a50ffe 0x1240e9830902d6 0x1f3c271804701a6))))) (q (q (q (q (w 0x107c048852b00e2 0x12628d84e70a1a 0x840e982390d81 0xa1444b869d0092) (w 0x1a0c376874704c6 0xcc39b82ef00e2 0x14ac36c81d703b2 0x1c0c352850d083e)) (q (w 0x34e1a084a88093 0x1db42258a6114e5 0x1d1c3a4849901a6 0x1b6401987370dda) (w 0x8e63e786c081a7 0xc54069822d016a 0x139c287855b0a6a 0x1bb43a388970d3a))) (q (q (w 0x75c0ec81d50d06 0x2d636c825f0d4a 0x1dac069c03f0a71 0x107c02480b5044a) (w 0xbbc35286d90a1a 0xcc39b870305d6 0x754069404983aa 0x10ec2ad8516816b)) (q (w 0x10cc13e83f1062a 0x112c530844d086a 0x1dac34c876d01a7 0x164c1d280b50eb2) (w 0x1bb43a387490092 0xbbc35286d90d06 0xcc39b870305d6 0x1d24069404983aa)))) (q (q (q (w 0x1b6434186ed0e8e 0xfa2069c1d50d4a 0x139c2ce822508ee 0x34c3b683410b8e) (w 0x1d1c3ac876b079e 0xcc39b86830dda 0x1a940eb81d90882 0x122c13e40d38db2)) (q (w 0x89621a84330876 0x163c1d280b501a5 0x1242a5854f0b9a 0x1cdc38182eb05de) (w 0x1d2411240498066 0x14a205ac3f907ee 0x1db41a084e704a2 0x1bb43a38419016a))) (q (q (w 0x1b6401987370d06 0x1a940eb81d90896 0xcc39b83a50db2 0xe94069844d03aa) (w 0x175c2e685470b12 0x43428285070a06 0x1a9403881d50092 0x1cdc38182eb05de)) (q (w 0x249c1f340498066 0xc24394819b12b6 0x139c2ae848f06b6 0x12f41ac80330e6e) (w 0x1b6413382650406 0x1d1c37686830d4a 0x186c11b876a81a7 0x5d411382290876)))))) (q (q (q (q (q (w 0xd5439442258db2 0x102406882a10546 0x89406981a907ce 0x99c13280f50b52) (w 0x1b6434186ed0e8e 0x34e1ac86a500e2 0x1574247835b01d1 0x11c00484e509fa)) (q (w 0x73c3dc80910042 0x1e2c20f810d03a2 0x1d7c06985470a06 0x1bb43a38427086a) (w 0x1c401987370d06 0x1392004c4190d4a 0x73c0488021008e 0x1e2c20f810d03a2))) (q (q (w 0x1b02069c0710a06 0x34c2a380e992de 0x1d1c004876d0682 0x1a9436c86830dda) (w 0x1cdc38182eb05de 0x1b62004c0490066 0x90c26a876d01d2 0x6a61ac86d904ca)) (q (w 0x1d7c109855310b5 0xd6c3b682cb0f72 0x840ca8047062a 0x157424783410122) (w 0x107c08681d1039e 0x151c281878b01a6 0x1d1c1ac80090352 0x1a9403886830dda)))) (q (q (q (w 0x1cdc38182eb05de 0x99a004c0490066 0x1fd42c9855101ea 0x1c40248009074a) (w 0x1a0c37687470e06 0x1a9436c80330e6e 0x138411c810a8013 0x1bc03681e30236)) (q (w 0x99c10180f501be 0x154428682550fea 0x1bb43a383a50b26 0x1b6401987370d06) (w 0x88425740218d4a 0x12625586d904ce 0x1d6426a80b50975 0x244074876c8123))) (q (q (w 0x99411082430092 0x841ac86d904ce 0xf4c0e640498cb6 0x20243af819b0bb6) (w 0xeec3c586a50f36 0x1b0412586c10eae 0xcc39b835f0e52 0x10ea069c3590db2)) (q (w 0x13541178233086a 0x10ea048c7590122 0x14fc22283f910c6 0x2d426684b481bf) (w 0x34c3b6809101be 0x10ea048c3590eb2 0x10d44b9816311c6 0x2d633083ed084e))))) (q (q (q (q (w 0x255411782330875 0x1b0412584c308e6 0x2d420c81c30eda 0x2442558661007e) (w 0x1242a385490bae 0x196c01080090db2 0x1438b400984aa 0x64a004c009000b)) (q (w 0x860b783f10462 0xfa024c48711f5 0x1dc2048c6610386 0xf0205ac19b12de) (w 0x21ac22140d38302 0x151c13380d301bf 0x4dc36c86830f16 0xf3c35280090eca))) (q (q (w 0x110c0ba83c081d3 0x135424484190876 0x1a9409b868309a6 0x37a08dc76b079e) (w 0x66c52281cd02f6 0x1d1c08d89810ebe 0xf3c35281370d06 0xbf407480df8d82)) (q (w 0x243b280330e6e 0x91412388190486 0x1b64360824b0eda 0x128c52240e986b2) (w 0x12244c2843a8237 0x66c3af898109a6 0x154429582670236 0x1d1c1ac80e90b7a)))) (q (q (q (w 0xf3c35281370d06 0x206412180090eca 0x92c3b68245048e 0x3a63b586d90d82) (w 0x16ac30d82270a21 0x110c1c980b50332 0x99c069811b01be 0x16342a8852b1056)) (q (w 0x1db407483a50b26 0x20641258247048a 0x1d1c3a482430d82 0x1a9409b86d90d06) (w 0xf3c17c82fd0ed6 0x243b280330e6e 0xd6c15b8728816b 0x1bb425e82cf082a))) (q (q (w 0x105206fc4190ebe 0x1db434a8729056e 0xcc39b841901be 0x243b281370db2) (w 0x1a940cd875f032a 0x25cc4c0843a81bf 0x1a543da876d0c6e 0x74403388570e52)) (q (w 0xf941e0817b02ea 0x66c3af80df0886 0x1a9409b86d90d06 0xbcc38182fd0ed6) (w 0x243b280330e6e 0x7c33a40e986b2 0x22ac4238043012e 0x1bb4074823f0476))))))) (q (q (q (q (q (q (w 0xcc39b87f50d06 0x151c29b878b026e 0x1b64512854d1056 0x3a635280090eca) (w 0x10c04b801f12e9 0x8ec4558847147a 0xc4c3944043847e 0x166c138831506b6)) (q (w 0x37c3af844307d6 0x3a40a780430336 0xbf434186ed0e8e 0xd64179870305f2) (w 0x4dc01987370fea 0x20ac2a385370f16 0x1d9436c8a250a9a 0x10a04bc6a50012))) (q (q (w 0x1bb404b814d032e 0x14dc3c581370d06 0x1d9436c8a250a8e 0x2d436086a50012) (w 0x12942554009879e 0x1629c80050012 0x154413380f504c9 0x30c047810a8013)) (q (w 0xcd400240438166 0x1601987370db2 0x201a019c2ed0ab5 0x94c512408f80e2) (w 0x2ce00485bc812f 0x2d60df81c50115 0x193a06fc57d0695 0x3a62f987331472)))) (q (q (q (w 0x8fa07ac9af1145 0x108209bc1b30356 0xfb447c414d823a 0x5d621a897e829f) (w 0x2014471898702c5 0x37c3d7418187f2 0x262447340df81c6 0x604048866a8327)) (q (w 0x19da0d4c8fb0912 0x4c00784330f2a 0x24433089e9002a 0x6041e684890352) (w 0x2872007c8fb0092 0x25e4244843b093a 0x111425d84b5086a 0x127421d4013900a))) (q (q (w 0x27a431f8a1d0ff6 0xfe450a84350093 0x285402441818026 0x15ea024c01307f2) (w 0x205c3e441a98966 0x2c404c849d0caa 0x16403381f9043e 0xe4c3f181230f32)) (q (w 0x12cc13e82b105b6 0x12e204cc9e5090e 0x7940ea80990352 0x112c0db88bb0382) (w 0x604024853f02a6 0x26650a801307ee 0x264369849d0db1 0x604024853f13ca))))) (q (q (q (q (w 0x9f416880788133 0x285426884d5090e 0x79404c801107ee 0x112c024853f0026) (w 0xb4446a40798302 0x1354243827d0133 0x4c1fb8a1509a2 0x604024853f00f2)) (q (w 0xe92009c00f12fa 0x98c2a7858f03c2 0x90c1ac87e30dee 0x18a4093857b099e) (w 0x88411a81910c1a 0x1bec25a84b907ee 0x260c4be866b086a 0x12423d883a8093))) (q (q (w 0x3e009800f0d92 0x42a024c11d1135 0xd7c1d24079865a 0x54e0d884c6824f) (w 0x24ca0c0c84d08e9 0x64617282e7055a 0x1b320d4c2d105c5 0xcdc2ae41ab8f52)) (q (w 0x82441f41b18666 0x30c0bf801b035a 0x43c06282670086 0x8c063803c8037) (w 0xf8417381850102 0xa1c1d784bb053e 0x464334402387e6 0x6e00d8262807b)))) (q (q (q (w 0x197a021c90b0d99 0x10c0d540819062 0x38c35f40438d66 0x47c36740c38e4e) (w 0x31e0ef81cc818b 0x332079c0f304c9 0x1a41f340cd806e 0x5fe0ea89de823f)) (q (w 0xd5a0c2c07105c1 0x7aa0d5c355109e 0x3120d6c1c31366 0x4b4309864f023a) (w 0x9943e88328818b 0x6ce24f8004825b 0x1b3c39a888d1189 0x6fe43b8734836f))) (q (q (w 0x193a0e0c2f3036d 0x3a438e41c385b2 0x1e449440e98d6a 0x1e63ea850301ae) (w 0x131c03c804b1059 0x6cc2a385490bae 0x295c26341c586ce 0x191432a8253038a)) (q (w 0x152403c85d70cba 0xd9c24d84a10a8e 0x259401f8658838b 0x19fa0e6c26503aa) (w 0x25542df851312ca 0xc7c1e2847308f2 0x1f6434d84c7036a 0x13fc2ea80f901ee)))))) (q (q (q (q (q (w 0x127c0e680d700f2 0x5f411083670936 0x736452825304ca 0x75c0e8c31f1185) (w 0x14407b87d90d36 0x35c03c84ff0baa 0x73432e874b0d0e 0x5f41b3849b093e)) (q (w 0x736452825304ca 0x1a6c26381b503a1 0x175407c80f70fb2 0x1cf406b807909fe) (w 0x5f40e686790caa 0x127c12988a504ca 0x35e1b3849b0942 0x65415080db0d55))) (q (q (w 0x1b5a06dc7fd127a 0x36c36a841b11f6 0x131c262841908e6 0x1aaa06dc6db06ce) (w 0x1e42ea80db049a 0x71406b86450da6 0x1e624d84a10366 0x106420d86610dad)) (q (w 0xc8402a810481af 0x227c47a8325061a 0x1e542c54055876e 0x29404f89cb020a) (w 0xd0c180831101be 0x27e15086450da2 0x2464085832d0695 0x90429e84eb014b)))) (q (q (q (w 0x11f404f847103de 0x14435580e300aa 0x183c04fc1bb0372 0x65415088e311e6) (w 0x1b543fe893d076e 0xd0c0d9841901ae 0x1e4313849b0db6 0x128436986450da2)) (q (w 0x19140ca809e81af 0x1b4430787190542 0x1b6c1db88f311c6 0x128436983430936) (w 0x23c028409f8366 0x1e543c486c904fe 0x11f4071827d07e6 0x7240e380550d56))) (q (q (w 0xa8404f8413136a 0x238c479860f0e32 0x1b6c1a181b3076e 0x1b4c32286d10936) (w 0x1434052408f8942 0x27e20485a90b4e 0x432052c35f05bd 0x1e3c06dc0e30282)) (q (w 0x66c364809f0542 0x127c25080e3077e 0x23c35586d50d22 0x1e4313864501ae) (w 0x110c14b80d2811f 0x40cf841b013f 0x144428e852102d6 0x208412781790a1e))))) (q (q (q (q (w 0x77c3d08a250556 0x140c2a385091056 0x118c25b4001821e 0x261433640d3843e) (w 0x1aa206bc6b91326 0x1afc000806705ce 0x14425d84af07ae 0x128435d821f0162)) (q (w 0x126c36186630c86 0xce445340df8d6e 0x242d080670d52 0x77c22185bd0b66) (w 0x34c02883e507ae 0x255435f841b043a 0x198c32180df08c6 0x1adc356849b0d86))) (q (q (w 0x6cc1db86bd0766 0x34e0d284a10d76 0x43c00d8045080d 0x154428684f90b42) (w 0x1ac41d285930b12 0x1adc356866306be 0x4042f4401b8c12 0x1ad4110805103ea)) (q (w 0x2864110841b0036 0xd0c06b80d3046a 0xecc0d983b70d7a 0x1894321849b0d86) (w 0x23c25086bb00f2 0x1b0c06b80910d7e 0xd0c25086bb0936 0x11610c801b8366)))) (q (q (q (w 0x11424d84bb0d85 0x128435d801b07b2 0x11fc04888ea8037 0x4243eb4045916e) (w 0xbe417e889d0662 0x242b9806f00da 0xd7c1d285930b12 0x9fc35b86ad0cc6)) (q (w 0x1afc02881df07ba 0x1aec24d86c3008a 0x1ac2069c1b30942 0x1ecc35a80d31342) (w 0x1b0c3ca86b90c86 0x34e25086bb0936 0x1abc02d89a10c11 0x1ab436186630c86))) (q (q (w 0x1afc02880d30d6e 0x1b0c25086bb008a 0x110a02dc1b30936 0x190c0ef86a90166) (w 0x2ce35b86ad0cc6 0x130419983370275 0x7d435a835f024e 0x2594034824f0bd2)) (q (w 0x1544004858f0bae 0x110c2de85bb0b6a 0x1ab424d8663093e 0x34e35f81df0d6e) (w 0x6e413e847d00a9 0x1c6420982af0376 0x1ae420c841b0d7a 0x154069805080ab)))))))) (q (q (q (q (q (q (q (w 0xf9402286bf0c86 0x16c1fa88eb07e6 0x1b0c47984a10d76 0x1560d983430936) (w 0x1af40c282a10e31 0x420d856f065e 0x77c35480b30012 0x69402a86af00a2)) (q (w 0x16c1f283f511d6 0x6c02286bf11e6 0x198c36186ad0d6e 0x6cc35d86250c86) (w 0x23c03c849b0942 0xcc414082a88003 0x1574261833d0806 0xd2c1b1836508f2))) (q (q (w 0x170c003830711d2 0x69c27383b50ace 0x25ac4b7881f02fa 0x20042eb85750a8e) (w 0x226c28285070a06 0x38c24d849f016e 0x5f425640078496 0x130c4b5896f026e)) (q (w 0x141428185d70a8e 0x128439e86790936 0x94067401b8496 0x6c3c080b1043e) (w 0x185c11a84b908e6 0x19e43d6823f000e 0x92c071873d0dce 0x6e0f784a10da6)))) (q (q (q (w 0x8b40f8852f0a69 0x25bc05c817d03fa 0x151c3c0889b12d6 0x6c29e853709d6) (w 0x1b4c071849b093e 0x1efc474401b8942 0x13ac48c8781065a 0x38c00d823d0a7a)) (q (w 0x1b4c12580a50e62 0x1c11e401b8942 0x226c28287db047e 0x18ac00d81330c2e) (w 0x1cc436980790496 0x1b9c33c80e3014a 0x1e250873d0caa 0x1d6a00dc34f121d))) (q (q (w 0x1e250870d000e 0x960b988650f3d 0xca2022c0d5023d 0x175c11e88e908ae) (w 0x38c28287db1002 0x33202ac35f0f5e 0x1dc1a7405b846a 0x2ce1e583fa811f)) (q (w 0x17aa066c16d0049 0x4a43138645022e 0x35e4f5812a81a7 0xe1a06fc47b08d1) (w 0x79c01040f784f2 0x3e61e3827a8043 0xe82080c81311b1 0xb74009410986ce))))) (q (q (q (q (w 0x4a650a843c823f 0x16a09bc3c50631 0x38c001405b8182 0x1a40ee80f28007) (w 0x4ee099859881e7 0x2ba0b9c1dd0645 0x208c1f040af81f6 0x117c4de40fb87e2)) (q (w 0x256c32141798696 0x69605b8610833f 0xdc41aa87d30c49 0x19520d3c34306b2) (w 0x1c35d41b593ee 0x11f434041bb8942 0x1b242b08942838b 0xd1a0e4c6cd0d9e))) (q (q (w 0x24d43d841cd8ba6 0x181c22241d18496 0x7864da84290896 0x1d8c39683bf0d89) (w 0x26b20f1c7070cbe 0x74436b41eb81c6 0x7c63b487270d7e 0x80e50988510219)) (q (w 0x1cd2104c85501e1 0x71c31f41f183e2 0x84e3fd8a6b1202 0x86608981030255) (w 0x236a10ec8b90db5 0x71c48041e183c2 0x7c432c41c794d6 0x896515864e83e3)))) (q (q (q (w 0x1c02113c06305b5 0x1b12114c65900e2 0x8b640a862504a6 0xc6a118c4831195) (w 0x2cc20b42398496 0xae43dd424d8822 0x21c0988026849f 0x113c1d340278112)) (q (w 0xfb44b088fb0046 0xe143f48380810f 0x10bc41789e484ab 0x99e0fe84e684bf) (w 0x8d401b80af019d 0x93201bc05b0182 0x13ec1d240af91e6 0x9ee125883684e3))) (q (q (w 0xa06302822b0cb9 0x8fa0d7c295035d 0x2292142c4c710a6 0xa563228621022a) (w 0x50c18180330b29 0x1934151893f068a 0x1f542d0829506f6 0x24dc2ee85d50aa2)) (q (w 0x12d432f822108e6 0x6641f988050976 0x114432886470526 0xce50384a106b2) (w 0xa8c20d88d30c85 0x1dfc326865f0c42 0xcc32984930fc6 0x20c40284033940e)))))) (q (q (q (q (q (w 0x124c3f1877f0cbe 0x12c01986490046 0x194c32581b50fe6 0x6642fb40338cb2) (w 0x12e2f784a10902 0x1f8a14aca1110a1 0x11ec0c7429f87e6 0x18a412486c8831f)) (q (w 0xb2e0cd86fe8553 0x18d2167c8b70f59 0xe9208cc6590232 0x16241328263035e) (w 0x141428185010a8e 0x114410841af8492 0x42648681088423 0x9243008a750bc5))) (q (q (w 0x90c2f585f50496 0xfd450b42d98bd2 0x264c0e3880b1416 0x120216dc5f50902) (w 0xef42f042e191e2 0x9541c2804b0bc6 0x36c24085f105b2 0xedc16d85f90336)) (q (w 0x17a422883cf05c2 0x12e2f785e70bca 0x17e4300819b1091 0x17ac1aa82b30096) (w 0x17e2025c5e70bd2 0x17a40ca819b072a 0x34402542d98bce 0xb6450d83e70be2)))) (q (q (q (w 0x12e2f385e50bd2 0x202a16cca6904f9 0x14640c78533041e 0x77c353418f94d6) (w 0x25dc4ed420f8db6 0x16f40ca84f70ffa 0x144038800907ce 0x1bbc3a584ab0f5a)) (q (w 0x19424d86870db6 0xb861db829a85b7 0xb6c08983ab1171 0x1b6c0688767041e) (w 0xe0c3f9828d0de6 0x824408894f01de 0x21542e2817107c6 0x1eb425582e1076e))) (q (q (w 0x6140f6824081df 0x27141508051032a 0x11bc0f7863f049a 0x250413e830b10fe) (w 0x1fcc10480ef059e 0x9fc14687510de6 0x17140b8894f07c6 0x1eb41db885505c2)) (q (w 0x3be06888110956 0xf612487c10079 0x29aa0f6c39114fd 0x8261d181c704b6) (w 0x1b4a107c591047d 0x9fe365825b8942 0xae015802d13b2 0xedc42c80950ccd))))) (q (q (q (q (w 0x1b2c01584a10da6 0xb60e3818e8057 0x63e213892d11b5 0x432167c0710ca9) (w 0x25c2a38503104e 0xebc08986310eb6 0x20c23340978caa 0x26cc42b844d0856)) (q (w 0x25c3aa868f07ee 0x1e943aa4083875e 0x1d6c42b875308ca 0xb6c033808285b7) (w 0xdd41ac83af0226 0x94c39f83770926 0xdec31883790eb6 0xde416780968107))) (q (q (w 0x20e04186fd06f6 0x175c26484191365 0x88423982630a92 0xfdc08984bb096a) (w 0x94c0418755075e 0xdec249875b0c62 0x20e1ac873f06f2 0x1b5c2fd81210cb1)) (q (w 0x219c4bd840a812f 0x1a40cd87b90a4a 0x17ac35580510ee6 0xf8c1d989d90daa) (w 0xfb436b828d02e2 0x1b6c25086d30d46 0x1b4c3228a490936 0x199c36587f90942)))) (q (q (q (w 0xb3e071834a84a7 0x3411b851903f1 0x12c17f80e8846f 0x22d4091887903e2) (w 0xee41eb803112aa 0x3412984b711ea 0x87c11b800b00a2 0xab413c82350182)) (q (w 0x6ec0324031855e 0xd405a825c8097 0x12c089812f0432 0x13a4018846311fa) (w 0x94c46a82ad05aa 0x7cc11b800b001a 0xc60608235043e 0x12a05ac2af12b1))) (q (q (w 0x23f446a82d50432 0x82c45f84e902c6 0x3401881f91336 0x8d4060821f046e) (w 0x3a608981ba8063 0xa7401b80cf06a6 0x118c23e88fd04fa 0x12e403f820d03f2)) (q (w 0x19400680310976 0x30410f82371052 0x3f40674031846a 0x9f41cd829d00b6) (w 0x12e419382350182 0x8dc01880990976 0x8d4060821f1052 0x5b40b880248063))))))) (q (q (q (q (q (q (w 0x21c43ad40258062 0x1b9c39e87310d76 0x1944e387130942 0x30c02486188063) (w 0xfb435140378cb2 0x133c41588c680b7 0x285c1ac850907ca 0x1c16f878108f6)) (q (w 0xc203fc1b30e1a 0x177c03f851910ae 0x34129844103be 0xe7402881b30016) (w 0x29aa03fc065016e 0x5041ac81cb0486 0xdc06282df09d6 0x94c012873500a2))) (q (q (w 0x128424f800b001a 0xa344ec875d0d7e 0x1c9c03281b302e2 0x1d1201bc05b0186) (w 0x3dc49282e305a6 0x16c1f9847b006e 0x6cc0b8828d13b2 0xde35183c900ca)) (q (w 0x19c43c809b00a1 0x1d7414682e71492 0x30c01b87690496 0x2764005800d04a6) (w 0x1940d98171051a 0x16c32c805b0d7e 0x11f4476846c806f 0xfcc45e827d0616)))) (q (q (q (w 0xa3444986a30792 0x118c10f405b91fa 0x5c42ef84b90052 0x66c50c409b91fa) (w 0x73c0bb810f0c82 0x1e2c2ef806700ee 0x8843d085470a06 0x3412981df0136)) (q (w 0xa340b889d90016 0x16c01280c500a2 0x228a01bc05b006e 0x276401b83a70132) (w 0x6cc02d828d02e2 0x33410f403780ca 0x16e11a80c1006e 0xe9c09982d10731))) (q (q (w 0x37c46f88d5075e 0x16c4f980a7108a 0xdc00682350972 0x19407483ae80b7) (w 0x174204cc47b006e 0xc4404c80370036 0xe3c0dd401b801a 0xebc1d381130272)) (q (w 0x16c01b801b00ee 0x162c468401b80ca 0x9d425c88d5074e 0x1e0200dc0990036) (w 0x2dc110896b0eee 0x3e4390868d023a 0x1ae430a88290ca6 0x6c0b0815b02be))))) (q (q (q (q (w 0x2c006825300b6 0xdc29c401b80ca 0x185a00dc01b00b7 0x11405b862b0276) (w 0x116250812102e6 0xec40fa881712b9 0x77c04180450bee 0x1c4c35d80510336)) (q (w 0x19425081b5138e 0x6c01b88d5056e 0x116005800d04a6 0x4c3bd83750d1d) (w 0x6c02289cf074e 0x5a2009c03705ba 0xa441a821f0a32 0xd3c04781ad1162))) (q (q (w 0x9f416c828907ee 0x1dec50a800d0d1e 0x6e01b88d5056e 0x6c1dc88af00b5) (w 0x6e01b88d5056e 0x31400d811f0095 0x6e0098037004a 0xdc03280250f99)) (q (w 0x6c3c840298026 0x12840324045806e 0x1c32022c045011f 0x1d6c018812710ae) (w 0x163c1d28359038e 0x12842a78a1d0052 0x4c4e380650f42 0x11403b80370036)))) (q (q (q (w 0x88402d8233045e 0x1aec03f86548053 0x271c03284a10c2e 0x6c0098037004a) (w 0x6e022802900ee 0xa639884a10e15 0xdc02880130036 0x36006800b04a6)) (q (w 0x4c00680250189 0x4e0cf8656801b 0xac402f805700b1 0x264200dc0750f32) (w 0x199a012c84113d2 0x157c2a2801710e2 0x178a01bc7e10b72 0x2972022c5f10212))) (q (q (w 0xa7c402405983e6 0x2764002405b805a 0xd6c1ae87f080bf 0x1fe3e2800480ef) (w 0x137a04cc37901e9 0x228406c409b879a 0x29e03480d5022e 0x12066c4710009)) (q (w 0x161400240cf92a2 0x2661c5809881d3 0x3d6048847f0049 0x3e648a8485113d) (w 0x1207ec24b00a9 0xedc47941098ffa 0x4862418004822f 0x1209dc46b0009)))))) (q (q (q (q (q (w 0xedc002414188da 0x58e228816282d3 0x120b6c4630009 0x11ec002417388c2) (w 0x6b61858004833f 0x120d9c30d0009 0x11f400241bb861e 0x73e0fb80048397)) (q (w 0x1fda0f8c4510ff1 0x11441dd41f388a2 0x7e6448800483ef 0x12105c9110009) (w 0x3dc002420d9242 0x86648a800481ef 0x12117c8d70009 0x1df400242378f12))) (q (q (w 0x97643f800484a7 0x25a213ac7bd0009 0x2394002428988a2 0xa7649e8004851b) (w 0x1214fc8f50009 0x1a8400242ad9326 0x41e08380048563 0x12168c9ef0009)) (q (w 0x125400242d38ff6 0xb6647b800485ab 0x1216dc6850009 0x265c00242fb942e) (w 0xc0e28c800485ff 0x12182c4230009 0x23cc00243078746 0xc2e52e80048613)))) (q (q (q (w 0x12aa102c2050009 0x114429c430d88a2 0xc4e38c8004861f 0x1218ac4511075) (w 0x2540024317913e 0x5560aa8004812b 0x1214dc29b0009 0x19b400242c18582)) (q (w 0xc6e21680048633 0x1206fc0df0009 0x245c002431f900a 0xc9e3f680048643) (w 0x12194c47f0009 0x714002432d8f26 0xcd646f8004838b 0x12019c0330009))) (q (q (w 0x97c00241c7838e 0xcde405800484bf 0x12118c2310009 0x74400242138426) (w 0x2be057800483a3 0x120f6c1ed0009 0xb84002405980b2 0xae015800485c3)) (q (w 0x12016c02d0009 0x16c00242098412 0x3d607a800480b7 0x1207cc0f90009) (w 0x18bc35f4005822e 0x5e61518178822f 0x123219cc6230b95 0x58426a84d30866))))) (q (q (q (q (w 0xca41dc83088677 0x2740788102867b 0x75420c8238813b 0x40e49d893881e3) (w 0x87211cc49f00c9 0x79403043458936 0xd2e24d806480c3 0xd3e51281df086d)) (q (w 0x109c13a810304f9 0x1f2a13ac1691282 0xbfe21382ff033e 0xd7611688870db9) (w 0x5840ad849f0cdd 0x85c1ef436582be 0x1f1c25088290e7e 0x57c33783c9078e))) (q (q (w 0xd94196815b02c2 0x57e2b1867282b7 0xe9a0b0c12300ea 0xebc09140338066) (w 0xd9624e86ba865b 0x1b5a1bbc8ad0ea1 0x8b43554381824a 0x1e0c36d435d86ba)) (q (w 0x124414a8346870f 0xe2e0cf856a868f 0x51a1a6c34d13b9 0x56c3d94147934e) (w 0x9f60ad827c8723 0x5210cc15b0431 0x56c144401582b6 0xe560ad891e8513)))) (q (q (q (w 0xe4a1c1c15b0705 0x56c31f439382b6 0xe8e0ad87e48743 0xb6a1d5c15b0b15) (w 0x56c0ac42db82b6 0xec60ad842482b3 0x124a1dac15b1345 0x56c3bf43b782b6)) (q (w 0xf060ad8a7a8777 0x172218cc15b0631 0x56c0c843c582b6 0xcde0ad83368323) (w 0x84a1e3c15b1291 0x56c043421382b6 0x93e0ad824e810f 0x920f0c15b03c1))) (q (q (w 0x56c02d402582b6 0x3e60ad80f880b7 0x26207ac15b01e9 0x56c13a409982b6) (w 0x56e0ad82fe84eb 0xe0a17fc2c305c9 0x66c35643c98f3a 0x9ac29288670816)) (q (w 0x1ee435643cb84de 0x9ac16743cb8796 0xebc372426d84da 0x44c3638647024a) (w 0xf3617986e4859f 0x1bba1e9c1691349 0x9f40e583d58936 0x4042a28171129e))))))))) (q (q (q (q (q (q (q (q (w 0x2543708317110a 0xacc4ac410182d2 0x15140b8894f04fa 0x14c1ecc169012a) (w 0x4060b48101035a 0xaf4126830907a9 0xdd44a783d902de 0x1b840b48101076e)) (q (w 0x1bac41c88a68203 0xdec4ab86f1045a 0x9ac1ac83b706f2 0xe9c37486c704de) (w 0x128437041018202 0x51a080c1010dce 0x5a415b8205012a 0x15441678964828f))) (q (q (w 0x9ac12588a70b52 0x8b637586c704de 0x21a413c837d0729 0x77c1e580670322) (w 0x1ba411686f10d26 0x1b7c00686ad028e 0x1b9c24d86ef0d8e 0x51e37086eb0942)) (q (w 0x1bac0a381010799 0x51e24d86e08203 0x23744c182ad13d1 0x3d64c180f4845b) (w 0x51c37784a10dce 0x1602080c1010dc2 0x22dc182885b078a 0x62c17d414782d2)))) (q (q (q (w 0xca401f8091066e 0x1694136418b87da 0x9ac35686470336 0x9be08086e304de) (w 0x151413e81cf04b9 0x238c12682bb055e 0x1ba40b483090f2a 0x1284373869304de)) (q (w 0x1b8424d86ef001a 0x614349426f8dbe 0x1b8c136857f0ada 0x9a413786ad0202) (w 0x1b82080c64704d6 0x2072080c101093e 0x8d40628613016e 0xb420c2c64f0442))) (q (q (w 0x5c402f426982d2 0x9b617382be84d7 0x17c0b4821b0199 0x5a410d825c84df) (w 0x44137831100be 0xa540e6870884df 0x44c1ac838f0862 0xb5418083af09aa)) (q (w 0x5740dc80cd00ce 0x68c0e7826d081e 0xffc139814512b2 0x9ac11b818902d2) (w 0xe9a0aec26f00be 0x2bc10d80cd0756 0x2be0c4816907e6 0x86c0a388ef05a9))))) (q (q (q (q (w 0x17c0b480af02ba 0x512057c26f046e 0x203a066c25d039e 0xe9c265839903ea) (w 0x8144da82bf053e 0x9bc06680af0212 0x2be0b4805f04d6 0x26c25d842f0431)) (q (w 0x253c084816f042e 0xc440b489b504fa 0xafc14f80110616 0x81413e82870532) (w 0x3360578169136a 0xbc0a282bb05b1 0x10fc0ab898f07fe 0xb44066402f82d2))) (q (q (w 0x132c14f40cd82d2 0x5760b483a704a6 0x5740b7c0cf074d 0xa1c157827c8313) (w 0x83414e8189042f 0x5ba0aec0af02ba 0xb4414e80af042e 0x238413e416f82d2)) (q (w 0x68a0c4c26902de 0x60c04d830b0022 0xa64083844d053e 0x2bc0b48273129e) (w 0x5bc0de840f02ba 0x26e0c48269019a 0x432057c8810215 0x228408540cd8f0a)))) (q (q (q (w 0x7d4300410b81c6 0x5be181876882bb 0xc5a0c1c18f0b6d 0x78207cc0f90242) (w 0x127c17041218306 0x102a0c1c715138e 0xba411441898d2e 0x3641ed82a100ce)) (q (w 0x217c275821f0816 0xf429d853d0442 0x1d7434b83b3047e 0x28406882e10536) (w 0x18d435f86590146 0x3ac36b8119022e 0x127c38a403d80a2 0xee201ec03d0143))) (q (q (w 0x1d5424e80950306 0x1a5c028403d807a 0x67c3b4824b041e 0x1fac0b4835908e6) (w 0x73c04a83530282 0x1b5c35f803d0376 0x62402840a38142 0xa8426285d50b42)) (q (w 0xecc158835706b2 0x2540b4875d08e6 0x67c3b4824b138e 0x1fac0dd81cf0282) (w 0xf635f86d7007a 0x994131817d02cd 0x211a08bc55109da 0x28401e418383aa)))))) (q (q (q (q (q (w 0xf64e380a31386 0x142051c0670321 0x1a4066418981e6 0x30c066c05110f2) (w 0x44c32c803d0442 0xebc09a85fb0dae 0x1d9c11580cc831f 0x196406185fb0c32)) (q (w 0x92c0b740cd807a 0x1afc06180cd0312 0x4cc0898659007a 0xebc09a85fb0dae) (w 0x1da2066c0a1031e 0x1fac4e3807900b6 0x18d401e872701ae 0x2860508715019a))) (q (q (w 0x336151892f1379 0x1c540b7c1250149 0x8d435f83030ed2 0x1cd432c803d0e4e) (w 0x6263f586d70142 0xb4c0c7ca0b0605 0xd643b487eb038e 0x140c2c483a5024e)) (q (w 0x186438a81bf0092 0x73c36b81250312 0x1cd432c803d0e4e 0x40446740498142) (w 0x49e08085568143 0x13620c4c1010ab5 0x40426e41918202 0x6f608085c08347)))) (q (q (q (w 0x12c20dfc10106e5 0x40428f41e18202 0x83e08085c6841b 0x21c210bc1010681) (w 0x404004421b8202 0x6c608081b08013 0x6ba115c10104e1 0x40403b41af8202)) (q (w 0x1e003806480ef 0x3ca026c04d09b5 0x1fcc240875101aa 0x94e02881018fbe) (w 0x1aac313819b014d 0x94c2f586d50c8a 0xa1c12780d706ba 0xd5410283a3071a))) (q (q (w 0x6b417180571182 0x15e15c805106ae 0x92407984a10bed 0x194315891b01aa) (w 0x19406b825b036a 0x1d6a102c051014f 0x246c25087ad04f6 0x2c17189b100ca)) (q (w 0x94c015812884a7 0x8141bd838502c2 0xb8c17280571362 0xd64008800b1182) (w 0x1eaa02bc2b906aa 0xae436782e500ea 0x1b4a129c0570dae 0x126c25086db0046))))) (q (q (q (q (w 0xae40328355076e 0x584065425384a6 0x93c1bd812f018a 0x44005811301ae) (w 0x1444d480308017 0xff425a87ac8063 0x41c0b9843f02ae 0x13c01889a5082a)) (q (w 0x2c02b838509b6 0xae41aa835704a6 0x26a4102403184e6 0xae401884db00ea) (w 0x20f43d288948063 0x1d443c88470d2e 0xae41aa835900ce 0xb5c48182e500a2))) (q (q (w 0xb6c127827d06ba 0x94c00580570062 0xae41aa8357035a 0x81414387968017) (w 0xdec1db84db00ea 0x13415c83550016 0x17e407986d48017 0x8e400540318cae)) (q (w 0x13608985988017 0x52c0058a4b10d9 0x1b72027c8c90016 0x15e32f873b024a) (w 0x1822065c3bb0751 0x41e3578643029a 0x4e4a3882d0025 0x8f2097c2a50339)))) (q (q (q (w 0x1862023c23b008e 0x49408e87351106 0x1b5c32c8119012e 0x46644586d4812f) (w 0x4764e782b7009d 0x9320a6c3810cb1 0xe4c19d416193d2 0xbf403b417384ae)) (q (w 0x5440a987c880ef 0x140c2a3869b04a2 0x54608785050bae 0xed20a9c89700a1) (w 0x165c398419d856a 0x45446680d2840b 0x4560a6873481a7 0xcb20a6c1cb0281))) (q (q (w 0xfcc12a423b8226 0x8aa127c02d063e 0x151c2c4881f09ce 0x1f2428181d703b2) (w 0x92c05b80710842 0x94e0b4812084a3 0x94212dc2f3138d 0xbcc35f867f0e86)) (q (w 0x9ae0d6833484d3 0x372136c0a50001 0x1e1c38e422f845e 0x9bc34f873a84df) (w 0xf601e85b884df 0x9c6392818705bd 0x74e09f813d03a5 0x1cac31c836105bd))))))) (q (q (q (q (q (q (w 0x19424d87ef0d86 0x2fc075895284e7 0x248a13dc1bb039e 0x1b0c31c8361035e) (w 0x1d2c343872b0e72 0xa54095849703e6 0x1ccc1b081ae853b 0x72400187410c66)) (q (w 0x219c3ed82950302 0x142429381d30a0a 0x932001c12b0406 0xc0445b82a101f2) (w 0x94c24883470692 0xa541e7800302d2 0x80c282880100a2 0x54c13240038256))) (q (q (w 0x1a240fe836f0312 0x6bc177836b0492 0x1acc366862d0086 0x74c001871f0e3a) (w 0x140c3ed85270a8e 0x1c410185050a12 0xa5409582dd00a2 0x3f43b74003853a)) (q (w 0x3e621381588087 0x964132817f0e99 0x3e607c824304ae 0x1d8427b81790ae1) (w 0x3f602886c301c6 0x151c07e80f90085 0x140c3ed880110ce 0x14403882c70a0a)))) (q (q (q (w 0x1cac39c821d0d86 0xe001849703e6 0x10e1df834b0ec1 0xb741e782530ea2) (w 0x1dba07cc0510006 0x1fbc1a586db03a2 0x14407c80710ea2 0xd1403240038006)) (q (w 0x90c0c140038006 0x1c2207cc4d5088e 0x10c02840038006 0xc3404d83cf0ea2) (w 0xe3c1c440438006 0x10c08980d7075a 0x1c24001830d0136 0x10e0dc809c8007))) (q (q (w 0x3f60ba823113d1 0x228a001c0030de5 0xe4c13941538352 0x56604c8153050e) (w 0x112c43181e50631 0x3ec451843311fe 0x5e6466870e81f7 0x13dc124810b0202)) (q (w 0x194028849b0fbe 0xc343a8814704e6 0x252c0cd80308203 0x75413e81ed0486) (w 0xc6428a8a0311fe 0xa1c080817302ea 0x144071815901f6 0xc3400181470ea2))))) (q (q (q (q (w 0x40624d86da81f7 0x58207dc06501f6 0x4415d80590626 0xfbc11b405982d2) (w 0x73c12e827d050e 0x23f44b1805902aa 0x1d820a3c169116e 0x5e43f741598936)) (q (w 0x173c125816f0216 0x4040cd84f30902 0x1d44032805102b2 0xc3407d8003028e) (w 0xebc3f740038e12 0xc07dc113024a 0x2a1a001c0650202 0x24ac4b2410b826a))) (q (q (w 0x51e2798050826b 0x27c0ca84190211 0x1e8412382450236 0x20ac293854712ca) (w 0x77c1e785090a06 0x135c01c87c6813f 0x1dbc1ac8131060a 0x3bc13682df0e1e)) (q (w 0x2c42ff806504e6 0x14404f8387146a 0x1d443a586870e72 0xd2c001830d0fd6) (w 0x42608d87a08073 0x91402884f703be 0x149c2a38965048e 0x1d2c1e785090a06)))) (q (q (q (w 0x64403b411b8d0e 0xb7c05c806d00ef 0x1ec400e806500a2 0x1a1c39c811b070e) (w 0xc3f587510e96 0x17fa00ec34b0072 0x1dbc31c810b028e 0x22b201cc24b0492)) (q (w 0x2e64b285470a6e 0xd2c07187610072 0x7404d87eb0ea2 0xe384830d0006) (w 0xc00ec34b0db5 0x77c3bc400381f6 0x4943f7403980a2 0x194001810081f7))) (q (q (w 0x6ac02e80268007 0x77415e88590bfe 0x5c43f3815503aa 0xfbc4a7823702ca) (w 0x2544a081f904fa 0x3bc13a8169116e 0x1dbc028824b00e2 0x1943a8849b04ea)) (q (w 0x116a013c30d0006 0x1bcc3f780270696 0x9c18683d2804f 0x1f9a013c01d0006) (w 0xd74226816503aa 0xedc1bd83ef129e 0x9d40b48071074e 0x9c18680510de6)))))) (q (q (q (q (q (w 0xd3410c40ef8006 0x42e0b48375120e 0x263c01781571289 0xacc0b8805f129e) (w 0x5a404a89590786 0x3bc439810b00a6 0x5a40018027012a 0x26a41db402f861a)) (q (w 0xbc029c2b7023a 0x9e00e8003004e 0x134069402f81f6 0x9c001802f009b) (w 0x6c41154027803a 0x35412480b8805f 0x1f741bb40b98d86 0x1b0c06a824901b2))) (q (q (w 0x101c00485a881a7 0x3e4226841903aa 0x18e41c280fd07e2 0x14427b807101a6) (w 0x1c143b086870e96 0x89c13e40ef8766 0x11241f783830582 0x280420584190542)) (q (w 0x7540eb81170b52 0x34c42384810c72 0x14427b807100d6 0x1d2c077876f0496) (w 0xecc38287610d86 0xc013830d043a 0x9540ba863881df 0x10d4038810301a6)))) (q (q (q (w 0x22dc18387c700a2 0x6c40c4815081f3 0x3ee1958333073e 0xa8401a87b700f5) (w 0x1f1c20580610446 0x4c42ca81fb0286 0x18741ac820f09ce 0x3ec12883a50456)) (q (w 0x164c2d482eb05de 0x18e40eb81d9022e 0x1c424080d3108e 0x92c02884f700d6) (w 0x1d2c1e780f90ede 0x1c143b086c30d0e 0xc3403280ef116e 0x9c39c821d0006))) (q (q (w 0x217c4b340618eea 0xddc033853b05ca 0x18e406a824901a6 0x34e27b87610d86) (w 0xac407e880d0b89 0xecc00580d3070a 0x19c2d1884281ab 0xa8417381650816)) (q (w 0xa1c1f789a907c2 0x262c524848081df 0xac42ed85c50a8e 0x92c06980ef0706) (w 0x1d8436180d50ede 0x14427b83b30016 0x1712077c0270006 0x3e6005809511fa))))) (q (q (q (q (w 0x3840f082a70815 0x107400483e70b52 0xf942ef806710ba 0xac42e280190d46) (w 0x77c10d876f070a 0x2e431c805109ee 0x3e41d980ef0ece 0xd0c03082dd0016)) (q (w 0x1a1c3a5830d0006 0x1d8439c86c3043a 0x252a00cc34b004e 0x31c33f406183be) (w 0x9ec0af40e1827a 0x6600c801c81df 0xf1a07ec00310e6 0x6401380fd12ae))) (q (q (w 0x1e2c01c41038006 0x92c3b089650a8e 0x1d443f585cf0936 0x40c07e80650de6) (w 0x64026801d004e 0x35407c401d8006 0xc3401380650936 0x120201cc003003a)) (q (w 0x34c2a382771316 0x13dc12583b30bb6 0x173c3a8876101f2 0xedc02880650936) (w 0xc34013803912ae 0x40400e80190006 0x2e43ef403980ca 0xdec032849b0fd6)))) (q (q (q (w 0xe40018019004e 0x151c27b85da8173 0x3e412589650766 0x173c3a887eb0ec2) (w 0xe405c80650936 0xc013801d061a 0x134032810101fa 0xe3d680190006)) (q (w 0x1cc430b88cd0bed 0x763bb8a248033 0x1522013c1af0219 0xac42b403980fe) (w 0xfc41a84ae809b 0x2e6001807f8122 0x24428a833f0049 0x9205cc0b90006))) (q (q (w 0xfb4048851512e6 0x3560b6821e81a7 0x2629581d30011 0x1cec39a824b0269) (w 0x3e635a86f70e3a 0x3f616f83590059 0x40631d852d00ca 0xb1c1df809f0e65)) (q (w 0x1cbc37b871d0e6a 0x4041e786b50ce2 0x74204fc4a500a2 0x4063b480510452) (w 0x1c1c125803912c9 0x18ec296810105e6 0x2e411c809f01f2 0x116406640398006)))))))) (q (q (q (q (q (q (w 0x27e400886703d6 0x16ac04f85051245 0x1cf42c1835b024e 0xbbc220849d0dea) (w 0x4841b2831505d6 0x1d6a04fc1f7097a 0x24c418a40b9893a 0xd9405c824b00aa)) (q (w 0x3f448d4055813e 0xe402a804b00ca 0x15601c870d0006 0x19412d84a10df9) (w 0xa202ac0550072 0xa3201cc0550072 0x25c202ac0030472 0x34c03f409f82c6))) (q (q (w 0x15404f800280ff 0xfc48989d080ab 0x1abc00180550652 0x9c31a40558a5a) (w 0xd641c189c3013f 0x27a05cc7430cfe 0x1d0c33f89c30f86 0x3364c68660813f)) (q (w 0x253c13e81ad0389 0xa341e1817100be 0x93415982bd049e 0x5a447180950612) (w 0x34e127800280bf 0x67205cc2f30171 0xd403d80ed81da 0x1864098808b0112)))) (q (q (q (w 0x18c17780fb04d2 0x211c2fd81d503b2 0x1a5c04f824b00d6 0x1c433f87430ed2) (w 0x9f417982c500a2 0x14403880b90582 0x3d4069805f00ca 0xe402a82390006)) (q (w 0xbac07d83a480f7 0x7640eb81170b26 0x1da434b824b108e 0xbcc038867f0e86) (w 0x2843ee81668113 0x16a42a3812f04c6 0x75c0a181170bb6 0x83c423859503b2))) (q (q (w 0x1da434b82170496 0x1c433f87430eba 0x144179808906b2 0x3d4069807b0526) (w 0x1941e7800300be 0x1ee01c80550472 0xfc2ed81d512bd 0x255c125814f0766)) (q (w 0x1444ca819b06b2 0x17c37f818b0e0e 0x50c02384048113 0x6f42ca85650402) (w 0xdb41b4820f024e 0x175c40184c305fa 0x151c2a485370b42 0x1c1c125853112ca))))) (q (q (q (q (w 0x1be40448701049e 0x8e402f807b0dfe 0xc25283cf00aa 0x9a023c0390686) (w 0x1cf433c8631104e 0x9c1b88630804f 0x1ee450810c80ab 0xbe39e802f0eb5)) (q (w 0x9a044c047061d 0x1aea013c359070a 0x8cc17d408b811e 0xc9c12b83f70426) (w 0x134c1dc82c10412 0x9e0cf815b004e 0x113406e81e71439 0xdfc1c183f7013f))) (q (q (w 0x99c01740a18942 0x16240cb817d047a 0x44405787c90fb6 0x43419785050a06) (w 0xd4c15080d1100e 0x1cf410580a106a2 0xbd42fb82eb0cf2 0x28612584a100e2)) (q (w 0xfdc4d980f10899 0xc22057c3590706 0xfdc4d9809f081a 0x2bc1aa82b304fa) (w 0xa0c05d8330813f 0x15e42c9802f03c2 0x7640eb80fb022e 0x27c3a9819b108e)))) (q (q (q (w 0xbac33c873d01a2 0x1c417a85f705de 0x99a04fc24b0942 0x98c017819703b2) (w 0x162411e823f04ca 0x141428187db0a8e 0xc040d6809f021a 0x1c6c12580550142)) (q (w 0xbcc17589c7004e 0x1c4250873d0cf2 0xc02880650116 0x9e01c8089008e) (w 0x11c013808f0df9 0x66c4258846804f 0x1cec028824b044a 0xbe02f87330316))) (q (q (w 0xbec12183f30781 0x77c0cd8185108e 0x1ccc0cf8051044a 0x8042ec404780be) (w 0xbc417681bd037e 0x175c43e84c3063a 0x25942a385490a6e 0x11c39d888d0496)) (q (w 0x1ccc017873500ca 0x1ad41a184a500be 0x8e401486f70e5e 0x9e01380030072) (w 0x19f41b384550671 0xbe0e584b88053 0xe603981a309e1 0x22ca023c3710599)))))) (q (q (q (w 0x106c023405586b2 0x1ce1fb827c808f 0x12ea014c4530051 0x292a039c02f00e6) (w 0xd7c4ca40898792 0x2860d98334813f 0x4405080b504f9 0x2be09f80e08143)) (q (w 0x2d60e3823113ad 0x1a3a05cc28704f9 0x264205dc26b0ef6 0x1aca069c14b028a) (w 0x692000c6c50002 0x180a070c10f0f5e 0x6cc0a640d981b2 0x3e600187f281e3))) (q (q (w 0x269415b825f031d 0x3f439840fb81f2 0x1940da870d0942 0x22c18780f901f6) (w 0x654030802a81fb 0xe6c4c6841505ca 0x21d406880eb06ba 0xf0c0e781bb01e2)) (w 0x2c15b804f007a 0x1c07c800d00a2 0xae07e808b061e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135026958703738912),(1,2031647),(2,1121525515335147634),(3,1135033564564774944),(4,1072086299564922611997035716622),(5,14698537099),(6,16711803015),(7,139104932995150),(9,4868357726705855670542472503869454),(10,98967590600851),(11,1053922586415644778),(12,1035883995830878224),(13,113813211979915),(14,10588940040805330313248),(16,1085494515131949201),(17,1121523315909451977),(18,9187564043223227007144),(19,1008919570590990367),(20,563013181447299101),(21,8855495627751888117792),(22,139104932823154),(23,136903493353586),(24,70727473587163584075661338),(25,131956495761438),(27,41875550224929795667250472380984057888),(28,193128923104871765245213884422),(30,1080984316354281584),(31,136905372786864),(33,544759510126079971256888819850),(34,539789010548616072404778049552),(35,114852565058373787259985949),(36,1080944732324888602),(37,138553901924384),(38,1058466322847776832),(39,8670960626971927199878),(40,46),(41,1058472921126363343),(42,9335151511563211997277),(43,138553498501153),(44,71032915280020047322505330),(45,1139547610426384498),(47,1121525515335458930),(50,86),(53,23878683284360327426474001),(57,1121528812058116210),(59,2292159902540378463859745679818758),(60,562999987039109149),(61,18136064199188913963876366),(63,139104932995303),(64,76171182126839188632756254),(65,616563661100777467167625453615),(67,9187564045425673248975),(68,8671010166567827906707),(69,1884218),(71,103),(72,136905372786861),(73,896306371543924372040243961903),(74,124259511984242),(75,16107044897),(76,9335106470618532126927),(77,1058472921126355058),(78,66498963705985443386458250),(79,5050916748228279694517825171841056),(80,75264303258652638276903026),(81,1040451924674600975),(82,37782510941182860168790047),(83,126454307356719),(86,7859141725703172726934),(87,1360219033223684131),(89,130304208887976),(90,76473745560058290192138304),(92,1040448076048335047),(93,5111783787106199810171684741832818),(94,11585037196439035723823),(97,1080983764852793371),(98,15033630753),(99,11142342363015744405542),(100,55616380669045303061651592),(101,123708481208477),(102,9187564043225844564173),(103,71335294367430789385797746),(105,9187564043220945027206),(106,9039927014399304450162),(107,1277985),(108,708148856186278416160097763342),(109,2312459644815663473041492838440974),(110,1121528812594897041),(111,1139547610090717298),(112,708167594536608558545346224142),(116,1139547609016713330),(118,986401031759044747),(119,554663332081441029865205547041),(121,19647258389713345988214801),(122,136905372786802),(123,9335133493865563725938),(124,248),(125,1139539913039536242),(127,41875225666782005104206695762565955729),(131,86445796845599330805432367),(132,29233400312967616021780419998690572339975823835168),(138,131956428636193),(140,128647155802155),(143,139104932995279),(145,15033565217),(148,1135039612953886941),(149,15033663521),(150,309520072249192106574746091552),(155,57491484122092335728539755907505143818),(157,134155586650226),(160,134154512908402),(164,98416089710726),(165,124804368777350),(166,1121513419297931378),(169,1053963823470993606),(174,1135030811692597264),(175,1008886590141939745),(177,15705333875),(180,129208120270962),(181,1324114368224616454),(183,37782510941182860571664415),(187,1360215733547810830),(195,9298212975316300472413),(197,1139547611097522290),(198,127008761061545),(199,1139547610157514866),(201,557105359801759038414996586510),(204,136904701452441),(207,139104933027954),(211,66196141712057802028720186),(218,1884190),(219,911200040096166724809433808943),(221,120410684416114),(222,36272091640008665385730100),(224,7464550728467797809643830102319151),(225,1135030266030170142),(227,1139547609687761010),(229,136905641074802),(230,27808651527870649867649038),(231,12013690994),(237,15101288605),(241,5111746641952664290868051273179168),(244,68010194853071508699709608),(248,942144),(250,15100780689),(255,86445796863649464919375904),(258,126458870415393),(261,136903292002418),(262,18943669410322057190275958781101072418),(264,1135044011469906035),(269,2535581007247792759326507889188896),(276,1080977167783157775),(278,9187564045425404625010),(279,9187564043222757023858),(284,115),(285,1179681),(294,1058470170803470504),(304,11806425149670160793647),(310,4612122917624860639263),(311,41875225666746941717083905890684502047),(312,5111746641948974820441273131073567),(318,14228750536),(319,1884224),(320,1116976274834137118),(322,37782916774041237999403034),(324,9298280541963484373107),(325,1139547611030405333),(326,1121528814138876018),(328,69520577260728968090386566),(330,119857236664347),(333,124255217016946),(335,1099002568523808882),(340,927827290380279867),(341,14508844018487257410486286),(344,990912325082046578),(353,1135039612953886923),(357,8634004010904221769771),(361,1139547610090455154),(367,29319845736439718850330655),(381,1139547610493157490),(383,9298244509318241706126),(385,139104932528242),(388,136904365744242),(389,1017933374499733618),(391,1884275),(397,9335174021863693779058),(399,139104932921458),(400,9335174030110500823154),(401,14508844018487257410486289),(404,1121528813870030962),(414,1121528814071357554),(423,34156139369243294849949728),(430,16912711741),(434,15435980858),(453,9335174029561080381554),(456,15101132957),(459,136905372278929),(464,98968060395688),(472,98967590625448),(475,123709890977992),(476,15705358563),(478,26296350451642499535708185),(483,15101288648),(489,1058472920723611762),(499,14508844018487257410519054),(512,7416419864085382987921),(528,86441406191725022686732313),(536,129208119345182),(558,11142761224169368928294),(595,8043708243427744768027),(599,136905372786872),(633,264946673867810079443064709137),(641,3383583),(657,2629935),(659,3481903),(661,3547439),(667,3383611),(688,981870487184056384),(692,123159127375905),(707,1035908187906162790),(720,3383659),(732,1080944184179867760),(747,3416445),(789,15436316700),(800,86446830160536372779540512),(818,80273610948666),(819,80273610948672),(825,1008886590141939808),(829,10588994084000791658528),(839,9298280541963685626060),(843,1080992560945946667),(847,37781330205425513064038426),(852,113253590360079),(902,15436824666),(904,10552573523848267087904),(955,2629919),(965,3383599),(966,129206508986507),(967,13893189647),(970,1121523315976560841),(972,13892804747),(976,11806425149669892284448),(978,309519165923766780676683456544),(982,2031846),(996,19647258394216945615552526),(1002,3383643),(1037,129206509478086),(1038,19647110820264355939139598),(1045,3481969),(1046,1080992561818869790),(1049,1135026961186545691),(1054,1135035757279698987),(1059,19647258394225192691040270),(1072,32644945066126123295170586),(1079,942110),(1085,1080943079768596527),(1086,14020088508102268911676),(1095,136905574113449),(1107,13356005721448725102666),(1109,19647258394225192691089440),(1126,15100747921),(1137,136904701657257),(1154,128657893703713),(1156,123159932780577),(1166,15032860705),(1179,14020088509751939129436),(1189,19647258443765338347929626),(1206,127008760782983),(1207,11806479192865622065184),(1234,129207784661199),(1242,129207784546474),(1243,79172421148730),(1244,131956429406272),(1245,113259361722383),(1247,131956429406238),(1249,131951865233435),(1251,16108011632),(1253,113253993013263),(1258,79172421148702),(1262,121510666330258),(1267,2957607),(1269,1843233),(1272,1085466478122246174),(1274,1139547611097038878),(1280,13355929156955920621615),(1284,127001244287006),(1292,10201022487),(1298,11806425149670160719904),(1299,1621361843598065703),(1303,109412398870107956040917039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x93415d81490615 0x238c3ca83090142 0xac11c816907a6 0x189a015c0f9001a) (w 0x732030c5eb03ea 0xc040da870d052a 0x85417380e900ce 0xe2c14c8359071e)) (q (w 0x3ec18f802d0606 0x3ae18780f90056 0x134027808f0105 0x3e40068051056e) (w 0x182026c30f0056 0x3ac025404f80d2 0x8e404d404d809a 0xae015804d00a6))) (q (q (w 0xec148881b04f9 0x2fc06480ab015a 0x44c006878d02be 0x31411a81230256) (w 0x2c044814a8077 0xec095800d134a 0x1640af404d81f2 0x5a447187950142)) (q (w 0x3401d804d0472 0xac4f5802b01f2 0x25404785868057 0xee407c800d0016) (w 0xc6a026c30f0056 0x1341dc80f90516 0x4da029c02b061e 0x4b417e82f90faa)))) (q (q (q (w 0x92c02080e30a8e 0x5c0c3872512de 0x12a00bc7330ec6 0xac2020c04d00a6) (w 0x11c49b862706b2 0x11cc51785a10baa 0xecc07481410dba 0x199c0e780950376)) (q (w 0x2d2023c00d0016 0x158436e819f111e 0x19416f826d06b2 0x1b3c0f880470d9a) (w 0x3e435586d70daa 0x11e02080510056 0x229c49b82a1034d 0x22026c5a90bba))) (q (q (w 0x11cc0e5804d0146 0xecc07481410d8a 0x19940e780950376 0x77c07c800d0016) (w 0xc7a004c6b700a2 0x13616982e707ae 0x88411a8a191039 0x73c026830300ce)) (q (w 0x8e407c800d0cca 0xb2029c041008e 0x854181405993ba 0x44030c05901d2) (w 0x4611c80f900a6 0x24008800100c9 0x10401586bd0d6a 0x14402381df0472))))) (q (q (q (q (w 0x73c0dd80e88013 0x52c0a4813a8023 0x67c006800b0022 0x3e411c80610023) (w 0x1e843bb80e080a7 0x134110823500ce 0x14c0e780650606 0x10407c80510022)) (q (w 0x14e0048239008e 0x18ca01bc0370ce5 0x13141ac83710562 0x92c4b785490bae) (w 0x187a030c7330ec6 0x92c06880a90156 0xf9c05880b706ba 0x66c05182ab108e))) (q (q (w 0x50423981cb00c2 0xdc0e781bb00ca 0x77c07c800d0016 0x1c7c10d406180a2) (w 0x412044c0e31066 0x17418883250f32 0xb9c00d80b880bb 0x28607c814d011f)) (q (w 0x14dc29385470211 0x2840f782410a76 0xb7c300835900ba 0x90c1ae8245048e) (w 0x1cb4032806700d2 0xf9c4a5868b0e9e 0x66c13780890d3e 0x3416e8017006e)))) (q (q (q (w 0x1440ef83cf01f2 0x8e4004805300c2 0x5e0158041008e 0xb7a01bc2710e65) (w 0x1cb4037806d00ee 0x1a7c1f3868b0e9e 0xdc0cd826f0112 0x18400b808d00ca)) (q (w 0xac0ef800900a6 0x8e4023804100a2 0x9e402a82de8013 0x17ec033808f00ca) (w 0x12427980db0b72 0x67c00880c30e4e 0xf3c02880f9001a 0x5e015875d0d7e))) (q (q (w 0x2c393816f00c9 0x30c02440538d7e 0x1da402985b9007a 0x8e40048735002e) (w 0x10407c800d008e 0x71c1eb81528013 0x82c10a83a105f6 0x223c00880df01d2)) (q (w 0x148c0bb4017833e 0x13411080670f42 0x5c02c81cf0606 0x77c32f886f0022) (w 0x196432786570436 0x2432186510c8a 0x14401580f90082 0x19040fa86328013)))))) (q (q (q (q (q (w 0x5e004802b00a2 0x67c07b83b9053d 0xc6c0e3818e807b 0x3dc008803d0132) (w 0x3e401183c68023 0xac00880008047 0x10401180f900ca 0x13a000c0090472)) (q (w 0x1b7436680db00f2 0xac00880510daa 0x8c07c8065079e 0x400482390082) (w 0x13cc0ae835c807b 0x1cb441e87631296 0x5a023c0511066 0x194015872500f2))) (q (q (w 0x5e00480410046 0x7f414b831d0379 0xd3c20484c30592 0x106c3d280bd041a) (w 0x175c05780170336 0x140c3c585370b42 0x92c4b785470a92 0xac00884a5008e)) (q (w 0x10401183cf01f2 0x77c00080090472 0x18d200bc051007a 0x1a7c03c887b03ea) (w 0x1a5c06187270ed2 0x8c000803d002e 0x8e4008804100ca 0x24028802b01f2)))) (q (q (q (w 0x5ac4f38a268003 0x5ec14b801f07a2 0x92c1a788471156 0x8e4008865f105a) (w 0x196432b81df0336 0x2400086430c8a 0x14401580f9094a 0x2625082048003)) (q (w 0x8d4181401180ca 0x31400580ee802f 0xf6c0a9809c8047 0x100413e829b00c6) (w 0x2ac056821f01fe 0xac0af81cf017e 0x5c11a81230226 0x340008023018a))) (q (q (w 0xbc047403d81f2 0x8d4091803d00ea 0xf607c8001018a 0x130c10382970379) (w 0xb2436781b704c2 0xa14430835f06c6 0x151c29d882b0836 0x66c11f85370baa)) (q (w 0xf412181150083 0x15c011890901c6 0x241411c8011002e 0x129402880c5123a) (w 0x35c01580f9001a 0x11e00089eb0002 0x5dc063801f0071 0x177407380e50a56))))) (q (q (q (q (w 0x70c121887d0082 0x6d400b803d00ae 0x1f411c80231212 0xb74062812b0246) (w 0x407c800d094a 0x191432c81df0c7a 0x14401586570336 0x44f580470c86)) (q (w 0x7e07c811f0003 0x3e44d282b70459 0x7c02540238002 0x2ea011c2390046) (w 0x8e400f804b0772 0x7e00080f90046 0x5040e580cd0d1d 0x34c0c581cf0376))) (q (q (w 0x1aca005c00d0016 0x8e35a86c504da 0x1cb406d806705fd 0xae011803700a2) (w 0xe636780a50d99 0x754161878f108d 0xe412583ed007e 0x8c01b819b0056)) (q (w 0x194146800b023e 0x8e400f83cf07da 0x8e07c800100a2 0x27c32f402b836a) (w 0x10c4005811f0c9a 0x1914327802b10de 0x407c80230c86 0xf1c00782108017)))) (q (q (q (w 0xe44318400f85ba 0x1c8c3ad82110052 0x3c08f8365093a 0x3e07c80010016) (w 0x4a40b1818d03d1 0x21c01f811f0586 0x3e400783ed0122 0x7a005c0010016)) (q (w 0x407c800b01ea 0x37400a815e8017 0x1cc017833d0036 0x34102803b093a) (w 0x48c1cb80c5046a 0x40628235095e 0x2c4f5800b01f2 0x26fa005c9b90003))) (q (q (w 0x2e000800b004e 0x3600082cb0d5d 0x129c00682a91295 0x112007c0010d5e) (w 0x20c1d3401585ee 0x7e0ed800a8037 0x1284124801d0e21 0x29a00ec0650c56)) (q (w 0x9fc4e3801d119a 0x22c00f800b00a2 0x2dc03887c8803b 0x77c00c82490dfa) (w 0x1944e3862b0942 0xe74000807d03ea 0x9fc04580510016 0x134c12180f28033))))))) (q (q (q (q (q (w 0x38c0cf838f0bee 0x19438680070942 0x22c00c80a70f5a 0x74028800b061e) (w 0x832003c1b504fe 0x7d414086210492 0x28244ea863d119a 0x1914324849703be)) (q (w 0x432e86590c86 0xc00383cf0016 0xa540c9400380a2 0x190c35486b30d7a) (w 0x17c04d40198002 0x4641de8626803b 0x7e35586450c16 0xcc210807101b1))) (q (q (w 0x151c28181ff020e 0x16c1ae801f144a 0x8e400e80650002 0x2c003800300a2) (w 0x7e00581f5119a 0xdec1db81990271 0xc00383af074e 0xc8a011c01f0016)) (q (w 0x3430685ed016e 0x1b52006c9b70002 0x19144e586cd01b6 0xc2014c0010d56) (w 0xd7400c8015052a 0xa40ef800f0102 0x402d81e3003e 0xc11c801d079e)))) (q (q (q (w 0x8c028800b000e 0x66409980ca801f 0x3433d80e0802b 0x3600089bb03be) (w 0x5400680130c91 0x19402d81e3001e 0x74011802903be 0xf3c11c800b0006)) (q (w 0x14400f89bb000e 0x7d44e1400d8002 0x92c035807b0bf6 0x7402d86970ed2) (w 0xc003800b0472 0x196438086bf0dae 0x400680510452 0x44c1d780110007))) (q (q (w 0x8ec00140078006 0x33c0d080428017 0x26d447180b30762 0x402f8169000a) (w 0xf940e040058226 0x16cc22e816507c2 0x15a42d485a10a56 0x2474482819b0002)) (q (w 0x3b40af400d8006 0x24c1d98909012a 0x15a4147800d145e 0x15c48e812b0002) (w 0x212007c003120a 0x4ac031811312da 0x32008c0c5006a 0x35450084b707ae))))) (q (q (q (w 0x31411a891d0766 0x15c04b89050836 0x5c406080110006 0x9f40318005001e) (w 0x8e400b8199005e 0x314095823500a2 0xc07c8097000e 0xc08983af0016)) (q (w 0x1600080268007 0x6c07c400784fe 0x14400384a10da6 0xc84016400b80ca) (w 0x1c187800b0096 0x1e0da80f90006 0xc07a800503e1 0xe9a002c00701f2))) (q (q (w 0xc002807f0512 0x3e407a80f9000e 0x27d2002c003000e 0x14437400b8122) (w 0x17944f8803e801b 0x2c32f824b00d6 0x282419480510336 0x190c3228649001a)) (q (w 0xc0008007000a 0x84012400181f2 0x3140048329045e 0x19411d8239075e) (w 0xc07c80010226 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h59 h91 h95 h97 h107 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1297 18),Z2700,Z3917⟩,⟨Z384,Z1751,Z2997,Z4010⟩,⟨Z720,Z2064,Z3452,Z4110⟩,⟨(R u18 Z985 18),Z2363,Z3739,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1394,Z2762,(R Z3940 u79 79)⟩,⟨(R u65 Z443 65),Z1852,(R u63 (R u59 Z3035 59) 63),(R Z4029 u87 87)⟩,⟨Z785,(R u98 Z2148 98),Z3521,Z4126⟩,⟨Z1059,(R u40 Z2450 40),Z3801,Z1059⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),Z2859,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u91 Z546 91),(R Z1901 u97 97),(R (R Z3198 u61 61) u64 64),(R Z4062 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2240,Z3602,Z4143⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2557 18) 34),Z3848,(R u82 Z1114 82)⟩⟩,⟨⟨Z287,(R (R Z1628 u31 31) u64 64),Z2946,(R Z3982 u87 87)⟩,⟨Z632,(R (R Z1984 u47 47) u55 55),Z3323,(R Z4081 u107 107)⟩,⟨(R u82 Z914 82),Z2333,Z3661,Z4160⟩,⟨Z1192,(R (R Z2645 u119 119) u123 123),Z3895,Z1192⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1305 18),(R (R Z2724 u55 55) u61 61),(R Z3924 u93 93)⟩,⟨(R Z403 u104 104),Z1779,Z3004,Z4014⟩,⟨Z735,Z2088,Z3464,(R Z4114 u107 107)⟩,⟨(R u82 Z1000 82),Z2368,Z3758,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1412,Z2782,Z3949⟩,⟨Z455,Z1875,(R u59 Z3074 59),(R Z4033 u87 87)⟩,⟨Z791,(R u59 Z2173 59),Z3542,Z4130⟩,⟨(R u18 Z1081 18),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3809,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1503,(R (R Z2908 u104 104) u119 119),(R Z3969 u79 79)⟩,⟨Z612,(R u34 Z1910 34),(R Z3203 u64 64),(R Z4067 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2300 u47 47) u61 61),Z3615,Z4148⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2583 82) 98),Z3856,(R u82 Z1121 82)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨Z643,(R (R Z2010 u111 111) u119 119),Z3335,Z4093⟩,⟨Z936,Z2341,Z3680,Z4164⟩,⟨(R (R Z1229 u87 87) u96 96),Z2670,(R Z3902 u93 93),(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R u1 Z417 1),(R (R Z1796 u97 97) u107 107),Z3015,(R (R Z4019 u87 87) u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2112 u97 97) u107 107),Z3489,(R Z4118 u107 107)⟩,⟨(R u82 Z1012 82),Z2374,Z3763,(R u82 Z1012 82)⟩⟩,⟨⟨Z139,(R u91 Z1428 91),Z2789,Z3955⟩,⟨Z512,Z1882,(R Z3097 u64 64),(R (R Z4054 u93 93) u107 107)⟩,⟨Z814,(R Z2192 u47 47),Z3560,Z4135⟩,⟨(R u18 Z1089 18),(R (R (R Z2487 u104 104) u108 108) u128 128),Z3823,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1515,Z2912,(R Z3973 u79 79)⟩,⟨Z618,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R Z4072 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2323 u111 111) u125 125),Z3619,Z4152⟩,⟨(R (R Z1154 u31 31) u55 55),(R u59 Z2603 59),Z3866,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R (R Z670 u79 79) u93 93),(R u40 Z2017 40),Z3384,Z4101⟩,⟨(R u91 Z963 91),Z2345,Z3706,(R u91 Z963 91)⟩,⟨(R Z1259 u27 27),Z2680,Z3908,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨Z88,(R u95 (R u91 Z1372 91) 95),Z2753,Z3936⟩,⟨(R u1 Z424 1),(R u98 Z1828 98),(R u63 (R u59 Z3023 59) 63),(R Z4024 u87 87)⟩,⟨Z780,(R u34 Z2125 34),Z3496,(R Z4122 u107 107)⟩,⟨Z1037,Z2380,Z3793,Z1037⟩⟩,⟨⟨Z184,Z1455,Z2799,Z3959⟩,⟨Z525,Z1893,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4058 u93 93)⟩,⟨(R (R Z824 u79 79) u96 96),Z2229,Z3591,Z4139⟩,⟨(R u82 Z1107 82),(R Z2537 u97 97),Z3830,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1546,(R u59 Z2926 59),(R Z3977 u79 79)⟩,⟨Z624,(R u98 Z1949 98),Z3317,(R Z4076 u96 96)⟩,⟨(R u82 Z907 82),Z2329,Z3635,Z4156⟩,⟨Z1187,Z2624,Z3875,Z1187⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u98 Z1739 98),Z2989,Z4005⟩,⟨Z695,(R u40 Z2025 40),Z3439,Z4106⟩,⟨(R u18 Z972 18),Z2358,Z3724,(R u18 Z972 18)⟩,⟨(R Z1286 u93 93),Z2691,Z3913,(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1299 18),Z2710,Z3918⟩,⟨Z387,Z1764,Z2998,Z4011⟩,⟨Z721,Z2065,Z3460,Z4111⟩,⟨(R u82 Z997 82),Z2364,Z3741,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1406,Z2778,(R Z3943 u87 87)⟩,⟨(R u65 Z449 65),Z1866,(R u59 (R Z3042 u27 27) 59),(R Z4030 u87 87)⟩,⟨Z786,(R u98 Z2151 98),Z3536,Z4127⟩,⟨(R (R Z1070 u87 87) u93 93),(R u40 Z2453 40),Z3803,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),Z1500,(R (R Z2881 u55 55) u64 64),(R (R Z3965 u79 79) u93 93)⟩,⟨Z588,(R Z1903 u97 97),(R (R Z3199 u61 61) u64 64),(R Z4063 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2276,Z3603,Z4145⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2560 18) 34),Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨Z288,(R (R Z1629 u31 31) u64 64),Z2947,(R Z3985 u93 93)⟩,⟨Z634,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3325,Z4083⟩,⟨(R u82 (R Z916 u66 66) 82),Z2335,Z3663,Z4161⟩,⟨Z1202,(R (R Z2646 u119 119) u123 123),Z3896,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨(R Z405 u104 104),Z1782,Z3007,Z4015⟩,⟨(R (R Z747 u31 31) u47 47),Z2096,Z3465,(R Z4115 u107 107)⟩,⟨(R u82 Z1007 82),Z2369,Z3759,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1413,Z2783,(R Z3950 u107 107)⟩,⟨Z486,Z1877,(R u59 Z3075 59),(R (R Z4050 u93 93) u96 96)⟩,⟨Z793,(R u59 Z2180 59),Z3543,Z4131⟩,⟨(R u18 Z1083 18),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3813,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1504,(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨(R Z614 u108 108),(R u34 Z1911 34),Z3220,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2302 u47 47) u61 61),Z3616,Z4149⟩,⟨Z1132,(R u98 (R u82 Z2586 82) 98),Z3857,Z1132⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨Z651,(R u40 Z2013 40),Z3337,Z4095⟩,⟨(R Z941 u27 27),Z2342,Z3682,Z4165⟩,⟨(R (R Z1232 u87 87) u96 96),Z2671,(R Z3903 u96 96),(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨(R u1 Z420 1),Z1799,Z3016,(R Z4020 u87 87)⟩,⟨Z777,(R (R Z2114 u97 97) u107 107),Z3491,(R Z4119 u107 107)⟩,⟨Z1021,Z2375,Z3764,Z1021⟩⟩,⟨⟨Z146,(R u91 Z1429 91),Z2793,Z3956⟩,⟨Z513,Z1886,Z3112,(R Z4055 u93 93)⟩,⟨Z816,Z2224,Z3561,Z4136⟩,⟨(R u18 Z1094 18),Z2488,Z3826,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1516,(R u59 Z2915 59),(R Z3974 u79 79)⟩,⟨Z620,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),(R Z4073 u96 96)⟩,⟨(R u82 Z902 82),(R (R Z2325 u111 111) u125 125),Z3620,Z4153⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2609 59),Z3868,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z322,(R u98 Z1735 98),Z2965,Z4000⟩,⟨Z671,(R u40 Z2019 40),Z3385,(R Z4103 u107 107)⟩,⟨(R Z966 u87 87),Z2351,Z3716,(R Z966 u87 87)⟩,⟨(R u91 Z1265 91),Z2681,Z3909,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 (R u91 Z1378 91) 95),Z2755,Z3937⟩,⟨(R u1 Z426 1),(R u98 Z1829 98),(R u63 (R u59 Z3024 59) 63),(R Z4025 u87 87)⟩,⟨Z781,(R u34 Z2132 34),Z3498,(R Z4123 u107 107)⟩,⟨Z1038,Z2381,Z3794,Z1038⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2802,Z3960⟩,⟨Z530,Z1894,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4059 u93 93)⟩,⟨(R (R Z828 u79 79) u96 96),Z2230,Z3594,Z4140⟩,⟨(R u82 Z1108 82),(R Z2538 u97 97),Z3831,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1547 u93 93) u96 96),(R u59 Z2927 59),(R Z3978 u79 79)⟩,⟨Z628,(R Z1955 u104 104),Z3318,(R Z4077 u96 96)⟩,⟨(R u82 Z909 82),Z2330,Z3639,Z4157⟩,⟨Z1189,Z2636,Z3878,Z1189⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u98 Z1742 98),Z2992,Z4006⟩,⟨Z698,(R u40 Z2027 40),Z3445,Z4107⟩,⟨(R u18 Z974 18),Z2359,Z3733,(R u18 Z974 18)⟩,⟨Z1288,Z2692,Z3914,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1302 18),(R (R Z2721 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R Z401 u104 104),Z1769,Z3001,Z4012⟩,⟨Z722,Z2068,Z3462,Z4112⟩,⟨(R u82 Z998 82),Z2365,Z3745,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1407,Z2779,(R Z3945 u93 93)⟩,⟨(R u65 Z450 65),Z1868,Z3071,(R Z4031 u87 87)⟩,⟨Z787,(R u98 Z2152 98),Z3538,Z4128⟩,⟨Z1076,(R (R Z2458 u47 47) u64 64),Z3806,Z1076⟩⟩,⟨⟨(R u1 Z206 1),Z1501,(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z3966 u79 79) u96 96)⟩,⟨Z590,Z1905,(R (R Z3200 u61 61) u64 64),(R Z4064 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2297 u47 47) u61 61),Z3613,Z4146⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2561 18) 34),Z3854,(R u82 Z1119 82)⟩⟩,⟨⟨Z293,(R (R Z1630 u31 31) u64 64),Z2948,(R Z3986 u93 93)⟩,⟨Z637,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3327,Z4085⟩,⟨Z917,Z2337,Z3665,Z4162⟩,⟨Z1224,Z2647,(R Z3897 u79 79),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2732,Z3928⟩,⟨Z406,Z1791,Z3010,Z4016⟩,⟨(R (R Z748 u31 31) u47 47),Z2100,Z3467,(R Z4116 u107 107)⟩,⟨(R u82 Z1009 82),Z2370,Z3761,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1418 u27 27),Z2787,Z3951⟩,⟨Z498,Z1880,(R u59 Z3080 59),(R Z4051 u93 93)⟩,⟨Z796,(R u59 Z2186 59),Z3553,Z4132⟩,⟨(R u18 Z1087 18),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3816,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1510,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3971 u79 79)⟩,⟨(R Z615 u108 108),(R u40 (R u34 Z1918 34) 40),Z3221,(R Z4069 u96 96)⟩,⟨(R u18 Z890 18),Z2307,Z3617,Z4150⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z3860,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z653,(R u40 Z2014 40),Z3339,Z4097⟩,⟨(R u91 Z951 91),Z2343,Z3684,Z4166⟩,⟨(R (R Z1233 u87 87) u96 96),Z2678,Z3906,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 (R u91 Z1368 91) 95),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u1 Z421 1),(R u40 (R u34 Z1810 34) 40),Z3017,(R Z4022 u87 87)⟩,⟨Z778,Z2117,Z3493,(R Z4120 u107 107)⟩,⟨Z1023,Z2376,Z3773,Z1023⟩⟩,⟨⟨Z172,(R u91 Z1430 91),Z2794,Z3957⟩,⟨Z517,Z1887,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4056 u93 93)⟩,⟨Z818,Z2227,Z3582,Z4137⟩,⟨(R u18 Z1095 18),Z2512,Z3827,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1525,(R u59 Z2916 59),(R Z3975 u79 79)⟩,⟨Z621,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R Z4074 u96 96)⟩,⟨(R u82 Z903 82),(R (R Z2326 u111 111) u125 125),Z3632,Z4154⟩,⟨Z1182,(R u59 Z2614 59),Z3873,Z1182⟩⟩,⟨⟨Z330,(R u98 Z1736 98),Z2966,Z4003⟩,⟨Z681,(R u40 Z2020 40),Z3395,Z4104⟩,⟨Z970,Z2356,Z3719,Z970⟩,⟨Z1271,Z2682,Z3911,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 (R u91 Z1379 91) 95),Z2756,Z3938⟩,⟨(R u65 Z437 65),(R u98 Z1841 98),(R u63 (R u59 Z3029 59) 63),(R Z4027 u87 87)⟩,⟨Z783,(R u34 Z2134 34),Z3500,Z4124⟩,⟨Z1043,Z2435,Z3799,Z1043⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1470 u31 31) u61 61),Z2804,(R Z3961 u79 79)⟩,⟨(R Z536 u27 27),Z1898,Z3177,(R Z4060 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2232,Z3595,Z4141⟩,⟨(R u82 Z1109 82),(R Z2539 u97 97),Z3832,(R u82 Z1109 82)⟩⟩,⟨⟨Z275,(R (R Z1548 u93 93) u96 96),(R u59 Z2928 59),(R Z3979 u79 79)⟩,⟨Z630,Z1958,Z3319,(R Z4078 u96 96)⟩,⟨(R u82 Z910 82),Z2331,Z3641,Z4158⟩,⟨Z1190,(R (R Z2641 u119 119) u123 123),Z3879,Z1190⟩⟩,⟨⟨Z353,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2994,Z4008⟩,⟨Z710,(R u40 Z2028 40),Z3446,Z4108⟩,⟨(R u18 Z981 18),Z2361,Z3735,(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),Z2696,Z3915,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨(R Z402 u104 104),Z1778,Z3003,Z4013⟩,⟨Z723,Z2077,Z3463,Z4113⟩,⟨(R u82 Z999 82),Z2367,Z3756,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1411,Z2781,(R Z3946 u96 96)⟩,⟨(R u65 Z452 65),Z1874,(R u59 Z3073 59),(R Z4032 u87 87)⟩,⟨Z789,(R u98 Z2160 98),Z3540,Z4129⟩,⟨(R u18 Z1077 18),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3808,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1502,(R (R Z2907 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z608,(R u40 (R u34 Z1906 34) 40),(R (R Z3201 u61 61) u64 64),(R Z4065 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2299 u47 47) u61 61),Z3614,Z4147⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2577 82) 98),Z3855,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R (R Z1631 u31 31) u64 64),Z2958,(R Z3988 u96 96)⟩,⟨Z638,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3328,Z4091⟩,⟨Z924,Z2339,Z3670,Z4163⟩,⟨Z1227,Z2665,(R Z3900 u87 87),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),Z2736,(R Z3929 u107 107)⟩,⟨(R u1 Z411 1),(R (R Z1794 u97 97) u107 107),Z3013,(R (R Z4018 u87 87) u93 93)⟩,⟨(R (R Z749 u31 31) u47 47),Z2109,Z3488,(R Z4117 u107 107)⟩,⟨(R u82 Z1011 82),Z2371,Z3762,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1424 91),Z2788,Z3952⟩,⟨(R Z510 u66 66),Z1881,(R u59 Z3081 59),(R Z4053 u93 93)⟩,⟨Z797,(R u59 Z2190 59),Z3555,Z4133⟩,⟨(R u18 Z1088 18),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3817,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1513,(R (R Z2911 u104 104) u128 128),(R Z3972 u79 79)⟩,⟨(R Z616 u108 108),(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),(R Z4070 u96 96)⟩,⟨(R u18 Z891 18),Z2320,Z3618,Z4151⟩,⟨(R (R Z1153 u31 31) u55 55),Z2594,Z3861,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R u34 (R u1 Z1669 1) 34),(R Z2962 u123 123),(R Z3996 u107 107)⟩,⟨(R (R Z665 u79 79) u93 93),(R u40 Z2016 40),Z3378,Z4099⟩,⟨(R u91 Z952 91),Z2344,Z3688,Z4167⟩,⟨Z1235,Z2679,(R Z3907 u107 107),Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u91 Z1369 91),(R (R Z2752 u119 119) u125 125),Z3934⟩,⟨(R u1 Z423 1),(R u40 (R u34 Z1811 34) 40),(R u63 (R u59 Z3019 59) 63),(R (R Z4023 u87 87) u107 107)⟩,⟨Z779,(R u34 Z2122 34),Z3495,(R Z4121 u107 107)⟩,⟨Z1025,Z2377,Z3774,Z1025⟩⟩,⟨⟨Z176,Z1436,Z2795,Z3958⟩,⟨Z519,Z1892,(R (R Z3119 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨Z821,Z2228,Z3589,Z4138⟩,⟨(R u82 Z1103 82),Z2525,Z3829,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1545,Z2922,(R Z3976 u79 79)⟩,⟨Z622,(R u98 Z1948 98),(R Z3229 u128 128),(R Z4075 u96 96)⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),Z3633,Z4155⟩,⟨Z1184,Z2623,Z3874,Z1184⟩⟩,⟨⟨Z333,(R u98 Z1737 98),Z2978,Z4004⟩,⟨Z694,(R u40 Z2021 40),Z3427,Z4105⟩,⟨(R u18 Z971 18),Z2357,Z3721,(R u18 Z971 18)⟩,⟨(R u91 Z1277 91),Z2690,Z3912,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u91 Z1391 91) u123 123),Z2757,Z3939⟩,⟨(R u65 Z441 65),(R (R Z1850 u104 104) u108 108),(R u63 (R u59 Z3030 59) 63),(R Z4028 u87 87)⟩,⟨Z784,(R u34 Z2137 34),Z3505,Z4125⟩,⟨Z1048,(R u40 Z2446 40),Z3800,Z1048⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1471 u31 31) u61 61),Z2805,(R Z3962 u79 79)⟩,⟨(R u91 Z541 91),(R Z1900 u97 97),Z3197,(R Z4061 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2235,Z3596,Z4142⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),Z3847,(R u82 Z1113 82)⟩⟩,⟨⟨Z277,Z1617,Z2932,(R Z3980 u79 79)⟩,⟨Z631,(R u40 Z1962 40),Z3321,Z4079⟩,⟨(R u82 Z912 82),Z2332,Z3649,Z4159⟩,⟨Z1191,(R (R Z2642 u119 119) u123 123),Z3881,Z1191⟩⟩,⟨⟨Z374,Z1746,Z2995,Z4009⟩,⟨Z718,(R u40 Z2031 40),Z3451,Z4109⟩,⟨(R u18 Z982 18),Z2362,Z3738,(R u18 Z982 18)⟩,⟨(R u18 Z1293 18),Z2699,Z3916,(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
