import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434217) (lf 14564335817) (lf 1941613)) (node (node (lf 3154370571) (lf 105565599039546) (lf 3154370571) (lf 3154370571)) (lf 12684992653) (lf 132505178595533) (lf 942183)) (node (node (lf 101715094462613) (lf 16107044965) (lf 101715094462613) (lf 101715094462613)) (lf 12685058227) (lf 53332287348809) (lf 3178789)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 9298154428528259072156) (lf 3285391))) (node (node (node (lf 13355786375) (lf 128653464518686) (lf 13355786375) (lf 13355786375)) (lf 95668787273890) (lf 120410282221707) (lf 132507057627309)) (node (node (lf 1204243) (lf 12885729344) (lf 1204243) (lf 1204243)) (lf 35737416622125) (lf 8265082710607389065360) (lf 16980599019)) (node (lf 32437673631771) (lf 35737953443865) (lf 123709622395033) (lf 3359035)) (node (lf 18144022437905) (lf 106115557105825) (lf 123709555343520) (lf 3539325))) (node (node (node (lf 900812294652559497) (lf 835619) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637881001) (lf 14027432139) (lf 1657386792259289136)) (node (node (lf 15944596496403) (lf 15704342595) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 133605361344659) (lf 139104664527037)) (node (lf 120407060603019) (lf 103916399648939) (lf 990912328639266970) (lf 3375433)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 7047274567) (lf 128652524994576))) (node (node (node (lf 95117487743115) (lf 138550143057966) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 114363102478534) (lf 1126034063570518226)) (node (node (lf 118207768879251) (lf 14630559834) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 14832803989) (lf 3350935)) (node (lf 103914654638235) (lf 68723570860077) (lf 139103053766869) (lf 3408225)) (node (lf 106113677861009) (lf 113812943986823) (lf 1630362445917274154) (lf 10201382936)))) (node (node (node (node (lf 1597575) (lf 10603642910) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 14564270217) (lf 68727060930637)) (node (node (lf 5301985311) (lf 123157785346106) (lf 5301985311) (lf 5301985311)) (lf 1433647) (lf 114912858284177) (lf 843831)) (node (node (lf 119307280507017) (lf 15704342630) (lf 119307280507017) (lf 119307280507017)) (lf 16443187381) (lf 14564384981) (lf 3309861)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 12986944727638820388896) (lf 3482023))) (node (node (node (lf 891803995751907463) (lf 442403) (lf 891803995751907463) (lf 891803995751907463)) (lf 7046766631) (lf 129206509461643) (lf 9298240007367613317292)) (node (node (lf 3422773267) (lf 131954281152576) (lf 3422773267) (lf 3422773267)) (lf 62125695688721) (lf 8855446076609772716176) (lf 16846315739)) (node (lf 32437539397643) (lf 12416622745) (lf 1794139) (lf 3350935)) (node (lf 53328528793617) (lf 106115490054304) (lf 106994141352965631956762658) (lf 86871082516496))) (node (node (node (lf 614411) (lf 16107044899) (lf 614411) (lf 614411)) (lf 58827026571307) (lf 14832771277) (lf 132506789224625)) (node (node (lf 99516339658901) (lf 16913031292) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 5973385299) (lf 1139548161054703804)) (node (lf 102815008776331) (lf 138001260044443) (lf 1810525) (lf 3457359)) (node (lf 88521357598865) (lf 1679561) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 1597494) (lf 95118293082253) (lf 95118293082253)) (lf 8633913990596238000266) (lf 1712209) (lf 1126033512673722546)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 133603213615283) (lf 119311441748167) (lf 3383707)) (node (lf 121506572230805) (lf 68723839311901) (lf 139103053766813) (lf 3539297)) (node (lf 8265006124671624773784) (lf 927851487757353094) (lf 131407546245291) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 58829979623499) (lf 139104396091627)) (node (node (lf 114910844559497) (lf 131953878499386) (lf 114910844559497) (lf 114910844559497)) (lf 131403384971431) (lf 132506252353741) (lf 16443449529)) (node (node (lf 119309428007061) (lf 131957099724906) (lf 119309428007061) (lf 119309428007061)) (lf 3825655847) (lf 123709622509721) (lf 3309867)) (node (lf 10738720922) (lf 35738221944865) (lf 12986944727638820388896) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 12886237248) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 8634004080183119200394) (lf 16040943823)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 16846119099)) (node (lf 50031738740763) (lf 12416524441) (lf 1558296054712647706) (lf 3506497)) (node (lf 53328528777241) (lf 614467) (lf 860261) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 14832738445) (lf 1085498367650955440)) (node (node (lf 954862087519273109) (lf 15369617486) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030800529) (lf 14564368595) (lf 2056431)) (node (lf 120409073868939) (lf 1126003273486385306) (lf 68725718605853) (lf 3342675)) (node (lf 123705863954577) (lf 1876173) (lf 16175145161) (lf 102264782405656))) (node (node (node (lf 918828891648401546) (lf 15033172022) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 62128917192783) (lf 16443662549)) (node (node (lf 963853893275631750) (lf 15369764960) (lf 963853893275631750) (lf 963853893275631750)) (lf 1089970077883973778) (lf 118761685926086) (lf 3391773)) (node (lf 121508719763613) (lf 139101174472891) (lf 123709890863261) (lf 3359083)) (node (lf 319523) (lf 5973352521) (lf 131407411962027) (lf 105563585773596)))) (node (node (node (node (lf 188423) (lf 123155906297886) (lf 188423) (lf 188423)) (lf 1026919682631073954) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 936845489248239752) (lf 113262583201856) (lf 936845489248239752) (lf 936845489248239752)) (lf 130853696299178) (lf 123709085524113) (lf 16376332472)) (node (lf 7969822190145161576596) (lf 11437233557518980268054) (lf 15101272277) (lf 3162419)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 123709622460577) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 14631067738) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 5436448843) (lf 1974385)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 133605361361107) (lf 1711436585662906428)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 121510733439131) (lf 3293509)) (node (lf 35736342700049) (lf 1663171) (lf 1908965) (lf 119856431841296))) (node (node (node (lf 909820593553113227) (lf 113261375242286) (lf 909820593553113227) (lf 909820593553113227)) (lf 96218878664843) (lf 1504246261309063238) (lf 138005152948435)) (node (node (lf 30238650343447) (lf 138552290541646) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 14832836821) (lf 3195139)) (node (lf 1286173) (lf 35738222026797) (lf 123709890978005) (lf 3490139)) (node (lf 123705863938201) (lf 56630151028807) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 5301739527) (lf 15704342582) (lf 5301739527) (lf 5301739527)) (lf 15906218155) (lf 62128917192777) (lf 16980549845)) (node (node (lf 48932092846103) (lf 138553498501216) (lf 48932092846103) (lf 48932092846103)) (lf 4094107701) (lf 118761685827734) (lf 3408159)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 9298167940976811344076) (lf 3178861)) (node (lf 1368227) (lf 14027399367) (lf 9224444023324234498218) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 434221) (lf 15638077641) (lf 68727060930667)) (node (node (lf 5301854219) (lf 13087752250) (lf 5301854219) (lf 5301854219)) (lf 15906349229) (lf 114912858316945) (lf 942167)) (node (node (lf 88520954929289) (lf 16108003440) (lf 88520954929289) (lf 88520954929289)) (lf 16443154611) (lf 53332287332377) (lf 3195173)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 9298167940976408625308) (lf 3375473))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 92370185240710) (lf 129206375243915) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 15369502784) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 8855378520966094717072) (lf 16980599003)) (node (lf 50029859676187) (lf 11511025036863824265240) (lf 15101272217) (lf 3391803)) (node (lf 35736342749209) (lf 106115288670369) (lf 1013430876934635680) (lf 3383707))) (node (node (node (lf 1138699) (lf 1335398) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 14832738507) (lf 132507192074417)) (node (node (lf 29139004497941) (lf 15705071722) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 8929206034056162730178) (lf 139104664395965)) (node (lf 120409073885339) (lf 103916399648923) (lf 1126020867820241050) (lf 3162443)) (node (lf 88521357631633) (lf 1646787) (lf 7047274535) (lf 131951059927056))) (node (node (node (lf 112709673787531) (lf 12482723894) (lf 112709673787531) (lf 112709673787531)) (lf 129205167022219) (lf 130855844045002) (lf 1126034063570518194)) (node (node (lf 87421443301511) (lf 15369715802) (lf 87421443301511) (lf 87421443301511)) (lf 63225878470707) (lf 1761367) (lf 3482023)) (node (lf 121506840682651) (lf 68723570860061) (lf 121510733455517) (lf 3473761)) (node (lf 123705863905425) (lf 118210990497927) (lf 1630361895557480490) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 102265185058846) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 15638012041) (lf 110016382146554406048989228)) (node (node (lf 3288473613) (lf 15369453626) (lf 3288473613) (lf 3288473613)) (lf 3288719403) (lf 132506252353743) (lf 712759)) (node (node (lf 119309428007063) (lf 16107044966) (lf 119309428007063) (lf 119309428007063)) (lf 12685058197) (lf 119311441764505) (lf 3326245)) (node (lf 88521357615255) (lf 9298010295745849426076) (lf 1585320401323098144) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 1335350) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 129207314768011) (lf 16175194347)) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (lf 35737416605713) (lf 1728595) (lf 16846315707)) (node (lf 50031738724379) (lf 106115288604825) (lf 51133398212635) (lf 3375425)) (node (lf 53330676293663) (lf 106115489988768) (lf 1053967672365564066) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16107462768) (lf 2885902347) (lf 2885902347)) (lf 58827831877675) (lf 15906513101) (lf 1085498367919587536)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 7852433491) (lf 1139548161054572732)) (node (lf 120407194820747) (lf 846779546229620890) (lf 53332555817037) (lf 3342673)) (node (lf 106113677910169) (lf 1745097) (lf 62129454243913) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 13825065014) (lf 112710479126669) (lf 112710479126669)) (lf 3288703019) (lf 53331750412365) (lf 2007157)) (node (node (lf 118208171532423) (lf 133055537627226) (lf 118208171532423) (lf 118208171532423)) (lf 133602810945683) (lf 119311441748119) (lf 3326221)) (node (lf 121506572230797) (lf 106115557187765) (lf 139103322218709) (lf 3162467)) (node (lf 8265006124671624773776) (lf 963880284776317062) (lf 130307900334283) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 113260301500446) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 58829979639883) (lf 132507057873101)) (node (node (lf 114910844690577) (lf 138550948364346) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688294) (lf 123709085556881) (lf 15638143161)) (node (node (lf 119309428007049) (lf 138554169589866) (lf 119309428007049) (lf 119309428007049)) (lf 3825655831) (lf 14564384969) (lf 3359023)) (node (lf 10738720918) (lf 11806208974138999439392) (lf 123709890961617) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 8634058123378647646346) (lf 16040943791)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 120410953392339) (lf 2072701)) (node (lf 87421711769747) (lf 864792845361676440) (lf 1558296054712582170) (lf 3522881)) (node (lf 35736342732817) (lf 680003) (lf 893029) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 11677384750) (lf 11476885643) (lf 11476885643)) (lf 90067113590792198824411146) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 13825261646) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 14832804051) (lf 2048238)) (node (lf 8043492070650799079562) (lf 1126002723126591642) (lf 68725987057749) (lf 3359067)) (node (lf 123708011454623) (lf 1876181) (lf 16175145129) (lf 105563317338136))) (node (node (node (lf 918828892453707914) (lf 827446) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 53331750412305) (lf 16443662517)) (node (node (lf 963857191810515078) (lf 15033221216) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482805) (lf 972895731106496662) (lf 3490077)) (node (lf 103914386137229) (lf 139100906021045) (lf 139103322218653) (lf 3391851)) (node (lf 352291) (lf 7047094345) (lf 131407411765419) (lf 13087506460)))) (node (node (node (node (lf 319495) (lf 10604027934) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 129206509478091) (lf 130307900154029)) (node (node (lf 936845490254913676) (lf 117660629778496) (lf 936845490254913676) (lf 936845490254913676)) (lf 130853696299174) (lf 132505178546321) (lf 134155989614776)) (node (lf 7969822190145161576584) (lf 1515577) (lf 123709622493337) (lf 3309875)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 123709823844560) (lf 3416479))) (node (node (node (lf 900803498022609030) (lf 15033172003) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879653513) (lf 7315529805) (lf 1657386792527921232)) (node (node (lf 14161240211) (lf 1876163) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 133605361377491) (lf 1711436585126035516)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 121510733373595) (lf 3342661)) (node (lf 53328528744465) (lf 1728707) (lf 1941733) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 15369355310) (lf 1155085) (lf 1155085)) (lf 102815948431499) (lf 131405666967751) (lf 134706483716307)) (node (node (lf 47830836371475) (lf 14362132566) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320592) (lf 16443449557) (lf 3260675)) (node (lf 85835946946058649289785356) (lf 35738222026781) (lf 123709890977997) (lf 3539291)) (node (lf 106113677893777) (lf 56630151012359) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 3154370577) (lf 16107044918) (lf 3154370577) (lf 3154370577)) (lf 12685025453) (lf 62128917192721) (lf 16980549813)) (node (node (lf 31337759285257) (lf 835685) (lf 31337759285257) (lf 31337759285257)) (lf 7852204085) (lf 118211594469526) (lf 3473695)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 8265136760400524181660) (lf 3244397)) (node (lf 1400995) (lf 14564270279) (lf 9224444023324234301610) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 14027399305) (lf 68726792478797)) (node (node (lf 3154370567) (lf 113262180548666) (lf 3154370567) (lf 3154370567)) (lf 15906218125) (lf 123709085573321) (lf 942135)) (node (node (lf 101715631349911) (lf 16242221170) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 53332287234073) (lf 3227941)) (node (lf 1302559) (lf 139100905906333) (lf 1843297) (lf 3408241))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 95668720124038) (lf 129207314800843) (lf 8855504637150434525356)) (node (node (lf 3422740499) (lf 12885737536) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 8855446076609906966672) (lf 16980598971)) (node (lf 32437539397651) (lf 106115288703129) (lf 14564270233) (lf 3506491)) (node (lf 53328528793625) (lf 869298094524989600) (lf 1859683) (lf 83572547584016))) (node (node (node (lf 106507) (lf 15704342563) (lf 106507) (lf 106507)) (lf 8560118009301034123400) (lf 15906480331) (lf 132507057856689)) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 8043744303020015894674) (lf 139104127525053)) (node (lf 102815008776339) (lf 103916399583387) (lf 1126020867820175514) (lf 3359055)) (node (lf 106113677910173) (lf 1679555) (lf 6913024071) (lf 133050571571216))) (node (node (node (lf 95118293049483) (lf 12885426230) (lf 95118293049483) (lf 95118293049483)) (lf 6862972516324592599178) (lf 130855844044998) (lf 1126034063570387122)) (node (node (lf 118208171548823) (lf 14630568026) (lf 118208171548823) (lf 118208171548823)) (lf 92487031301390908245950482) (lf 5973401683) (lf 3514795)) (node (lf 86322065875085) (lf 68723839311925) (lf 139103053766861) (lf 3490145)) (node (lf 123708011454617) (lf 118211393151111) (lf 131407546245347) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 105563719991326) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 8560262142083443769480) (lf 110016824868412175078228012)) (node (node (lf 44533509398541) (lf 12483084346) (lf 44533509398541) (lf 44533509398541)) (lf 1360113478899417126) (lf 123709085573265) (lf 16443580633)) (node (node (lf 119307817394325) (lf 16241279078) (lf 119307817394325) (lf 119307817394325)) (lf 16443220149) (lf 123709622509769) (lf 3162407)) (node (lf 87971601793174) (lf 9298023808193998979228) (lf 1585320401323032608) (lf 3309941))) (node (node (node (lf 92918464454791) (lf 12483584058) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 8634058124478226456770) (lf 16175194319)) (node (node (lf 5570453523) (lf 13825065027) (lf 5570453523) (lf 5570453523)) (lf 62126769446957) (lf 63228026216531) (lf 16846250203)) (node (lf 50029859659795) (lf 12953526441) (lf 1558296054712647754) (lf 3408193)) (node (lf 18143888220177) (lf 106115221553312) (lf 1089996469384528034) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 58827831894059) (lf 14027432077) (lf 1085498367919587504)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751733905) (lf 7852466261) (lf 1139548160517701820)) (node (lf 120409073901723) (lf 1126003273486450858) (lf 68725987057755) (lf 3162451)) (node (lf 123705863954585) (lf 1876169) (lf 62129454243881) (lf 10939990040))) (node (node (node (lf 112711552966797) (lf 14362001462) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 53331750412361) (lf 13724904574675183108148)) (node (node (lf 711652314142883974) (lf 138553095848026) (lf 711652314142883974) (lf 711652314142883974)) (lf 133603213598867) (lf 119311441649815) (lf 3211543)) (node (lf 103914654638229) (lf 106115557187757) (lf 123709890928797) (lf 3309929)) (node (lf 8265006124671624741008) (lf 1646665) (lf 130307900334251) (lf 10469425180)))) (node (node (node (node (lf 873787397950750854) (lf 117658348077086) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 99739700883462732043010058) (lf 132507057873069)) (node (node (lf 792721505079361672) (lf 12885450816) (lf 792721505079361672) (lf 792721505079361672)) (lf 1071953480082866342) (lf 132505178579089) (lf 16376463576)) (node (node (lf 6789122479188201341064) (lf 138554572243056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405351) (lf 119311441666201) (lf 3408175)) (node (lf 10671571094) (lf 1441187618913452080) (lf 123709890961569) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 13825761358) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 8634058124478159274122) (lf 16040714415)) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 133605092925651) (lf 1711436585663037532)) (node (lf 87421711769739) (lf 1531963) (lf 1558295504352788506) (lf 3547567)) (node (lf 53328528777233) (lf 811075) (lf 958565) (lf 13087408144))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 90068884478223274941366282) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 16443416787) (lf 3162371)) (node (lf 8043618171440365453450) (lf 1548349) (lf 68725987057741) (lf 3391835)) (node (lf 88521223381137) (lf 1026937276964864194) (lf 15638012073) (lf 13087473688))) (node (node (node (lf 2080514059) (lf 1876022) (lf 2080514059) (lf 2080514059)) (lf 12684992683) (lf 62127843434513) (lf 139104664576213)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 3825639475) (lf 118761685926038) (lf 3522845)) (node (lf 121506572181645) (lf 103916399599773) (lf 139103053717661) (lf 3457387)) (node (lf 417827) (lf 7047159881) (lf 138004481532075) (lf 113260167282716)))) (node (node (node (node (lf 581639) (lf 15369224222) (lf 581639) (lf 581639)) (lf 88859811120682653817520134) (lf 113813212455051) (lf 139104396091597)) (node (node (lf 936845490254913672) (lf 119859653066816) (lf 936845490254913672) (lf 936845490254913672)) (lf 130853629149350) (lf 132506252353681) (lf 15571026104)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 14564368537) (lf 3359031)) (node (lf 35736342749213) (lf 11806208974138999439392) (lf 123709823844512) (lf 3473789))) (node (node (node (lf 900812294115631238) (lf 15033720928) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 5436448781) (lf 1657386792527921200)) (node (node (lf 14161436819) (lf 835651) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 120410953375891) (lf 14020088509751603462204)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 120410684874907) (lf 3211591)) (node (lf 53330676293657) (lf 1859779) (lf 2007269) (lf 15369109520))) (node (node (node (lf 9887797121270329483274) (lf 11677777966) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129205167038635) (lf 131405532717255) (lf 134706483585203)) (node (node (lf 84023517546404981246148614) (lf 138552827412566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8855301943827497287824) (lf 14564368533) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 139103322218715) (lf 3318163)) (node (lf 123705863938193) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 123155503644696))) (node (node (node (lf 5301854225) (lf 16241279030) (lf 5301854225) (lf 5301854225)) (lf 11879686285) (lf 101553310987325458780586000) (lf 16443416757)) (node (node (lf 88520954929301) (lf 1876070) (lf 88520954929301) (lf 88520954929301)) (lf 7852236853) (lf 1777753) (lf 3490079)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 9298167940976811344028) (lf 3309933)) (node (lf 1466531) (lf 15638012103) (lf 9224435015574619766954) (lf 15369207836))))) (node (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 15638143177) (lf 68726792478765)) (node (node (lf 5301854215) (lf 119859250413626) (lf 5301854215) (lf 5301854215)) (lf 8707709976289488486540) (lf 132505178595529) (lf 843863)) (node (node (lf 101715094462601) (lf 16913309820) (lf 101715094462601) (lf 101715094462601)) (lf 12416622741) (lf 123709622509781) (lf 3260709)) (node (lf 2080595991) (lf 7084401006900703232156) (lf 1585320401323098192) (lf 3457393))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 120410416439435) (lf 9298226494919463764140)) (node (node (lf 5570224147) (lf 128655746220096) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 8855446076609906933904) (lf 16846315755)) (node (lf 50029725442067) (lf 12953526453) (lf 8265118743802991411352) (lf 3522875)) (node (lf 35736342749201) (lf 106115490054320) (lf 63229100089443) (lf 85771570872336))) (node (node (node (lf 221195) (lf 15704809578) (lf 221195) (lf 221195)) (lf 1400875) (lf 13758980237) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 16241942642) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 8929206032956583854226) (lf 1139548161054703836)) (node (lf 120407194820755) (lf 102816351084699) (lf 1126020317460381850) (lf 3408207)) (node (lf 123705863954589) (lf 1745091) (lf 6913024039) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 548918) (lf 112710479093899) (lf 112710479093899)) (lf 8633859947400709554314) (lf 130855776895174) (lf 1099011914909499570)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 92487031319405306755432466) (lf 5973401671) (lf 3547567)) (node (lf 103914386186389) (lf 68723839311917) (lf 121510733389981) (lf 3514795)) (node (lf 123708011454609) (lf 963883583378350274) (lf 131407546245323) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 1663051) (lf 110016824881924623227781164)) (node (node (lf 114910844559501) (lf 128655343566906) (lf 114910844559501) (lf 114910844559501)) (lf 131403519221931) (lf 132505178595473) (lf 16443580601)) (node (node (lf 101715094446217) (lf 16912449638) (lf 101715094446217) (lf 101715094446217)) (lf 3825655859) (lf 15101272279) (lf 3244331)) (node (lf 87971601793174) (lf 1581121) (lf 1585320401054597152) (lf 3342709))) (node (node (node (lf 110510650499207) (lf 12885426211) (lf 110510650499207) (lf 110510650499207)) (lf 7046897705) (lf 8043708269824413548682) (lf 16175194287)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 63228026183699) (lf 16846250171)) (node (lf 50029859659787) (lf 12953526425) (lf 12765561280206010400794) (lf 3473729)) (node (lf 35736342732825) (lf 581699) (lf 827491) (lf 9664118800))) (node (node (node (lf 11476770955) (lf 16912449571) (lf 11476770955) (lf 11476770955)) (lf 58827026554891) (lf 15906611405) (lf 1085498367919390896)) (node (node (lf 954862087519248530) (lf 13825253454) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 7852433429) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 1126003273486450842) (lf 53332555816989) (lf 3277139)) (node (lf 106113677910161) (lf 1745101) (lf 13282128667113555558440) (lf 10200989720))) (node (node (node (lf 774704907479523466) (lf 14630469686) (lf 774704907479523466) (lf 774704907479523466)) (lf 7315267629) (lf 62127843434569) (lf 16980549875)) (node (node (lf 963857191877664914) (lf 15033213024) (lf 963857191877664914) (lf 963857191877664914)) (lf 837768498751226002) (lf 118211661586583) (lf 3375389)) (node (lf 103914654638221) (lf 106115557187741) (lf 139103322218701) (lf 3342697)) (node (lf 8265006124671490523280) (lf 7047028807) (lf 131407411962059) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 119857371365406) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 99740291233316286277107722) (lf 139104127639757)) (node (node (lf 936836693155217544) (lf 13087801408) (lf 936836693155217544) (lf 936836693155217544)) (lf 1071953480082866342) (lf 132506252353737) (lf 16376463544)) (node (lf 7969714099905612644488) (lf 3691405335) (lf 14564384921) (lf 3522863)) (node (lf 1318945) (lf 1441187618913452064) (lf 123709890896033) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 14630469667) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 1679437) (lf 1080995317913600174)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 118211795902611) (lf 1711436585663037500)) (node (lf 102815008792731) (lf 33539064422427) (lf 121510733439179) (lf 3178821)) (node (lf 53330676293661) (lf 1630403) (lf 1876195) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 13087653934) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 1695823) (lf 64329148424243)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320616) (lf 14295916693) (lf 3187075)) (node (lf 8043618172539877081226) (lf 35738222026805) (lf 68725987057693) (lf 3473755)) (node (lf 106113677893785) (lf 1630279) (lf 1080992018976014504) (lf 113259898847256))) (node (node (node (lf 2080514055) (lf 835638) (lf 2080514055) (lf 2080514055)) (lf 11611234445) (lf 62128917192781) (lf 139104664576181)) (node (node (lf 31337759301653) (lf 131956428636256) (lf 31337759301653) (lf 31337759301653)) (lf 7852171315) (lf 972895731106496662) (lf 3359007)) (node (lf 121508719730837) (lf 139100906021037) (lf 139103053652125) (lf 3539307)) (node (lf 811043) (lf 99135754527527676485877768) (lf 9224444023324234498250) (lf 117658213859356)))) (node (node (node (node (lf 10134560903) (lf 10604036126) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 8855446076609906966728) (lf 16980599027)) (node (lf 1269787) (lf 35737953542169) (lf 15101272265) (lf 3211577)) (node (lf 53328528793629) (lf 106115557171361) (lf 123709823778976) (lf 3506557))) (node (node (node (lf 900812294652502150) (lf 1876131) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 7315628109) (lf 1657386792527724592)) (node (node (lf 7748434236364146507923) (lf 1597542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 133605092909203) (lf 139105067245757)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 1126020867820241098) (lf 3342663)) (node (lf 53330676293649) (lf 696393) (lf 7047274595) (lf 9664512016))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 1071971074416656582) (lf 133605898215603)) (node (node (lf 87421443301523) (lf 123159932829786) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 16443482325) (lf 3326211)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 123709890977949) (lf 3375457)) (node (lf 123708011454621) (lf 118211393167559) (lf 1630362445917470762) (lf 15369175064))) (node (node (node (lf 5301985297) (lf 16912449590) (lf 5301985297) (lf 5301985297)) (lf 15906250925) (lf 123709085573325) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 15705350250) (lf 84122774184073) (lf 84122774184073)) (lf 12416622771) (lf 53332287348821) (lf 3522847)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 9298167940976811278492) (lf 3342701)) (node (lf 1859747) (lf 13490512009) (lf 9224444022773874507946) (lf 10469818396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x183248bc4bb09e1 0xacc42a460d8b66 0xa9c3d948558552 0x11623d6c8550f5a) (w 0x10041ea485588e2 0x119c1fc84629233 0x24763d186f69237 0x1caa48fc1890e56)) (q (w 0x4c40c449218f46 0x249624184629247 0xd3a399c6e70e65 0x100c2324927823e) (w 0x24ae28a83d49253 0x1d7a496c7a30e25 0x1e8c390492f923a 0x242c23d87be8e43))) (q (q (w 0x1c4e49087129263 0x119a499c4250a7d 0x110448c493587ca 0x119249cc465126f) (w 0x1e8c3c1493b8882 0x120c24483d4927b 0x24fe20e83d48907 0xa7237fc6e70dfd)) (q (w 0xa9c1cd494184c2 0x64c05981909287 0x251e0718192928b 0x119a4a4c0e709f1) (w 0x69c3dd49399272 0xbb400a494b8356 0x1e4c38c494d83fa 0x1c6610282e50e02)))) (q (q (q (w 0x19324a7c35d0729 0x254636886510896 0x254e1fc840109f1 0xbba493c355124d) (w 0x1c84395495585fe 0x25660e9819292af 0x24da4adc6110c95 0x150c2ce859f09a2)) (q (w 0x145c34e495d8a8a 0x2586337866492bf 0x16824b1c3250431 0x1e6c3b049658a42) (w 0x122c2d049678f32 0x25ae072819292d3 0x45a4b6c0e5031d 0x1e5a4b7c51101ca))) (q (q (w 0x1d9c3b249718dd2 0x16344bac73112e7 0x1d263c4874892ef 0x1bda4bcc4970b41) (w 0x24bc2c646f792e2 0x1e643cd872c92e3 0x4f40a0801492f7 0x25fe3d1875292fb)) (q (w 0x1b9439249818ebe 0x26163cd87229307 0x260c3ac49878df2 0x20b44be88869307) (w 0x20e400a497d9106 0x4ec09f8839916a 0x1e5a45ac97d0286 0x232400a497d92fe))))) (q (q (q (q (w 0x20c400a48c990a2 0x22e400a4831912e 0x20b400a483d907a 0x4cc09a882d9106) (w 0xeb413d838a9107 0x12141ea48b98752 0x16842b7856b1313 0x156c4c4498b8b3a)) (q (w 0x15bc23f859e9313 0x262c290851b07aa 0x15bc2b583d4931b 0x1b3413f83aa931f) (w 0xcac4b149918702 0x264e20c854492c7 0x24aa4cac6a30aca 0x25d41cc492b8a16))) (q (q (w 0x25be0e6896e932f 0x524ccc47f07a9 0x14fa41fc3d5107e 0x1c724cdc3b90776) (w 0xb8419d471d8f46 0x16ec2de86c6933b 0x26863458864933f 0x20ac00a489b9136)) (q (w 0x1b9c38b482b90d2 0x268e15a83aa8e2f 0x1a2c43f49a58702 0x26a62b283d4934f) (w 0x1bf23ccc79b0f31 0x145c34c46e58dca 0x26ae11b82188dfb 0x258a4d6c1490321)))) (q (q (q (w 0xdb41b8890710a2 0x26c639b83c0935f 0x26ce0fd81fd0699 0x26d62dd85bd0d91) (w 0x258e35289b312c6 0x214648388510431 0x26ce192832b12c6 0x1b8610286e10e15)) (q (w 0x1c2e0a280df031d 0x26aa4dbc66f0d31 0x1a6434e85bd0ce6 0xdc41a749ab83f2) (w 0x26ee0a681949373 0x5340a481451071 0x26fe0a48194937b 0x27061db83bb09f5))) (q (q (w 0x270e35782610bf5 0xe9a4e2c6350da5 0x19bc33149c78586 0x272e0a3818e9393) (w 0x1d7c3a2c7a30e89 0x273e3cd8754939b 0x24524e8c3df08c9 0x1a52430c8610586)) (q (w 0xb241d549d38cde 0x13840bb80ce93ab 0xedc1f541778616 0x275e057817687d7) (w 0x20124ecc4270a7d 0x524edc35d06b6 0x52413c82710ae 0x198241ac8af106a)))))) (q (q (q (q (q (w 0x13d2457c5b70b7a 0x1ffa25bc50b096e 0x142e446881f0242 0x27762dc85bd0d2d) (w 0x277e20084070ca1 0x237a4f0c6e30f0d 0x278e3fd88f90aa2 0x279613a82830bf5)) (q (w 0x279e1e583cf0951 0xcf23d1c7a30ee1 0xe6a4f4c363049a 0x24f43b849eb854a) (w 0x119249ec5df0c7a 0x7040c749ed87ca 0x13ca4f8c0e513df 0x8cc11049f38966))) (q (q (w 0x27d64bd83968443 0x10324fbc133031d 0x16ec313440d8482 0x27ee0a6819093f3) (w 0x27f61cb89570675 0x1c044ffc7930da9 0x92412782050002 0x280e204803c9403)) (q (w 0x1b5636b86d50001 0x64236bc3f907d5 0x1dc42f04a05838a 0x281e3cc87848ee3) (w 0x11923b8c6e90ee1 0x1b5c2314a09804a 0x9cc13446d788ce 0x1c8c3cd87149417)))) (q (q (q (w 0x283626985828e47 0xcf2507c957072d 0x5342a1495792ae 0x284e0e283a89423) (w 0x1c9a50ac48707a9 0x180435d46e78dce 0x285e07481948e4f 0x16b60ff85b70b59)) (q (w 0x119a50cc7210f2d 0x10942334a1b8852 0x1b8e371872e943b 0x1e1a50fc2610531) (w 0x184436346e38dc6 0x288602981908f0f 0x14fc2b0c5611351 0x53c25e85469353))) (q (q (w 0x289605b818e9447 0x4c49580e109e5 0x28a629c8350944f 0x2064515c07b0f75) (w 0x28be3c48774945b 0x28c613a827b0531 0xcea118c2310531 0x9342f04a3385c6)) (q (w 0x1dce3cd8772946b 0x189251bc2cd0129 0xeec2a346478c8e 0x1e4c3a64a398772) (w 0x1e4c3a1474d8e6e 0xf0420a87370e87 0x26262ac8988882b 0x1f0a51dc48b0b35))))) (q (q (q (q (w 0xa9c42fc85f054a 0x1eb442f4a3d8512 0x28fe30186ba90bf 0xf52520c6350449) (w 0x13ec27a83df0a0e 0x29161ef84f89487 0x1fc3d94a478a1a 0x1aa425d85469493)) (q (w 0x2936301863e9497 0x1fc2527c55b07a9 0x9c27d4a5186c6 0x13641ea4a538046) (w 0x11244a984f514ab 0x29661ef845e94af 0x226252dc1470329 0x136c1ea4a5d80fe))) (q (q (w 0x141c28683d494bf 0x298e31686d294c3 0xf52532c3e509f5 0x134c1ea4a678a3e) (w 0x1a74184867e94d3 0x1564527467f8d2a 0xb7410682da94d7 0xb7629b846085b7)) (q (w 0x118a536c2390665 0x19ac34a4a6f80aa 0xbfc1994a718b92 0x1a6412085d694e7) (w 0x8f434e4a758d2a 0xb7c53cc23914ef 0x29ee14d829d04b2 0x119a4ccc4851331)))) (q (q (q (w 0x1f3400a4a7d8c6a 0x116c27847cd8faa 0xc141d54a7f8b42 0x1e5c35d4a81875a) (w 0xfc04b46e98dd2 0x2a1604d82cd1507 0xf0400089ff0e6d 0xbbc18083a88e6f)) (q (w 0x18cc2d549ff92aa 0x1941bf8178950f 0x13d4269859c9513 0x81e10380149517) (w 0x642546c49707a9 0x11242ce4a8f8296 0x2cc4ac4a918b42 0xdb41a84a938322))) (q (q (w 0xeb413d83a8952b 0x167c200859c952f 0x2a6e26d86c69533 0x18b43db82a510b1) (w 0x7440c8485990be 0x16ae2db85aa953b 0x15fa4cbc9970b15 0x163a2bec57d079e)) (q (w 0x1d9c3c5457f88f6 0x2a8625d84f4953f 0x19824a4c92b1291 0x12e42a18aa389be) (w 0x17542898694954b 0x1a541208698954f 0x13ec1fd84f49553 0x2ab603d87ae9557))))))) (q (q (q (q (q (q (w 0x114404c4aaf90a6 0xb0414c4ab18892 0x151c22185429567 0x2ade3cd86f8956b) (w 0x2ae60f384930b3d 0x13d24c3c9870679 0x1542184abb8a1e 0xe5a55ec5430a7e)) (q (w 0x7742514abf86d2 0xf3c1e5859b0b3a 0x189e22786269583 0x1ba629686e90ea5) (w 0x1772561c2cf0c99 0xffc01f4ac58c06 0x75c1d44ac78042 0x1d5655b87549593))) (q (q (w 0x2ade09885331246 0x2b2e290851b07a9 0x2a32533c51914cd 0x48c29944918922) (w 0x9fc3134a8d8826 0x1d5a566c6510c96 0x6223bac7750f12 0x1aac36947898242)) (q (w 0x1e940cd87c8959f 0x2b4e34f86c695a3 0xa7256ac54d0a65 0x2b5e31a82318462) (w 0x14c456cc9810b15 0x2b760e4819295b7 0x6423b2ca9f0ec9 0x4e40c84a9f826e)))) (q (q (q (w 0x27364e6845895bf 0x1a2442e4ae18b1e 0x11c431d4ae390a6 0x2b9e1c183a895cb) (w 0xf02574c7610b15 0x1a9c369473b8e76 0x1b4a576c63115d7 0x25ec35d4aef8c62)) (q (w 0x2bce245846295e3 0x253257ac9670d69 0x78c2d04af784c6 0x24be497818895f3) (w 0x2bee3b48733157d 0x13d257ec1970321 0x117a57fc4f1004a 0xd8c19d4b0188d2))) (q (q (w 0x2c160f283a89607 0xe9a583c1970b3d 0x18c42314b09859e 0x2bfc1f484f09617) (w 0x2c3e238863e961b 0x166a588c50f14e9 0x18ac3694b138a1e 0x113c225859a962b)) (q (w 0x18ec50386b4962f 0x2c6e21484629633 0x163258ec66f15a5 0x106c2314b1f8ebe) (w 0x2c8e11b85d69643 0xf02592c1310a65 0x74c54847398e72 0x2ca62408462964f))))) (q (q (q (q (w 0x2c32595c62b0836 0x18ac5754b2d8a1e 0x2cae59583d4965f 0x1d621e0c74d0781) (w 0x5442a3474d8ece 0x1d4e49087528eb3 0x162a490c5071619 0x47c0ca4afb95f6)) (q (w 0x2cce2b58ad29663 0x2cd62cf84d90b41 0x1ae259bc36f069d 0xc741cd4b399432) (w 0x16b61de85ac9677 0x8922d5c1ff0b55 0xeec262422583f2 0xf9e1db83e6898b))) (q (q (w 0x131a178c1fd05e1 0x7ec13244c78776 0x9a60fd826884cb 0x10ba133c1fb04cd) (w 0xeec261442f8772 0x88e0fc82228987 0xbba1f4c3b707d1 0xee421942ef83fa)) (q (w 0x18962dd86248867 0x10b2218c3b90861 0xee421a442d8772 0x24de1dc8936886b) (w 0x18a22ebc5b90bad 0x16ec31146298b76 0x25560fe89548c47 0x290242fc38f10bd)))) (q (q (q (w 0x7e41104a4183f2 0x282e0fd8a0a8443 0x952543c1ff150d 0xebc1ee425583e6) (w 0xec61d88416875f 0x19b21eec5b10b9d 0x7d417344178b6a 0xb960fa82e485cf)) (q (w 0x182a2e7c5b30c1d 0xecc258460b8b66 0x94e0f982528963 0x16a210ec1f10439) (w 0x38425b41f783ee 0x16a62dd8646896f 0x26ca307c38f10b1 0x7f44ff4647935e))) (q (q (w 0x21663548aa48cdb 0x295a0fac1f50e31 0x15b456047199382 0x26ce4e08a42935f) (w 0x24ffc1f31401 0x1b7c00046dd8dba 0x1b6636c80008dbf 0x812000c6db0001)) (q (w 0x1c0c10246db8e02 0x1c0e38282048e03 0x812382c7070409 0x1d041fb42058e12) (w 0x1bc63cd86f087ef 0x1bd2379c7670de5 0x1e4c3b546f58e6a 0x1c263c9870c8e0f)))))) (q (q (q (q (q (w 0x1c0236cc7950db1 0x1e4438147018f2a 0x63c080008e07 0x1b72382c7810e09) (w 0x1d7439c46dd8eba 0x1bae39486ea8e1b 0x5236fc7290dbd 0x82c00a41f983f2)) (q (w 0x7fe0ff80148417 0x520fdc1fb0029 0x82400a41fd83fa 0x1ca640380148413) (w 0x5239ac8430029 0x212c00a4739909a 0x1d763f580148e83 0x523b3c8470029))) (q (q (w 0x1c10c40158f56 0x360068218800f 0x862008c0110431 0xed40fb42199066) (w 0xef42d541f78b5e 0x16ae2db8a86876b 0x8620ffc3bd03fd 0x112c2d442199176)) (q (w 0x16be3168af28b53 0x1ca23b5c6ad1265 0x22fc39a47299022 0x1ce646387388e6b) (w 0x1d723a0c8c50e81 0x230c3b3475d8fe6 0x563da80148ecf 0x166a3c0c37112c5)))) (q (q (q (w 0x273c3a347918886 0x1e4e0958b028e8f 0x7f23cac69f0da5 0x118a3cdc00d000e) (w 0xd6c1cb47ab883a 0x201e227864e8fd7 0x99a419c3430321 0x9d4133484380a6)) (q (w 0x2ec423c353069e 0x249c298484b8016 0xcdc2f0484d8d72 0xe64371863e9177) (w 0x14cc2ed86bc918f 0x26144e78799067a 0x249e20c84628d7b 0x2a8a499c11f0321))) (q (q (w 0x1354334496389a6 0x9fc4fc4a018cc6 0x1892521c64b0ca2 0x2ccc52bc6cb0506) (w 0x1aec4be8532950f 0x2a8e1b185510256 0xeaa552c1350321 0x15445464ac186fe)) (q (w 0x2c0e05b84c495e7 0x19a2599c0bd0989 0x7742cf45a58b4a 0x1ada59ec5710926) (w 0x3ac0c94b3f940e 0x2d0e14f83989683 0x340088007104d 0x2d162558664904f))))) (q (q (q (q (w 0x140aa4b4785c2 0xb8425585a49693 0x12ec220853e8b4b 0x2d2e2ad86a91626) (w 0xa7c5a6c3550755 0x2d463cc86b8969f 0x1ae25a9c97d0a61 0x2d4437c4b5592f6)) (q (w 0x2d5e18e8abe96a3 0x2d6630184130dd1 0x216c193832d104d 0x2d763aa853096b7) (w 0x4ac5a9cb530d71 0x2d864bf853096bf 0xe763d087330739 0x1ae43c986570a61))) (q (q (w 0x2d8e1bc86ca8caf 0x13e25b2c2790c51 0x1c343be4b6781a6 0x2da6138877d8c16) (w 0x1ada5b5c1cd12d5 0xdb41d54b6d8f32 0x180c31d4b6f8592 0x295e52b86c696e3)) (q (w 0x12ac27a4b738cf2 0xc6c335869896eb 0x1544095865696ef 0xe6c37186408caf) (w 0x48c2a8853096f3 0x2df614f83aa96f7 0x60c0bf80b10199 0x209e42d88268163)))) (q (q (q (w 0x14b21e0c3c10961 0x2dfe255885b8826 0x161a5c0c01d075d 0x39427a4b8392e6) (w 0x15d42bb83d4970b 0x2e26255852c970f 0x1dfa5c5c2430235 0x136454d477f8dc2)) (q (w 0x2e360de83969537 0x13c25c7c6030d69 0x2e4629683d70956 0x13e427880b7098d) (w 0x182e3bd860a9727 0xeaa5cac6af0da5 0xfe43254b9785a6 0x100c3264b9987fa))) (q (q (w 0x39427c4b9b8c9e 0xefc5c08458973b 0x1b643a7873d0962 0x1982000c0ab0002) (w 0xefe34f8675096a 0xeaa39ec6770cc5 0xdec0064b8183b6 0x2e8616983ac973f)) (q (w 0x1241d84ba383b6 0x111c04b404988b2 0x256e315895a8763 0x1b4a3b7c6e10edd) (w 0x259c2c54ba58d5a 0x162a5d4c6b9174f 0x5045254bab92ea 0x5442158544975b)))))))) (q (q (q (q (q (q (q (w 0x34c37f8188975f 0x2ece1b883509763 0xd4c1a8830105e1 0x2e665cc84f0976b) (w 0x256a4b8c9710311 0x2e645dbc401080e 0xd4a5ccc62b0c22 0x4fc1a84bb980aa)) (q (w 0x167a5dec2631777 0x2f44254bbf8922 0x46c4eb811c9097 0x9741a849d78752) (w 0x141c2ce4bc186da 0xfe45c94bc3977e 0x2bc0674bc58796 0x622057c11b023a))) (q (q (w 0x1b843c74b5d96ba 0x159c2b183d48f1f 0x17fc2278b648ac7 0x19ac34b4b658bee) (w 0x1c0c3878254978f 0x1243a189b084ab 0x26c60e181908e1f 0x1aea5e4c2810135)) (q (w 0x155c1b1858d12ce 0x1b1e30e86c69797 0x24da5e6c4fd0d31 0x17441ea4bcf89a2) (w 0x144c28483d497a3 0x154c27f858697a7 0x149428e83d489ff 0x2f5e19783ac97ab)))) (q (q (q (w 0x246626c84491231 0x2f661e585d10cfd 0x1a725edc32f0751 0xd741cb4bdd865e) (w 0x2f861ae839897bf 0x19fe1e584030cfd 0x278435a8a710c75 0x29c63b087990ec6)) (q (w 0x265a5f1c1970325 0x1a843694be586ba 0x2fa60cb809697cf 0x1ae25f5c9810a65) (w 0x130433449f593ea 0x2fbe2b08b1c97db 0x16325f8c6370da5 0x3640c44bf38eca))) (q (q (w 0x113c222853e97eb 0x2fe62b28b1c97ef 0x1aa425d8bf717a5 0x2fee1fe8b0c97ef) (w 0x2dc25fec44907a9 0xba43324b7188e2 0x2fdc5fc4bff8ce6 0x1a404a4bf797a6)) (q (w 0x1b241bc857a97f3 0x300634f866f163a 0x15841ea861d1639 0x2ccc3314c038972) (w 0xdb41d34b338cc2 0x301e0cb89f4980b 0x2c2a383c7070db5 0xd8c32b4b0b8836))))) (q (q (q (q (w 0x302611e85d68caf 0xf52590cb2107a9 0x19f434c4c0b8836 0xf2c33c8a748cfb) (w 0x303e26a83d4981b 0xf52608c6190d91 0x100c34a4b7396e6 0x30563188ba49827)) (q (w 0x18fa60bc42508c5 0x1a843c34c198eca 0x2c6e3188b1a8f0f 0x1b8260dc3cb0af5) (w 0x7d2370c2ad0562 0xa7c31e4c1d85ea 0x1a5c1d385c9183f 0x1c343c684169843))) (q (q (w 0x308e1978ac88f1b 0x191a612c44314a9 0xdc41d483ab058e 0x309e5ba85308c8f) (w 0x1e3220bc78f082d 0x117a17ec2fd099a 0x19c4330478f87fa 0x1ad2615c4b51853)) (q (w 0x151a17ec6bb05fa 0x2492260c4c1029e 0x111432549258836 0x28562408a14985b) (w 0xf5424385d11485 0x121c52c4c2f8c5a 0x30c625f84f494b3 0xf52619c0b512a9)))) (q (q (q (w 0x2a6e3088bb71536 0x6425dbc2390ca1 0x30de2338c3580aa 0x290a61cc30105dd) (w 0x7141d54c2d985a 0xaac15781f49877 0x30fe1768352987b 0x198a534c44314d1)) (q (w 0x1d942c74c4185c2 0x13442634c438c76 0x311e25f82ee988b 0x2e72624c7650c81) (w 0x12fc2784b9d9256 0x25341a74c4b87be 0x313e4c1833c989b 0x13c2628c6a90da5))) (q (q (w 0x1a62629c4bb07be 0x19ec34b4c558cf6 0xb241678b5b104e 0x167c28f898e904f) (w 0x11fc5334b5b8b42 0x3166196869c98af 0x15fa62dc27f0d91 0x14c22bfc47b1832)) (q (w 0x2dc0fc4c198256 0x3ac0ca4c5d8046 0x21fc1bc87ec98bf 0x2f92630c54d0a9e) (w 0x4cc4154be58a9a 0x2bee2ab8afa98c7 0xd4a632c3690fd9 0x1fc4294c6784c2)))))) (q (q (q (q (q (w 0x15344bb8be098d3 0x31b61b186ba98d7 0xf9427c84d11271 0x4d46314c6f94ca) (w 0x2bc65788be098c7 0x2932638c26306a5 0x2244354c738dc6 0xe5c17d86b898eb)) (q (w 0x255c5f042fb86ca 0x4bc36e4c7786ba 0x2604297412f825a 0x15b41ea452f8b1a) (w 0x31ee2cd8c798ae2 0x31f61ab831f072d 0x31fe15082a30409 0xd44640c30106a5))) (q (q (w 0x44006882a9907 0x50c1a84c8590ea 0x32160038c84990f 0x322626d84d10cc1) (w 0xa62645c07d10d5 0xa946354c8d858a 0x2fac2c34c8f837e 0x13442624beb8262)) (q (w 0x2b5c111829c9923 0x293e26c8a4e95af 0x282e14d8a0b0539 0x642175c2eb0ccd) (w 0x2c0a649c137038e 0x11042194b0389a2 0x26064c0852c992b 0x5144154c978b16)))) (q (q (q (w 0x21d46424c998292 0x326e246859e990b 0xb3464ec32b0759 0x328619283a8993f) (w 0xb1c5604ca386f6 0x329e176834e994b 0x2b1a654c37b0751 0x2b1e04b809b0476)) (q (w 0x32ae1bf837b1909 0x2fb2656c2370445 0x2fb6434882b129a 0x32be17486730cc5) (w 0x21aa658c1cf0759 0xdac6424cb380fe 0x2e41a64cb586da 0xa040384cb786a2))) (q (q (w 0x27a2038c17b02fa 0x29bc4154cb98256 0xcac6424cbb8166 0x145c3ee4cbd864a) (w 0x8fc0204cbf863a 0x6d43f440418226 0x26a635189a88227 0x28fa660c3e508c1)) (q (w 0x28661b189e91432 0x13e249cc4e91271 0x1d62661c4f118ba 0x110425047598d62) (w 0x296e0748a5a998b 0xe32663c9570731 0x332e13d8cc98602 0x20f2666cc4509f1))))) (q (q (q (q (w 0x2d40fe4ccf81d6 0x15142698bfc99a3 0xc0c1774bfd8a8e 0x1192669c6690cc2) (w 0x282a64aca7d192a 0x13e266ac29d00a6 0x299453e8465179e 0x181c35b4bcf87ca)) (q (w 0x272e07489ca99af 0x13ec27a83fb07d1 0x336e25d866899b3 0x12ec33083030cd1) (w 0x3374177866899bb 0x97c5da4cdf8976 0xacc6398be0976b 0x3386317829898e7))) (q (q (w 0x338e0fd81f90539 0x33961db83b914f9 0x2f3e31a80eb179d 0x18d4231805715ad) (w 0x3ac074883899cf 0x632675c19319d3 0x6f43ed4ced826a 0x33c6074819299df)) (q (w 0x33ce1ad81b30731 0xbc265fccbf10e1 0x1ac41a8835306d6 0x1c8e391833899eb) (w 0x1f3267bc0e9031d 0x1a5a67cc7d901d2 0xfe45fe4cfb8bae 0x337a67ec46708c6)))) (q (q (q (w 0x333427d4cdf8d52 0x29343b28590999b 0x1b24227857a8b23 0x198c1a18cff8d96) (w 0x2e563188b949a03 0x17243358b3f0c79 0x12a259fc69d0d32 0x18c45f34d038892)) (q (w 0x341e1538b3a9a0b 0xa32268c4d11271 0xff427c47138e26 0x1fc3dd4939880e) (w 0x162685c1cf1a13 0x1ae2686c279050a 0x113c2fe4b7796ee 0x343e356841f0a8a))) (q (q (w 0x2f82688c6b106a1 0x2c0784d13854a 0x15b44cc4d158006 0x2d6a68cc5a11a2f) (w 0xfec1f54d1b98ae 0x49c060815c9a3b 0x49e2e8864a8183 0xd041774d1f8c5a)) (q (w 0x1b2422183010bfa 0x17f2690c61715a6 0x2b4c36485370682 0x28a63628a288a6f) (w 0x15122f3c5e70da5 0x28a651486cb0686 0x179c51485e90da5 0x2ccc34b89550a6e))))))) (q (q (q (q (q (q (w 0xeec1ea8bd3080e 0x198c33080bd1a42 0xcca2f4cc890cde 0xdc45998c010a22) (w 0x277417786c90a6e 0x17a410b82110b76 0x198405e8d211912 0x1b2229bc66f0cc6)) (q (w 0x16e43cd861906ee 0x2aa434a895505fe 0xeec05e85370d32 0x14de33786630cc2) (w 0x17a62fc84450bfd 0x1f0a2f9c5f30da5 0x1ea2514c8d700fe 0x1eda690c07f0112))) (q (q (w 0x3484691c81300f6 0x7a2692c0991a43 0x1ac599850f0a2e 0x2ac404c809d0a8a) (w 0x234a693cd211912 0xa2694c86b0d12 0x148c28780ef07ce 0xf9e23a864081df)) (q (w 0x32241ea8d2715c5 0x90c2dc86610776 0x349e20385d7047a 0x38c2a2855b0a4d) (w 0x101c1ea80eb1606 0x32240ca85b90776 0x1b4c3188d270cc2 0x2bdc1a083a70be6)))) (q (q (q (w 0xeec3498261068e 0x175c10782ef047a 0x198c33080bd080e 0x310e2388c428be7) (w 0x349e43d86891215 0x310c695c0891031 0xe32696cd291a4e 0x34b2697c17b075a)) (q (w 0x2b8c6978197032a 0x34be300844f08a6 0x17f4211802903f9 0x13ac27480cd1a5e) (w 0xd44599850f0a2e 0x172427e85371a1e 0x90c1068b230d26 0x175c10782ef047a))) (q (q (w 0x18c43198663017a 0x322420383d50bd2 0x343e2dc86610776 0x81c0a48bbd03d1) (w 0x145c27584e90052 0x32241dd8b330a1e 0x2f410782ef0686 0x7aa5dec6630cc2)) (q (w 0x7f422980ef0132 0x2ebc0a681430bfa 0xeec5de841f0a72 0x198405e820f05de) (w 0x3be2f486310cc6 0x2b8c0f5c09f1a41 0x107c0a685fd08a6 0x17a431886331666))))) (q (q (q (q (w 0xbbc1a183a701de 0x1a4c33180bd041e 0x90c11e85f31a1e 0x32241ea85d71646) (w 0x101c2dc86610776 0x108c0c18152975f 0x18042fe8443088e 0x18c43198ae31a5a)) (q (w 0x13ac06681930bd2 0x2ebc28785170976 0x2c8c2e484fd01de 0x343c1a183a70486) (w 0x198c05e820f05de 0x17cc34985d7047a 0xeec644840707aa 0x3482077c5b90cc2))) (q (q (w 0x2ccc275809d0326 0x65c57186611912 0x20340d487b28847 0x1a1c40f4baf913e) (w 0x2ebc4a58815902a 0x17f42cf8453013e 0x107c25d8539029a 0x90c07781970846)) (q (w 0x343c1a183a70c62 0x198c05e820f05de 0x18cc34985d7047a 0x101c1ea85f30bd2) (w 0x16e433083bb1912 0x108e34488fc81df 0x9742fe45f390ea 0x149c198879b0c36)))) (q (q (q (w 0xbfc1e483d1083e 0x186e2f983d48a4f 0xeec05e89550a4e 0x1a1c344886c8a4f) (w 0x236c3458876977b 0x198425d8d0f977a 0x6940c988169a5b 0x63a697c1970fb6)) (q (w 0x20140d28825026e 0x34bc2a6854f0fce 0x11c42c3858f032e 0x2f04196879a9a5f) (w 0x6f41cd4bc185fe 0x47c5e08865054e 0x1d7c399897f0a62 0x21fc2a68d2f0ed2))) (q (q (w 0x21ec42988710f9e 0xc6c43a886b10de 0x6f46834d3192aa 0x14c408f8bc1114a) (w 0x1da43af873312fe 0x243c3f0854d1a5e 0x23cc42e88fd1216 0x34c434488d311ca)) (q (w 0x13ac3698aed0c66 0x34b4599850f0a2e 0x14dc077869712aa 0x198405e84ab0776) (w 0x3be64484fd0cc6 0xbba42ec5570b15 0x2ff42fe820f068e 0x277420f844b0bae)))))) (q (q (q (q (q (w 0xeec293849f0d2e 0x992293c401017a 0x14c1a382ef0426 0x24dc22585450bfa) (w 0x149c2c985f314ce 0x198405e83bb0976 0x18cc5768c890cc6 0xa2293c0ef0da6)) (q (w 0x2c8c01445938442 0x1e6c01685930d2e 0xeec6578af704ba 0x1b4c3198663017a) (w 0x129c33084e909d6 0x112c22085fd07a2 0x149c599850f093e 0x3bc2008aed1912))) (q (q (w 0x25541078cfa89d3 0x3bc20084e905de 0x2c543318661017a 0x18ac30a85f881df) (w 0x149e4d388dc89d3 0x10ba2c9cd2515c5 0x179c2fc48dd80aa 0x1e6c4aa825d0bfe)) (q (w 0x16e4554869905fe 0xeec05e80ef0d2a 0x16022f3c6630cc2 0x269e2cd85a102c6) (w 0x164c0a480eb03f9 0x2bde4aa828306a2 0x3945fecd2115c5 0xa1c1b683330132)))) (q (q (q (w 0x102c318863315ee 0x13a453a89390806 0xbfc3cd895504ba 0xeec05e8aa90d32) (w 0x1a542dc86630cc2 0xd4257bc5e701de 0x9fc13d85fd11ba 0x14421748dd84ba)) (q (w 0x237457b82850bfa 0x29d41e486310976 0x255412e84e90bce 0x2aa434c82ff0f36) (w 0x198c33083bb017a 0x237607786950b72 0xa042fe853d06a1 0xa2140c25d050a))) (q (q (w 0x9ec5718d2501c6 0x2f041a881fd0666 0x1e6c12e853d0856 0x25541dd85b905fe) (w 0x164a110c221017a 0xa0c13f8351029a 0x2ccc14082210bfa 0xff4205840311ba)) (q (w 0x18cc3188a750796 0x1e6c12e84e90bce 0x1a544aa82ff0b72 0xeec07786991552) (w 0x3be3318661017a 0x2264110c0891019 0x94c36e87108503 0x34003873884a7))))) (q (q (q (q (w 0xad400344e9920a 0xad43cd453d8576 0x1c41645938576 0xd4a2f3c88b001a) (w 0xa4a388c14d0d62 0x7e414a48dd8446 0x864006800703f6 0x179e00885e695ef)) (q (w 0xd441a586ab05e1 0x2f060a4835085e3 0x1ca257bc01115ed 0x4440e8007001a) (w 0xe7451f4cfb903a 0xe761b481b30aa2 0x1c00680111061 0x18cc14c4d259146))) (q (q (w 0x194422589f89a5b 0x524418444b8c9a 0x28c41a849f9828a 0x34c6182834c9463) (w 0x45a699c4d30989 0x95c5184d358066 0x8e4119829a9463 0xbfe17f8d309a6f)) (q (w 0x34c611c82330525 0x34e6239847b11ad 0x34ee2a6854f1009 0x22240a481451079) (w 0x34fe0e681929a7b 0x198a5f9cbf30c81 0xa626a0c6d10b56 0x12443284d438c6a)))) (q (q (q (w 0x351e03f88849a8b 0x13e401485130081 0x13d434886608053 0x1846308864c8083) (w 0x33da6a4c41308b1 0x11340c14d4b8266 0x33626a6c5710b3e 0x34c446e4d4f897e)) (q (w 0x33de0a28cf69aa3 0x10c62a38ab50861 0x28e462f8a5b03f5 0x296e12f814d0d62) (w 0x354e193832d000d 0x1eba688c14d1a21 0x1aac6534d5580fe 0x1fe42ab88ec994f))) (q (q (w 0x1aac6664d579a76 0x356631583b4999b 0x356e2ce8a910b01 0x1b226aec6af04cd) (w 0xd2414e4d5f8cde 0xa3c17f43498da6 0x113c3124d618da2 0x359615d82189ac7)) (q (w 0x17fa4a0c6331281 0x8c4a04d6784c2 0x2d163358b449ad3 0x28960058a250861) (w 0x35ae1e483cb0b01 0x2a624f1cd5713c5 0xcb41d64d579ad6 0x358e6b186ca9adb))))))))) (q (q (q (q (q (q (q (q (w 0x2bfc0764d6f8d92 0x87c1494d7189ea 0x12641ea42bd857a 0x8c14d4d738926) (w 0x1a642038b229aeb 0xf242534d778d2e 0x19bc26344a5894a 0x35e61e784a0894f)) (q (w 0x45a6bdc4710b19 0x1a0440f4d7d806e 0x18bc13a82989aff 0x19ec1b986c89b03) (w 0x8e43294d838d4a 0x2024344881e9b0b 0x3626248859a9b0f 0xf526c5c4130a65))) (q (q (w 0x1ac42a14d8d8936 0x141f44d8f8286 0x32426c8c4c71726 0x11c19e4d9397a6) (w 0x177a6cac24d0e42 0x153440b4d97849a 0x366e24684629b33 0x27226cec62d0ca1)) (q (w 0x18b42eb49c98d3e 0x36860138cc29b3f 0x2fca5fdcbfb09e1 0x18cc5f34da388f6) (w 0x12ac3a68c1897cf 0x369e202803c9b4b 0x36a61bf837b19f5 0x36ae1e48acb12f1)))) (q (q (q (w 0x36b616782c919f5 0x36be196832719f5 0xa6a077c6a701dd 0x338a11bc23d046e) (w 0x174c2254db181d2 0x2fd60cc8bf49b67 0x354c00680110ecd 0x36d6196832711fe)) (q (w 0x36de27883fd0d39 0x33426afc69f1abd 0x36e61a7835104be 0x36ee197836f0751) (w 0x20626dec3ff0079 0x252e4a587a9037e 0x36fe16782c91909 0x370643d847110d5))) (q (q (w 0x3212039c05100e5 0x25726e1c2c7059a 0x2abc404495d8abe 0x167c28389989b8b) (w 0x372653085a09b8f 0xb662488d7305b1 0x163a645cc8b0f5d 0x14345274dcb88e2)) (q (w 0x37c071882a949f 0x16ae1de85aa9b9b 0x31722d4c27f0b51 0x13ac5814c5d8776) (w 0x189e2dd86269607 0x270a591c5b91645 0x252c5d749c38c66 0x2ebe0eb8ca29297))))) (q (q (q (q (w 0x3092651c1e1193d 0xeec5344c258772 0x366e31a8d9a94d3 0x36ea66dc6a919b5) (w 0x1aa42604dbb83ae 0x30fe3558c3e8983 0x32ba3cdc0110f35 0x1a7c29b4caf8d56)) (q (w 0x121e2438d1e8a6f 0x184268fc0e315b9 0x10045e246118c56 0x2f661e68bd8978b) (w 0x36da6c9c3bb1b25 0x244a44db78a26 0x266e4cd8abc9293 0x30321e0c3b30781))) (q (q (w 0x1a8454d4abd87a6 0x1e362da878c9537 0x2b5a601c3bb1805 0xc6734ad78c6a) (w 0x94e0f98252981b 0x35da268c3bb09a1 0x51c5124ce793ba 0x28961068db2828f)) (q (w 0x31ba542c0031509 0x1aac5f64c6f8012 0x2a1e34f8a8697db 0x10ba680c6a51a01) (w 0x35de2fb85f900ae 0x337252cc62d14b1 0x8643cd4cdd8d52 0x2ece3528bb28f37)))) (q (q (q (w 0x2ed2666c6b11999 0x73c5424bb58016 0x209e1618826950b 0x10ca1cec2b30739) (w 0x179a6d9c0550a76 0xda44fa45e79116 0x8e01181929b9f 0x6545a4c0031691)) (q (w 0x374e0138cac9ba3 0x74c3d7847b10e1 0x11cc3e34dd5839e 0x104c5514dd791b2) (w 0x376e13482989bb3 0x10ba2fac5f50531 0x16ec6bb4ddd8882 0x16e42dd864c9aef))) (q (q (w 0x1d843cc8a3e9bbf 0x378e25586689bc3 0x2b7a6f2c1b10fe1 0x1a404d4adf838a) (w 0x2b9e0e28ae69bcf 0x32a23b7c76f07b9 0xc3434b4ca9838a 0x1eec23a88cc9bd3)) (q (w 0x37b631a8a089bd7 0x246a6f7cda90751 0x17a43144df1884a 0x10a436b45e98bf2) (w 0x1a9c1da4df38006 0x37de3338df58cca 0x287a39ec69f0e79 0x1ae250fc2c30c5e)))))) (q (q (q (q (q (w 0x37ee5bd8df992fa 0x2bda6fec40b007d 0xd3a6ffc36d06d6 0x2c059834b1aba) (w 0x16662cc86528697 0x1c006801103fd 0x440fc4d5d8b6e 0x301615a8c049c03)) (q (w 0x380e19682bb074d 0x32dc1a8805502a5 0x381e32e8d709c0b 0x1e3e2eb84030f1d) (w 0x1982696c2611a59 0x12ec57f4e098976 0x37866f08d7a9c17 0x1d62706c0d70dbd))) (q (q (w 0x281c5264e0f8856 0x18bc6464a07947e 0x384635286c8991b 0x29522fcc6af0bf1) (w 0x13d427d89c107f6 0x1a946b18e109c27 0x385612b82929ac7 0x385e20184010d39)) (q (w 0x2d162988b450d71 0xeb42ce823b13ad 0x7941d64e1983ca 0x292a70ec32b1c37) (w 0x1a6270fc05300ae 0x3ac67c4e218666 0x443e64cf989c6 0x1f7c00387df001a)))) (q (q (q (w 0x1aac42586649c47 0x3400387669097 0x7ea712c8ff0022 0x20d2713c011000e) (w 0x2344008800d000e 0x234c10d886a9c53 0x1a5c360864c9c57 0x117c03f88348c9b)) (q (w 0x191632286969c5b 0x5434b86491c59 0x3c00983b910ae 0x351a42bc009076e) (w 0xa3412687b108c6 0xb8c095833e9c5b 0x22343ff890d049a 0x38b438a89850d12))) (q (q (w 0xcfe340887685c7 0xb8e1718e2d90fa 0x1efc03f846311a5 0xb8e1718e2d0436) (w 0x23ac716c68111c9 0x118c46a42e385c6 0x2b8c17187c100fe 0x38be09087f885c7)) (q (w 0x1a846af829f05c5 0x2e1c61286490d46 0x215c4ee86970ba2 0x1b3c364869905a6) (w 0x19144e38e11074e 0x1a941a642e3874e 0x13a43428dbe8c8b 0x16f4337867b0022))))) (q (q (q (q (w 0xe9c1648b0905c6 0x215e03f801485c7 0x38c600680071c52 0x209c33d8e338022) (w 0x190c31689dd0d2e 0xe9c16982c905c6 0x17245e342e39612 0x272434284e88c87)) (q (w 0x27740088d5d0f36 0x3214171837d0702 0x13a6171837d0702 0x1401d82250489) (w 0xec0e58d208077 0x385c57183d5092a 0x2b0c3298a150c5e 0x4c34b86c10cf2))) (q (q (w 0xb8c2e98d6d0422 0x1a5a01dc4e9059e 0x18b432642258cde 0x13a416782e30ba6) (w 0x209e6a387b08c9b 0x4ac47585a711c9 0x1b9c3d1833d0bc6 0x16222d3c7690ebe)) (q (w 0x237a2c4c5a70a9e 0x1f122d3c8cd0826 0x24323e2c07f0d02 0x34a43e288770d0a) (w 0x1b04561862f15c6 0x894171864d0d2e 0xf52326c4e90ba6 0x19e43298e17092a)))) (q (q (q (w 0xb3c10882e30d82 0x1a5c3e2c4e90ba6 0x174c32686111186 0x38ba461c4e9059e) (w 0x174c34b48eb8262 0x9342c44b0989d2 0x1a74571841309fa 0x20e4416875d107a)) (q (w 0x18b4234899b106a 0xeec00783c50c5e 0x1f1456186530012 0x2c2436186c10d7e) (w 0xdc41aa864d1186 0x35b40cb86110706 0x89401d82cf05c6 0x166201dc4e90ba6))) (q (q (w 0xec34b869d0d82 0x13a416785d31ada 0x1a14642403b85c6 0x3400880070e72) (w 0x16ec3cd89c905c7 0xcb4193861f1aba 0x104c55b44e98076 0x16661b886448b13)) (q (w 0x3214308c6890e69 0x191601d8327065a 0xcb4326c6891909 0x384235fc03b064e) (w 0x1afc47e46c186e2 0xcb41938645000e 0x108c00646458076 0xc9c1968c850c8a))))))) (q (q (q (q (q (q (w 0x193447e44238076 0xcb421186458022 0x2b8a01dc03b064e 0x184441544238c5e) (w 0x1afe344890c8c9b 0x1a2446d47398d0a 0x230e34487e08f8b 0x21f246dc68911c9)) (q (w 0x1a1443b46bf8d7e 0x2b0e35f890d8d02 0x2c26431824d10f1 0xec1c08d5f1585) (w 0x1a14438403b89d2 0x44003883c89d3 0x6c43d24bc7801a 0x246d04d47836a))) (q (q (w 0xc6ed4da18006 0x4ac09887e89bb7 0x38d609187ee9c5f 0x1eea6edcddb0445) (w 0x5271bc1a1034a 0x23c45e34e39801a 0x38ee03f87bc978f 0x3400880070e69)) (q (w 0x1ec4104e3d91fa 0x384c2a14e3f8f82 0x245a720c4bb156a 0x245a721c3fd080e) (w 0x2fea722c3f90802 0x199405a81fd084e 0xf5461284df1c16 0x28e47208a4b1c86)))) (q (q (q (w 0x12ec3548543156a 0x391e0e783aa9c87 0x233239ec2e90e79 0xa9c1cc4d099a12) (w 0xc740d183969c93 0x170c11483dc9c97 0x39363aa8b7a8453 0x5f40bc806b0af1)) (q (w 0x16f42dc86949c9f 0x28f43d688a89ca3 0x21e4576887c9ca7 0x25c11d82d690fb) (w 0xb041d54e558136 0xda42a88dfa9caf 0x396605a84f49bf7 0x259272dc2c70755))) (q (q (w 0x313c2994e5d839a 0x305e3188c169cbf 0x2e32730c1d30321 0x19ac6204e638e66) (w 0x1c8e391828c9883 0x6e146801b0439 0x11e431d83f50b1d 0x163e09b89b0843b)) (q (w 0x15542a984710829 0x28fc526821d0a9a 0x1cc43cc89e112e6 0x180c1cc872d0e5e) (w 0x105602f8178843b 0x6e36d87090035 0xeba2aac54d0b19 0x1cb21d7c6df0e7e))))) (q (q (q (q (w 0x4dc502470996da 0x1f163e2886c8e7f 0x182a502c5230d31 0xa7c4a7460b8e06) (w 0x399631986d296db 0x399e309841b0bf5 0x35ca734c48d0b41 0x39ae2d0859d0ada)) (q (w 0x3252736cb3d1596 0xa7456b8003004e 0xf9e15983e69cdf 0x28063348a010989) (w 0x176e35d85db0a65 0x2d4e255866b16a5 0x2d12559c2471565 0x1b4a5a2c799139e))) (q (q (w 0xc9c34c4e718c5e 0x11ec2aa4e738ce6 0x39d61938ca88aab 0x168273bc11f1cc1) (w 0xc4c1cb4e799ae6 0x39f623f8aca9cf7 0x28c00c83f10e6d 0x1ae421e8045099e)) (q (w 0x5740c4858b0b1a 0x1b944b9879702be 0xcec39287210de6 0x661b181210aae) (w 0x25c2022c2c11701 0x5e221ec1310a9a 0x2b2c2ce44cf84fa 0x1cde5e6858a8dcb)))) (q (q (q (w 0x30625c0c9990b35 0x17446a24bcd8a9e 0x2efc28c859c9cff 0x167c28d8d729d03) (w 0x19bc3654e838b3a 0xc3c19d4e858d3e 0x118a744c3971d0f 0x2c1248dc91b1a06)) (q (w 0x1a842d44b05864a 0x16a62cf86cb0d9e 0xce264ec1cb1939 0x24b4390828d062a) (w 0xc3c1888722862b 0xd7418a872b129e 0x277c22783d4862b 0xc9c1d447238c9e))) (q (q (w 0x277e2a686b8929f 0x1682681ca6712f1 0x15c44cc8e8b94ce 0x15c45334e8d8ada) (w 0x1b72747c59f0b42 0x193a748c0850102 0x13643914e938c56 0x3a564c7859c8e47)) (q (w 0x2d12502c32f1409 0x33f274bc54d0262 0x3a5a2ffc5ff00a6 0x2c9267ec131133a) (w 0x190c35b4e978826 0x9cc13f85fa8c87 0x365410e85e09d33 0x1cac3d1824d0c06)))))) (q (q (q (q (q (w 0x8761ae82a70732 0x193c328862117a1 0x125624a8d8c8c43 0x93419c4bd18c42) (w 0x80c17b877d1b1b 0x1ae421d84cd0f1a 0xfc439087990d76 0x31ac5f2872b0e5a)) (q (w 0x80e2a6835d0732 0xcf419c80a91839 0xc2418286c88153 0x8942038c0885ef) (w 0x101c5c3477d936e 0x101e4db82251d0a 0x2d122e7c77f0b9d 0x104c51a477f8aa2))) (q (q (w 0x3026533859c946b 0x3a0a60ec499131d 0x12447474d9583c6 0x1a40c14e838ada) (w 0x3a7612b844a9d37 0x2b8a74fc07b1049 0x97c5dd4ea180f6 0xd4c13a838c9777)) (q (w 0x2243fa4ea3869e 0x1a2c34388769d4b 0x60602781809d4f 0x2b8a754c08911a9) (w 0x197c0774eab8112 0x175434e465f8cba 0xc6c55f45d587aa 0x3abe03d87c69d5b)))) (q (q (q (w 0x1f0a758c40b0079 0x34e669c87b708e2 0x1942759c085025d 0x3ad624785d305a2) (w 0x1eca75bcc751011 0x347134a5d94ba 0x16ec7084e278432 0x340a94e118b7a)) (q (w 0xb443cd4eb98022 0x22bc48242d18596 0x3af603f87b89d77 0x35ea587c2a7161d) (w 0x2b9275fcb0f0eca 0xa02760cd7b0eca 0x31246bd4ec3854e 0x15343dc4c4988e2))) (q (q (w 0x11242504ec58f8e 0x2092763cb9b0c9e 0xda448a4d999b32 0x25d44a14ec99006) (w 0x389c1a94ecb9af6 0xfa427b4ecd8f36 0x3b3e03d87b889ef 0x1ebc43f8473191d)) (q (w 0x3b4603f87f4991f 0x2214769c0891015 0x3b4e7698ae29dab 0x1e9a76bc68711a5) (w 0x4ac3fa4ed19da2 0xa2c19e4ed99196 0xa2e39887250732 0x1ad435c843b16d1))))) (q (q (q (q (w 0x379e1658de696d3 0x54a76dc06b012d 0x3b2276ec003000a 0x38e2764c3971286) (w 0x1e6a71cc0070022 0x140ab4edf8606 0x4c44314ee18006 0x3b9601b80969dc7)) (q (w 0x3a22773c00307d1 0x1be448e89850e56 0x18641c28d5e9d13 0x3ba602f8096870b) (w 0x21ea775c5a711e9 0x3a9c4364eed9af6 0x6dc0df87a690db 0x3bc633986989ddf))) (q (q (w 0x1a2c3e24ef38652 0x136427081169deb 0x3be6174834e9def 0x3bee46a860311ad) (w 0x3bf646c807f0f8d 0x1e9a77fc0cb0239 0x443ae4f0180fe 0x1d02781c00d000e)) (q (w 0x3c1600680070022 0x2552783c1b70fe9 0x3c263308663017a 0x1e6a785c66f19cd) (w 0x1a244524f0d86ee 0x19cc34b4f0f90ca 0x3c4e0cf87f09e23 0x1ad278ac54f0fe1)))) (q (q (q (w 0x4fc4184f1792fa 0x3c6e1398e269e33 0x205a78ec0891041 0xdf46ae4f1f8112) (w 0x6a43d34f218702 0xdf46b74f23833e 0x1e6c5004f258426 0x3ca618686629e4f)) (q (w 0x2442769ced31109 0x2e82795c891049a 0x44c3d44ba183c2 0xaa43db41139e46) (w 0x1f44124f2d91ae 0x3cc646c8f2f8f8e 0x1f1a799c19b0ff5 0x1e5c51f4e9f9d3e))) (q (q (w 0x3cde1b68e5a9e6b 0x3ce63f281bd1151 0x3cee0d581a50fa5 0x3cf60d581bd0f95) (w 0x3c9a461c8c30f9d 0x20e2793c0111aba 0x3cfe008800d000e 0x3d060d2819f0f91)) (q (w 0x3d043e581b10fd1 0x3c164818f049e83 0x348279fc8e31e7d 0xb1c7234f4383b6) (w 0x3d1e71385989e8b 0x1e9a7a4c7bd1c71 0x351e6a387c90376 0x3d2e71181b11e05)))))))) (q (q (q (q (q (q (q (w 0x3c127a6c3811e89 0x35b27a7c2c705a6 0x1f2a7a8c2cd03b6 0x1e927a9c1a90376) (w 0x3d4e7a987a9034a 0x3d2c71181b10ff9 0x236477d86ba9c47 0x5fc27080cc9e97)) (q (w 0xb2469c4f5582f2 0x76c54b4f57858e 0x3d6e0ed8b969eb3 0x17f27aec79b1391) (w 0x9dc0368285085e 0x3d7e2218058885f 0x133e1bf83a3099d 0x15e27b0c1db0135))) (q (q (w 0x76c6524f638892 0x1ee409887b0994b 0x2e7a7b2c18900f6 0x5042a04b9f86fe) (w 0x224c12689128a83 0x3da6340890e9ecf 0x3410c80071c01 0x316e62d8d6e9c03)) (q (w 0x19bc4db8b030cc1 0xe046084f6b8d3e 0x1ef45d78e389823 0x1c1a71cc1a91e46) (w 0x248c3fc470786be 0x4fc54a4f238f12 0x1ff47814a9584b6 0x3db651f88e89e07)))) (q (q (q (w 0x1fde3ff86870fed 0x9925e5c6031795 0x15436b4a219442 0x26c202803e9edf) (w 0xdfc4ea403f812a 0x36ce2218db293ab 0x38226fec2431bf9 0xa247294e098d52)) (q (w 0x33e60728cf89ca7 0x3d3a721c5b91c85 0x1a846084f4f859a 0x2ffe3558bfe9823) (w 0x399a492c6311249 0x18b475a4e678c62 0x3dc60e18aa49d6b 0x37ca1a5c0b50695))) (q (q (w 0xf0c6d54df38c62 0x38661958e189b57 0x19fa543c56b150d 0x16c43b7467f879a) (w 0x212e176884a8edf 0x39fa305c5b30c15 0x7547364e7f8796 0x16ce2d985ce9cdb)) (q (w 0x188200cc19f0031 0x8545e845cf842a 0x18860e5896a842b 0x2a4a50ec6311439) (w 0xf346d54a9383a6 0x36ae3548e4097a3 0x19fa33ac675150d 0xf0c73f44018802))))) (q (q (q (q (w 0x1c8e6ef87228cff 0x2bea10ac2cb0429 0xf2c6bc4a87836e 0x35e613c8e2695f7) (w 0x1f42720c79b1e8d 0xed273fc7b10376 0x9cc1334f478bca 0x3dd61dd86609ee7)) (q (w 0x20127bbcf711079 0x6843d348058256 0x2b4656887ca9ef3 0x1682643c36f190d) (w 0x6647bc4f7b9596 0x146c5df4f7995a2 0x4ac50c451b8b3a 0x1ffc09588e4977f))) (q (q (w 0x3dfe03e87c69efb 0x44c3dd8f331031 0x3cce3198aea8227 0x268a5a6c2c11699) (w 0x79c69049a386fe 0x3e0e0cc87fa9f03 0x242e48582a90f7d 0x118a7c2c07d0f7d)) (q (w 0x2d1c60c4f878c66 0x2d1e390897f0676 0x14fa5d2c6331749 0x2efa7c4c4bb0d52) (w 0x20843f488170aa2 0x29845454bbf9016 0x2a2e24989c11ae6 0x2c325dfcbbf1045)))) (q (q (q (w 0x1e6c3314f8b8956 0x30443648d5d0b76 0x6b43d446c98d3e 0x2b467bc8ad10fd2) (w 0xeb27bcc07d0f61 0x76c7c24f8d8576 0x207c3c487fe9f0b 0x3e460fd85e89f1f)) (q (w 0x3e4e79d8f3d1019 0xa327cac1bb0f65 0x15c2314ec39d86 0x1c2e0e4870a9f2f) (w 0x3e662a68ba713bd 0x338a7cdcf710e81 0x10527cec63519ca 0x4ec78c441583aa))) (q (q (w 0x27e4406819f0fe2 0x51409b875c93f3 0x1c4e38983989e33 0x1f4a145c74d0515) (w 0x75408a4f959f2a 0x3c4c4064f9f818e 0x3e860fd83529e27 0x1fa278acf151139)) (q (w 0x3c4e78981b70356 0x3e8e44c81ab1025 0x3e9645281ab103d 0x280e08c8a030229) (w 0x27e409d81ab0e51 0x1d1c6a44fa79e26 0x26a7d4c5350e8f 0x18b42334fab83aa)))))) (q (q (q (q (q (w 0x2c062078b009f5b 0x11927d7c3ff07d1 0x285422f4fb1942a 0x2e405d866888bf) (w 0x6fc0de87a49f67 0x20846c588129f6b 0x5240db8f189f6f 0x4fc7d349f993f2)) (q (w 0x6d43d94fa79e26 0x33f2777ceef0fe2 0x31da7dcc98506ba 0xd0c1d34fbb849a) (w 0x3efe1708d8c9f7b 0x34827e0cd731a41 0x19c45884fc383ba 0x266425a89b29f8b))) (q (q (w 0x108429f447f88fe 0xeec1db84f09367 0x3f1e5348462876f 0x192a7e4c4010945) (w 0x193a2dcc5b90b76 0x1b9c19e4fcb8c4e 0x26ce4d9899a9f9b 0x1dc27e7c2a70c79)) (q (w 0x4140764771848e 0x3f4e28783b69fa3 0x76408289b71ad5 0x21ac63487ae9fab) (w 0x3f6623a8c729faf 0x21ac43c87af10c6 0xd4a7edc87b10fe 0x4a436a4fdd94b6)))) (q (q (q (w 0x39456e4125824a 0x3f7e6068ce28253 0x3e42618c0e91861 0xacc5034f918412) (w 0x3f8e1f184f29fc3 0x166a7c8c1ff1f21 0xda451f4fe585ba 0xc6c33589f49fcf)) (q (w 0x198a7f4c69d0d2a 0x3fae34c8aa914e6 0x85c108833313b9 0x22447f388929fdb) (w 0x16727f7c7ef111e 0x12d45964ff1839a 0x134c26f86669fe7 0x3fde0e9859c9feb))) (q (q (w 0x3fe60a281490e81 0x2c427fdcc790b39 0x3ff62878e5109be 0x25627ffc25f15ad) (w 0x13c24acca9301e2 0x2d3c526500187f2 0x40161b48fe0a007 0x231648188c507a9)) (q (w 0x334a481c0e31a7d 0x401e1de83bb0026 0x3ba804c4d31619 0x354c1d440ef8cba) (w 0x46c18380cea017 0x3b9c0aa500d822e 0x35ac27a84f9097e 0x1a7c2d081c70316))))) (q (q (q (q (w 0xd7472f4ee78d56 0x1f1c3d88413049a 0xa943db87c10f72 0x403e14f829915c6) (w 0x362a808d0091ab5 0x286443d47478e8e 0x286643f88790fda 0x244c46c8d8b11d9)) (q (w 0x1a5432c84f0a027 0xf5280ac40307f2 0x112472890151fe6 0x403c7dd4ee79dce) (w 0x1d9c464812b15c6 0x7ec3ae8ce31062 0x3a40758ce9105a 0x1a7c3688195032e))) (q (q (w 0x7440e986ab0d4e 0x33440ff8ff499c7 0x356c07480eb19d3 0x1524671869f031e) (w 0x405441f4ce39dce 0x16840c780e901d6 0x338c0e3856d0ae2 0x20144764ce39dce)) (q (w 0x3eee221842c900b 0x224c3f7839d1121 0xe76443888f0f62 0x1a244378c190fd9) (w 0x1c844bf833d1efa 0xe4e4ed83930e56 0x403e43186891119 0xc6c14f82470726)))) (q (q (q (w 0x114434c864f00b2 0x16042558659162e 0x1b442a48ff3161a 0x1a7c6b586a71f76) (w 0x3b9c6718597032e 0x9f416f50178d56 0xb7e02c82990462 0x239a507ca0f0679)) (q (w 0x8cc1114f6d9eda 0x29ec16f82591356 0x16c0af42338006 0x93402c880100b7) (w 0xb7e4ed8a0f048e 0x4ac4008a3f1005 0x1e6416f88051eda 0x217c1ca872d0de2))) (q (q (w 0x2a744ed823315c6 0x1f42119ca9d073a 0x1f5c3f287a51fb2 0x8cc18e87e30fce) (w 0x1b442a490171fb6 0x2a743538fbb0d56 0x74c0e681970d3e 0x162119cee719c6)) (q (w 0x1d6c12386f500b6 0xd8c2098d8b1cbe 0x229c44c88ab0256 0x8cc440889d0fe2) (w 0x3eec355869f0a92 0x65c6718ee70d4e 0x16e773819103a6 0x273c80985311ed9))))))) (q (q (q (q (q (q (w 0x71c55242338f32 0x330a02dcce300b6 0x3aa46c342df9ba6 0x3b541408393049a) (w 0xe4c5058ae28727 0x1a6414f831b0746 0x2c5c25586590c9e 0xb7c7f98581161a)) (q (w 0x1b442a485b9159a 0x35ac02d86ab0d4e 0xe4e2cb81970d3e 0x16d43a7822b0e09) (w 0x12c45f082fb04d6 0xe761cb86b90996 0x1bc663b824d1d51 0x1f94795831d141d))) (q (q (w 0x1bc451e82a703c6 0x2b8c5df88eb1432 0x1b447f482df1416 0x39ea378c9db032e) (w 0x104c3ad8ab70e66 0x236447688052026 0x1bc4412887f1226 0x3762378c19713b6)) (q (w 0x226445587058c06 0x22a43f8889d114e 0x1fe46c588008e9f 0x273c19e83630fea) (w 0x23ac79186f9130a 0x1fa43828822941f 0x1c1640b88131042 0xa640698247141d)))) (q (q (q (w 0x1a7425f83a309ea 0x282c6d082df03f2 0x65c35586a70da2 0x3cc4353870517fa) (w 0x1a7c378874f03ce 0xe720fcc6ab0d4e 0x2fd43e840ad815a 0x1ec43ad81e30dfe)) (q (w 0x1fbc091807d151a 0x218c4438885111e 0x15241c981f91016 0x7e6355805b0d4e) (w 0x196427c8fd10d31 0x35ac16fcb0d07d2 0x2c001805b0d3e 0x6743d341f983f2))) (q (q (w 0x7e48084393834e 0x31e20fcc69f1ad6 0x165c2dc8acd0ba2 0x1a9c34f86d10747) (w 0x3944248459783f2 0x7e42b685970b42 0x1ea47ec880c8b2f 0x1bc640988211046)) (q (w 0x238c468858911fd 0x283e03e87b88fa3 0x19cc1998d3717f9 0x1b441fe869d0d2a) (w 0x36845058bfc947b 0x12fc0768a7b8006 0x1f4463c8a3d09e2 0x1aac368854901a6))))) (q (q (q (q (w 0x77c0ee86f103b2 0x16c2cb819703f2 0xff463c45978d4e 0x13e432c8e510d2a) (w 0x165e0fc859709ea 0x31e2378c1310a61 0x165c2d090151ca2 0x7747bf459783f2)) (q (w 0x16846b98f7e8fa3 0x241c41288d90fa2 0x7e42b6869f0b2e 0x7747bc459780b6) (w 0x1f4480a85a08fa3 0x222c405888518f2 0x7e402d86ab0b2e 0x248c3aa86f080b7))) (q (q (w 0x207403e87bc83f3 0x165e248849d11a2 0x15b42cb83a30b41 0x1e341798e288747) (w 0x2b8c28285030572 0x27d414f820317ca 0x1124227831b0c9e 0x19642bc8699086e)) (q (w 0x3fa42e98bfb09a6 0x232c44c87d706ba 0x152446688cf115a 0x16c34f86d10caa) (w 0x2f8478747bd8c72 0x14b43ad87d18e66 0x11cc63549078826 0x28f647a88a70f82)))) (q (q (q (w 0x236c4374a8d920e 0x193c14f8a8d11b7 0x12ac2698579089e 0x2b3458bc5d1161a) (w 0x1a9c36885490b72 0x7140e087bd0386 0x65c34f805b0afa 0x2efe57d8f628f7b)) (q (w 0x16c2be81c30f7a 0x2db432747bd8d3e 0x1ba43ad86010e66 0x2db61ae86d10a5a) (w 0x2a940c98c5d1415 0xcca16ac21305aa 0x113c32782d512d6 0x134c32c85790d32))) (q (q (w 0x15f435585d317f6 0x16e456687bd00b6 0xb56353869f0da2 0xc9c71e86891b7d) (w 0xb3c5fd86590d32 0xb544ea86270c9e 0x2b343de805b0afa 0x1a9c34f86d10b72)) (q (w 0x27541698fca85ab 0x338e126831498bb 0x376646a889910d6 0x20e45b6c41316d9) (w 0x2b8c6ec88310ece 0xc6c3278c8d053e 0x85434c844f04d2 0x12fc26986590af2)))))) (q (q (q (q (q (w 0x3dc462e8bfb0956 0x15242dc8acd05aa 0x15f435586a70da2 0x1ef45a0869f00b6) (w 0x13d40748ce885ab 0x15e457d84d31ee2 0x1ef45a082d50892 0xb5634f805b0afa)) (q (w 0x1d144bf8b911a91 0x65c2c647bd8826 0x22ac0df858c9723 0x3bf44304ce991f2) (w 0x33a44ea86271d8e 0x375c3de875f1722 0x15f436885490f8e 0x236448988f90c72))) (q (q (w 0x30c4464486191da 0x70c5c8cf711682 0x15f435382d510c2 0xb7a16ac69f00b6) (w 0x17445fd84bf14f6 0x1a9c36885b9159a 0x2efc16a869f0d56 0x34a2430c69f00b6)) (q (w 0x16e45668549162e 0xb544a586d1177e 0x29ee353869f00b6 0x3d4c3ee8e371031) (w 0x33a671c8bc6962f 0x193c6ebc2c317f9 0x218453d89d50c4e 0x16c5df82d50afa)))) (q (q (q (w 0x3cc4353869f0da2 0x3c7a430c2d50d3e 0x2b8c14f8f1d120e 0x113c1348c8d0c9e) (w 0xb7c2bc82150006 0x2fec25584bf09a6 0x218435585490ba2 0x2b3402d82d51a52)) (q (w 0x1a9c34f86d10b72 0x3b846fe8096920f 0xccc18383051c9e 0x19642bc869908a2) (w 0x1aac2e98bfb09a6 0x16c16a88610afa 0x1a7c36885b9159a 0x3cfa483c9070d4e))) (q (q (w 0xca46928e2516da 0x196410a86990636 0x174c5fd84ab09a6 0x16e45668d29120e) (w 0x218435386d10a92 0x10f446549078d3e 0x40242bc4a7b919a 0x241c24dc4490936)) (q (w 0x241e02d869f10c2 0x229a5b6cfa31199 0x2272692c8f50356 0x2246c34dfd8356) (w 0x193c1628ae31c6f 0x2fec2698579089e 0x1a9c36885b9159a 0x241c5b6869f10c2))))) (q (q (q (q (w 0x1d1a483c05b05aa 0x126c48347478262 0x126e430805b0d3e 0x1e6c2248ff5107d) (w 0x1c6ae800d1736 0x112c1208c5d0022 0x76c6ef8a810c4e 0x1b441698ca51746)) (q (w 0x201a225c6a70d3e 0x2b8c2348579058a 0x13d4044858d09a6 0x2adc4bf80d30ebe) (w 0x22ac20981ab164a 0x209448988d911da 0x2184225849b11f2 0x1a9c368854905aa))) (q (q (w 0xb5634f805b0afa 0xc743db81290fad 0x1ccc4b983970aaa 0xd747a587a10f3e) (w 0x235c465889910d6 0x37ac639449b919a 0x20fe44f88f70f76 0x34e4430c7bd163d)) (q (w 0xacc51e483f907e 0x20fc45389110f82 0x227469c8c72907f 0x237c47387b911d2) (w 0x1ef43af483f907e 0x20f43b384711af6 0x3dc45a088390e82 0x126e24d883f0386)))) (q (q (q (w 0x233444c81bf0f6d 0xd746f58fe0907f 0x227c47b88f50f76 0x6fc51f87c2920f) (w 0x2a944184a3d86ba 0x28f60cb8797147a 0x2c7e3dc81bf1139 0x65c5a087bd1479)) (q (w 0x2e6e0df87c0947b 0x34e458f8a3d114e 0x3cd251ec83f120e 0x11c41ae8ba38f7a) (w 0x1d04418883d0ece 0x28f47b888351072 0x30c424d81971682 0xb542be86a70a92))) (q (q (w 0x7d224dc05b0d3e 0xab417a8313014a 0xe5c491833b0456 0x1ccc37f86e717c2) (w 0x4c41ae8f4b0f42 0x233c46b88cb1132 0x25f451f41f59026 0x169c40c835d164a)) (q (w 0x227c47b88df11ea 0x1ccc5ef88a8947b 0x1624592875b0626 0x2184238882310f6) (w 0x180c5384c5d8826 0x23a42388d7b1c73 0x2dd41194c5d98ba 0x35ec4b8876101a6)))))))))) (q (q (q (q (q (q (w 0x2444098835d08e2 0x317441088e7114e 0x28f434f865503ea 0x11c45d14b758d4e) (w 0x2e8e1ae81ab1046 0xfbc1af85c10edd 0x178451f826b045a 0x28bc3cb8a4d16e2)) (q (w 0x1d5c4bf874713c2 0x20bc59284710c06 0x104c5d1880d1152 0xd7e6fe8816845b) (w 0x8b43a3cd251041 0x28f45ba8b6d06be 0xb5435385490936 0x2e44412422d80b6))) (q (q (w 0x65c0df81ab0f8e 0x2454455847110c2 0x23e448988d911da 0x15f43538549045a) (w 0x8b616a869f00b6 0x20f224dcaa51069 0x3e6c69c482f954a 0x38e44744b7588e2)) (q (w 0x1d9a5c8c58d10c2 0x20bc5ba8b91154a 0x30c40e28b410936 0x12ac3784ba38d4e) (w 0x34c3af84f512fe 0x37f621e8c5d8b1a 0x2b8a71cc37b129d 0x1eec04485e11566)))) (q (q (q (w 0x2c943ab807d145e 0x23d42d388190c06 0x26a559c8f711be 0x15e457184510582) (w 0x34c27a84d30112 0x34e441181db0b12 0x1524430846908e2 0x11c45c84e4f8afa)) (q (w 0x2e462a48e4f11d2 0x239c48884711bf9 0x34a45598b911042 0x1a9c36885491746) (w 0x126a559c69f0afa 0x275a5c8cc311682 0x38a45d1c0350656 0x1f5c3db8baf194a))) (q (q (w 0x2e4440981a50352 0x1f925c8c197119a 0x63c3e180e50376 0x65c3a081351ee2) (w 0x2d3e5a78a3e8e83 0x180c3c187970c7e 0x1ef455288389bfb 0x1f8a727cb411bfa)) (q (w 0x63c3e080e50376 0x393c3b381351ee2 0x2d044178b750e82 0x1d0635381971862) (w 0x28fc6f58b4d15c5 0x28bc3cb8dfd146a 0x180c592875712fe 0x237c47a85a71032))))) (q (q (q (q (w 0x3d3c5eb45a791ee 0x6a43f287c3175e 0x1f960cb8823034a 0x1f9423887bd1bf9) (w 0x327c79f482f832e 0x1f6c3dc8baf194a 0x20bc40b81a50352 0x2e8c712482f832e)) (q (w 0x1f8c3e08baf194a 0x20bc41081a50352 0x65c5c887410b4e 0x15f435385491566) (w 0x2a9446445a78d3e 0x1d0634f8c311682 0x2ebc6528c9f10a1 0x6940d487e70f8e))) (q (q (w 0x21840cb8741104a 0x2364476891508e2 0x8b42d388f91226 0x15f4353854905aa) (w 0x20b2116c69f00b6 0xb560e18f711682 0x169e23981bf10c1 0xb563558c3105a9)) (q (w 0x11a456685d105bd 0xb5440581ab10c2 0x169c3d886d11116 0x221c44286a7111e) (w 0x8b435585491112 0xb7e34f805b0afa 0xc6d08a0b1da5 0x1d0635586a70da2)))) (q (q (q (w 0x222c56684bf17f5 0x1a9c34f86d10d56 0x20bc3a082de905f 0x202c0d5886108d2) (w 0x15f42d387b105aa 0x2214353888f1102 0x1a7c02d8889110e 0xb7e11685490d56)) (q (w 0x26c47cc2c51d55 0x202c0d5886108d2 0x1ec402f82df05aa 0x1a9c44788810b4e) (w 0x15244448887110a 0x16c2be822d0d56 0x20bc3a0882d0d3e 0x202c0d5886108d2))) (q (q (w 0x22042d387b105aa 0x2214443857d0a92 0x16c44486a7111e 0xb56355869f045a) (w 0x189c2f382cf0c9d 0x65c73f89d5175e 0x1ec45df847310c2 0x1b442a482d50896)) (q (w 0x223c44288870afa 0x8b402d88890d4e 0x220216ac6ab0d3e 0x37f45268a3f0722) (w 0x1ef40cb87830f2e 0xb54448847110c2 0x221c442888f1126 0x152402d822d1112)))))) (q (q (q (q (w 0x16e35586a70d3e 0x8b64bf89331b15 0x21c216ac50f00b5 0xb5416fc8f30d12) (w 0x104c7178e5e85ab 0x1f4c0cc880c8723 0x93457145a78fe2 0x1ef60d187c88e83)) (q (w 0x20be09583631cbd 0x1a4c65448618826 0x6f428b87d68d27 0x2364465889917ca) (w 0x28d614f869f09fa 0x15242c587d10ed1 0x65c4b547d189fa 0x230c0de8f0e9567))) (q (q (w 0x2dd6677889c969b 0x1f463e88ab31699 0x16cc19085170fcd 0xe6c80983370bc2) (w 0xd5c399897f0f46 0x265c3b4875f06b2 0x213c48984fd0b16 0x3944fb88c8866f)) (q (w 0x1f1c3f38f711a3e 0xcdc0cb81bf037a 0x244c47688ab0826 0x1c8c14f8a350fa2) (w 0x1a9c36885490c72 0x15e422484370afa 0xb5402d84d90b0a 0x4cc24d43578d3e)))) (q (q (q (w 0x1f5c67c8d1f031e 0x65c41f81bd1ee2 0x3d2c3cf89730b16 0x161446c889906ba) (w 0x22a423885908267 0x181c20b449b97ca 0x8ac42489010996 0x2f7c51f89df0d76)) (q (w 0x22ea2d9c35d05f6 0x16cc4548a3f0c06 0x362c209852d0936 0x1e8c4bf87690e66) (w 0x162c3b087990ebe 0x22741ae8f6c8937 0x1f4627e849a8b67 0x20fe3e081c30135))) (q (q (w 0x24445f282b3053e 0x1e642d987d1114e 0x1f4627e858b0ec2 0x11c42c3822d0ebd) (w 0x213e0cb8ab31e72 0x11c451acb830f3d 0x1d9a2d9c8e90b66 0x3dc468f80e513ee)) (w 0x6fc0de87c10fc6 0x65c2d9884f114e 0x3e8c4fd0fa2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30510117960608411251356660745974163549692723544070),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,2535548817783202240660741470543901),(13,411078048925814595148352666896638757109794),(17,91819959640199),(20,64987068548196707719053447),(29,16980517057),(31,53198934889711963091337350),(32,75566829861465873641316502),(34,869298093920854161),(36,827043686533867342118183862342),(45,621519350119245270781798236354),(56,544755278406032920444406988938),(57,918845935957803149),(84,52174511276858908223245567086349860904),(86,284378989985798848779419333305396402693296112412147744),(87,534854176828936409132123234440),(88,544757697290793403921059741836),(96,703177750965524787600633831443),(119,1094503917235626163),(137,1008893188419747873),(146,117570471193471488559898630),(147,1085498367919390921),(148,118208171548817),(151,122407096840658888262115334),(153,23021327195925567255521937205200835312938553819195),(163,75566497788542398319812755),(187,121508719665298),(192,66497856824778177679360139),(245,515045322516402924517489442863),(250,23021327195926065716020356245241204277404448022560),(251,194621209362531),(252,27808651527885493341773846),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,1393951762278700316422382197580195337890816032),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(266,8892402616800571138193),(268,107214464712872),(270,20771479611373918284407259527203119136),(272,864777995175854127),(273,11275657350),(274,139104530268344),(276,197919140020263),(278,124827494549445220143685711),(280,130853629149353),(281,69291121041790809157195973726378098714),(283,130857521504425),(297,163425616307353245215308726278),(298,2150183021712667094620374800023562),(306,837765199746654346),(307,1053937981860438154),(308,1053944578930204810),(320,927847086958313519),(325,104876713198547079537098778),(350,788223404620783751),(360,8892357563211104788625),(362,621519350119245270231438344288),(364,4624946526731039330177480918401192),(365,1080969475564880016),(366,8154447284910453022918),(367,1835104),(369,1089996466230231208),(370,11289920813158069854226),(371,11289920815357093109778),(373,9003105606938620502163),(375,102266662445202),(376,6936818043812565958802),(379,1139548160517415093),(381,114859759342597481028821024),(382,63140865383266934065693321275441217602),(383,1126002723596443818),(394,37781330205429361757511722),(411,12656071677512589657757257496745337687226847362253788933390368),(415,942134),(420,1071959527396786331),(421,6936818040514165268627),(427,341683876577602134008674466050918153707579),(431,8043645194133748531233),(450,1139544312159510685),(456,3205006987011381251101328037863466),(457,702640711069343775),(462,284378989985798848779419333305396402693291713761640466),(465,343044673677471901379467737441264827875485),(471,2069018727022511956627962493747206),(472,7674768884197953249416),(474,1917155),(475,14497276099),(479,1139544311555875029),(480,282280555275775397087943393298),(494,1621353597059530792),(499,13577312602188029632529),(500,113263121064070),(501,117661167575174),(507,124523196739434889154707464),(512,138554707157193),(515,76473524235172498428592285),(518,65289669010057027776749704),(522,56825306493165181198278795),(523,289712427268365146958739079202),(529,16175194158),(534,1053962173398221003),(535,5071184301043734251195342676664458),(536,75566497788544600430035082),(537,1053962173263995018),(538,1053962173398212746),(542,309514329630138465305336471574),(549,621519350857128532432957710481),(559,596759038434490537482842063042),(575,601707776166416069465973735574),(577,8412670175645416308881),(579,132506990534857),(584,8892357587952331268290),(586,8892357580805304238225),(589,2676350781452969951506841121774445380592164896),(594,1080987069898670224),(595,9335156003066735124626),(600,12470512451469814947858),(603,118211795427475),(608,1094495119531794579),(609,1089990970954121427),(610,981902380739747986),(611,1089990970819895442),(615,58337496888945382551404692),(616,8781677119112228790479),(628,15033327712),(635,65289927305010855409795206),(639,12987070831177098764368),(645,837756402579324955),(653,72846193360509894789431449),(659,16913186940),(663,240188176272891670371462545434),(667,139104530292962),(670,8412584591307564245127),(672,8117553796212875042955),(682,106390084321065885076029457),(688,9335079443522806939842),(689,8412710713539151020189),(702,1135030266232520860),(703,34156139337730741036646417),(708,264946977058585753522872246294),(711,102815008792721),(712,2535581007247682056356713288040480),(713,564559297937638673671957897362),(715,72846082621492610867937438),(716,1139516821147631786),(722,1126033504149856307),(723,7084261378817700397089),(724,76473561115164140616687776),(725,16040878255),(726,1982691),(727,132506252337354),(729,326709956585018334067782743625183737274427),(732,132507124932816),(743,72846562236837976755011757),(746,68916741666348989693755561),(747,131957033337000),(749,7708172341677700124820318760296474),(755,837768498281513018),(756,623997346519066714172260974762),(761,229),(762,9261337510919749894319),(764,8781713157805590405290),(767,41543202663665025700566356593236000907),(773,277331515939561726010775109666),(774,13429788191944845393964),(775,8818327372738400362545),(776,80273610948663),(781,116561924391106),(784,118210453299353),(785,1135039063399415980),(786,1080994218401956012),(787,1135037413930541228),(788,1135039063399170220),(801,14020354227077420752956),(802,98967590600851),(803,76471679376098848704438396),(806,9799024774),(811,940939013525403965817992208413),(815,133606435086515),(822,869296994677686418),(826,76473524289237686672859340),(830,118761551495349),(831,8892402625598744764592),(841,8597160125582810538141),(862,8458074324795364698291946002014234),(863,1982578),(864,1139544861982597307),(867,9335178535360469369037),(868,626471413319574983329378107560),(874,14351864145614343323654),(875,1071974372951539846),(876,14499438098204019736582),(877,14315123789751604543522),(878,14942159955973048975366),(879,15089733908562725388294),(880,123616834470152191827386402),(881,3023169),(882,68917073743771113484451993),(883,3547451),(884,37782916774058281973399612),(885,3350797),(888,12765561280206010277919),(889,3514653),(890,3547421),(891,3121439),(894,134154848501913),(895,3547423),(896,14499591230488700059682),(897,14647165183078376472610),(898,4868357726708844398926162876129310),(899,878975210514106519097813827618),(900,1445724207648178236),(901,842260551761551505),(902,14942313105852063088706),(903,454634856505781752285016908601761049657410),(904,986391134678106271),(905,19647258394225192691089440),(907,3547439),(908,8412710711340798976150),(910,3383607),(912,3383611),(913,72846562277375322143342768),(915,1711498158918041660),(916,711649014735487006),(921,3547457),(922,80273610948710),(923,12987606807362182807584),(924,1982519),(925,15052993570294320398402),(926,1139544311555645621),(927,106115422740637),(928,95664692748331),(929,3187019),(930,3383631),(931,8634085138376321482785),(932,3481935),(934,3514715),(935,5111761502069282085085689812615227),(937,2842945),(938,2842911),(940,986403780672577675),(942,702641815480746012),(946,3023201),(947,1053922586415644778),(949,1058466873409683663),(951,31738066224962816010682402),(952,1860080661596823626),(953,3416427),(954,2974043),(958,1139544312495145137),(959,8458383848191200402402401539301402),(960,9334921798841869369497),(963,1139544862318485724),(964,10551803340134145040406),(966,35365286459720864111280180),(967,8855509140198896779432),(968,1013428677374484683),(969,11585118278274758623261),(970,16980533486),(972,3416445),(973,1026919683100868776),(977,3383659),(981,1071971074416681099),(982,864786795631353905),(990,5756068733877083168796),(994,1753174),(998,684627416971264024),(1000,12053469910915468304431755270444155209458908470819569982365755),(1010,72542670331745262673600545),(1013,11806208973589243494429),(1019,14362574876),(1026,9298140883638609731611),(1027,8892402621749313249456),(1034,14362591262),(1043,927843787483856943),(1045,80273610948662),(1046,837749804301860922),(1047,37782326473734976247775261),(1048,864771402066083904),(1049,851283145924018335),(1050,927821796849270862),(1052,981864992377716826),(1054,1008886590141939808),(1055,579418809022148001977447825424),(1057,1053937981860438171),(1059,75566497644411818020651146),(1061,9003105611335123452051),(1062,63145348132532910933258546447611813970),(1064,1135006073687965820),(1066,12322934001327489499206),(1067,5387097863744825974831),(1068,1094498968963555482),(1069,12765628834750780817487),(1070,12987070831177165439005),(1071,1080959577744744497),(1072,309517351981630540618521722909),(1078,1753142),(1086,113807104753718),(1089,6862904954082770862138),(1101,14362869824),(1111,137455262802130),(1114,707150362641645626),(1116,76169447916704787734986908),(1117,109411771653769707727052827),(1121,1245208),(1122,1080980472493310064),(1123,34156139261156903793066016),(1124,1134987379708313724),(1133,1785946),(1134,792729753094520966),(1141,981870484633411611),(1148,1085464826706780191),(1153,123705729687687),(1155,39881586512054135041752243399245398075),(1157,1080943082251624495),(1158,115),(1163,1094495120471548102),(1164,1026942225639678146),(1165,72544330835984662687989904),(1166,3383583),(1167,1445673074652561430),(1168,68010010412656769361313986),(1169,10551947470165694996502),(1170,129206509478033),(1171,1071977121797759181),(1172,1071984818311995590),(1173,8412692696941886718105),(1174,3383599),(1175,1589788262728417302),(1176,1080943082252017745),(1177,10738720795),(1178,1071974922707353735),(1179,1026940026280878283),(1180,128107534688406),(1181,1071970524526633158),(1182,34156139382775536758947882),(1183,68916594069877852527411339),(1184,129205167055014),(1185,11806425149669892284448),(1186,10738720915),(1187,87971601784967),(1188,8412683683694915035271),(1189,1008911880251637793),(1190,8965991420966902775942),(1191,106115490029728),(1192,1130536013192077488),(1193,118211527385238),(1194,102266997989522),(1195,1445688469694529562),(1196,8301998709603099148422),(1197,1139543212648366288),(1198,619038936716429399463579328666),(1199,127557778735257),(1200,1139548160987381938),(1201,1126033512673812693),(1202,1013424278857842841),(1203,3121505),(1204,1085491219751624864),(1205,118208238706841),(1206,968361891486449817),(1207,8302003194510626160776),(1208,29319845686869884500394006),(1209,3514721),(1210,2892097),(1211,1445708812874547232),(1212,1085491219751575712),(1213,3121473),(1214,3121499),(1215,3383643),(1216,1589821252104241226),(1217,2842939),(1218,3416379),(1219,1292566082363932698),(1220,68917073748282960456048834),(1221,76472970819351584162988192),(1222,76472970819346635487969433),(1223,9335079445721964413122),(1224,9335178522163108225184),(1225,9224362949183213772954),(1226,1139531116141191322),(1227,29319845722916825407553568),(1228,8412728724089973891266),(1229,75566497793053148128592076),(1230,1414228693312036890),(1231,139105000005852),(1232,12885614656),(1233,869290946961080477),(1234,1139516820342284448),(1235,623989789920938291659305222299),(1236,76472970792326687528386754),(1237,1094493469056270503),(1238,102815075917963),(1239,8855450584058294812829),(1240,87421711761553),(1241,75566497793053148128592011),(1242,139105000005820),(1243,139104530137272),(1244,9335178507319298637978),(1245,120409073901718),(1246,842260551895662682),(1247,102815008735371),(1248,14430003350),(1249,1062978718233223343),(1250,16778911919),(1251,1085473625686343855),(1252,139104530219186),(1253,986406526632845459),(1254,1589814654229102662),(1255,3416411),(1256,1071974922774503625),(1257,139104530268376),(1258,1085473624679514269),(1259,66801121396443998319747208),(1260,9224362949183415115915),(1261,1134992872366907451),(1262,1876152),(1263,14020088509750865256508),(1264,3481969),(1265,1135030266030686301),(1266,9224444022772263788717),(1267,1080987070167130256),(1268,94905289007684416478355482),(1269,11806208971939372072977),(1270,1071974922774503559),(1271,716158662750707862),(1272,968361341596418201),(1273,8080646800016091431062),(1274,37783211921949166198521888),(1276,58035339139943329654644769),(1277,120409073909919),(1278,19647258443769736931311642),(1279,2170465435547780508135207559380998),(1280,75566829861467523177136274),(1281,455612715245090992391564951686),(1282,134155519664281),(1283,37783101309053563100954672),(1284,1071971074416238727),(1285,8781704123664878059658),(1286,9298167940976341516444),(1287,981863889644412959),(1288,9224362949183414952095),(1289,869298094524850333),(1290,8892357580805304344770),(1291,118208171557011),(1292,5111761502066994175337067939487770),(1293,1071985917823598731),(1294,129207314800838),(1295,1085496715766096047),(1296,6862972516324592582815),(1297,9224358443384227455123),(1298,9298244511517398925481),(1299,68916704763853643288092819),(1300,1080977169931173935),(1301,1008885487811026975),(1302,1008893187614048303),(1303,3481963),(1304,9224443996382172651674),(1305,11585073225236054728730),(1306,1715924790516842576),(1307,7121204408759574691976),(1308,137453651910810),(1309,1085491220020134095),(1310,326709956706777189055988631770224998973499),(1311,14020088508102268911676),(1312,131405532422278),(1313,76171219038350535755956428),(1314,972895730905194646),(1315,1013428127551529110),(1316,864770298594459695),(1317,1094495120404332698),(1318,13577366650333239574576),(1319,68917073748282960992985282),(1320,7084252354570109820987),(1321,118211594215559),(1322,8412710712439907877058),(1323,76473782561672416254984396),(1324,1085485721589465289),(1325,8080642281020750913695),(1326,927847086018789423),(1327,9039931536143424225474),(1328,8412728726839155589314),(1329,16779190479),(1330,968389382498336903),(1331,1026944424662892738),(1332,1026942225236975816),(1333,8412728729038447247554),(1334,864792845361750168),(1335,1071971074416271499),(1336,106695673137442950270910544),(1337,864792845294567576),(1338,1099010265776324808),(1339,118759605280937),(1340,14496964777),(1341,37222805957340318574729013610982662166),(1342,113813011087535),(1343,72241619729702993593491616),(1344,106115020226720),(1345,515043508832525594096175251590),(1346,515043509754858294182025461899),(1347,4612122915974116999197),(1348,58337054090517623562469515),(1349,68917073721255861844885649),(1350,2609492113133236943756667484653500226481815584),(1351,120407261962379),(1352,123709555318944),(1353,123708011438227),(1354,9224241334398806630539),(1355,106115221528736),(1356,123709823721632),(1357,76473450479740094625972418),(1358,123705729695889),(1359,102815075917981),(1360,1094495120471548054),(1361,4612172457219889520669),(1362,87971601817739),(1363,134154848641193),(1364,16376332457),(1365,118211594494102),(1366,79168461463583),(1367,95667175735327),(1368,995408229403074696),(1370,1126020317460406426),(1371,27808651491856696322809878),(1372,1013430876196315281),(1373,123709488251030),(1374,139104328810709),(1375,11806479192865420607517),(1376,869291496716894365),(1377,242),(1378,13356005721448725102666),(1379,7674741838960152158348),(1380,869298094524833945),(1381,8412728726838417309849),(1382,623994626362167588914137374928),(1383,16309403835),(1384,711654513233231905),(1385,1139544862452711644),(1386,12765709902292852490266),(1387,113811198918790),(1388,1562802403186245664),(1389,29319845736440270149648410),(1390,87421443293329),(1391,120409476554909),(1392,29319698112943136233275424),(1393,1425454),(1394,13577312604388730871887),(1395,1139516820946149533),(1396,1873550777474809888),(1397,16309403883),(1398,16309379279),(1399,16779141327),(1400,309517654212968340240143351840),(1401,104576695564619044209549341),(1402,1589839395724034140),(1403,71939498793112749145948328),(1404,1013428677374058641),(1405,1008923428546789520),(1406,10671570977),(1407,118761685926023),(1408,1071970524055871563),(1409,119861331779735),(1410,1013416031648391321),(1411,123709823778849),(1412,1053944571010342955),(1413,129206576603341),(1414,7969961829224957935810),(1415,111225344855148633803726895),(1416,9003092097240256929992),(1417,123709823836368),(1418,16779190507),(1419,1008893188151312417),(1420,37783212016548400826384464),(1421,129206576603275),(1422,139104530301148),(1423,8043645186437167136801),(1424,589330491504413545411657662658),(1425,131957033336999),(1426,12765561280205473407007),(1427,1013428677173059743),(1428,1085498365973209290),(1429,72846451628433328431497410),(1430,8302003222551729864898),(1431,16309428459),(1432,10671538203),(1433,75566866831521262576779476),(1434,123709354016928),(1435,9224241334399142174874),(1436,1418702609883824188),(1437,11806208971389683367961),(1438,123708816728209),(1439,65288783224021183625658416),(1440,118208238706823),(1441,1441249191900184608),(1442,8458383848191200402402953375744026),(1443,68626466488985379665682959290887020570),(1444,981886983818403975),(1445,1094498419207758029),(1446,105563317608481),(1447,940892766431206530451080183857),(1448,1292601820317450300),(1449,74054491540395679445123098),(1450,1445724207648047164),(1451,96718677547952975860965401),(1452,309519165923766794971811274812),(1453,9335079445721091948704),(1454,27808651527870649867649046),(1455,309520072064724675183499501597),(1456,1860037229746470938),(1457,9335178535359059812509),(1458,623997346519066714172261376202),(1459,118761685827607),(1460,517249969260297448407461202620828797698114),(1461,123709487833241),(1462,8265069192108837552161),(1463,1085473625619144864),(1464,111225787599529900205940815),(1465,5132068672287698587442025701376194),(1466,8043645190835213647905),(1467,14020498342264422498361),(1468,34155991687204313848217632),(1469,12765709898993713274909),(1470,106115489857585),(1471,12766097217358431739983),(1472,68917073743777711762563266),(1474,972895731106177177),(1475,9335079443521531822237),(1476,1558361475721683018),(1477,70427898814747242860322966),(1478,11806353092076122865689),(1479,14020088509751939129436),(1481,8929206035155875692742),(1482,15772278971),(1483,1085473625686147217),(1484,9335137998014275797193),(1485,8633724803123037872161),(1486,68916704736828746720600217),(1487,8412584596254762442891),(1488,1085473625417654417),(1490,15772377263),(1491,1715924790516842528),(1492,37783211944482009621430304),(1493,1445708812874612768),(1494,8966104026352293486731),(1495,106115020071065),(1496,1950141653927059482),(1497,1139516821147566234),(1498,9224462010780681977995),(1499,8892402627796627038377),(1500,9224286370395415986315),(1501,9224218816400803995787),(1502,1753191),(1504,9224218816400468467851),(1505,72846193360509896198996128),(1506,1089990971021205705),(1507,1008905284121591904),(1508,7674696811761380884625),(1509,309519165923789306921090285597),(1510,12765583798204147130397),(1511,8412683685342639022215),(1512,1085491218744606873),(1513,1026940026482163906),(1514,1026940025743884441),(1515,106114684551321),(1516,1135040163179331785),(1517,106115489857689),(1518,127557845917849),(1519,11806479192865622130720),(1520,11806479192865622065184),(1521,10671538209),(1522,309514329630174497402702397472),(1523,16980467887),(1524,936828446482432033),(1525,240188176272918691969226989599),(1526,73450582456301171074187318),(1527,76473524271219989225734338),(1528,1126031863943119022),(1529,34155991763780352531103776),(1530,10551785325185745502233),(1531,76473524235186244270350530),(1532,6494033124652764766344),(1533,8597155634079757615298),(1534,113261375897744),(1535,133604757168309),(1536,626471110829816136789755789499),(1537,76473524293737987362676936),(1538,869297544769167533),(1539,48663876447975390342250552),(1540,8412728728487684751520),(1541,71032804572534009650282690),(1542,114363102257291),(1543,9039931532844889342146),(1544,1139544861915488429),(1545,134154915815625),(1546,15772377295),(1547,129207314809039),(1548,12765561280206010277917),(1549,8265136760399987286172),(1550,76472970819354333076275345),(1551,1657421977235587176),(1552,111230178284951948858630252),(1553,106115489833113),(1554,1026942225639629000),(1555,104580053358461655569883162),(1556,1126033512673747154),(1557,1126033512673763541),(1558,76171219038350535755956427),(1559,623994626214566603730171035842),(1560,1094493471136538771),(1561,102266997989527),(1562,111611168940171),(1563,8781582533071002132619),(1564,103916332540050),(1565,869298093987979421),(1566,2312442302471184555697872650256401),(1567,1094477525197996179),(1568,1126033512672960563),(1569,34156139369260888915304480),(1570,1089990971155439762),(1571,8966086009753687195827),(1572,34155991763780352463994912),(1573,8966090515553747280019),(1574,619043469044415206315850285190),(1575,1562782060006162458),(1576,16309403867),(1577,8966104026902922125513),(1578,139102717935797),(1579,8412728726838752960706),(1580,127557845917865),(1581,76473782561672416254722225),(1582,35893516844445689950426590911112929303),(1583,118208171556999),(1584,6973711486325084610614),(1585,716158662817660982),(1586,702630265709109302),(1587,9224430485583491883162),(1588,95662813659153),(1589,309514329630138468605683433504),(1590,14020088505352482938909),(1591,8781677118012179792007),(1592,9224430485583491711115),(1593,309519165923712737481087778833),(1594,113253321924639),(1595,37781330205425513064038426),(1596,8412728729037172129949),(1597,68917073725758914401157277),(1598,11806208973589042167833),(1599,122105197422654854925770786),(1600,9224223320000834125978),(1601,1126002723327918234),(1602,98967590600758),(1603,9224358431288592777373),(1604,1126033512673779925),(1605,113259361779743),(1606,132502896590993),(1607,5111523776171343925250159546908719),(1608,981904030141407378),(1609,123707608785053),(1610,71939720325195463474405514),(1611,29319845736440270149992480),(1612,842260551895662646),(1613,1013430876330262673),(1614,869291496448450713),(1616,869298094323531929),(1617,106114214731921),(1618,106114483200145),(1619,1094478076094660755),(1621,869298643206905910),(1622,15637733510),(1623,133605830910133),(1624,869295894964723857),(1625,113253321924625),(1626,869298644482064438),(1627,1126003273486385299),(1628,94905289007702009469853725),(1629,71938761044935444219871286),(1630,869296444452053046),(1631,8265118744344961491001),(1632,968388282987135111),(1633,7969961822627082592394),(1634,8265082710607321956496),(1635,19647258443765338347929626),(1636,9298023808193931870364),(1637,9298023808193931911324),(1638,9261233907786281304210),(1639,67707778714526292569571424),(1640,873796744135131270),(1641,9224466535823135162514),(1642,8781704123664878059675),(1643,14020088509751536091181),(1644,968389382431228038),(1645,1094498968963571890),(1646,1094498968963571893),(1647,8966135553749580988562),(1648,132502963740842),(1649,37782879758955350617096239),(1650,13893132463),(1651,134156526223527),(1652,4543737650481146651058823999266847),(1653,8043748778028850823258),(1654,720663362091008139),(1656,118208238706835),(1657,11806208973588706598929),(1658,73148092629886893682802834),(1659,968376734960574611),(1660,968361341193633816),(1661,810742502202261534),(1662,69292378575947752997978706248991203359),(1663,626473226745148367570164220060),(1664,42041784876348427154792627861454028955),(1665,72846193360501099166449824),(1666,16980467919),(1667,96718234826095207838384153),(1668,1008919575893114927),(1669,67706967066798643294625839),(1670,1067464173972308107),(1671,214),(1672,986391685037899935),(1673,96718677547955175890878481),(1674,117657945956491),(1675,68917073748277462763585693),(1676,564568668145920500156685615261),(1677,76472970819352133918802080),(1678,119311374540934),(1679,87421443252359),(1680,113260302041135),(1681,927828394321231919),(1682,8634085138372831223839),(1683,1966192),(1684,1687630),(1685,1008893184392683567),(1686,129205167063215),(1687,58491143521554798647692929610321428559),(1688,101716571013289),(1689,995415378779332754),(1690,65289410570967669760229511),(1691,130854300278953),(1692,1080977169931051089),(1693,1134992874514653275),(1694,8264857502583775559738),(1695,123705729687702),(1696,9003105614084372316335),(1697,113811266068650),(1698,596759038582136557562832109744),(1699,702645114417979425),(1700,12322906976431257542726),(1701,968361891486474387),(1702,8301958174457740894356),(1703,8966086007002491936902),(1704,833262699832230022),(1705,1026926830329102471),(1706,79170139242543),(1707,9298172442926029996188),(1708,16175194339),(1709,76170628652458287555674268),(1710,124806650757288),(1711,139104530301116),(1712,8818385942080457679023),(1713,76473561182725831608721580),(1714,7195099482442733838508),(1715,75566645434563579969233071),(1716,1058448728514551943),(1717,1135028616763613340),(1718,106114684625056),(1719,76473782561672416254722220),(1720,7969961829221736317074),(1721,8412728724089973784721),(1722,1071953480082710663),(1723,619041959399958371103059591372),(1724,1067478468093370536),(1725,12987016787981905813536),(1726,65289410570967669760229521),(1727,10604142622),(1728,1085471425857708205),(1729,139104060137653),(1730,8892393620597372297385),(1731,1294366),(1732,72846193360509896266252482),(1733,12765628834750780792858),(1734,11585037196439035723823),(1735,990912328639144093),(1736,599228873441254880666002768072),(1737,8412697201641495560338),(1738,8412728728487013326993),(1739,13355929156955920621615),(1740,9298140884736309698590),(1741,1013423729169260689),(1742,1085495067505451184),(1743,1076488417939357864),(1745,34155991763780350383489041),(1746,15828256725347812728861),(1747,941344690761965702),(1748,7121294485151041167390),(1749,8966144560948835467414),(1750,8892199937224012447774),(1751,869296444452093982),(1752,589324445620770215125528428678),(1753,128657693171867),(1754,1053948428093325418),(1755,118211594494136),(1756,619028659481759488027248484486),(1757,106115422724249),(1758,896308694488260742),(1759,1085473625149415478),(1760,1080977166776803382),(1761,869293696008462390),(1762,95668115996726),(1763,564568668109031520007813087392),(1764,68917073721255315042222240),(1765,12987016787981637378080),(1766,716156463526002742),(1767,37783211921949165929889821),(1768,8043618173089700036743),(1769,15637995687),(1770,7121168379410651947062),(1771,8892258491165993844880),(1772,579418205149380839198089936943),(1773,589330187723269991831885381799),(1774,981899631557959818),(1775,132507124932784),(1776,309519165923789313519502458912),(1777,1126033512673460307),(1778,7084252339176946802713),(1779,8892267487368991449233),(1780,127556033904821),(1781,8265069165717538734161),(1782,936862533691826311),(1783,58337459954917691727519774),(1784,1071985918628978889),(1785,129206979256459),(1786,1099011914976608434),(1787,134156727763122),(1788,1562817797959680060),(1789,37783211917454912755327005),(1791,589328374592853540312551121064),(1792,1026919682631073959),(1793,106115489980585),(1794,619035913590084008211354206364),(1795,606664069463339735602240356498),(1796,1099011914909573335),(1797,1094495120471548039),(1798,1012654900665982928595003260938),(1799,1058466323049701515),(1800,139103590383803),(1801,8412710711340798935190),(1802,842269899086995622),(1803,14027399352),(1804,1013428676367556761),(1805,1013416031379914905),(1806,1013416030842986649),(1807,1094495120404078731),(1808,9002983991054970454168),(1809,54408008319310178454085665),(1810,1053941280395296874),(1811,1026919682631098536),(1812,927840490828922958),(1813,113254932537383),(1814,14630674522),(1815,711654509138894875),(1816,564562924235446136796620128303),(1817,68916372587334733495664687),(1818,6862891406993494630427),(1819,10603847727),(1820,106115020095645),(1821,125903745703983),(1822,98967590600806),(1823,1053929183887835183),(1824,76472970675220451356410024),(1825,1094502817254269082),(1826,1094495120404390089),(1827,869298093987979409),(1828,11806425149670160719904),(1829,11806208974138932191257),(1830,10588994098295986184221),(1832,1876184),(1833,1080969473349263407),(1834,594274090083935937877033230476),(1835,869298093920878737),(1836,972895731106341011),(1837,869298093786661009),(1838,1013424278857834649),(1839,27808651491857247890653210),(1840,123708011438234),(1841,15975317252734481530905),(1842,16779141295),(1843,9224457533571481575594),(1844,1013428677307007121),(1845,68917073725751215135105169),(1846,8412728714190879137937),(1847,8781704141259211661482),(1848,16779190447),(1849,133605159870645),(1850,106115020087453),(1851,123708011438107),(1852,68917073725761113021481105),(1854,68917073730263064254103705),(1856,8892357587952868016288),(1857,72846193360510444545245341),(1858,139104530170044),(1859,11584825526706659319834),(1860,86742825904327642453377050),(1861,8412728721890614984864),(1862,68917073748276362379264157),(1863,8412728721889943617693),(1864,14942159963120948469778),(1865,1085497268340654256),(1866,76472970819351583693226144),(1867,104576031414278396255363103),(1868,9224444022772263690413),(1869,66497856833787026402869393),(1870,5111763979158876888362070366871723),(1871,1134993977180651567),(1872,11677196305),(1873,623997344747949569275357003930),(1874,927827288299659292),(1875,87),(1877,11677589535),(1878,11806749441829015650333),(1879,1134986279256449055),(1880,1049431081818857606),(1881,122407096840666035289055259),(1882,132505044066449),(1883,113260301303855),(1884,564566551012904980684949651611),(1885,137454323122290),(1886,981863889644412975),(1887,279807093454708262015361998880),(1888,34156139369260889183739936),(1889,747778050492341194612722188326),(1890,9298140877039728304144),(1892,792357796324418850233786949664),(1893,279803768724178326555694850080),(1894,75566276283484032883556506),(1895,981863889644150815),(1896,927827294809350172),(1898,927843788423381039),(1899,13825138766),(1900,8043708243427744768027),(1901,7674768860558251925640),(1902,981871590655615111),(1903,1103507265045233832),(1904,981886983952621703),(1905,837719562094108699),(1906,7674750846159474008204),(1908,7674566196924947456136),(1909,8634085152673193787467),(1910,106394327000142494650777632),(1911,864776900026572833),(1912,133605159796917),(1913,133605159772313),(1914,1753143),(1915,8154420235271450837128),(1916,9224466514930870689946),(1917,8855491110951476633678),(1918,1135020365459718191),(1919,65289853400915678606860424),(1920,702640712008982556),(1921,810742502202245148),(1922,1080962878159519856),(1923,7600761173241754034209),(1924,9224471048769685110969),(1925,1139544312495145127),(1926,76472970657206052846985384),(1927,1572928),(1928,133606233538741),(1929,864778000343506977),(1930,8043645193034236928064),(1931,1562817797959811164),(1932,6899798441129537486876),(1933,1026919682966642856),(1934,1053929181337477167),(1935,981871586225807407),(1936,1139535513248047272),(1937,86446239585456102966550550),(1938,76473782561672416254763189),(1939,619043470298928926162072993960),(1940,9224466535821725835442),(1942,8855364976073895190575),(1943,1134993977180651599),(1944,1135020366399406204),(1945,16309379247),(1947,869297544030847121),(1948,8855301930079440609313),(1949,864774697848676383),(1950,711652310518341665),(1951,981883686357368922),(1952,711654513232846881),(1953,7600927841617708294191),(1954,869298093786652817),(1955,16040960227),(1956,810742502202146832),(1957,940910601039015841510602686524),(1958,1139516820207952017),(1959,869293696008462448),(1960,106114214764689),(1962,465519862336850895076083253388),(1963,7600927850414807457873),(1964,869295894763380881),(1965,1085473625686122641),(1966,76473524235190090077667496),(1967,8154384211972057038987),(1968,7674714826158816501900),(1970,708167595791243854139286085654),(1971,9298212957725321977899),(1972,16912449651),(1973,9335147000265929326743),(1974,940906974040123966614305194044),(1975,8781614063215860342918),(1976,87421711687819),(1977,1053939631262097546),(1978,1126034063570518211),(1979,67705712670180088998838368),(1981,68917073689727917956006041),(1982,981870487519322139),(1984,8301962680806214451247),(1985,8264843959342521901081),(1986,7121168378310402105375),(1987,1058460275534545071),(1988,1094495670428688586),(1989,7969961827025531977811),(1990,869295894897696928),(1991,86444025976190899132301334),(1992,5111786262684194522481567974113414),(1993,864778000075071521),(1994,7084234350619175419937),(1995,1071971074416402571),(1996,37783211944481459865616416),(1998,932341339932147846),(1999,55616380669045303061651592),(2000,619028659444825455937773977734),(2002,864777996719628321),(2003,58035339135439730027274273),(2004,264946674495093971136369180698),(2005,7674638254519522304140),(2006,132505044336838),(2007,113263053447302),(2008,72846562308897770688790722),(2009,1126033512673271955),(2010,684626314707607585),(2011,856725236946700783730016108570),(2012,8458383848189244921429799096246303),(2013,1053963823470985419),(2014,7121285486749288890523),(2015,11585361481450796834863),(2016,564568667813847581082766262319),(2017,8301962663213827072047),(2018,73451099005688527476924616),(2019,71939498977779577536504008),(2020,76171255940832136789590160),(2022,1950091627960025114),(2023,13577312604388730609711),(2025,15101255875),(2026,4929182673506229621155317171822743),(2027,113261375782966),(2029,5111761502068839273129533849911328),(2030,619036216264256261090582978714),(2031,71938761044956886307324038),(2033,7969961829224621981831),(2034,68010158000120707809927366),(2035,114852565058373786924490781),(2037,75566866831521262442381464),(2038,15369502872),(2039,7707939643711617683618049972248634),(2040,1013430876934234265),(2041,73450545544812923360706754),(2042,1094498969097773234),(2043,1013430876934512799),(2044,8855279415932480438384),(2045,68917073725754515951714461),(2046,8855450586807208157384),(2047,932347938948079750),(2048,972895731106586825),(2049,911182205488357403853501104189),(2050,309519165923766788923356061713),(2051,137455262523578),(2052,66801121495539136127893698),(2053,8412584595705275089031),(2054,534854175943384603354314457224),(2055,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c43f82b31675 0x65c0e081c30fce 0x1da43af8733045a 0x245445584710b0e) (w 0x4cc3e8891311da 0x1a9c32a854906ae 0x1144224857d09fa 0x16c26c85850af2)) (q (w 0x2f92099c69f05aa 0x2364465889916da 0x3a5c40643578b0a 0x25fc5f0889d114e) (w 0x162c3b4875f0e66 0x1f4428b8f928fa3 0x13f414f83570d4e 0x6ac19b47e78d3e))) (q (q (w 0x23b445588250826 0xa7c1ab87e71226 0x1b442a486390e46 0x112421b84fd0d4e) (w 0x16c26c85850af2 0xcde099869f05aa 0x7d646c8b6d03e9 0xd7419e80a70739)) (q (w 0x229c09889230de2 0x1e6424d8821108a 0x1ccc37f86e712fe 0x162c3b4875f0ec2) (w 0x11c451a8a3e86af 0xe761ae81ab1046 0x20343f3c47117d5 0x1d1c209839d1152)))) (q (q (q (w 0xd5e2c285b306ae 0x245441284130fcd 0xd5c1cec91311da 0x138c099833703ea) (w 0x1a9c34f86550a92 0xb542c2805b09fa 0x2b8c3498e328267 0x1c8c4ea823d0586)) (q (w 0x1a9c368844b159a 0x13642bc844907a2 0x1a7c2c2857d038a 0x3d5c1938e2883eb) (w 0xeac11c829f0b22 0x1e647a583550752 0x235c46c858b0ec2 0x3d44714433791aa))) (q (q (w 0x6ec3db8ca51cea 0x152419b85170fae 0x1642349c1c509fa 0x11c42c8c35516fa) (w 0x71411688e91eda 0x1f9e03f8ae28e8f 0x19ac7cc484f9346 0x24561d4869706aa)) (q (w 0x213c3e0837f1e89 0x31242e489151b6a 0x36d2427c911038a 0xa7c1d683ab06fe) (w 0x1e643a388e7109e 0x13f42c5875f0ec2 0x3d447824747838a 0x11c469c8ca51cea))))) (q (q (q (q (w 0x24568018f6c909f 0x27de0e2822d11d2 0x1f046528f511c49 0x145c73a87e30376) (w 0x27843af874713ee 0x161c3b087990ec6 0x23b23a3c4fd109e 0x1d7c3a38913045a)) (q (w 0x7d4349884f0b0e 0x13f43538549038a 0x1a7c16a85850afa 0x1c8a0fac13300b6) (w 0x15f4368844b1bae 0xb542c285790892 0x4cc02d84d90d3e 0x364435422d83ea))) (q (q (w 0x34e43eb8a7b0897 0x152419b81db03ae 0x23642c2857d09fa 0xd4166809e8d27) (w 0x1f5c6528baf1c52 0x65c0d481a50f6e 0x11242be88130d26 0x13642c2857908a2)) (q (w 0x23a474b88228d27 0x104c45d8d8a8e8f 0x283a427c7a312fe 0x11c480148bb83b6) (w 0x28fc42788171176 0x1d7c4bf87470c06 0x1d843cc876313c2 0x27de2a484fd0b16)))) (q (q (q (w 0x2b8c3e082c11ec1 0x27dc410808900fa 0x283e5a78a4c93ef 0x1d8c3b089e10f32) (w 0x1f942388587146b 0x145c3f147e5832e 0x27dc3f28821034a 0x1a4c1ce84fd0a92)) (q (w 0x114409981f5045a 0x16142be85790892 0x1a9c34f854905aa 0x403c02d84d909fa) (w 0x25f4579405b8d56 0x224c44787ef1fde 0x7d60d188968267 0xf141db850f0af1))) (q (q (w 0x1a7c02d822d878e 0x1e4c3448c3c80b7 0x1b9c6798c7d0182 0x30643ad87330dea) (w 0x234c3eb87b70956 0x65c0e681d1161a 0x35ac3fa8ff31ab6 0x232c46786550a92)) (q (w 0x25e216ac8d906ba 0x16021cecc79038e 0xf166b58b272012 0xe741e282d51131) (w 0x20bc78042d591a2 0x1b4a1e3c413049a 0x1d4c68946938846 0xf1c40087c11832)))))) (q (q (q (q (q (w 0x1fc41268860878f 0x12ac75e83c7114e 0x356c0cb81d1161a 0x2b8c16a85491fe6) (w 0xf1e6b5805b1ce2 0x3d9c20989db1cbd 0x244c47688ab100a 0x2b8c16a8549078e)) (q (w 0xf1e19a805b1ce2 0xe742d0849d1c75 0x2b8c16a83c7038e 0xe7216ac05b1ce2) (w 0x2c5416a83c51ca2 0x3e2c60c42d580b6 0x2b8c4f487250e9a 0x1fd476c88d51ce2))) (q (q (w 0xe421e3c8d91196 0xd7478e8391849a 0x16c6b583c70d26 0x1a4a3a9c2d50a92) (w 0x229c3f883630722 0xb546b583c70ea6 0x1a4a1c8c54900b6 0xe4440b87538112)) (q (w 0x16c16a8d6b078e 0x27a43f443918a92 0x1d6c3738e3f0112 0x79c58684ab0a62) (w 0xf1c7178ff31ab6 0x39c457185491ad6 0x3c7c16a805b0722 0x35ac1e38e7115c6)))) (q (q (q (w 0xe462a4805b05aa 0xf1c1c887531049 0x35ac16a805b0a92 0x2b8a1c8c05b162a) (w 0x165c31785a11f86 0x247a1d1c56d0746 0x2b8a1e3ce4b01b2 0x25e40ee8e711a46)) (q (w 0x35da2cbc8d118f2 0x1f43d947c18b6e 0x201602d8e708fcb 0x1cb43cc8727024d) (w 0x1c9e1ae87a91a26 0x1c9a489c99d1689 0x2b8c31582210112 0x15b42488549100a))) (q (q (w 0x31e44bc81dd032e 0x16c2b8862b0f82 0x25e40ee85971e5e 0xe8c31587c118f2) (w 0xe4402d857105aa 0x1f0463c897903be 0xe442b883a30c56 0x80a110c05b05aa)) (q (w 0x233c0e187b7054a 0x16c36942d5915a 0x114404d860e8723 0x35644b185790892) (w 0x15e21d1c29f00b6 0xe422cbc3c90796 0x195416a82030746 0x884466857d0c72))))) (q (q (q (q (w 0x2b8c46588ad119e 0x376216ac05b1ce2 0xb540cb86d30746 0x88402d8e7115c6) (w 0x7044b542d59132 0x1ebc34487be8747 0x1c9e54682a50c1f 0x70c58684ab1d7a)) (q (w 0x8842cb857d0a92 0x16c7388ae305aa 0x178c2d2852c915b 0x1c84209824d1b1a) (w 0x80a2d2c7a312fe 0x16d42d288f51182 0x1cac39687990d72 0x178e1ae865517c2))) (q (q (w 0xa7c04d872715c5 0x39c457186390bc6 0x1ee47b88cea8e4f 0x1124228872700fe) (w 0x258c58685790956 0x152445683911ab2 0xb5411085970afa 0x1c9e02d8e7115c6)) (q (w 0x3faa456cb9b11e9 0x1ae40c7866b01ca 0x169472f8797023e 0x1d9a460c413049a) (w 0x6f47b887e31a3e 0x356446088f5115a 0x30c42be85490722 0x39c457182d50442)))) (q (q (q (w 0x1c9c0cb835d00b6 0x26c14f831485ab 0x21bc2bc844908a2 0x2c7c1268b8509a6) (w 0xb5446f88e716ea 0x2b8c1108727032e 0xb56787805b1ce2 0x3ed43ee81b90f75)) (q (w 0x1c9e3158390862b 0xb3c6b642d585aa 0x30c473a8e31115b 0x39c457181c513aa) (w 0x2304169809a9183 0x15e41e8844908a2 0x71459783b512c6 0x8842be805b05aa))) (q (q (w 0x21fc344890e85ab 0x2b8a16ac2d51183 0x233e16a8d21100a 0x25fc7dc8eeb1649) (w 0x2f84395872d1b0e 0x1124227864f053e 0x15241da89630af2 0x247e11082d500b6)) (q (w 0xa2e098828b0de1 0x1d6c5ef86e70151 0xa8c150852d0e56 0x104c12685a50d12) (w 0x204c410881f0406 0xa2c40c881b101e 0x18bc5868ae30956 0x16c32a8549123e))))))) (q (q (q (q (q (q (w 0x88416a85970c72 0x18bc755420386ba 0x113c47c864f0517 0xed44b185790892) (w 0x16c10188171196 0x80e467822105aa 0xb14327860105f9 0x11a4235846d0c5e)) (q (w 0x2242c6858b15c6 0x362c4bf875f0f2e 0x227c40688a70262 0x228444e8899112a) (w 0xb5432a85490406 0x397a101c8cf0442 0x34940988413049a 0xe443178ae31b0e))) (q (q (w 0x80c5b6854906ba 0xe46787822105aa 0x80c1c8835f11bd 0x244a101c2d50442) (w 0xe46395872d0e42 0x193c2e9861519f5 0x80a407c62b0ca2 0x201a101c05b162a)) (q (w 0x313c37848078892 0x36bc778481b8262 0x361a44ac2c91b5a 0x3d6c3d748a185aa) (w 0xb0c75548cf9956 0x23e4145880691f3 0xed44b185791a52 0x80c110805b1142)))) (q (q (q (w 0x22865408bc68517 0x36bc4078ca515f5 0x15e426f8699064e 0xb542be8895100e) (w 0x884145862b0406 0x203e34487ae8517 0x2a0244ac1db0c1d 0x1a243df8e3d05a6)) (q (w 0x233e45689d5119e 0xa2c694807d112a 0x80e11082030afa 0x13da110ce39178d) (w 0x3d82145c005016a 0x13de228844905a6 0x209446c805b0ea5 0x2552101c20305aa))) (q (q (w 0x137c33286990516 0xd747a5428b89a6 0x310435c42d59132 0x12642d047538676) (w 0x22563b08d7a904b 0x2c440e38c131d1d 0x244e0cb8e8e91f3 0x247e18d840317be)) (q (w 0x22a444f85550f65 0x19cc4b68f54933b 0xcf4056833a92db 0x1da43b086e70466) (w 0x2b66bd89671af6 0x1634119c46d0781 0x1cc44bf89730a5a 0x8ac20b446d8e56))))) (q (q (q (q (w 0x11b45ef8be105f6 0x181c209849b099a 0x105e35d86b90c0a 0x1634264846b0465) (w 0x1e7c4bf89730a5a 0x104c24d84170f2e 0x1b9c052833a8467 0x1d6c37c89230466)) (q (w 0x1d1c0988fb90356 0x195442489011046 0x6ac1c880ac8467 0x244445388210262) (w 0x27d2056c655108a 0x19ac4618fdb063a 0x29d40cb81cd03a2 0x15246b5874f1ab6))) (q (q (w 0x21e220bce51066a 0x104c236c9090d12 0x1ae43cb897f0a5a 0x105c47c866b099b) (w 0xed44b18cd30956 0x34a4101805b0a92 0x105e19a8e511862 0x394c60c8be10fe1)) (q (w 0x1e5c571873312fe 0x65c0e886330f42 0x19ac6ad8b650d72 0x3f142558a690cb6) (w 0x15246b58b2d14ea 0x105c728820300b6 0x25b402785fc8c0b 0xe243148135081e)))) (q (q (q (w 0x25fc10682070a5a 0x1e5c255865b0666 0x1ae42788b9d01d6 0x19cc70b83f912a6) (w 0x71c47c85a10cd6 0x105c302857118f2 0x30c4101805b0a92 0x3c3a1c4c3351ca2)) (q (w 0xe261c4841786ba 0x12ac3358df90de1 0x35ac3828b2d14ea 0x378a302ce510a92) (w 0x25fc19d86f105c2 0x1e843cb81310dce 0x1d4a303c2d51026 0x1d6c4bf86e70f2e))) (q (q (w 0x208c3a381310c53 0x36dc61986688e0b 0x2d64382474789ea 0x4c431486f08e0b) (w 0x1d1c25587051042 0xed43028c790c0e 0x80c19a805b0a92 0x37ea302c3891ca2)) (q (w 0x2cb453a84ab0cd6 0x181e7288d6b0fea 0x394434c891f0d29 0xfe448989228c53) (w 0x12ac27a84f101a6 0x1e5c37f897f0de2 0x1c1633586b90f42 0xe443038c790c52)))))) (q (q (q (q (q (w 0x152444c88130262 0xe24728820300b6 0x2cb45a98a748c0f 0x39442a48d6b1c5e) (w 0x208c1f387a88e9f 0x3a3c4f0813103ba 0x1724201872f0722 0xf9e72886950c52)) (q (w 0xfe418d8c071d1d 0x18a672884f11b6e 0x65c18d8e170b41 0x2b8c1538be1072a) (w 0x208c2078b650c66 0x12ac32d86f10a5a 0x1e5c399897f0c52 0xf9c33586b90f42))) (q (q (w 0xe567288c790a92 0x12ac747819703f1 0x24e45fd840301a6 0x1c1434a43e79ca2) (w 0x31e41ca880d07ce 0x152430286070e9e 0xe24728820300b6 0x180c78b8d8a8713)) (q (w 0xe2620b8388872b 0x65c0e1885f17c1 0x25b413a8a2087cf 0x181632d8b650c66) (w 0x65c0e183e71339 0x2d942fe86330c0a 0x14b408f841308da 0x1ccc4bf89730a62)))) (q (q (q (w 0x1ae43d087970f3e 0xcd42a4866b0cb6 0x80c02d8a750956 0x114422783d11862) (w 0x2c3426985790886 0xe242be85971a52 0x5d404d43e7882e 0x11a43eb81d50232)) (q (w 0xa7c06980f90f6e 0x162c2aa858d0636 0x1d845ef8be11246 0x4c47dc83910df2) (w 0x22644098b6d06ba 0x3e62a488cd11ae 0x35242ee85c51f49 0x29c43a287a31af6))) (q (q (w 0x28fc30184710f2e 0x28f405684130466 0x170c32040ad89c6 0x11c45718ec3054e) (w 0x208c40c8633048e 0x1bc45b285fd103e 0x2c342a484ab0cb6 0x110c38b897f13c2)) (q (w 0x1e843cb879d089e 0x19ac26f86b90af2 0x15f407c80ad0b2e 0x16c101838907ce) (w 0x394453a40ad8a92 0xe242cb80ad01f3 0x25f46c540ad8406 0x2b47874233947e))))) (q (q (q (q (w 0xa2c6ad40ad882e 0x14c21c4c05b1ad6 0x12ac2a4897f1cee 0x36d43018f048723) (w 0xf9e19686371346 0xb641048135099d 0xd541d583e70c66 0xe443cb86b90d6a)) (q (w 0xcbc27880eb019a 0xfe44a9866b065a 0x39d463c88f91c2e 0x74c2d083890ada) (w 0x394410183350a92 0x16c05686d31862 0x11b430285fc85b3 0x14b4694811f0826))) (q (q (w 0xcd42a4897f0a62 0x17f21c8c65b0956 0xeac19683e71e36 0x1ae435a83550752) (w 0x113c22883910f2e 0x19ac2bc865b14d2 0x39d407c828b161a 0xb642be8597038a)) (q (w 0x16c2a48c310da6 0x2b47288203066a 0xe467e687a085b3 0x311a1f3c98519f9) (w 0x1a643308663064e 0x200c1ca8800882f 0x38bc3a783630fea 0x133c56045c58a92)))) (q (q (q (w 0x3b40668ee11aa6 0x1d1c4a9832f097e 0x77c63c85a11c2e 0x105c33586730b8a) (w 0xcd402d83b512c6 0x80c16c80ad1ca2 0x18160ef8e8e8b8b 0x2c4434a8d6b0806)) (q (w 0x3643f646079ca2 0x12ac3f481f90f92 0x2c341b1819703ca 0x15246b5874f0712) (w 0x80c05682d9066a 0x10bc1bf8f548713 0x3b40018ee11aa6 0xcbc27884bf0cb6))) (q (q (w 0x168470b83f912a6 0x19cc1c481df18f2 0xcd402d85c50c0e 0xb640568e510406) (w 0x34e45388554815b 0x233446b8efb0f6e 0x3bec78b86f08713 0xe54693442f9026)) (q (w 0x10bc6c3813108da 0x171671b8d28885f 0x17dc319860795c6 0x2c34255865b085e) (w 0x35b2217c0f90cd6 0x203a314c32d14ee 0x1c160ed8f8500fa 0xf542278443085d)))))))) (q (q (q (q (q (q (q (w 0xb6405685970516 0x80c19a805b0a92 0x2b8a056c8db1ca2 0x2b446042038c66) (w 0xa2e5818192815b 0x2b216cc19d0f79 0x1e5c4ef442f8a1e 0xd5e1ab8a3c8e2f)) (q (w 0x1f5c16a81bd174d 0x237a16ac8cd1132 0x70c49945b38b66 0x23dc48388f50466) (w 0x2db47dc8ae88e8f 0x9942fd474f9026 0x198c3738fbe8ea7 0x39c4335876915c6))) (q (q (w 0x6f43decba90b16 0x235416a880f86ba 0xb5646688990fae 0xb8429689831b19) (w 0x19ac33086630956 0x104c2d287970d72 0x211644f88f506ba 0x16943af8b4d0b15)) (q (w 0xa7c152883e8b4b 0x16943f181bd0bc6 0xed4422863906ba 0xb547388ae31e1e) (w 0xd743a342a5876a 0x126c23645a5913e 0x13f432a8549169a 0x15f415285a50a2e)))) (q (q (q (w 0x13642bc84510892 0x10bc28b83b505aa 0x152402d80ad09fa 0x239c40785b2854b) (w 0xa943ed889d11be 0x13f402d854905aa 0xed40568517085e 0x232c3a78898854b)) (q (w 0x211434942d5919a 0x12ac42d88208937 0x1a3457186610112 0x25fc39186530c5e) (w 0x162c3e8875f053e 0x13f416a849b1f26 0xd743de449b8a92 0x227446f88e706be))) (q (q (w 0xa9416a83570936 0x19542a484e3076a 0x113c22484fd00b6 0x145c21784d90af2) (w 0xc3c05442a5815a 0xa9c10142d58672 0x7cc123860b0bf6 0x1aec115826f05aa)) (q (w 0x1b9c3cc8bdf05f6 0x1da43b085b50e66 0x17642c589971752 0x13f42a48b4d06ba) (w 0x195416f8f0f0a2e 0x113c22182a5086e 0x2b426c842f0af2 0xaec6b642a580b6))))) (q (q (q (q (w 0x22b44ea8e2885ab 0x38a21abce75038a 0x6ec3db8f51194a 0x7143eb8357066e) (w 0x1c42b43379cea 0x2754008800d15c6 0xf4427b88ad1ce2 0x180c4278a3e86af)) (q (w 0x1d7c3b0879908da 0xd7e69384710b0e 0x71473a833706ae 0x112c0c443378a92) (w 0x4c42c587690dfe 0x15243eb8813034a 0x39c45fe444b89fa 0x112c1af849b89ee))) (q (q (w 0x15f427e8549066e 0x16c16f84d90af2 0x1e6448a43378a2e 0x161c3b1876113c2) (w 0x39d41ab88e908e2 0xd5e4738549038a 0x2394571868918e9 0x22ec2c8435f9ce2)) (q (w 0xd7c4748f6d08e2 0x6942c587610f32 0x1f6c4738357102e 0xb7c28b83371196) (w 0x15f427e805b0a92 0x2b426c842f0af2 0x10bc16f4337854a 0x3d446528e3c86af)))) (q (q (q (w 0x26a1afc7bf1cea 0xd7c34487af1b86 0x39d40e28d2900fe 0x1eba225ce6515c6) (w 0x34c06c84fb158e 0x1f456d843d0956 0x4c43828471034a 0x126c6c38d271186)) (q (w 0x145c69484510892 0x112c46d854909fa 0x15e4224835708a2 0x2b426c842f0afa) (w 0x2b6152833700b6 0x2c92152c32b1f19 0x230219bc1ab15b2 0x7e440940ad815a))) (q (q (w 0x126457c43579196 0x204c0d387b6885f 0xf8c4a4444b9132 0x4ac1ad8e5e8937) (w 0x1fec0ce88188b23 0x19a22d2cf13113e 0x16ce27a8cd3016a 0x16d606380e1022d)) (q (w 0x3faa2f1c3c91835 0x24e41da8b5b1faa 0x1a54728898f0806 0x12fc4aa460b8cde) (w 0xed45fd86630e0b 0x1a544db833500b6 0xbda391c0ad0cde 0x14dc19987950bca)))))) (q (q (q (q (q (w 0x24e45ad8fd505ef 0x39444c785e58806 0x26dc3378aa90d2a 0x18ac4f283868e8f) (w 0x33fc07c8a69060a 0x19bc19a87470bc6 0xe1e26989b71ca2 0x227c47b8deb16f1)) (q (w 0xc547ca889e8e8f 0xbde5ce82f68e9f 0x1ef646f81f91031 0x3b2c3e8cbe715c5) (w 0xd5c40688230fc7 0xd5e069831b03f2 0x232c44e87e311d1 0x34c18d87bd06ae))) (q (q (w 0x14dc1c28d5c86af 0xd5c16f8f930652 0x17441fe893905ee 0xe1c2b98577170e) (w 0x15243918bfb0956 0x2aa472889b700b6 0xbde056866f0d2a 0x20921abc19b0029)) (q (w 0x30441da438783ce 0x105c1938d5d07fb 0xbdc33789b71552 0xbde056833500b6) (w 0x226220bc50d131d 0x1f0454d450d9e0e 0xc0462347238c56 0xed43dec9c90cc2)))) (q (q (q (w 0x2b43378cff066a 0xbdc28784d900b6 0x14342388f388fc7 0x1982286c58b0b0e) (w 0xed42368d2916fe 0x20960958b46901f 0x1ccc5c6831d10dd 0x1fe40d8858b0ed2)) (q (w 0xd5446f854909fa 0x2b433784d919fe 0x145c3ed805b0a1e 0x1d6a41fc89d05ee) (w 0xe0c29688a31cc6 0x12ac18d841306aa 0x277447f87df136a 0x23c447188d1115e))) (q (q (w 0x16c2a487e3170e 0x144c28b850f015a 0x369439247e385ee 0x91c180833d0cca) (w 0x174c2fd89e5178e 0xd54337895b0c56 0x172c1fb48458256 0x3ec39d846f07b2)) (q (w 0x23dc1cc83970dc2 0x57406180c5108a 0x6bc5a3872b0dde 0x1fec479889f0256) (w 0x22dc41d88cd0fba 0x19bc28784fd11de 0x265a07dc3550a2e 0x200c1ecc2a7037a))))) (q (q (q (q (w 0x2b8c41287c90fe2 0x2c54286875f1cca 0x145c33784fd01f6 0x342c1d640fb86aa) (w 0x23345718d2b119a 0xfdc319823687ef 0x2f1c19682250efa 0xfde3378c110076)) (q (w 0x11be3ff86890fd9 0xb346b6450d904a 0x65c6a38e230dc3 0xfdc286875f0b16) (w 0x13f407d8c1106fa 0xd5428b866f0a1e 0x113c221883f01f7 0x33fc2bd84370892))) (q (q (w 0x2b43f1866f09b2 0xbdc287854900b6 0xf6c092815c87ef 0x1d0c38180490186) (w 0x9bc30687790ef6 0x27842e48ae51892 0x1d8c11286f50e8a 0x89c19687690ebe)) (q (w 0x23a479f84711af6 0xfdc01d8c1106fa 0x1f6c3fc88e50362 0x238441b88cb11be) (w 0x110c1aa80fb1166 0x33fc21b8449089e 0x1acc02d85490af6 0x2b4337850f09b2)))) (q (q (q (w 0x1f8c2ec82f70a2e 0x2b8c1ec88a28093 0x231431983550706 0x23c43e087df136a) (w 0x1242bb8b870e46 0x143c28b85130fc6 0x2b417b84fd09b2 0x8b2024c05b0a92)) (q (w 0xef41dd86610cde 0x12602d8049015b 0x1fa2061cb450e59 0x169c16c87cb035e) (w 0x496269892081f7 0x1a62116c12317e9 0x1e5c35c866b1d5a 0x14b43ad897f0e66))) (q (q (w 0x1fbc440841306d2 0x221c442888f1126 0x1e9c5ab87ae84df 0x230c03f87b30f8e) (w 0x14c43ad87331a52 0x3fac32e8ea3023e 0x39c40e681d115c6 0x32bc25581970a1e)) (q (w 0x22469442d9876a 0x356c16c85c485ef 0x2b8c596850f1fe6 0x12ac13788db1ce2) (w 0x3fcc6ad8197165a 0x16c2a480490a1e 0x204a137cd6b0afa 0x208216cc7f516f6))))))) (q (q (q (q (q (q (w 0xb64209880116f6 0x79c5fe42d98a5a 0x356c1378e71078a 0x143c6b5805b1fe6) (w 0x4cc405426f8afa 0x4012099c8851102 0x22443d883c588ea 0x223c44987ef1102)) (q (w 0x25ec72443d9910a 0x349c301846c87b7 0x1e5c46083f78d6a 0x3a8c08f853112fe) (w 0x23721ecc1d107b2 0xe3413d8475841a 0x3b740a98053069a 0x19ac1ec81331d46))) (q (q (w 0x2cb4255850f01f2 0x3e432e867317e2 0x4ce59684bf0a1e 0x205c0c480f71b9d) (w 0x1ee40f181d10fb6 0x3a8c08f815d078a 0xda43d086ff0dea 0x227447388e91fce)) (q (w 0x232c47688870ff2 0x19ac339865d0266 0x15240cb80f9165a 0x143c6b5804900b6) (w 0x3f1207bc26f0afa 0xfda099c50f1ca2 0xb641e2c97f0f2e 0x19ac25588db1e62)))) (q (q (q (w 0x2c9c0f380f9165a 0x4cc2c08d5b01ee 0x143c6b5854904de 0x16c58a80f78afa) (w 0x1efc10d87ae8267 0xda403f87130437 0x394c6948a491e02 0x2b8c0cb81d11dfa)) (q (w 0x2d54724426f8afa 0xb666fd83691046 0x54e13181531d45 0x1fbc44082d91125) (w 0x15241378153110e 0x91c0cb804900b6 0x2c9c7c0415395c6 0x17f43198ae302a6))) (q (q (w 0x19cc32e865b0bee 0x113c09980f90cd6 0x12fc53485811ab6 0x3dc59681250956) (w 0x35ac2be850f1ca2 0x95c3cd40f780b6 0x39646b8412585d2 0x54e5dd8c4c8267)) (q (w 0x4961a88125069d 0x403a137c94d108d 0x381c1a742d98092 0x1a540b881d9194e) (w 0xe742e88979134e 0x143c7288c790922 0xd544ef439d8ae2 0x3fac32e866b069e))))) (q (q (q (q (w 0x13f43cb88c1161a 0x104c2968c9712fe 0xf661da82df08da 0xe6c03f831d0f5d) (w 0x162c3b488c30e66 0x194c14f82d105be 0x19a433084fd0d1a 0x32bc1ec84ab161a)) (q (w 0x26c452e43d9876a 0x15245718d2907b2 0x11241e88597100a 0x258c1ce8579089e) (w 0x3dc09b89f1076a 0x4dc57e805b05b2 0x201430380f705b2 0xfde09b89f087b3))) (q (q (w 0x2ff21ecc3d911b5 0x12442d0450d8e7e 0x209a2d3c50f03be 0x2b8c2d3857909ee) (w 0x13dc28645a79116 0x258c2d3839d0af2 0x16c0248805076a 0x1621cec3d901ee)) (q (w 0x32fc3a343d9826e 0x7ec1a644f7913e 0x54c286c94d0276 0x2eac68341539776) (w 0x235c43587d7037a 0x3eda2d3c8cd1132 0xf6c51f45f78112 0x143609f850c87b7)))) (q (q (q (w 0xc4400d460d84de 0x39242d882f904e2 0xa9c6248ecb1d7e 0x25cc6bd401b83e2) (w 0x3cb427e857e83e3 0x3bec46b87b70712 0x3d52138c8cd11b2 0xd3c02782e91e86)) (q (w 0x14343068351194e 0xc465718dbb06de 0x9c40ed8f372015 0x234440987d7034a) (w 0x9c66dd836f119a 0x11c46da8a4d10a1 0x27846908f4f1e6e 0x8e414f85f70eae))) (q (q (w 0x3dcc1a84389864e 0xeac1d48389023e 0xc1388d2b1e86 0x2b8c1b785490622) (w 0x4dc62f42718e7e 0x47c1e285308623 0x3fac335865d069e 0xf8c57f89490956)) (q (w 0xe2672883b502a6 0x13c433584ab0999 0x3a3c20183f90d2a 0x15241c4835502e2) (w 0x143c7288c790ae2 0x403c6948bf11182 0x16c07b839d0092 0xf1612f81fa8713)))))) (q (q (q (q (q (w 0xeac31b853d02a5 0xe241b781df0da6 0x403c657850f1ca2 0x16c02480f7073a) (w 0x197407c4389876a 0x97c1ec43f9961a 0x253467b8fa087b3 0xc440a983d902e2)) (q (w 0x1dc41a843d9826e 0xe5435a811f0f2e 0x34ba266c6030826 0x2c0c4bf82df0ebe) (w 0x13f41da8661101e 0x16c60768cd88a1b 0x9ac6bd8399113d 0x5c15e82531296))) (q (q (w 0x19a461f879b0b62 0xecc05582470096 0x25cc5ac85e10956 0xd541ba87330f46) (w 0x47c3d087970f3e 0x19ac1ca86b5099a 0x104c69386030a1a 0x11b44608289076a)) (q (w 0x5e1da8caf0a2e 0x18ec2c685c11f49 0x27843a4875f1a92 0x1d5c4bf860308e2) (w 0x11b4209852d1a4e 0x2c3446084ab05be 0x165c7dd83d9002e 0x15e4694845107a2)))) (q (q (q (w 0x403c1c483b512c6 0x3dc1ce805b0092 0xe7402d8bf10a92 0x2ae0b183aa802f) (w 0x54c701853d024a 0xf4400b827106de 0x403c65783890af2 0x258c1ce80f70092)) (q (w 0x5e46d805b076a 0x110c4e141259e66 0x6ac6bd4153889e 0x134c26c8b0c84e3) (w 0x21c413888088713 0x15e2138c86b10f6 0x3a3a1cec3d107a6 0x1fc0e387b10932))) (q (q (w 0x39447328ae31daa 0x5c02488850a1e 0x143c7288c7900b6 0x3bc6b8404981ee) (w 0xd44653834f0be2 0x143c0b8816303b2 0x3f0474740ef8da6 0x143c728856d01de)) (q (w 0x1240928c9315c6 0x12602d80f7002e 0x3be4e787991099 0x3b0c4798fa50035) (w 0x1d841388d270d12 0x2304077872d0e2a 0x89c18882811a52 0x98c12e8e2703f6))))) (q (q (q (q (w 0x19cc32d85fd048e 0xfe425584bf0cd6 0xd2a00dcb0d01f2 0x6440ca81fb02e2) (w 0x98c12e81370622 0x4960b8819081df 0x38dc077813706a2 0x6c27e85170b4e)) (q (w 0x3b2a00dcae30a92 0x6a077c1bd063a 0x113c1ce80f70e4e 0x15e416c81530886) (w 0x1242cb805b0712 0x1cfc303401b802e 0x3dc00d8e6505b2 0x388200bc05b002e))) (q (q (w 0x134c26f8bff1552 0x5e00b88da8037 0x12624c81d10b41 0x3de3f481b30f51) (w 0x54e43881ab1011 0x1df212ec50f0c15 0x3c2c14942718472 0xf443cd82711a62)) (q (w 0x33fc2bd83770682 0xed46a083bf195e 0x19bc16c8e710f2a 0xa0602d801704ba) (w 0x89200dc4d90035 0x27243cd85d31b0a 0x18dc3ca434b876a 0xdcc1bb84490696)))) (q (q (q (w 0x6c67f857b0d8a 0x97433782d91fda 0x6e140805b002e 0xe244e48f0d19fd) (w 0x19bc16c805b076a 0x3d72140c5e3002e 0xca4140434b9aba 0x145c72889b71552)) (q (w 0x19bc02d825d0036 0x2aa42f2401b802e 0x143c4c789b70d2a 0x14dc2db866f00b6) (w 0x13da12ec0170036 0x22a2140c89f062a 0xa046a389971892 0xa0627e85a71ca6))) (q (q (w 0x15242e482431562 0x7bc1458664873b 0x8fc55881ef1066 0x2c54138839d044a) (w 0x15ec1aa8be715c6 0xddc6ae8aa90a2e 0x178c1c48cff06e6 0x14dc16c805b04ba)) (q (w 0xa2e00b866f0036 0xe7631585d30c95 0xa062e4809b0501 0xa04112823f03d5) (w 0xa2c0f4839d04e2 0x11446ae8aa90a2e 0x1b141b983770892 0xe2467f857b06aa))))))))) (q (q (q (q (q (q (q (q (w 0x2f9c571825d0bc6 0x19bc16c805b0a92 0x6e00b801b0a6e 0x263c76e80ed1271) (w 0x178c07c41eb83a6 0x2ecc65b83ab03d6 0xcbc3648d7918b6 0x26dc34a8aa9064e)) (q (w 0x1b044da844f17a6 0x16c00d803b06e2 0x6e00b866f05b2 0x4140fe813f02f1) (w 0xbb449c849b0202 0xed414289c91fd6 0x1a542e884071ac6 0x19bc1bc89b517a6))) (q (q (w 0x17b417f8d5c83d7 0x2a9c0f585370c32 0x2e1c3378577080e 0x2eca0f5c379136a) (w 0x1b246bc8c5b0156 0x1a542e881eb064e 0x2e1c5e98407154e 0x15cc1bc8c01136a)) (q (w 0x19bc00d85770aea 0x2b400b805b05b2 0xe4c07b401780b6 0x2c341c48d908037) (w 0x2b8a02dca6b002e 0x174c62c40ab8532 0x3de193867c815b 0xf540f5c3bd1ee9)))) (q (q (q (w 0x267c58e866f0c3a 0x71c3f8425d8d3e 0xef42db84908503 0xa2e2a8882e850b) (w 0x3c9a16ccddb0535 0x1a5434e86730472 0x19fc09385d104fe 0x3a6432742ff9ca2)) (q (w 0x29b432943798c2a 0x263c53382fe8713 0x2ccc2db8d59050a 0x7ac2b5856f0aba) (w 0x263a142c69f0cde 0x143c72886950ba2 0x1a7c33781eb050a 0x1ffc1b1888c83d7))) (q (q (w 0xbfe03e881e850b 0xc9c57b43938f7e 0x248c71a43b3865a 0x3ae476643d98312) (w 0xc5c18989fc87f3 0x133602f817a880f 0x1cea27bc55d1789 0x392a286c5030a0a)) (q (w 0xc2419945758e66 0x12147fe89988af3 0x132427283c08af7 0x163421f863e8783) (w 0x10fe23b875f0f06 0x1a7434c85d1181d 0x11ac2a5858c8993 0x152e49c85d689cb))))) (q (q (q (q (w 0x2a92117c22f0edd 0x246404f45a7832e 0x5ac04b45b1822e 0x1706047818282d7) (w 0x17960a486af18e1 0x31e22f6c521070d 0x5ea2f8c59d0092 0x26a2fbc05f026a)) (q (w 0xc741cb46079ae6 0x18361b48e488c17 0xa0230ec6311be1 0x319a140c89f0aa2) (w 0x1534140463b8d5e 0x28c4118800c8503 0xd240ca464b84be 0x11843188db28693))) (q (q (w 0x3a4418465388ca 0x332c23a467d81d6 0x2fdc4db44759992 0x1ac47ee467f9ed6) (w 0x14d63aa85348d93 0x3672243c4871655 0x1a74377c5d30472 0x1c4e7cb80588e07)) (q (w 0xed2391c69f0cc1 0x91c67047278c62 0x13c02b84548e87 0x15cc0ee859c809f) (w 0x7440248e948e8f 0x1d5673287e68093 0x1dbe2b981c70b39 0x1a523b8c3b71161)))) (q (q (q (w 0x3644261477997f6 0xf6444344c38cf2 0x1a7c56143d99e46 0x1dee694867994c6) (w 0x193a1e3c1a3078d 0x151a3bec48f0c5a 0xdac4a747a7884a 0x1ede0158be88f63)) (q (w 0x146e5e88c790a35 0x162a178cbaf05e1 0x138406747b98a9a 0x1f061b78350819f) (w 0x3c423e3c3051bd1 0x2bd43dc47d7864e 0x15e434e47db8a9a 0x9fc69645798d2a))) (q (q (w 0x1f8e0e6898c8fbf 0x10ba3f3c54d1af5 0x36544c7842f8a42 0x1fd62a785328fd3) (w 0x35bc1818e031c4d 0x19ec6b7430384ae 0x76428d467b8426 0x1fe61618ce08a37)) (q (w 0x20061a788430699 0x134c29c80bb0989 0x35647948800900b 0xba410986ab0c56) (w 0x18bc74e8ce09017 0x204e535859c901f 0xeac1d482391e35 0x1fd609587f49043)))))) (q (q (q (q (q (w 0x8c614e82310445 0x29aa14ecc63031d 0xfec6124823892e 0x1faa413c46308ca) (w 0x18cc2fc47eb833a 0x82410382d68bf3 0x14846128c9a85af 0xac68e482f9cd2)) (q (w 0x2b2c228809708c2 0x12347348d950a22 0x3cec44f482f905e 0x20de25d8ac29067) (w 0x189e14186c50c4d 0x8b2146c2a70519 0x184c243422d9c9a 0x1b163718b0e890f))) (q (q (w 0x4c455b8b0112e1 0x17fe21285fe8dc7 0x39221d8c4410761 0x7546be44418d8a) (w 0x127e4d7849e8d8b 0x295241dc1c71531 0x102608a81190812 0x5aa131c2631781)) (q (w 0x24c2e0416b82c6 0xbe01780968127 0x151a2e0c3770699 0x359a2a2c545141a) (w 0x6943f0483f8c66 0x20ca3f0c81f11e6 0x3e4c3ee88190346 0xe644bd89de9067)))) (q (q (q (w 0x21161538a4c9087 0x31e459e81dd1811 0x1ce22380729093 0x99e04c827704cd) (w 0x2af213bcd1b1315 0xf6a426c99918ae 0x1354263484f86d2 0xa1e12d828690af)) (q (w 0x216e62288570d31 0x217e69c8deb11ed 0x221640f893112e1 0xfe0018061007d) (w 0x39e2030c2610bf1 0x222e3b885f99ca2 0x8de6ff8237101d 0x3dba447ca670d39))) (q (q (w 0x13b468e48918006 0x226649d846689db 0x1942364c14d0d91 0x117a44ec5d30c5e) (w 0xcac1d2445f8c5a 0x66c3d948a7859a 0x6e00d87f1101a 0x3c623f8c14d1cc1)) (q (w 0x1ac450848a98292 0x1c8e3378722915f 0x202a3d3c6ad0f4d 0x1abc131480b8c5e) (w 0x20fe357883e84c7 0x19d2453c1e1114d 0x18cc2fa4675879e 0x17de0e185f68beb))))) (q (q (q (q (w 0x26ca458c3b71985 0x154443048b393b2 0x126e1e4849a90c3 0x20ba1bcc62b06f1) (w 0x1f7c030482f83c6 0xfe106803e80c3 0x2c322dcc5b91599 0xedc5fd47df876e)) (q (w 0x22ee1e58fc4916f 0x952462c6351929 0xeec26441f383e6 0x132631885fe84ab) (w 0x9ba2ffc5231fa9 0x70c2f8426f8d56 0x192e0a4864a8be3 0x16a24fc3cb093d))) (q (q (w 0x1a34261405b876e 0xc0e13083028987 0x64c01284ed1cd1 0x232e246846103a2) (w 0x126a276c02509d9 0xf4c45d43cd879a 0x126e00784c887a7 0x130a24fc3cf093d)) (q (w 0x1a9418144c38cde 0x132628b8e0a8607 0x22ee1958325000d 0x233614f8d4315c5) (w 0xdce1bb83731ab9 0x2082468c48313d9 0x1b3246acbaf03ae 0xd8466b46cd888a)))) (q (q (q (w 0x235e0ef859c86c3 0x16ec482801715a5 0x384472045bb8b7a 0xad46b248d986e2) (w 0x238e2388bca91c3 0x1f72473cc330cc9 0x1cea474cf411f06 0x944062805d0dd6)) (q (w 0xcf40ae815f0496 0x30e061839880bb 0x183a062c1d71345 0x361c0aecd2900fa) (w 0x12fc17686688dd7 0x23be15d8bfc91db 0x2c721e0c3f10781 0x2f7a1f8ce850506))) (q (q (w 0x36421e48f18626 0x23de0708f9e91eb 0x183a47cc92b0b69 0x12ac11648ff80fe) (w 0x2416750860e9203 0x276c3f783691125 0x242635589c4920f 0x2bc2488cbaf0225)) (q (w 0x122c7cb491386ba 0xe405749158c5a 0x2be5ea8bdc8073 0x1fec44f81b30f75) (w 0x10ac5d6491f9dde 0x2e410782ee9243 0x137c34d86650bae 0x158c1ea85450972))))))) (q (q (q (q (q (q (w 0x10945b283bd0b6e 0x112458545458c62 0xafc44e45458a8a 0xe76309839c857f) (w 0x334405981ff0cd1 0x2bfc21584f50a86 0x258234dcf890976 0x2f4a44ec0bb0172)) (q (w 0xed434d8933883e 0x47c19d82e119b6 0x22fc47e8f890a86 0x382a49cc4bb0d52) (w 0x10ac05a81fd17a6 0x47c5258dab156a 0x19941da82e10676 0x152435c866b0cc2))) (q (q (w 0x22fc47e84bb1272 0x24e63cc89850d52 0xce4025826b03e5 0xf7c7d8404b8676) (w 0x50c4ae41f38c5a 0x24ee270811c84d7 0x212674784991091 0x39a46ca842f1849)) (q (w 0xe4435d49499b36 0x35cc24e849e8723 0x1d1c54c8a5e893f 0x123424f47478ae6) (w 0x123659e8dc914c2 0x1d7224fcdd308c9 0x3c009881106ae 0xdf458243578012)))) (q (q (q (w 0x2b2c01c898e92a7 0x15cc10782110656 0x175a01cc56f0ad6 0x45a107c4030c92) (w 0x42108c11b060e 0x38bc3f7456b8472 0x15be47588870246 0x2aa210ccca30431)) (q (w 0x1a0c3e246498cde 0x21940d387ae910f 0x2586771886e91d7 0x1ee24b3c6490695) (w 0xf7c605496d89fa 0x18c42328463157a 0x5a4bcc4570ef6 0x146a7497b9496))) (q (q (w 0xd44174882092fb 0x17721a7c6ab069e 0x121a21cc4390876 0xc141a5443b879e) (w 0x3a144db86491ca2 0xd6c4ab87ea860b 0xf1e09883c68697 0x1f4a243cf090d31)) (q (w 0x1f263e487dd036e 0x33fa3f5c1af0ff5 0x25541a8853902c6 0x1c8c4e484d3017a) (w 0xeac56183f10cde 0x16147a386d10666 0x9fc13c820d0426 0x2ce419e41638506))))) (q (q (q (q (w 0x18ee4a6863a8507 0xc123fdc42f14d5 0xdac77c482187e2 0x1f3c61187ec92af) (w 0x8e611c8e3c9307 0x49c6a28a430c2a 0x23f41e584910792 0x1a54339869d117e)) (q (w 0x185628f8bd90ba2 0x11c25684af075d 0x11646c5852d003a 0x76209874512fe) (w 0x2022023c2431d61 0x10a453e43af91d6 0x3314224853e895b 0x12be72284bb0942))) (q (q (w 0x99a475c0e30319 0xda43ff42679ee6 0x3e5c2fd498b921e 0x1e9a4c6c6310852) (w 0x3ffa4c7c0b70166 0x107422f499d8006 0x2774278825509aa 0x2a2c2d0499f801e)) (q (w 0x6743fe49a79ca2 0x1d723fec8a3103a 0x18c389475d833a 0x20c2031ca6f083a) (w 0x114456547138eba 0x204a3aec5a11b2a 0x1d7404b4813885e 0x2b54000852c8ebb)))) (q (q (q (w 0x207649283d48003 0x1672030c0610bd1 0xc8a2f4c59f1cfa 0x1c0436e871f01ae) (w 0xc8e05282f5040a 0x1bb463e8ea701b9 0x21cc36a86d90db6 0xaac15788671052)) (q (w 0x31bc51282228e03 0x1cac38080db0f8a 0x1dc390829710d6 0x944191833b00fa) (w 0x18bc35985d9048e 0x21cc1ae807b15c6 0x34c433882910ea 0xa5e15582af053e))) (q (q (w 0x21c446d866b13bd 0x2b0c28d8cdf0dfa 0x1f3c0ad87ed076a 0x36c06a80a30f8a) (w 0x1dc04587010142 0x1bcc395879700ea 0xa5c19e87250e42 0x21d41ae85d9066a)) (q (w 0x37203ac31b10d2 0x1c6c37682e50d06 0xc8c36e86d90642 0xcec03b80a505ea) (w 0x1cac128824b0e42 0xd7403a839918ee 0x1d6433882910e6 0x3a9c3e28c6f15ad)))))) (q (q (q (q (q (w 0x21ac123863510ea 0x1cac390807d067a 0x34c1ae807b15c6 0xacc03a887a80ef) (w 0xd7403b8be1072e 0xacc3a1887a80eb 0x1cac19e8be1053e 0x62437c891d130a)) (q (w 0xd7403d8ae300ea 0x3a24203818880eb 0x1afa03ac35d00ea 0x25d45ef407798a2) (w 0x192c12f8c808117 0x2c4c42f40a39b72 0x6ec00a40a588d2 0x36e07480eb19f2))) (q (q (w 0x3a22000c0790001 0x145c5c2407986ba 0x67c0d8881f1186 0x37634587c50d12) (w 0x194439a827f0ad5 0xed46ac8921024e 0x1a541848e0b0b66 0x158c2e88db70a26)) (q (w 0x12ec35488bf11fa 0x92e28785a082b7 0x1a240cb80dd11e6 0x1852128c68b0f8a) (w 0x22fc47e8a6b0aba 0xf2c5cc858284ff 0x305c3ef42978792 0xed46ac827f052e)))) (q (q (q (w 0x56c25d86a90b66 0xa5e49c876084ff 0x243c2c582af850a 0x13f42878bf711e6) (w 0x56c3ff825104fe 0x1a2445f88fd066a 0x1a2c3e284bb0a92 0x1b4a0adc6850d7e)) (q (w 0x56c48c85b31ab2 0x1a2c3e286a90976 0x23f419a86850d7e 0x37da0adc689117e) (w 0x285433886991866 0x1a6213fc9190e32 0xe7478d42e591ce 0x19cc1ea88071cce))) (q (q (w 0x18b435382e50ce2 0x2b8c67188a485eb 0x1a2415c82c90647 0x30cc33342b9853e) (w 0xae4403439d8d32 0x19c433983d51c7a 0xed42dc85d3073a 0xf7c48782f508da)) (q (w 0x115c27884f50ef6 0x56c00b827f0c5a 0xcd434488fd117e 0x1a2c3e286850d7e) (w 0xcd413f882685eb 0x56c00b862d117e 0x1a2447e86850d7e 0x9fe17a868b0f8a))))) (q (q (q (q (w 0x3f1a17ac6a71ccd 0x9fc25a8a1503e6 0x1f140ad80170c5a 0x23f434286bf0d16) (w 0x1eaa0adc689117e 0x13d213fc62d0902 0x101e25a867105ca 0x10a452c856b87aa)) (q (w 0x13d22dccbd30d4e 0x30bc25a8671073a 0x1dec2dc839d876a 0x1a2c3e2827f17a6) (w 0x23f419a86850d7e 0x9fe22b8689117e 0x115c5e9877b0739 0x27b46258734873b))) (q (q (w 0x1a9c2038a1507aa 0x22fc47e8bd3073a 0x3e1c132439d8c5a 0x1a9c17a841b06f2) (w 0x2ca41ce42f58902 0x18b419a827f0d12 0x1a1435f868b0f8a 0x121c26886608b73)) (q (w 0x193c15c8e3d0ce6 0x16e461684450ba6 0x974487862d11fa 0x56c24083c9079e) (w 0xe7417a83b508da 0x1f1419a827f0d12 0x111634286bf0d16 0x1f12175c4bf05d5)))) (q (q (q (w 0x1a5a268c68b13da 0xbac71e85d30dde 0xb3c14f832285d7 0x1a3471e8951057e) (w 0x97448782eb0ce6 0xed423683c9079e 0x1114268873505ea 0xcd41ce848102b6)) (q (w 0x1a2c3e286850d7e 0xafe344827f0c5a 0x18b445f82b90b9d 0xf3c12e890f0902) (w 0xbd423683c902b6 0xcd413f8689073a 0x1a1435f868b0f8a 0x38f42e987028573))) (q (q (w 0xae417582bf0ce6 0xbd41da84d10e6a 0x18b413f839d0902 0x1afc34587c50d12) (w 0x8e213fc3350d0a 0x1de434e86510ce6 0x1a7211cc8bf116e 0x1e3215cc5d3176e)) (q (w 0x25cc2c585030a0a 0x2e3421b89f50e62 0xd741ea88c3169a 0x22942e8831b0652) (w 0x19cc73986950d32 0x153415c8e3d05e6 0x8e425d84b511b6 0x9fc45f88bd11fa)))))))) (q (q (q (q (q (q (w 0x1a2c3e28b1311e6 0x1a1435f8821121e 0x1c5a11cc68902b6 0x14b4452897f06ba) (w 0x38f42a68413015a 0x12ec335867311b6 0x11b42d984870956 0x8e4368862b1ab2)) (q (w 0x1a1435f8821121e 0x23cc13f88d3066a 0x56c34587c51626 0x233c5a642398d12) (w 0x325c3ff81970376 0x236c2a6841310c2 0x9fc46984ab0976 0x243c28b88c309fa))) (q (q (w 0x1a1435f850904ba 0x1a2c3e2851302b6 0x18bc571824d0d12 0x25f215fc62b08da) (w 0xbae6698669016a 0x1f143688d59057e 0xcd434286bf0d16 0x1f842c442bf84fe)) (q (w 0x25f406980e9103e 0x11cc00042f391a6 0x10c3ff8f710c1e 0x1d144bf87350fea) (w 0x162c40f875f01d6 0x13f442088bd0b12 0x142412e890f0a9a 0x144c0ad86850d7e)))) (q (q (q (w 0x234c209868b0f8a 0x6069868904fe 0x2d34021c35f0ffd 0x944191c1bb0fc2) (w 0x946461868911e6 0x2c946c58b31103d 0x162c000875f12fe 0x236c2a6841305e6)) (q (w 0x234c35386a908da 0x145c27e88f304fe 0x1afc284825d121e 0x1f14289815b0d0a) (w 0x636986890d16 0x23cc15f851704a2 0x56c34587c51626 0x13c13242f38d12))) (q (q (w 0x1a9c30985fb1ce2 0x325c207841308da 0x13f413f88d3066a 0xafc45f88fd17a6) (w 0x12ec46d854d0956 0x142412e890f05e6 0x8e428986850d7e 0x1a2c3e28b1311e6)) (q (w 0x1ffa027c68902b6 0x6ec5a681b1119e 0x230c027819704cb 0x2c4c47982390a2e) (w 0x1a240ad868b0f8a 0x1a2413288c2809f 0xb245eb4239832e 0x1efc6f387fe84cb))))) (q (q (q (q (w 0x99445281bf036e 0x23cc0cb86890472 0x56c34587c51626 0xe4a194c04f0d12) (w 0xcbc54b8ba10396 0x3e3a1c9c68911a6 0x142c00c8079062e 0x23ec45e83350ffe)) (q (w 0x66344881f1082 0x1efc16580691f55 0x6440f88d300fa 0xca413f8393114a) (w 0x1afc02783f1121e 0x1f1458988f30d0a 0x66344815b0d16 0x39408f89ef1ef9))) (q (q (w 0x1b9c7438bde8597 0xb2c298875b0e66 0x2a8425588db0a9a 0xd7400c80e5170a) (w 0x9fc28b8393114a 0x1a2c3e28b1311e6 0x56c02783f1121e 0xca434486850d7e)) (q (w 0x19ac4b987368033 0xccc1cb89f50e62 0x23cc1c7835d063a 0x84c34587c51626) (w 0x13c1f8890f041a 0x1a2434286bf02b6 0x84e00c88c30652 0xd7c3ff828500b9)))) (q (q (q (w 0x1634272850508e6 0x1bd4373875f0b16 0x11b46c5875b12fe 0x153410988a5165e) (w 0x234c47d88bd066a 0x1f1458988f304fe 0x13c1f8890f0d16 0x1a2434286bf02b6)) (q (w 0x17600c88c30652 0xbcc175869b0769 0x1a2c3e286a90976 0x22fc19a86850d7e) (w 0xb2e13f815b0d12 0x1747be837f1875 0x153410988a50592 0xfc448782cb11b6))) (q (q (w 0x2c4c47986850d7e 0x1a240ad868b0f8a 0x1a9c1bc405d809e 0x162455b846d081e) (w 0x153402e881f01b2 0x6446182cb11b6 0x13c1f8890f0652 0x1a2c3e28b1311e6)) (q (w 0x234c0ad86850d7e 0x1f7a00cc68904fe 0x124424b804f896a 0x1424027405d8a1e) (w 0x40043ef404f8796 0x2b41328e3c8427 0x6fc11c88a51ce6 0x1a1435f8689032e)))))) (q (q (q (w 0x104c597846c815b 0x16343af897f0a5a 0x153410984ab015a 0x234c0ad8821121e) (w 0x183c02e88f308d2 0x1afc13f804f092a 0x6434587c50d0a 0x2b634488bf11fa)) (q (w 0x20adc35d0c15 0x2b428b82bf0472 0x22fc00c805d11e6 0x1afc13f868911fa) (w 0x634587c50d0a 0x446d86a9095d 0x6402e804f092a 0x1a2447e88bf04fe))) (w 0x1a1435f868b0f8a 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16173719607),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1094496220117393614),(13,864778000343892001),(14,562165579976300144974562315531499812175906),(17,91819959640199),(20,64987068548196707719053447),(23,7674750846158937096327),(28,626465670110090427011580559513),(29,16980517057),(31,6494033124652429222027),(32,75566829861465873641316502),(33,869282146102247440),(34,869298093920854161),(35,128102769434758),(36,76472970819351583290286225),(37,52174349017582079009859655311515041832),(39,133605092925646),(45,68917073748281311591252168),(46,601711705286055320747991744706),(48,5111786262684194522499162911924394),(49,8781587041621451612299),(56,544755278406032920444406988938),(57,111611974221965),(58,309517350985362219609727647761),(59,15973703794),(60,86745039536134485736423450),(69,13023964301730452537376),(73,66498631664601462463430801),(81,340321916078682831602156223465171247521926),(82,8855428065509931876433),(84,52174511276858908223245567086349860904),(85,130853696258094),(87,8560316183079479156889),(88,544757697290793403921059741836),(96,703177750965524787600633831443),(97,340322745831888852551484192427410242928666),(98,869290946961055897),(103,995394484165582994),(109,64985629549024475609833505),(110,945809251753009181),(119,279803768724178326555627741209),(123,118761551569077),(124,134156526485704),(125,864778000343957537),(137,1008893188419747873),(146,995399432169300122),(147,1085498367919390921),(148,118208171548817),(151,122407096840658888262115334),(153,7969961829223145652376),(163,75566497788542398319812755),(169,1008893182312103969),(173,96718677547955176427749401),(174,13825605663),(177,76473376701747356589293665),(181,8154397715624180719752),(187,121508719665298),(192,66497856824778177679360139),(245,1139544312562589917),(248,15827815375333176762400),(249,72846193315469501341966530),(250,878307482668359705),(251,194621209362531),(252,27808651527885493341773846),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,16040943662),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(263,128107131838632),(264,7969808679346279465096),(265,972895731106586830),(266,8892402616800571138193),(268,7195099482442398113937),(269,79167991635984),(270,20771479611373918284407259527203119136),(272,67706967116343191293632608),(273,11275657350),(274,139104530268344),(276,197919140020263),(278,37782289539703984942719001),(279,31738066224965565326655522),(280,130853629149318),(281,309519165923766794971609792538),(283,41875570517269519321915156601131892911),(293,123709488234656),(296,8265087215303037214753),(297,163425616307353245215308726278),(298,8892357583004461793464),(302,9335147008512400982216),(305,1058449279075737739),(307,70729835076710823032340616),(308,1053944578930204810),(309,619038936716429399465391292573),(311,601709588411321238805166506118),(312,1139544312495087785),(315,9335079445721024839840),(320,58034379909235001332031552),(321,37783211921946417352228890),(322,837755300987322429),(323,71333560175304735051579531),(325,4612095886679368613917),(326,11142342363015744405542),(331,874059118059662309732135698491),(334,5903674262249538633782),(338,869290946692645017),(343,7160292295144753916074924088016955),(348,1085498366577213609),(350,788223404620783751),(360,8892357563211104788625),(362,106114617516192),(363,594269858843580798572375916678),(364,71939720181063231424790696),(365,1080969475564880016),(366,8154447284910453022918),(367,1835104),(369,1089996466230231208),(370,75566866831515764481540247),(371,11289920815357093109778),(373,75566829861465873641488570),(375,102266662445202),(376,477901681577526655508297228434),(378,73451135930691976011661450),(379,13824811039),(381,114859759342597481028821024),(382,63140865383266934065693321275441217602),(383,86868264345617),(385,5132043909858622607816467296936107),(386,1139544311153229996),(392,968376734893449351),(394,1008889889078911009),(401,67705454168038132007796761),(411,240188176272918688670088126495),(415,942134),(420,8781492448434473656470),(421,19647221536763092773609498),(423,73450656126184428645122202),(427,878288799226003489),(431,869282149793841168),(432,14020088509751536082989),(441,1139535512979595432),(450,1139544312159510685),(451,1013428676904624273),(452,596758434119136660111943434392),(456,37782916774041237999403034),(458,309520072839559989372977274906),(465,118208171581593),(471,864777999537848353),(472,923349534779777160),(473,71939498851664492171223212),(474,1917155),(475,14497276099),(479,1139544311555875029),(480,34458075608697675394416658),(482,7158178969948368552070),(483,27505460743210812892766233),(486,118210990121095),(489,1094506665947619541),(492,86446239720617418101612566),(493,309519165923766780676683456544),(494,1621353597059530792),(499,8458383848189244921429798760701983),(500,113263121064070),(501,117661167575174),(504,139104530170029),(507,968376734893449369),(508,5071166967464188801415526418202780),(510,1139544861378617517),(512,138554707157193),(515,9224466530325912789178),(516,4624936620792319960538468557439124),(518,65289669010057027776749704),(522,56825306493165181198278795),(523,76472970819354333613318338),(529,16175194158),(534,1053962173398221003),(535,123708548259985),(536,75566497788544600430035082),(537,1053962173263995018),(538,1053962173398212746),(540,1630361895557537869),(541,8892389114798654726338),(542,309514329630138465305336471574),(543,15200626076826045120544),(544,279807093454649707523289243680),(549,7600923336367873310753),(559,72846193301955953345216706),(566,1917034),(567,1277980),(570,623979815212848661163731550342),(575,601707776166416069465973735574),(577,8412670175645416308881),(579,9224471048769685356730),(582,68917073721247615507734673),(584,8892357587952331268290),(586,8892357580805304238225),(589,75566534722573941461344395),(591,1071984818379153575),(594,1080987069898670224),(595,9335156003066735124626),(598,1058459725174530187),(600,12470512451469814947858),(603,118211795427475),(608,1094495119531794579),(609,76473598044679987086868680),(610,981902380739747986),(611,1089990970819895442),(612,1094495120403931271),(614,66496823744058005491163275),(615,58337496888945382551404692),(628,15033327712),(630,14564253847),(635,76473487328188397346496713),(639,12987070831177098764368),(646,123314123386405014953541657),(653,8892357587951122882713),(659,16913186940),(663,240188176272891670371462545434),(666,1292583126337929242),(667,139104530292962),(670,8412584591307564245127),(672,8117553796212875042955),(674,23021438711905879543547382839627351734894231765176),(677,1080992018103337110),(682,106390084321065885076029457),(688,9335079443522806939842),(689,8412710713539151020189),(693,5071204108688751980660202774479034),(695,8043618172539943247899),(698,15975173134797290856473),(700,1044953873692033176),(701,594280135930730812713012420802),(702,1135030266232520860),(703,34156139337730741036646417),(711,102815008792721),(712,27808651491859996669722653),(713,564559297937638673671957897362),(715,1135030266232520905),(716,1139516821147631786),(722,1008911880251736097),(723,87421711638561),(724,76473561115164140616687776),(725,16040878255),(726,1982691),(727,132506252337354),(728,310374242490502703344517289643383903584392),(729,75566829861466423732879546),(730,65289927079803932852248712),(733,9335083945472898482290),(736,9335178504020159733930),(738,13825720367),(746,68916741666348989693755561),(747,131957033337000),(749,7708172341677700124820318760296474),(753,1008927827197239452),(754,1058448728715944075),(755,837768498281513018),(756,68917073743772762751893657),(758,1013420430030217361),(760,68917073725751215067996305),(761,229),(762,1130532712710799535),(763,8117283551094550700171),(764,8302007727250063229073),(767,601706869324490912302164549783),(770,8412728721889943888029),(771,564568667813780010593399480460),(774,96718677764131256539545629),(775,1179664),(776,80273610948663),(781,116561924391106),(782,129207314800841),(784,118210453299353),(785,1135039063399415980),(786,1080994218401956012),(787,130307833176253),(788,118760209195168),(797,601709890642776143012215996550),(801,14020354227077420752956),(802,98967590600851),(803,76471679376098848704438396),(804,139104530137257),(805,619041959141514777595122802827),(806,9799024774),(809,995409880751325339),(811,940939013525403965817992208413),(815,133606435086515),(822,869296994677686418),(826,9335147007963584798933),(828,16980517071),(829,9335178533160976089269),(830,7932964730244871307328),(831,626471110534677237159182139543),(841,16779190318),(845,619043470557192353144456798402),(862,8458074324795364698291946002014234),(863,1982578),(864,1139544861982597307),(866,65289410557456870878118033),(867,9335178535360469369037),(868,8080642281020952273055),(870,9335178522163913777340),(874,14351864145614343323654),(875,1071974372951539846),(877,14315123789751604543522),(879,15089733908562725388294),(880,106114214789265),(881,39548731823642778517413030308285243414),(882,68917073743771113484451993),(883,3547451),(884,37782916774058281973399612),(885,13825720464),(888,12765561280206010277919),(889,3514653),(890,3547421),(891,3121439),(894,134154848501913),(895,3547423),(898,8966086009753687236787),(899,878975210514106519097813827618),(900,1445724207648178236),(901,842260551761551505),(902,14942313105852063088706),(903,454634856505781752285016908601761049657410),(904,986391134678106271),(905,58034195383254618657267743),(910,3383607),(912,3383611),(913,139104530219218),(915,16040878287),(916,711649014735487006),(921,3547457),(922,80273610948710),(924,1982519),(925,15052993570294320398402),(926,1139544311555645621),(927,106115422740637),(928,95664692748331),(930,3383631),(931,5132056289260196125301374752891025),(932,3481935),(934,3514715),(935,1008911879848984609),(937,5071191731706911683804820590133386),(938,137454724702225),(940,986403780672577675),(942,564568667666206049207160283272),(946,3023201),(947,1053922586415644778),(949,1058466873409683663),(951,1139534415279677597),(952,14497112150),(953,3416427),(954,2974043),(956,9002984003701367750850),(957,16980516942),(958,1085497266461343889),(959,8458383848191200402402401539301402),(960,9334921798841869369497),(963,1139544862318485724),(964,10551803340134145040406),(967,8855509140198896779432),(968,1013428677374484683),(969,11585118278274758623261),(970,16980533486),(972,3416445),(973,1026919683100868776),(977,3383659),(979,1058466323049865370),(981,1071971074416681099),(982,864786795631353905),(984,106115422920864),(987,7674534665130150518817),(988,12987070831177367224352),(990,626473226745233940361332105402),(992,9224241334398605303962),(994,1753174),(995,15570804917),(996,8265006121922442043416),(998,684627416971264024),(1000,16980467758),(1003,133606233612469),(1005,37783211994024354503131168),(1007,972895731106562248),(1008,1008893188150968353),(1009,76472970819346635487961241),(1010,864770298594459679),(1011,106390084321065885076414496),(1012,9335079445720152088721),(1013,8264843959344669401113),(1016,1013430325635145887),(1019,14362574876),(1020,132504104591530),(1021,68917073748282959448973457),(1022,1031429878388588577),(1024,75566497648920365718945964),(1026,121510397894811),(1029,1094507216642728117),(1031,76171219020335034714685615),(1033,564568668072133516712740069521),(1034,14362591262),(1037,27808651527886044909617183),(1038,71032804572534009448906897),(1040,139104530170072),(1041,72846193360510446223368386),(1042,8377254210081223103721064366563357),(1043,8781677121311386239183),(1045,80273610948662),(1046,837749804301860922),(1047,8412728721340187746449),(1048,864771402066083904),(1049,1008911880251703329),(1050,927821796849270862),(1051,14698602707),(1052,981864992377716826),(1053,1013430875927601309),(1054,1008886590141939808),(1055,1058470170803527855),(1057,309520072249192106574746091552),(1058,111225787599529898595065903),(1059,75566497644411818020651146),(1060,8412728714191080497297),(1061,9003105611335123452051),(1062,76473413554725100010987714),(1063,309519165923766780675810918429),(1064,1135006073687965820),(1066,12322934001327489499206),(1067,1103514964244193426),(1068,1094498968963555482),(1069,1089990970752565394),(1070,12987070831177165439005),(1071,1080987069696835665),(1072,37782879876059936313393181),(1078,1753142),(1086,113807104753718),(1089,6862904954082770862138),(1090,4868169537453908160731639007363094),(1091,1753203),(1093,8302007727247781404758),(1095,8560316194625022345400),(1096,1071974372951154827),(1098,15348200029416728420384),(1100,130855776919750),(1101,14362869824),(1102,1139548160986931347),(1104,67706967134359789363265632),(1107,869298093518168209),(1108,842260551895662620),(1110,132504104542368),(1111,990912328639144095),(1112,972895730300936330),(1113,9224426000128558121099),(1114,707150362641645626),(1115,1049457474863251662),(1116,76169447916704787734986908),(1117,8412584594056007590023),(1120,2064508),(1121,1245208),(1122,8634058125027579388042),(1123,34156139261156903793066016),(1124,1134987379708313724),(1125,1013423729169129617),(1126,113810862383150),(1128,589328375404613873343524905095),(1130,8412584595705207955609),(1131,1013430876934512797),(1132,9334921798841533825192),(1133,1785946),(1134,792729753094520966),(1136,878308042290372783),(1137,309519165923789306371334471709),(1140,8264852999535111446559),(1141,720663361889706119),(1142,9224466535823470715027),(1143,7600927850414539522192),(1144,96718677547955176427749399),(1146,2535541388330094307793960826036249),(1147,64986551913254707258335368),(1148,4624921765511848427887129443590280),(1151,9664323631),(1152,63775449080547921094746137),(1153,123705729687687),(1154,11678122015),(1155,1135009371148263485),(1156,133604555841711),(1157,1080943082251624495),(1158,115),(1160,67706967156870089911959585),(1161,37782916774043986778521632),(1162,1085491219147350155),(1163,1094495120471548102),(1164,1026942225639678146),(1165,72544330835984662687989904),(1166,3383583),(1167,1008911880117420065),(1168,8966176086146227085451),(1169,10551947470165694996502),(1170,129206509478033),(1171,1071977121797759181),(1172,1071984818311995590),(1173,8412692696941886718105),(1174,3383599),(1175,1589788262728417302),(1176,1080943082252017745),(1177,71032804604064705405345986),(1178,1071974922707353735),(1179,1026940026280878283),(1180,1032515443088190984919223599163),(1181,66801121486515990867157128),(1182,34156139382775536758947882),(1183,68916594069877852527411339),(1184,129205167055014),(1185,11806425149669892284448),(1186,10738720915),(1187,87971601784967),(1188,564568667629312569306548215953),(1189,1008911880251637793),(1190,8965991420966902775942),(1191,106115490029728),(1193,1139534413736353945),(1194,102266997989522),(1195,9224466517679649759386),(1196,8301998709603099148422),(1197,1139543212648366288),(1198,619038936716429399463579328666),(1199,127557778735257),(1200,981886976972283931),(1201,1126033512673812693),(1202,1013424278857842841),(1203,9335147001365306704044),(1204,1085491219751624864),(1205,118208238706841),(1206,12987485177736650776608),(1207,8302003194510626160776),(1208,29319845686869884500394006),(1209,3514721),(1211,1445708812874547232),(1212,626468692682992971905498734786),(1213,8966113033551817031834),(1215,3383643),(1216,1589821252104241226),(1217,869298085799624728),(1219,1292566082363932698),(1220,68917073748282960456048834),(1221,1134992874849968189),(1222,9224435015573411848331),(1223,1058466322848080019),(1224,9335178522163108225184),(1225,9224362949183213772954),(1226,1139531116141191322),(1227,29319845722916825407553568),(1228,8412728724089973891266),(1229,75566497793053148128592076),(1230,113812004266123),(1231,606663465000429943683500408971),(1232,12885614656),(1233,869290946961080477),(1234,1139516820342284448),(1235,8302007728897048887441),(1236,76472970792326687528386754),(1237,1094493469056270503),(1238,102815075917963),(1242,139105000005820),(1243,139104530137272),(1244,9335178507319298637978),(1245,120409073901718),(1246,842260551895662682),(1247,102815008735371),(1248,14430003350),(1250,16778911919),(1251,1085473625686343855),(1252,139104530219186),(1253,986406526632845459),(1254,1589814654229102662),(1256,1071974922774503625),(1257,139104530268376),(1258,1085473624679514269),(1259,66801121396443998319747208),(1262,1876152),(1263,14020088509750865256508),(1264,3481969),(1265,1135030266030686301),(1267,1080987070167130256),(1269,11806208971939372072977),(1270,1071974922774503559),(1272,968361341596418201),(1273,8080646800016091431062),(1274,37783211921949166198521888),(1276,58035339139943329654644769),(1277,120409073909919),(1279,2170465435547780508135207559380998),(1280,75566829861467523177136274),(1281,455612715245090992391564951686),(1282,134155519664281),(1283,37783101309053563100954672),(1284,1071971074416238727),(1285,8781704123664878059658),(1287,7708226831593123118503808989888592),(1289,869298094524850333),(1290,8892357580805304344770),(1291,118208171557011),(1292,5111761502066994175337067939487770),(1293,1071985917823598731),(1294,129207314800838),(1295,1085496715766096047),(1297,9224358443384227455123),(1298,9298244511517398925481),(1299,68916704763853643288092819),(1300,1080977169931173935),(1301,1008885487811026975),(1302,1008893187614048303),(1303,3481963),(1305,11585073225236054728730),(1306,874044004309795995606527475792),(1307,7121204408759574691976),(1308,137453651910810),(1309,1085491220020134095),(1311,14020088508102268911676),(1312,131405532422278),(1314,972895730905194646),(1315,1013428127551529110),(1317,1094495120404332698),(1318,13577366650333239574576),(1319,68917073748282960992985282),(1320,7084252354570109820987),(1321,118211594215559),(1323,76473782561672416254984396),(1325,8080642281020750913695),(1326,927847086018789423),(1328,8412728726839155589314),(1329,16779190479),(1330,968389382498336903),(1331,1026944424662892738),(1332,1026942225236975816),(1333,8412728729038447247554),(1335,1071971074416271499),(1336,106695673137442950270910544),(1337,864792845294567576),(1340,14496964777),(1342,113813011087535),(1343,72241619729702993593491616),(1344,106115020226720),(1345,515043508832525594096175251590),(1346,515043509754858294182025461899),(1347,4612122915974116999197),(1348,58337054090517623562469515),(1351,120407261962379),(1352,123709555318944),(1353,123708011438227),(1354,9224241334398806630539),(1358,123705729695889),(1359,102815075917981),(1360,1094495120471548054),(1361,4612172457219889520669),(1362,87971601817739),(1364,16376332457),(1365,118211594494102),(1366,79168461463583),(1367,95667175735327),(1370,1126020317460406426),(1372,1013430876196315281),(1373,123709488251030),(1374,139104328810709),(1375,11806479192865420607517),(1377,242),(1378,13356005721448725102666),(1380,869298094524833945),(1381,8412728726838417309849),(1383,16309403835),(1384,711654513233231905),(1386,12765709902292852490266),(1387,113811198918790),(1389,29319845736440270149648410),(1390,87421443293329),(1391,120409476554909),(1392,29319698112943136233275424),(1393,1425454),(1395,1139516820946149533),(1397,16309403883),(1398,16309379279),(1399,16779141327),(1403,71939498793112749145948328),(1406,10671570977),(1407,118761685926023),(1409,119861331779735),(1410,1013416031648391321),(1411,123709823778849),(1412,1053944571010342955),(1416,9003092097240256929992),(1417,123709823836368),(1419,1008893188151312417),(1420,37783212016548400826384464),(1421,129206576603275),(1422,139104530301148),(1424,589330491504413545411657662658),(1425,131957033336999),(1427,1013428677173059743),(1431,16309428459),(1432,10671538203),(1433,75566866831521262576779476),(1434,123709354016928),(1435,9224241334399142174874),(1438,123708816728209),(1439,65288783224021183625658416),(1440,118208238706823),(1441,1441249191900184608),(1444,981886983818403975),(1445,1094498419207758029),(1446,105563317608481),(1448,1292601820317450300),(1453,9335079445721091948704),(1454,27808651527870649867649046),(1455,309520072064724675183499501597),(1456,1860037229746470938),(1457,9335178535359059812509),(1459,118761685827607),(1460,517249969260297448407461202620828797698114),(1461,123709487833241),(1463,1085473625619144864),(1464,111225787599529900205940815),(1465,5132068672287698587442025701376194),(1467,14020498342264422498361),(1472,68917073743777711762563266),(1474,972895731106177177),(1475,9335079443521531822237),(1476,1558361475721683018),(1477,70427898814747242860322966),(1479,14020088509751939129436),(1481,8929206035155875692742),(1482,15772278971),(1483,1085473625686147217),(1487,8412584596254762442891),(1490,15772377263),(1492,37783211944482009621430304),(1495,106115020071065),(1496,1950141653927059482),(1497,1139516821147566234),(1498,9224462010780681977995),(1500,9224286370395415986315),(1502,1753191),(1505,72846193360509896198996128),(1506,1089990971021205705),(1507,1008905284121591904),(1508,7674696811761380884625),(1509,309519165923789306921090285597),(1510,12765583798204147130397),(1511,8412683685342639022215),(1513,1026940026482163906),(1514,1026940025743884441),(1515,106114684551321),(1517,106115489857689),(1518,127557845917849),(1519,11806479192865622130720),(1520,11806479192865622065184),(1521,10671538209),(1522,309514329630174497402702397472),(1526,73450582456301171074187318),(1527,76473524271219989225734338),(1529,34155991763780352531103776),(1530,10551785325185745502233),(1531,76473524235186244270350530),(1532,6494033124652764766344),(1534,113261375897744),(1537,76473524293737987362676936),(1538,869297544769167533),(1542,114363102257291),(1545,134154915815625),(1546,15772377295),(1550,76472970819354333076275345),(1551,1657421977235587176),(1552,111230178284951948858630252),(1553,106115489833113),(1554,1026942225639629000),(1555,104580053358461655569883162),(1556,1126033512673747154),(1557,1126033512673763541),(1559,623994626214566603730171035842),(1560,1094493471136538771),(1561,102266997989527),(1562,111611168940171),(1563,8781582533071002132619),(1564,103916332540050),(1565,869298093987979421),(1569,34156139369260888915304480),(1570,1089990971155439762),(1571,8966086009753687195827),(1573,8966090515553747280019),(1577,8966104026902922125513),(1578,139102717935797),(1579,8412728726838752960706),(1582,35893516844445689950426590911112929303),(1583,118208171556999),(1584,6973711486325084610614),(1585,716158662817660982),(1586,702630265709109302),(1588,95662813659153),(1589,309514329630138468605683433504),(1590,14020088505352482938909),(1591,8781677118012179792007),(1593,309519165923712737481087778833),(1594,113253321924639),(1596,8412728729037172129949),(1597,68917073725758914401157277),(1599,122105197422654854925770786),(1601,1126002723327918234),(1602,98967590600758),(1603,9224358431288592777373),(1604,1126033512673779925),(1605,113259361779743),(1606,132502896590993),(1607,5111523776171343925250159546908719),(1608,981904030141407378),(1611,29319845736440270149992480),(1612,842260551895662646),(1613,1013430876330262673),(1614,869291496448450713),(1616,869298094323531929),(1617,106114214731921),(1618,106114483200145),(1619,1094478076094660755),(1621,869298643206905910),(1622,15637733510),(1623,133605830910133),(1624,869295894964723857),(1625,113253321924625),(1626,869298644482064438),(1628,94905289007702009469853725),(1629,71938761044935444219871286),(1630,869296444452053046),(1632,968388282987135111),(1635,19647258443765338347929626),(1637,9298023808193931911324),(1638,9261233907786281304210),(1639,67707778714526292569571424),(1640,873796744135131270),(1641,9224466535823135162514),(1642,8781704123664878059675),(1645,1094498968963571890),(1646,1094498968963571893),(1647,8966135553749580988562),(1648,132502963740842),(1650,13893132463),(1651,134156526223527),(1652,4543737650481146651058823999266847),(1654,720663362091008139),(1656,118208238706835),(1658,73148092629886893682802834),(1659,968376734960574611),(1660,968361341193633816),(1661,810742502202261534),(1663,626473226745148367570164220060),(1664,42041784876348427154792627861454028955),(1665,72846193360501099166449824),(1666,16980467919),(1667,96718234826095207838384153),(1668,1008919575893114927),(1670,1067464173972308107),(1671,214),(1672,986391685037899935),(1674,117657945956491),(1675,68917073748277462763585693),(1676,564568668145920500156685615261),(1679,87421443252359),(1680,113260302041135),(1683,1966192),(1684,1687630),(1688,101716571013289),(1689,995415378779332754),(1690,65289410570967669760229511),(1691,130854300278953),(1693,1134992874514653275),(1694,8264857502583775559738),(1695,123705729687702),(1696,9003105614084372316335),(1697,113811266068650),(1699,702645114417979425),(1700,12322906976431257542726),(1701,968361891486474387),(1702,8301958174457740894356),(1704,833262699832230022),(1706,79170139242543),(1707,9298172442926029996188),(1708,16175194339),(1709,76170628652458287555674268),(1710,124806650757288),(1711,139104530301116),(1712,8818385942080457679023),(1713,76473561182725831608721580),(1716,1058448728514551943),(1717,1135028616763613340),(1718,106114684625056),(1720,7969961829221736317074),(1721,8412728724089973784721),(1722,1071953480082710663),(1725,12987016787981905813536),(1727,10604142622),(1728,1085471425857708205),(1729,139104060137653),(1731,1294366),(1732,72846193360509896266252482),(1733,12765628834750780792858),(1734,11585037196439035723823),(1735,990912328639144093),(1737,8412697201641495560338),(1738,8412728728487013326993),(1739,13355929156955920621615),(1740,9298140884736309698590),(1741,1013423729169260689),(1743,1076488417939357864),(1745,34155991763780350383489041),(1747,941344690761965702),(1748,7121294485151041167390),(1749,8966144560948835467414),(1751,869296444452093982),(1752,589324445620770215125528428678),(1755,118211594494136),(1757,106115422724249),(1758,896308694488260742),(1759,1085473625149415478),(1760,1080977166776803382),(1761,869293696008462390),(1762,95668115996726),(1763,564568668109031520007813087392),(1764,68917073721255315042222240),(1765,12987016787981637378080),(1766,716156463526002742),(1767,37783211921949165929889821),(1768,8043618173089700036743),(1770,7121168379410651947062),(1774,981899631557959818),(1775,132507124932784),(1776,309519165923789313519502458912),(1778,7084252339176946802713),(1782,936862533691826311),(1783,58337459954917691727519774),(1785,129206979256459),(1786,1099011914976608434),(1791,589328374592853540312551121064),(1792,1026919682631073959),(1793,106115489980585),(1794,619035913590084008211354206364),(1796,1099011914909573335),(1797,1094495120471548039),(1798,1012654900665982928595003260938),(1799,1058466323049701515),(1801,8412710711340798935190),(1802,842269899086995622),(1803,14027399352),(1804,1013428676367556761),(1805,1013416031379914905),(1806,1013416030842986649),(1807,1094495120404078731),(1810,1053941280395296874),(1811,1026919682631098536),(1813,113254932537383),(1814,14630674522),(1822,98967590600806),(1825,1094502817254269082),(1826,1094495120404390089),(1827,869298093987979409),(1828,11806425149670160719904),(1832,1876184),(1833,1080969473349263407),(1834,594274090083935937877033230476),(1835,869298093920878737),(1837,869298093786661009),(1838,1013424278857834649),(1840,123708011438234),(1842,16779141295),(1844,1013428677307007121),(1845,68917073725751215135105169),(1846,8412728714190879137937),(1847,8781704141259211661482),(1848,16779190447),(1849,133605159870645),(1850,106115020087453),(1856,8892357587952868016288),(1857,72846193360510444545245341),(1858,139104530170044),(1861,8412728721890614984864),(1862,68917073748276362379264157),(1863,8412728721889943617693),(1864,14942159963120948469778),(1865,1085497268340654256),(1869,66497856833787026402869393),(1871,1134993977180651567),(1872,11677196305),(1874,927827288299659292),(1875,87),(1879,1134986279256449055),(1881,122407096840666035289055259),(1882,132505044066449),(1883,113260301303855),(1885,137454323122290),(1887,279807093454708262015361998880),(1888,34156139369260889183739936),(1890,9298140877039728304144),(1892,792357796324418850233786949664),(1895,981863889644150815),(1896,927827294809350172),(1899,13825138766),(1901,7674768860558251925640),(1902,981871590655615111),(1903,1103507265045233832),(1904,981886983952621703),(1906,7674750846159474008204),(1908,7674566196924947456136),(1910,106394327000142494650777632),(1913,133605159772313),(1914,1753143),(1915,8154420235271450837128),(1919,65289853400915678606860424),(1921,810742502202245148),(1927,1572928),(1930,8043645193034236928064),(1936,1139535513248047272),(1938,76473782561672416254763189),(1939,619043470298928926162072993960),(1945,16309379247),(1947,869297544030847121),(1950,711652310518341665),(1951,981883686357368922),(1952,711654513232846881),(1955,16040960227),(1956,810742502202146832),(1958,1139516820207952017),(1960,106114214764689),(1964,869295894763380881),(1967,8154384211972057038987),(1970,708167595791243854139286085654),(1972,16912449651),(1976,87421711687819),(1979,67705712670180088998838368),(1981,68917073689727917956006041),(1982,981870487519322139),(1988,1094495670428688586),(1991,86444025976190899132301334),(1992,5111786262684194522481567974113414),(1995,1071971074416402571),(1996,37783211944481459865616416),(1998,932341339932147846),(2002,864777996719628321),(2003,58035339135439730027274273),(2004,264946674495093971136369180698),(2006,132505044336838),(2007,113263053447302),(2009,1126033512673271955),(2014,7121285486749288890523),(2020,76171255940832136789590160),(2023,13577312604388730609711),(2025,15101255875),(2027,113261375782966),(2031,71938761044956886307324038),(2033,7969961829224621981831),(2034,68010158000120707809927366),(2035,114852565058373786924490781),(2038,15369502872),(2040,1013430876934234265),(2042,1094498969097773234),(2043,1013430876934512799),(2044,8855279415932480438384),(2045,68917073725754515951714461),(2051,137455262523578),(2054,534854175943384603354314457224),(2055,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c48c89370a7d 0x159c15785868033 0x107c4878f890a92 0x23f427e8bd317ee) (w 0x1a244698471117e 0xbac1da80011a4e 0x1afc19a86a90976 0x2b634587c50d0a)) (q (w 0x25ec6bd840f1399 0x30c4070813d0fc2 0x274c2c189210e6a 0x22dc1eb85490792) (w 0x245c705869b0fbe 0x11c41da80ad1542 0x349c19a88d305d6 0x12ec35488bf0002))) (q (q (w 0x1a1435f868b0f8a 0x1cd2056c68911e6 0x1e9c4c7844914de 0xed41ea86310ed6) (w 0x2a8470585b318a6 0x12ec35488bf11fa 0x37414b885c8473 0x3e242b187ff050a)) (q (w 0x2f4c5fb8419121e 0x2b411c84fd0a26 0x12ec45f88fd066a 0x1a1435f868b0f8a) (w 0x1daa056c68911e6 0x19941da8c330a8a 0x2af40278c2b1542 0x2b41e585090ce2)))) (q (q (q (w 0x12ec3548001066a 0x1a1435f868b0f8a 0x1be40e98f8e815b 0xa146e78939114a) (w 0x15242af81970ffe 0x243c34d85a10636 0x19bc1da80191b6e 0x8e41ea80d30cd6)) (q (w 0xf4c55d82e50b66 0x12ec056850f1696 0x1afc34587c50d52 0x23f400083350d0a) (w 0x2d7a00cc689117e 0xcd43ff82850aa2 0x2b441d82fe815b 0x236c20186950cd6))) (q (q (w 0x12ac410890f11a6 0x2c4c6b9860f0426 0x13c45f8019002e 0x1a2c3e286850d7e) (w 0xf1a11cc68911fa 0x229440f88c306ba 0x2b446b81c703b2 0x12ac11c8b110cd6)) (q (w 0x4589859d0426 0x208448788db11fa 0x1a2c3e28019002e 0x8e634486850d7e) (w 0x35ec08f89f11699 0x1e7c4bf89730a62 0x22941ae86b90f2e 0x349c34587c50d12))))) (q (q (q (q (w 0x6446d854d0002 0x229c7ac8e3c84cb 0x1f847d28355065e 0x1d7c3cb8d7b13be) (w 0x1bc403e897f0f7e 0x1f6479854d103e 0xcbc13e80cd0305 0x30ec31483a91c7a)) (q (w 0x19ac132427f838a 0x18a41bf8e3c84cb 0x30c413281c504fe 0x236c0008d2700fa) (w 0x2084487804f11a6 0x1a2c3e28019002e 0x19ac344823911e6 0x1f634286bf0ce6))) (q (q (w 0x277c452835504fd 0x1d84399879902b6 0x183c0dd8d7b0ed2 0x1cd446180cd0bee) (w 0x46938c31170a 0x23cc2a6804f11a6 0x208448788db0472 0x19ac3448019002e)) (q (w 0x1f42558aff0ce6 0x1a1435f868b0f8a 0x1f840578fa484cb 0xf24132881f087a) (w 0x13d43ef88b701a6 0x22fc47e807d0956 0x5c410890f11b6 0x1afc34587c50032)))) (q (q (q (w 0x8e447984710d0a 0x1a2446980011a4e 0x1e7c06e81f080fb 0xa1405686b90956) (w 0xcd4335807d0ffe 0x153446980011a4e 0x243c46d823911e6 0x1f1400c80171042)) (q (w 0x1a2434286bf0d16 0x229419786fc80fb 0x35ec0d881b71186 0x11b435388250ebe) (w 0x1ffc1428f7d0466 0x1afc34587c50d12 0x469383350d0a 0x2be00c88db0a9a))) (q (q (w 0xdfc3f084bf04fd 0x1a5471e832f116e 0x13c7398aa90d32 0x33b468f873481bb) (w 0x6fc61880e50f7e 0x3744528fa5169a 0x23cc03e80af032e 0x5c410890f0472)) (q (w 0x1afc34587c50032 0x37634488d30d0a 0x28fc158830f0095 0x31ac1cb82fb1c92) (w 0x23ec0008d2706ba 0x6446d854d0d12 0x1bc413f881e8097 0x22dc1bf84ab097e)))))) (q (q (q (q (q (w 0x39cc55486951c7a 0x25fc3cc804b114a 0x1d7c3b087330dce 0x2bc06e8d7b0ed2) (w 0x23cc238854d00fa 0x349c410890f0472 0x1a2446988db0002 0x1afc0278019002e)) (q (w 0x12e34587c50d0a 0x283c23686a70ea9 0x1afc057835f038a 0x1e643b189e10d0a) (w 0x229447a881f0ec2 0x161c3b4873302b6 0x13f400c88db0a9a 0x234c0008d2708e2))) (q (q (w 0x145c461850f11e6 0x1a2434587c50096 0xd54509828480fb 0x1f433586910d72) (w 0x56c45288f5103e 0x1ccc28b88c3066a 0x161c3b087990ed2 0x13f400c88db0a9a)) (q (w 0x234c0008d2708e2 0x1f14025850f11e6 0xc8a03ec6890d16 0x1a2428788f30362) (w 0x1a2c3e285171186 0x198c3e38c46815f 0x310c1da85c90e46 0x3a1433786010c2e)))) (q (q (q (w 0x1f4460869f163a 0x143c5e988f3015e 0x234c00b804b09fa 0x1a1435f868b0f8a) (w 0x23f40008d27066a 0x12e00c8689117e 0x1f6337869f0f79 0x185c58e8449104d)) (q (w 0xcd403e83b50c62 0x2f4c34286bf0096 0x22fc47e868b0f8a 0x2e1c67f40dd8d12) (w 0x144c28480dd1d0a 0x22fc47e868b0f8a 0x19bc34f80190d12 0x3762c286850d7e))) (q (q (w 0x100c0f8c9790769 0x3744e980f9090e 0x419a868b0f8a 0x12c34488bf11fa) (w 0x1a1435f866f0d3e 0x26640f8848681bb 0x374479850f07a6 0x1a2c3e2869f0cde)) (q (w 0x419a86850d7e 0x12c34488bf11fa 0x18c44f680ec81bb 0x312c2ff83b5038e) (w 0x2e042d08d6b148e 0xf4c4cc8b11090e 0x23c449141f18a1e 0x4c41f380790e5a))))) (q (q (q (q (w 0x1a1435f881f1f4a 0x22941ae801911b6 0x8e634480dd121e 0x1e3c4f684291f21) (w 0x312c20183b50c62 0x3e42438aa90d2a 0x1a1435f868b0f8a 0x1a2445f8001066a)) (q (w 0x248a132c0dd0096 0x1c14330427f81b2 0x28fc33183551842 0x2bb423683b50c06) (w 0x27843cc815b114a 0x1da43b187610e66 0x145c057858b1186 0x23cc2a6826509fa))) (q (q (w 0x1afc34587c503e2 0x469383350d0a 0x6446d88bf11fa 0x1a2406e890f0096) (w 0xd7c14f857e83e3 0x207c1aa82851876 0x56c13f8a3f114a 0x1d8439986ff0f32)) (q (w 0x230c2a6858b0ed2 0x143c28b80af11e6 0xcd434587c509fa 0x11b4301801911b6) (w 0x243c34286bf0d4e 0x4693868901ba 0x1a541ef892882b7 0x7c4368815b01f2)))) (q (q (q (w 0x12c000868b0f8a 0x30c43d5873482b7 0x99603d860e83e3 0x12c60680631209) (w 0x65c2fc825080c7 0x1bfc03d827f0f7e 0x7c440f801911b6 0x19c427883df07aa)) (q (w 0x196457f88bf11fa 0x1f1402586d102b6 0x1afc46186890d16 0x1c1c0fb42978d0a) (w 0x1e846cb86b706c2 0xa5457182970eee 0x18c39a826901c2 0x23ec19a81f1103e))) (q (q (w 0x13d4368866b1082 0x1a9c236860315fe 0xf5469380dd121e 0x1a2445f88fd0ce2) (w 0x8f4113820d1646 0x196427883df0bae 0x12c34286bf02b6 0x18e000868b0f8a)) (q (w 0x266458c854d11e5 0x23f42e4806308d2 0x12c00c88db117e 0x180c0ad86710cd6) (w 0x1a1435f86a708da 0x349c34480dd121e 0xcbc46140638002 0x16340df81bb114a))))))) (q (q (q (q (q (q (w 0x23cc307854d14e2 0x23f423489990906 0x3e920fbc689117e 0x1bfc4918251065e) (w 0x23cc2a68b8f0f42 0x6446d80011a4e 0x56c33580dd121e 0x1e22113c689103e)) (q (w 0x1ffc0cb8b8f0dee 0x2e0463d8a910a92 0x7dc0f8881f044e 0xf7c1ea80630d3a) (w 0x13c457f860301a6 0x1a9c32c846d09ea 0x349c34587c50da2 0x236c45f88fd0002))) (q (q (w 0x374487804b0032 0x56c338866b0d12 0x207a031c6850d7e 0x1ffc7be88c317ea) (w 0x22940ef832f03a6 0x1e8439986ff17be 0x15240cb831b0d6a 0x23f45c085a10d3a)) (q (w 0x243c0258019117e 0x19c4335868901ba 0x7c634286bf02b6 0x207c72381cf1791) (w 0x230c71e827f058e 0x2294498832f065a 0x19cc0008bdf0b1a 0x153434286bf02b6)))) (q (q (q (w 0x374487801911b6 0x10a0fbc31b0d12 0x230c5a681bb0362 0x33b439a40438d12) (w 0x13e425583e5015a 0x30c402180e5170a 0x1a1435f868b0f8a 0x243c025801911b6)) (q (w 0x56c335868901ba 0xcbc3f040ad832e 0x1a740fb80ad0472 0x1e8437f873300c6) (w 0x153435a879f12e6 0x6446d81f111e6 0x374487815b0cd6 0x312c59040ad8d12))) (q (q (w 0x18c44c689ed0e6a 0x2b4300860308da 0x4693868b0f8a 0x243c02588bf11fa) (w 0x56c338868901ba 0x2b603186850d7e 0x175c20d820d0ea5 0x27b439a8c4b07aa)) (q (w 0x11b4318898d1cca 0x1a2c3e286010c06 0x23f40008d27066a 0x374487804b117e) (w 0x1a1435f86710d12 0x7c60ad80ad00c6 0x16cc6db881d0769 0x24c44bf86f10956))))) (q (q (q (q (w 0x7c435a8b190f2e 0xcd434587c5103e 0x22fc47e80011a4e 0x1afc338866b0096) (w 0x1a3c2e480630d0a 0x236c2a6815b015a 0x1a2406e890f0032 0x278460f8cb083ef)) (q (w 0x1ad458c879d1262 0x19ac0008d2703e2 0x56c056868f0b92 0x243c00c88db0a9a) (w 0x89e0fb868901ba 0x2b8c31a8bcf1fbd 0x23f46938b3f054e 0x1afc6188689117e))) (q (q (w 0x8e634587c50d0a 0x18c458d89ed0e69 0xd7411c860308da 0x7dc6188227114a) (w 0x1a1435f868b0f8a 0x243c02580011a4e 0x2b4347868901ba 0xacc06140ad82b6)) (q (w 0x229430782851efa 0x74c0e881c705de 0x469383351862 0x374487801911b6) (w 0x2e042a480630ce6 0x23f445f804b0ce2 0x2b447985a1032e 0x1a2c3e2815b0d12)))) (q (q (q (w 0x248a061c6850d7e 0xd7403c89f50626 0x19ac34480dd121e 0x6446d813102b6) (w 0x1e8437f827e80f3 0x7c40f286b51186 0x30c40f8079114a 0x2e042d08549032e)) (q (w 0x22fc47e80ad11e6 0x243c025801911b6 0x19c4335868901ba 0x1e634286bf02b6) (w 0x4c40d48c5d1109 0x434587c5103e 0x1534241860f08d2 0x19c403c899911e6))) (q (q (w 0x22fc34286bf02b6 0x6446d804b11fa 0x2b634480dd121e 0x1e645c78aef08d9) (w 0x4693858d0ec2 0x153423480630cd6 0x19c403c899911e6 0x22fc34286bf02b6)) (q (w 0x6446d804b11fa 0x18e34480dd121e 0x6fc02186211149 0x23cc30780ad00c6) (w 0x1f1403c89990906 0x1a2445f88fd0d16 0x1afc0ad86710096 0x2bb423640438d0a)))))) (q (q (q (q (q (w 0x162c3b08799171e 0x143c05788f30a9a 0x56c335804309fa 0x236c02580dd121e) (w 0x1f143448d270032 0x434286bf0d16 0x10e03e8e848033 0x4201fc1cf007d)) (q (w 0x37fa008c37b06fe 0x7145a4404b8742 0x18e0758193032a 0xeca03cc1c51a95) (w 0x12c14c89c704ae 0x1acc3178ddf144a 0x2dbc1208af68097 0x18bc6ef83ad1502))) (q (q (w 0x12e359880f0096 0xb6203ec25719c1 0x1acc4e38a251b02 0x343a056c04b0c5e) (w 0x343a057c52900c6 0x1bac24a8ac3009e 0x30c6378d0e8187 0x88c0048d75015e)) (q (w 0x9e4327804b1a6e 0x2b46ef83b319c2 0x338412c8a0b0c5e 0x12c3178ddf0766) (w 0x774246404b815a 0x2f0c4118dc8815b 0x9843198060815f 0x1a944dc40618d5e)))) (q (q (q (w 0x167455c8a668187 0x56e41385a081bb 0x29aa0f8c5231c31 0x7de740855b1a06) (w 0x472113c7330c19 0x7942f4423982ea 0x9063528e70847b 0x18bc328849f0535)) (q (w 0x9e60f28f7a84a3 0x2d0a13fc2c304a1 0x18043ad864f0e66 0x1544551812b0a66) (w 0xf2c0f9429586ba 0x362425a821283e7 0x3fd214bca3b0b36 0xa6e26f84d31bea))) (q (q (w 0x1672157ce4514d5 0x2ddc5ef42b18ae6 0x382400b42bf86ba 0x5a165c9090b56) (w 0x13dc25142af855e 0x121a16cc4491f92 0x1a7c337896707fa 0x12d439c42e59ce6)) (q (w 0x2d046a587cc85d7 0x1f3c34587d91ee2 0xe3c3e481971e7a 0x15aa179c3150fba) (w 0x14dc35f42fb97a6 0xc3e66d86be85ff 0x1afa18ac197129d 0xee441f431787ce))))) (q (q (q (q (w 0x279c2324323877a 0x16e728805a8653 0x3b7a196c6ab0d7d 0x19a435f435f8b7a) (w 0xde63ca86be86c3 0x3721c7c37d0cf5 0xe4e0f38b5b183a 0xe7634f86771e49)) (q (w 0x55654981551cc1 0xf0c1dec50f0fbd 0xb3c70e43c38776 0xf1e5e98c54859f) (w 0xf9e4358dc31aa9 0x1ac421880bd0e21 0x204c00b8d9487fb 0x148c44d841b9cd2))) (q (q (w 0x106e288841a883f 0x11160cb8811102a 0x6743f9841b0fed 0x6c3fe8197088a) (w 0x106a222c5a501f6 0x225c20f44878ee2 0x6c3fe8197088a 0x121a20fc5a501f6)) (q (w 0xbcc3e9444589c6 0x121e645880885e7 0x2c613e827b0161 0x9ee3d481a30f49) (w 0x9ec0dc81a70f95 0x109c2b1854084f7 0x86c03f8e2a891b 0x34a416388fe8437)))) (q (q (q (w 0x143c07b888a892b 0xf1a07bc1e709c6 0xe3c6c18d0f0c2e 0x85e19382170d4a) (w 0x1afa1c7c4bb0d7d 0xba435f43c78d52 0x125e33186be85d3 0x1afa24fc6610d7d)) (q (w 0x199c35f44af8cca 0x134635386be8977 0x1afa272c94d0d7d 0x195426344f78cb6) (w 0x142e34f86be898f 0x1afa299c66f0d7d 0x12e435f44b5896a 0x12fe25f86be8973))) (q (q (w 0x1afa29bc65d0d7d 0x19c435f453f8cb2 0xbb617686be8a83 0x1afa2a2c9ab0d7d) (w 0x19542d6455b9496 0x15fe42c86be8ad7 0x1afa2c3cacf0d7d 0x19d435f4589963a)) (q (w 0x16e65a586be8b5b 0x1afa2dec6551725 0x258c35f43bf877e 0x182e61586be8b9f) (w 0x1afa30acb2f0d7d 0x2fdc35f464f922e 0x100632a84008cb3 0x1afa32dc6551789)))))))) (q (q (q (q (q (q (q (w 0x2ccc35f465d9806 0x130626086be8cc3 0x1afa331cc890d7d 0x2bb435f466598a6) (w 0x19a666f86be8ccf 0x1afa337ccdd0d7d 0x195467a4671995e 0x19d632a8bb48ce7)) (q (w 0x1afa33bcd010d7d 0x10435f468f97da 0x1a5665386be8083 0x1afa34dc9c90d7d) (w 0x382c35f469f9a82 0x1aa670486be8d4f 0x1afa355cd5f0d7d 0x89435f46b595d6))) (q (q (w 0x1ade66986be844b 0x1afa35cce1f0d7d 0x390c35f46d997de 0x1bae72286be8dbb) (w 0x1afa376cdab0d7d 0x212c35f46ef8e7a 0x1bfe74286be8def 0x1afa380c9b70d7d)) (q (w 0x195417147039402 0x1c1679986be85c7 0x3f221e9c3d30d7d 0x11fc35f47078caa) (w 0x17fe2ff86be88ff 0x1afa388cfb30d7d 0x16cc35f4017802e 0x1c5e7c486be8b67)))) (q (q (q (w 0x1afa1c2c3850d7d 0x30c435f4719a00e 0x197e32f86be8e3f 0x1afa137c26f0d7d) (w 0x3c9c35f427184e2 0x1c8e39186be8e6f 0x1afa39cc9d30d7d 0x7ac35f467f8cfe)) (q (w 0x97612e86be83d7 0x1afa39ec7d70d7d 0x195442d47439016 0x1d563bf86be8ea7) (w 0x1afa3b5c6551889 0x195442b44c98992 0x1dfe61486be8eef 0x1afa1f8c3f10d7d))) (q (q (w 0x227435f4305860a 0x1e3e4b386be8f1b 0x1afa3cac97b0d7d 0x192435f434f869e) (w 0x1e7649086be8c93 0x1afa3cfc8ed0d7d 0x255c35f40438086 0x17602e86be8f4b)) (q (w 0x1afa3d4c8210d7d 0x18ec35f4407880e 0x1ef655086be8c77 0x1afa17ac2f50d7d) (w 0xa5c35f404f809e 0xa6e14d86be852f 0x1afa165c2cb0d7d 0x195416c42af855e))))) (q (q (q (q (w 0xb9617286be85b3 0x1afa17dc2fb0d7d 0x106c35f439d873a 0x107e20f86be8837) (w 0x1afa32acef30d7d 0x1fec6ca4445888a 0xd240138ccc8d7f 0xd2607580050da6)) (q (w 0x1f2646d89e315b5 0x16ec29b85c11c01 0x16ac36886ef0cee 0x1f2425a82910c6a) (w 0x65c08f831105be 0x13f410f80eb0326 0x14529876b0956 0x9c4588c5f029a))) (q (q (w 0x9c458850f0006 0x1dd42f040278006 0x34a42098fa8843f 0xa461eb88db08da) (w 0x29425585c189f2 0x243400b8abb0a1e 0x3ac0c9811f03a2 0x53431986350c5e)) (q (w 0x145c2e0467798be 0x170642f811f03de 0x11540038bd30ba9 0x1bc311860b0ce2) (w 0x14602875313ba 0x18bc2d586d10012 0x18cc0018635086a 0x1bc148802880df)))) (q (q (q (w 0x47c188857d0b82 0x53431980eb0326 0x217c252802718be 0x12ac33b86350c5e) (w 0x14f470a88d88053 0xdc410b89b51c06 0x129c07c406f8012 0x7bc28b83cd157a)) (q (w 0x534188800500de 0x1b44075819318be 0xa433b80270c5e 0x10429e8fbc8053) (w 0x24343388ebb06c2 0xa457f851703de 0x3ac0c9831118be 0xa633b85ab0da2))) (q (q (w 0x10634684c309e9 0x1ddc122869115fd 0x146b1869b0082 0x1a7c33583948083) (w 0x349c2368d291182 0x18bc4f1890d11b6 0x102037c6350c66 0x1c27d802d07c6)) (q (w 0x358c34d867b0eee 0xa3c12b834500de 0x1b4408f8009000a 0x18d4319862f0b56) (w 0x152c3e38006805b 0xa4c1a682bd056e 0x317c0a68311005a 0x19dc013862f0da2)))))) (q (q (q (q (q (w 0x2b740c981cf1fda 0x1a5a016c0eb0052 0x152c1af80071ac2 0xd1c14982bd056e) (w 0x18bc62f8fed005a 0xa40e78add004e 0x9e1a480eb0326 0x7fc161859900c1)) (q (w 0x5140a4829903fa 0xa619182610c66 0x16dc325856b0c75 0xa464186330646) (w 0x182016c2610d5e 0xa45d9802d143e 0x8da014c02704c2 0xa431782c31bbe))) (q (q (w 0x377c03e83b2805b 0xb44e3862f0586 0xc0c061402d8482 0x1a945d98371136a) (w 0xf141a84041805a 0x36c2030c32d0d2a 0x33940ca8635133a 0x19d41fe406f804e)) (q (w 0xa452d86b10ce6 0x168438382ae80fb 0x2c9c72883b70b3a 0x30e0e98a9d0a1e) (w 0x1d1400e83ef1a91 0x1634301875f1d82 0x21bc43d887910fe 0x219c414887110d6)))) (q (q (q (w 0x1f44f186810d0a 0x217c0e281970052 0x1040618191039e 0x160c457401d805a) (w 0x156c1c781fd0842 0xcb401386c91472 0x13f45d482de80fb 0xa4c67385450cd6)) (q (w 0xdb41cf83a1078a 0x2304013806106aa 0xed43cf807d13c6 0x7419681c5009e) (w 0xb40618191032e 0x22fa00ec0410052 0x74016c8690d12 0x1a1464c401d80de))) (q (q (w 0x19c2020c01d004e 0x35441d2406183fe 0xd840c58343068e 0x7fc1dd88e11382) (w 0x524020832d00c2 0x186013801d028a 0x232433585510729 0xf140fe8599092e)) (q (w 0xcb47388ff900c2 0x1d9c7ce88350082 0x52445489bd03fe 0xa400e811f028a) (w 0x184464c401d804e 0xa60a48027028a 0x342020c38f0861 0x43426e816d0616))))) (q (q (q (q (w 0x1a5425f84f5017e 0x1860748cf705da 0x9c34486850e6a 0x285c415406f8052) (w 0x1be014802700de 0x28c23a86c30595 0xe3c4578ebb02e2 0x26fc007801d004e)) (q (w 0xd441a986750322 0x1f6014806f04be 0x281c30188c70501 0x11b446088db1a4e) (w 0xb7a051c197053e 0x1a7433584fd1f32 0x32b446088db19ce 0x3469880a30526))) (q (q (w 0x39c4216885f07a2 0x5bc1ba8059138a 0x7423a8f71038e 0x1f46418191032e) (w 0x97c1a8835506a6 0x9c014806f1cca 0x34698867e803b 0x271436985bb0b56)) (q (w 0x1f46418675001e 0xd4400e8377137e 0x76014806f04be 0x7436880270461) (w 0x230a00ec06f04be 0x14c0c0402796d6 0x1be5a08f768053 0x1f61c181591305)))) (q (q (q (w 0x3dc468f8dcd0539 0xe0c74d8cbc8147 0x30e2768652817f 0x6bc3d78ab910c9) (w 0x1fa43d740d1835a 0x218c3f88864821b 0x221a0acc36306d2 0x2f6c432416d8a1e)) (q (w 0x6060d281ab0f9e 0x21947a88cab1c8d 0x62e0d281bd1012 0x20aa0d5c1730129) (w 0x7be5a080791ee2 0xe0c1d58e751b85 0x202443287af0fda 0x6940de81bb0362))) (q (q (w 0xe4c3d74231832e 0x1fb40d781ad10ca 0x1f3c11888710ae6 0x370a118c86910ea) (w 0x32f465883a906fa 0x125442942379e9a 0xe044d283ab0483 0x1f8c01c8953190a)) (q (w 0x8dc3d781b510e2 0x8c40cb886910ea 0x43608688708073 0x21a443a81b70366) (w 0x67c0cd810c84c3 0x2022086c86910ea 0x984432810d0072 0xcbc57340398462))))))) (q (q (q (q (q (q (w 0x6a40df880910ca 0x1fb42b988710462 0x31c41542818072 0x3732147cced0d8a) (w 0x2e1c14782919ee2 0x1b12147c86910ea 0xa3c47580e302d2 0x5a643a8869170e)) (q (w 0x37320b5c16b11d5 0xa3e0c6809700be 0x5a448c816b18c6 0x21d44348b87006e) (w 0x32f46e18bf882d3 0x21941c183a9064a 0x1ebc01b816902a6 0x1fb45c385730502))) (q (q (w 0x21a443a82310072 0x43c5fc4039832e 0xc9405f8cbd1b86 0x54c43283830752) (w 0x21d43f48039032e 0x347c63140bf90d2 0x5a66e68192821f 0x28e0cb80a3017d)) (q (w 0x43443282371011 0x65c05187ed04c2 0x21941c988708147 0x21d43f681af0362) (w 0x2fe05187cf10d2 0x60c35084530c49 0xc2418386cb0d9e 0x2b9c7238b971b86)))) (q (q (q (w 0x21c2086c3831e9a 0x43443281bd1092 0xe40cb886910ea 0x43605f80a30f9e) (w 0xe0c3a385a90755 0x68c4388865167a 0x2fc0868809034a 0x21a443a80a30f9e)) (q (w 0x3532051c039032e 0x16741d48acb0222 0x6a41c187cf10e2 0x21d440483af0342) (w 0x1ebc01c819710d2 0x1a442d440bf8146 0x6ec438838311ae 0x1ebc01c819700fa))) (q (q (w 0xe0c61d8ae70146 0x148c3b7407d817e 0x6fc0dc88710f9e 0x1ebc05f807d10ca) (w 0xf9c429407d8146 0x321470d82a5017f 0x254c2858991197a 0x21c4432823d121a)) (q (w 0x6b40da81b30f9e 0x28c3d7807d0fda 0x65c43488750072 0x34429187ce8073) (w 0x148c2d1407d964e 0x66c3e787af0926 0x65c03e88090332 0x1884687407d8fda))))) (q (q (q (q (w 0x1f3c0cf88090147 0x34643887ed0362 0x374438407d80fa 0x21d405187cf0362) (w 0x4363f6819710d2 0x1f3c4388acb1fe1 0x4343d781ad036a 0x1f43f6886910ea)) (q (w 0x21c46ca87ae80fb 0x6640cf819b0f9e 0x21a443a807d1012 0x32f408e407d8fda) (w 0x2812086c2c70122 0x21a42f683d509be 0x148c593416b90ea 0x5ae068807d02d6))) (q (q (w 0xb346e185d70e79 0x2c9c0b683c905a6 0xf3c228860701a2 0x1f40cb886910ea) (w 0xfc0aa41b581a2 0x126465a8c8514d6 0x21a443a8e8b1ada 0x6d40b580d100fa)) (q (w 0xfe72381971502 0x2564535800302a9 0x3a2c07b87b10932 0x5ac0da803f1b86) (w 0x1f40cb886910ea 0x240c01e403f81a2 0xcbc2d089d7080a 0x1f3c07bc1f10a46)))) (q (q (q (w 0x34401f87af035a 0xfe0cb87ed00fa 0x1384086832f1c35 0x21d428885a11ae6) (w 0x1f4687819710d2 0x6643e7819b0f5e 0xfc40487ed01a2 0x2444b78d0e807f)) (q (w 0x16846ca8d5b09c2 0x1f3c43486bf0a46 0xe40ce8809035e 0x21c40d987af032e) (w 0x1fb401f8865036e 0x13454e407d90ea 0x365477b8dcd012a 0x21a435f85231ab6))) (q (q (w 0xe40d787cf10ea 0x1ebc0cb819d1012 0x21940db88710366 0x1f603e87ed007e) (w 0x1f3c03e81071a7d 0x21c40ce8809035e 0x1fb401f8865036e 0x2cd424e80f880fb)) (q (w 0x365421784d909be 0x6dc438819710d2 0x1f3c0d987af10ea 0x1fb401f8865035e) (w 0x356c0848adc8123 0x21c435f81970122 0x6cc3d78869036e 0x20240d787cf10ea)))))) (q (q (q (q (q (w 0x1fb401f8865033a 0x24ec6b940918072 0x1f4048875d1232 0x21c43e787af1b2a) (w 0x21940db81af0366 0x21a443a87ed007e 0x8e42d1403f832e 0x2ebc6e1407d9596)) (q (w 0x4546e6815310ca 0x2192048c03f032e 0x5946e1828f02a6 0x17c03e80910192) (w 0x21d404b809d00d6 0x1f601f819710d2 0x20ac43288eb02a5 0x5cc0b280c7074a))) (q (q (w 0x24601f805f032e 0x37340a983ad10c9 0x17c0cb8091022a 0x35ca047c08f007e) (w 0x11340478acb1dfe 0xfc0cb886910ea 0x2461bd8dc2811f 0x21940a985f71b99)) (q (w 0x45448c80930122 0x65c4348875023a 0x43c57e4091807e 0x3246e1886502a6) (w 0x23c04a8e6d0122 0x65c434887500fa 0x16c40c1407d807e 0xc941958dc31956)))) (q (q (q (w 0xfc0cb886910ea 0x54a047c1110216 0x21d4424409195ba 0x24e01f819710d2) (w 0x219403e810b0122 0x2760c981528123 0x24465e8069011d 0x20aa047c07d007e)) (q (w 0x45c063816511d6 0x17c04781971b9a 0x39b40a94091807e 0x1a465e88650122) (w 0x1f401f886910ea 0x24c14881528123 0x370c04a40d1807e 0x4260cb8325012b))) (q (q (w 0x2192085caa51b99 0x24403e810901a2 0x25c6b9809c80fb 0x32c048886910ea) (w 0x23c0cb807d022e 0x254432409d807e 0x24403e8211013a 0x39b203ec197011e)) (q (w 0x23e43a803f10d2 0x54c048cc630321 0xfc0cb8cab10ca 0x23c03e80350056) (w 0x3fc20a8dcc812b 0xfc0cb8c63031a 0x1f604a807d0056 0x65c43881811011))))) (q (q (q (q (w 0x1f6047807d012a 0x2a9411d8dcd0229 0x32ac1528dc5193a 0x1f401f81970752) (w 0x6a43728870811f 0x9f40368c3b1012 0x23c65e837f0306 0xfc0cb886910ea)) (q (w 0x3fc2047c07d0f5e 0xebc0df88710a46 0x1f43d7808f10ca 0x10140858116811f) (w 0x21c463c85211cba 0x21d443283af037e 0x1ebc01f819710d2 0x31a204ac08f00fa))) (q (q (w 0x101408e8cbd018a 0x25401f81970946 0x21a448c807d0f5e 0x21ac047844910ea) (w 0x4744ea8cbc813b 0x27428d84a1080a 0x25403e803f032e 0x112443a88691232)) (q (w 0x36fc64e409d811e 0x20245d789d5190a 0x65c4b488710352 0x2b7c40440c5807e) (w 0x21c425481a90b2e 0x314224803f0072 0x1ebc43a88691232 0x21a443a809d1a2e)))) (q (q (q (w 0x254047807d007e 0x3162b88278813b 0x2022048c9470121 0x31443881a90b4e) (w 0xfc0478095013a 0x1f43d7887510d2 0x21c40d4880902d2 0x23c04a809d018a)) (q (w 0xfc0cb886910ea 0x5a2047c07d0f5e 0xfc0cb8aa5032e 0x2c1a04ac07d090e) (w 0x32c43a88691332 0x27604a803f011e 0x266404e896518f1 0x32c0cb886910ea))) (q (q (w 0x23e04a803f011e 0x21c40d480911011 0x65c03e87af011e 0x148c32a407d807e) (w 0x24617084ae811f 0x25661d8d6d1955 0x20240dc8865032e 0x1f43e787af0342)) (q (w 0xaec05f409d807e 0x315c63c80b1190a 0x27428f8e8f0a32 0x24c3d781b910ca) (w 0xfc0cb886910ea 0x3fea049c07d0f9e 0x268c120409d8802 0x83c2ce85791d1a))))))))) (q (q (q (q (q (q (q (q (w 0x21d403e88690b42 0xfc0498a79190a 0x25443240b1832e 0x21d42f887af0372) (w 0x1f3c01f819710d2 0x18a4642409580fa 0x68443287af194a 0x2c404a88090346)) (q (w 0x1f3c01f81970126 0x370c0c5409380fa 0x6f443281bb0f5e 0x1f43e7809310e2) (w 0x12ac24f4093807e 0x219473a8808812b 0xfc43881bd034a 0x2c6049807d0f9e))) (q (q (w 0x2fe0498e75007d 0x21940dc88490f5d 0x65c4348875017e 0x2c403e87cf007e) (w 0x4e41e3895c8163 0x21941bd8314817f 0x1f3c05888090346 0xfe01f809300fa)) (q (w 0x212203ec1dd1cd5 0x24e43a886903ba 0x2c60ef8dc711ad 0x31e42b884851b91) (w 0x322a058c1df0162 0x71c05f40c58126 0x3462878d0e817f 0x1674746801710d9)))) (q (q (q (w 0x71c43480bf01a2 0x1dbc04e40bf90ea 0x71c74780bf02da 0x167204ec86910ea) (w 0x31440440bf9a32 0xd7438440c5813a 0x14cc43f860317c2 0x264a084c03f0cd6)) (q (w 0x47c098886f078e 0x21bc5b389228217 0x2e0463c855f07be 0x1cac28783d3123a) (w 0x21d41598be11a1e 0x274404803f10d2 0x21ec04987af121a 0x181462b80be821b))) (q (q (w 0x2c4c687410f83be 0x43443f8573109a 0x21a443a810f10ca 0x2744048c8b10c6) (w 0x157c00b410d8126 0xae42e885788223 0x54e28d8c7b0273 0x21fc03a843b10f1)) (q (w 0x14642ca825d0216 0x3a3c0a9851f14ce 0x43c245862d10ca 0x24c3d7810d018a) (w 0x202401f886910ea 0x316431890d013a 0x243419689c5155d 0x2744048093018a))))) (q (q (q (q (w 0x27440480931916 0x2761b7834e8127 0xddc44640c583b6 0x1a24342861f0d56) (w 0x9646a140018002 0xe634280388217 0x32086c01311f1 0x520a9c3250656)) (q (w 0x20c20b2c83d0352 0x5a66a58f711682 0x1faa0b5c0e9199d 0x379444f416d837a) (w 0x20620b6c2f302da 0x1acc32341819e82 0x1c4405a86ec8317 0x2d61e38669061e))) (q (q (w 0x2ad443a886917a5 0x2620c6c38f078e 0x11cc43d87af05a2 0x16320cdc87508e2) (w 0x67601f819b139a 0x74c0ac89f510c9 0x3a2c18d81051ae2 0x15743f6887f111e)) (q (w 0x1440ce88710126 0x20ac1eb83ff10d6 0x634353864f0cca 0xf542a4840f0dd6) (w 0x15fc2a1855b156a 0xf1c434803f0dba 0x1aa4335866f071e 0xed405a830f05da)))) (q (q (q (w 0xe3c391415990ea 0x21fc497885c831b 0x1fb408f8809031a 0xfc6c78543115e) (w 0xe3c27d80d3078e 0x193c287887109fa 0x5620c6c875016a 0x2f4c353882b1c1e)) (q (w 0xf1c43486ed156a 0x2d418782ed071e 0x370c0f4415990ea 0x8464580970132) (w 0x62406984fb14ca 0x53448e8809007e 0x132427e858b0ebe 0x1a3c22484510d4e))) (q (q (w 0x47c0a181510b06 0x19bc1c7803f02b2 0x15242c28875016a 0x384a0cec3c70b9e) (w 0x162c2b287691762 0x13f42878871033a 0x53434788090d4e 0x2d41c7803f02a2)) (q (w 0x56408f854910ea 0x111c0cd8ae082b3 0x24dc1ea886b10e2 0x8427e86630a1e) (w 0x1a3c35383e307ca 0x634207815107ae 0x2d40ac87170a86 0x21a401f830f0cde)))))) (q (q (q (q (q (w 0x5661c783c710ea 0x1c5c43a88691265 0x6360ac83b50d4e 0x136c1ea841907d1) (w 0x13ec3de84af07f6 0x63441580b30172 0x21a438b854300aa 0x2e61c783c710ea)) (q (w 0x2ea419d866b0121 0x21fc01f886306c6 0x214c4a083b48123 0x5340ff8a531d6e) (w 0x47c04884c102a2 0x158461287ed0f2a 0x5641c783c70ac6 0x372c3b486e70a92))) (q (q (w 0x21d405c8a4f10e2 0xfc27e886b10d2 0x1da048c87b0a26 0x2460ac80911ab2) (w 0x21a443a8919104d 0x24439380910172 0x25c4404409182b2 0x20ac65d814b08d2)) (q (w 0x1e9c4c78631023e 0x199453583b510e2 0xe3c43a8869007e 0x1a9c05c854902b2) (w 0x63604887bd01a6 0x15744ad8eed10e1 0x1e643af8c6d10fe 0x1e2430086f9123a)))) (q (q (q (w 0x218c40487ed0bf6 0x383c0a5879d0d72 0xfc29d80b31056 0x1a9c05c8549078e) (w 0x22dc43587bd01a6 0xe3c048818d0426 0x20c36f850c8337 0x11642c5846b010e)) (q (w 0x1bec48e87490ebe 0x35ec2818b68833b 0x1d7c3cb858d0b16 0x2154093887a8347) (w 0x15a443f81a30e8a 0x18ec43187890fda 0x21cc0ce808910a6 0x152401f88671052))) (q (q (w 0x176406983d70172 0xfa41f6886b0426 0x17ac207818d0c9e 0x202407087cf0142) (w 0x19ac0ac81ff01d2 0x156c2158cd1095e 0x1a9c3de88690336 0x2861e3838f0122)) (q (w 0x218c3c4836316a1 0x21fc04488530c76 0x21c4049855d0fda 0x12bc404866b0142) (w 0x10ac0ff8cd101d2 0x21a401f819b0ab6 0x15240ac838f078e 0x1ef406986a70172))))) (q (q (q (q (w 0xed40c6886b0122 0x52c75b40a182b2 0x17bc3ca80b31056 0x2842d58853076a) (w 0x24435387bd031a 0x249a048c1590172 0x180c32140a18902 0x1e643b189e116e2)) (q (w 0xc408a40b38ec2 0xea418688b88063 0x241c52888aa8173 0x1ccc3cb82be824f) (w 0x6362a48d7a82b3 0x16320cdc36f0755 0x24fc22f419d9302 0x11820d1c5f303e6))) (q (q (w 0x135407c41a98906 0x14d20d9c4830912 0x20ca0dac9230262 0x11920dbc1970b42) (w 0x6d444441bb8906 0x17cc0d441bf91be 0x77e0ea84cc8353 0x7a626283cb07d5)) (q (w 0x49e09389071101 0x163204ec5f30139 0x1ec3af87bb1d8a 0x11a4207819c83e3) (w 0x6760128a0908ce 0x18c427783bb0375 0x6ee2f98d0f096a 0x119c0f9c4290c99)))) (q (q (q (w 0x18c427780b701ce 0x15340ce420f9a1e 0x8de31883788463 0x8dc46d82311181) (w 0x6ec58b84ab05be 0x2dc10780ed0c62 0x39c416185f48377 0x6fc2b78970841f)) (q (w 0x7b403889e31afe 0x34c6b48157041e 0x3b40018b170956 0x2dc3bb8787081e) (w 0x205c6cc819c80e3 0x8c451541579032 0x2b8c0ab8ecf1d5e 0x11a44f3878700e2))) (q (q (w 0x3b458b89ed08ce 0x2dc3bb86310956 0x16f426984d7079e 0x343c27584ef0376) (w 0x55e2148fac80e3 0x7c20bdc1d702f5 0x3d94232891d08d2 0x1534371419d8c62)) (q (w 0x12b441e88c9105a 0x18c45ca819d15c6 0x6740ab8838833b 0x361c2de86310652) (w 0x6763188a1a82af 0x6740dfc1650e51 0x55c3c38328833b 0x34c03880e7033a))))))) (q (q (q (q (q (q (w 0x134c05b87770c62 0x13ac27781bb0b7a 0x82c17140719a1e 0xeec07382070412) (w 0x17cc68781bb016e 0x18c41188f6882af 0x6ec2558e2d09d2 0x2af405b815701da)) (q (w 0x55c07689ed091e 0x6ec2de80b70c62 0x1c468784eb09de 0x55e342803e80e3) (w 0x13bc50d81bb00e2 0x13bc50e86311a1e 0x20dc68740719a1e 0x21bc0da8862833b))) (q (q (w 0x183c4ce8ea08377 0x361c09f81df03db 0x77e05b800301da 0x2ee429b8a571995) (w 0xdc04b809903c2 0x15c02883d51c0a 0xeec24181a9083a 0xde0f685f3065a)) (q (w 0x361c038819d03be 0x13bc48684b50346 0xc07683bb1a1e 0x68c01b4099816e) (w 0x3ba201bc3bb096a 0x3fc01b81ed0906 0x13bc1dd809901fa 0x12d46c3819d00e2)))) (q (q (q (w 0xc0768d0f121a 0x29a201bc5f3016e 0x6a402f81d51dca 0x7b42f983bb0906) (w 0x14cc07c4099896a 0xdc04c857d0bc6 0x68c6c3819d09d6 0x343c277890d096a)) (q (w 0x2dc00180ed0776 0x2665ae88da806f 0x12ac80781f911b5 0x236a0efc54901fb) (w 0x1ea446041ed833a 0x2b8c516854d03e3 0x7e60da840f14fa 0x22242a687a91125))) (q (q (w 0x7e420781a8841f 0x12ac0f6820f036a 0x77c07e83bb096a 0x6746c3890d006e) (w 0x34c68784eb09de 0x14477283d4806f 0xd3a07ec1a9083a 0x252c089836f027e)) (q (w 0x3f20efc5f3032e 0x403a07ec5f30906 0x3f40ef81ed8032 0x3b401b8197007e) (w 0x13bc05b83bb0006 0xde687890d096a 0x20aa07ec54903e1 0x285450441df83da))))) (q (q (q (q (w 0x24120f8c5f30c5a 0x1c40ce84ef118a 0x7e668780371b0e 0xd4c1a681611db9) (w 0x1a2407c81bb0a6e 0x14dc07c41618956 0x14d40c440f986a6 0x6d444680f9023e)) (q (w 0xf241d8816111ca 0x99c368840f0866 0x23440f88cc11bda 0x13ac25580d3003e) (w 0xdc6c38071033a 0x12d41dd81f90906 0x19342f98d0f121a 0x2f7207cc037016e))) (q (q (w 0x8ec16b80ed1b3e 0x111c1d8809b003e 0x118431684330792 0x13bc27580b708ca) (w 0x120c0388037033a 0x243425a83bb03f2 0x17cc07c81971a1e 0x1c40ce8037118a)) (q (w 0x3f9200fcd0f09de 0x17cc1dd84b31332 0x11843c88432806f 0x3e648684b480e3) (w 0xdc03881619332 0x13bc27585f30776 0x1192038c01f1a1e 0xeec038863102c2)))) (q (q (q (w 0x17cc00f8d0f09de 0x1684269899880e3 0x17cc1dd81e5047a 0x15bc1c6880082c3) (w 0x361c2eb8099041a 0x17fc04787010a6e 0x1bf434e819d098e 0x764082854909a6)) (q (w 0x1b44318862d032e 0x34c23285a10b36 0x3b40b084ef0956 0x7c05b80710006) (w 0x1672047cd0f09d6 0x12d42698753020a 0xeec04789990966 0x3b400f8d0f09d6))) (q (q (w 0x17cc05b80710006 0x167408286fc811f 0x12144cc8a6909aa 0x23c31a8a7d08ca) (w 0x7c038800301da 0xeec68784eb09de 0x343a00fc5f3016e 0x17cc1dd8999096a)) (q (w 0x13bc61b4071921a 0x167c5358c90811f 0x3c40e68e5d0b42 0x2662f980b70776) (w 0x1a6c3248a730cfd 0xed426384430b02 0x71c2698461006e 0x13bc2d0859b03a6)))))) (q (q (q (q (q (w 0x2dc1dd80e509d6 0x343c2f98071003e 0x2642778464806f 0x1c401b86311412) (w 0x1a0c25c4037803e 0x26617581a280e3 0x28520d1c03705bd 0xeec277846505d6)) (q (w 0x6d677a85f30c5a 0x14b42a6877b10fd 0x27ac46641bb8e9a 0x1ebc0dd87310736) (w 0x15c232886f091e 0x3ac277882b084e 0x7c05b84ab08ae 0x10ca0ddc62d081e))) (q (q (w 0x940f8889900e2 0x6ec3e280f11a2a 0x68c05b83bb036a 0xc743e640718c5a) (w 0x13bc34c899f1056 0xc6c68780eb09d6 0x1c600f80b700e2 0xeec27780990cf9)) (q (w 0x3bd40388865003e 0x1932038c07110ca 0x10a4687809981d6 0x1c600f80b700e2) (w 0x3ac078c0b70c99 0x1d942aa41b5803e 0x1ce446081bb949a 0x120c201860f0f5a)))) (q (q (q (w 0x7c62f9890d08d2 0x152430085891181 0x2784296863f149a 0x24343af876312fe) (w 0x16342aa80fc83f3 0x183c3d6847b03f2 0xd4409340fd921a 0x230430186e906aa)) (q (w 0x3dc42f187a91a76 0x1b4407e890d11b6 0xf5456b81f108ca 0x236c693890d096a) (w 0x15420e805708da 0x13bc0da84270852 0x12ac1dd80eb09d6 0x68c2078037003e))) (q (q (w 0x1c668785f300e2 0x3f61e784190989 0x22642328c1307a9 0x16f429f86d10776) (w 0x20dc2f984eb09de 0x17742df8284824f 0x278451783510c7a 0x14b4374875706aa)) (q (w 0xaa446089e30c06 0x349c3078ae30f52 0x73c2368ad711b6 0x7142f18191038a) (w 0x107402b819107aa 0x49c531864d00aa 0x2dc25583bb0b7a 0x13ac075840f006e))))) (q (q (q (q (w 0x7c038883709de 0x343c07c85f31a1e 0x2dc68780eb03e6 0x1a2c4154071803e) (w 0x38c05b842901f3 0x7c03880e50f8a 0x6440828698824f 0x15426284d51606)) (q (w 0x1c407280fd0866 0x49e09380b7003e 0x38c093842701f1 0x1c407287c5016e) (w 0x24341e34071803e 0x13bc01281e881c7 0x3e60ce8025816e 0x1e3c19981630d81))) (q (q (w 0x14cc38086490ce2 0x1c0434d89550be6 0xaa416f81bb1182 0x39425a81a90c1e) (w 0x11b446d8d0f1a4e 0x11843188469076a 0x2dc1dd84671f5a 0x2b8c0ce8b03006e)) (q (w 0x7c03880f914fa 0x3ac6874071921a 0x3452078c0f1003e 0x3c40388197011e) (w 0x39477a408f803e 0x1c401f801f011e 0x36c1038a82811f 0x3f407280eb02d6)))) (q (q (q (w 0x15421983c9088e 0x7c05b83bb0322 0x18c40388197006e 0x9423040db811e) (w 0x6ca012c19d01b6 0xb7c6a385f30776 0x94316803701ca 0x2c0c00f808f00e2)) (q (w 0x4d43264025833a 0x64468780eb004a 0x2dc00f8071032e 0x16412d8e54803f) (w 0x2744a5805f004b 0xde09f8197154a 0x17c0ea80c50049 0xa1a012c5f3027e))) (q (q (w 0x4fc686837500ca 0x349c6d1860e80bf 0x257c2e4806585be 0x5fc0bc85490202) (w 0x1c609f80590682 0x1c4033877f07a9 0xd84571809d1ca6 0x1c62f9813f076a)) (q (w 0x19c22a854900c9 0x1c8c3bf862307aa 0x17c3cd82450b92 0x40c0eb82db1ca6) (w 0x35c40128071020a 0x139401b82e915c6 0x16cc57f83b706c2 0x6ea012c5f3076a)))))))) (q (q (q (q (q (w 0x183c460805f88f6 0xb7c693846d11b6 0x2e1c066802880cb 0xed41a08065077e) (w 0xa62f9858f05d2 0xa402c816f06a1 0x64439f858f1ca6 0x4fc01b802501ca)) (q (w 0x1b442d9836109ca 0xed431a8ae3076e 0xf7c22d845d0c62 0x7c57f8a4109e2) (w 0x32945d7800c804b 0x243401240298be6 0xdbc46a82f0804b 0x145427840378be6))) (q (q (w 0x17cc007848d07be 0x16401286d280b3 0x17cc00780b1003e 0x218c21e887e804b) (w 0x202401f887110de 0x3b4531802480b3 0x246a012c00301e6 0x9f416381830592)) (q (w 0x2b241d5810102a6 0x12ea038c5f303ae 0x2434047c4d1076a 0x18a4006409d8cda) (w 0x1b445d7807106fe 0x3c05881d7004a 0x17cc00180f301da 0x137c065817a804b)))) (q (q (q (w 0x13c41ef809d07aa 0xde2f981d7006e 0xdc3e0890d0b65 0x14420e8055001e) (w 0x10a41da80ed00ae 0xc079801f004a 0xc07680f30a2e 0xde1528bfc804b)) (q (w 0xc076851701e5 0x15611d83ac80a3 0xc076810703ae 0x2762f98b9e80e3) (w 0x2b2205bc4c7002d 0x3b40838071013a 0x2a240a940718006 0x3b40eb8071023a))) (q (q (w 0x1c62f980510006 0xe9415a8f5917f9 0x3d7c0bf40cd83ae 0x229c477406780ce) (w 0x75c1d280cd001a 0x1c40648101004a 0x3262f9800301da 0x3b401281d7006d)) (q (w 0x28dc064809d0006 0x3fc064809d02e6 0xc07681d700e2 0x8ec1498bfc806f) (w 0x54c08e8035046a 0x75c1bf809d02ce 0xe92038c5f300a6 0x75c19588a711de))))) (q (w 0xad40a98ac88193 0x2ff42f9800311ba 0x14c01280710192 0xc0768051006e) (w 0x2b62f980ac819b 0x1c406480290199 0x3b40128051006e 0x258006)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139104395567159),(3,1026919682631073927),(6,1026919682631073931),(8,8412584596254762442899),(10,657604719695413264),(11,995415378846400626),(12,483383),(13,864778000343892001),(14,118210050777247),(15,14161666199),(17,91819959640199),(18,7121154867514808877195),(19,123709487833112),(22,195),(23,7674750846158937096327),(24,55616823422429918951276679),(28,16979484705),(29,16980517057),(31,442401),(32,619040749883779884720984244338),(33,9335070435773527834738),(34,869298093920854161),(35,128102769434758),(36,76472970819351583290286225),(37,72846414577299400697028699),(39,118211795861618),(42,869295894494969993),(44,623989487689348250317785317398),(45,8302030247448633000136),(46,596756016009274548366310129778),(47,309519165923789312967666040849),(48,7932942212246935855218),(49,8043748796172604792967),(50,623994323983093688968673624096),(51,61964384996721368115658891),(55,554662123266328911722218397792),(57,111611974221965),(58,309517350985362219609727647761),(59,15973703794),(60,968380033428332691),(62,8412728726287990104209),(69,13023964301730452537376),(71,1130537660982902898),(72,120410952581174),(73,15100780598),(74,1126034062428749907),(76,968361341193699466),(78,869298643206905995),(80,1085498366778532045),(81,12953313433),(82,8855428065509931876433),(84,52174511276858908223245567086349860904),(85,130853696258094),(86,1013428126678753425),(87,596756016009292566063220277408),(88,68917073721254764615311517),(89,874041282935375731036481249340),(90,8412733231538294440050),(91,66801195282514881545879698),(92,76171366409614750700011676),(95,68917073725758364242411677),(96,703177750965524787600633831443),(97,8154438276061863305367),(98,68915893003505767162191986),(103,995394484165582994),(104,1843417),(110,68917073743765615859204241),(113,2056411),(119,279803768724178326555627741209),(123,68010231683486170383327376),(125,864778000343957537),(132,606625077805141433188625072176),(133,932341891634405515),(134,564565645203929936007949082760),(135,8412728721340188074141),(136,8302030246898272804978),(137,1008893188419747873),(146,995399432169300122),(148,118208171548817),(151,122407096840658888262115334),(153,7969961829223145652376),(156,72846562254852375734386840),(163,75566497788542398319812755),(169,8412584594056007590027),(170,68010121003036021777203338),(171,942113),(172,1072180601350116065245481361440),(173,71939498995799473604124832),(174,13825605663),(176,8302007726701180100761),(178,67705232996282978609143839),(180,64986847074673984699244608),(181,8265109706363072757856),(182,1008911880117485601),(187,121508719665298),(192,8264852999535111446558),(197,9334921798840191492241),(198,12987503185538090393632),(205,869297544232173725),(206,1794259),(213,57128238951367436309504136),(219,7969930294128740073505),(223,67705675727151245697269793),(239,102264380407942),(245,1139543211977187442),(246,1523767),(247,64986883968162132118347830),(250,878307482668359705),(251,8892357587952800907424),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,16040943662),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(264,7969808679346279465096),(265,972895731106586830),(266,8892402616800571138193),(267,9335133471873183473845),(268,7195099482442398113937),(269,113259361722407),(270,20771479611373918284407259527203119136),(271,1562808451506716714),(272,67706967116343191293632608),(273,11275657350),(274,139103791677554),(275,130870832168244530724995101),(276,197919140020263),(278,37782289539703984942719001),(279,31738066224965565326655522),(281,309519165923766794971609792538),(293,123709488234656),(296,1085481873298555055),(297,163425616307353245215308726278),(298,8892357583004461793464),(305,1058449279075737739),(306,9664061471),(308,1053944578930204810),(309,619038936716429399465391292573),(311,579414578187675272741955616882),(312,1139542658999722098),(315,9335079445721024839840),(317,711652313672458273),(319,1085481873298694319),(321,37783211921946417352228890),(325,4612095886679368613917),(326,11142342363015744405542),(330,40047821101527098401009962182148096029),(331,596756016009297070213341659250),(333,121510330515570),(343,564568668145915997657375457394),(344,1139534415279685789),(351,940931151892014619635155951648),(359,1085491218207809689),(362,106114617516192),(364,594279229088765124254954029171),(366,8154447284910453022918),(367,1835104),(370,9335079440772282925170),(371,11289920815357093109778),(372,102816485367922),(374,102816350888050),(375,102266662445202),(377,1008911879848075288),(378,72846451533853886556225650),(379,13824811039),(381,619038936347426967295794561138),(382,63140865383266934065693321275441217602),(383,139103993348210),(386,1139531666500714610),(391,1017933926738837618),(395,8458383812525527414428616496734239),(406,16845856882),(411,240188176272918688670088126495),(415,942134),(421,19647221536763092773609498),(427,878288799226003489),(432,1126024165750882418),(441,1139535512979595432),(444,16980492402),(450,1139539909952118898),(451,1013428676904624273),(452,596758434119136660111943434392),(455,120410953375858),(456,37782916774041237999403034),(462,9335133493863415980146),(465,118208171581593),(474,1917155),(475,14497276099),(478,1013428127752896712),(479,1139534964968824946),(480,34458075608697675394416658),(481,123709488218307),(483,16846119026),(489,1080987620057194610),(492,86446239720617418101612566),(493,309519165923766780676683456544),(494,1621353597059530792),(499,7600927852064342982703),(501,117661167575174),(504,139102986281074),(507,968376734893449369),(508,5071166967464188801415526418202780),(515,9224344932586083532914),(516,4624936620792319960538468557439124),(518,65289669010057027776749704),(523,76472970819354333613318338),(525,564568667924460466239094005874),(527,864778000343646241),(529,16175194158),(540,1630361895557537869),(543,15200626076826045120544),(544,279807093454649707523289243680),(546,564568667961448529978687889522),(549,7600923336367873310753),(566,1917034),(567,1277980),(575,564568667924528046074779320434),(577,8412670175645416308881),(584,8892357587952331268290),(587,1126034062429274226),(589,75566534722573941461344395),(591,1126034062429536370),(599,1126034061355532402),(600,12470512451469814947858),(602,118211795902578),(603,118211795427475),(604,120410819158130),(605,1099002567986659442),(607,118211661160562),(608,986399381619105906),(612,986406526162886770),(615,58337496888945382551404692),(616,16846250098),(626,7158178972145177116786),(635,134705409843314),(639,12987070831177098764368),(645,16980598898),(646,123314123386405014953541657),(653,8892357587951122882713),(659,16913186940),(663,240188176272891670371462545434),(665,16980549746),(672,16443416690),(677,1080992018103337110),(685,986406529451376754),(688,9335079443522806939842),(689,8412710713539151020189),(693,1859699),(695,8043618172539943247899),(698,15975173134797290856473),(701,594280135930730812713012420802),(703,1017933926604423282),(707,15973441650),(708,139104060407922),(711,102815008792721),(712,27808651491859996669722653),(713,564559297937638673671957897362),(722,1008911880251736097),(725,16040878255),(726,9335133493865563725938),(727,132506252337354),(730,65289927079803932852248712),(732,1013430327111688306),(738,13825720367),(747,131957033337000),(749,7708172341677700124820318760296474),(754,1058448728715944075),(755,837768498281513018),(756,68917073743772762751893657),(760,68917073725751215067996305),(761,229),(764,8302007727250063229073),(773,1126024166086713458),(774,96718677764131256539545629),(775,1179664),(778,16175161458),(781,116561924391106),(782,129207314800841),(784,118210453299353),(787,130307833176253),(802,98967590600851),(804,139102717812850),(806,9799024774),(807,986407080079966322),(810,118759403757682),(811,940939013525403965817992208413),(812,76472970792330536691449970),(813,981902930294153331),(814,76473450448209949029367922),(815,129206777700466),(816,75566866754955670596518002),(819,15772278898),(822,869296994677686418),(823,1017933926738862194),(824,124257364779122),(828,16980517071),(829,9335178533160976089269),(841,16779190318),(845,139103388975218),(851,986407080079450226),(852,1099002568590942322),(853,139104060145778),(858,15973834866),(859,9224389965831765901426),(860,986406527370879090),(862,8458074324795364698291946002014234),(863,8412728727937257513105),(867,9335178535360469369037),(870,9335178522163913777340),(874,14351864145614343323654),(875,1071974372951539846),(876,76473265980769211195605106),(877,14315123789751604543522),(878,1049459124130234482),(880,106114214789265),(883,3547451),(886,8412701704137785655410),(888,12765561280206010277919),(889,3514653),(890,3547421),(891,9003065053099081228402),(894,134154848501913),(895,139102986403954),(897,75566202636138018593980530),(898,15772016754),(901,842260551761551505),(902,14942313105852063088706),(903,454634856505781752285016908601761049657410),(905,58034195383254618657267743),(907,990912328974811250),(908,137452041224306),(910,3383607),(911,972895727683526770),(912,3383611),(913,139103389237362),(916,711649014735487006),(921,3547457),(922,80273610948710),(923,619038936458152456737732755570),(924,139103791939698),(925,15052993570294320398402),(926,127556302315634),(927,106115422740637),(928,95664692748331),(929,1085498914386649202),(930,3383631),(934,3514715),(935,1008911879848984609),(938,8458383828544200429253268336779290),(940,986403780672577675),(952,14497112150),(953,3416427),(956,9002984003701367750850),(957,16980516942),(958,1085497266461343889),(959,1126024165952471154),(960,9334921798841869369497),(966,1139548155081285746),(967,9335079440771410395250),(969,11585118278274758623261),(972,3416445),(973,1026919683100868776),(975,9224389968580612087922),(977,3383659),(978,9224241334399343476850),(980,139102986633330),(981,1071971074416681099),(984,106115422920864),(987,7674534665130150518817),(988,12987070831177367224352),(994,1753174),(1000,16980467758),(1005,37783211994024354503131168),(1007,972895731106562248),(1009,76472970819346635487961241),(1010,864770298594459679),(1011,106390084321065885076414496),(1020,132504104591530),(1024,75566497648920365718945964),(1026,121510397894811),(1037,27808651527886044909617183),(1045,80273610948662),(1047,8412728721340187746449),(1048,864771402066083904),(1049,1008911880251703329),(1052,981864992377716826),(1057,309520072249192106574746091552),(1058,111225787599529898595065903),(1059,75566497644411818020651146),(1060,8412728714191080497297),(1063,309519165923766780675810918429),(1064,1135006073687965820),(1070,12987070831177165439005),(1071,1080987069696835665),(1072,37782879876059936313393181),(1086,113807104753718),(1089,6862904954082770862138),(1096,1071974372951154827),(1098,15348200029416728420384),(1104,67706967134359789363265632),(1107,869298093518168209),(1108,842260551895662620),(1110,132504104542368),(1113,9224426000128558121099),(1114,707150362641645626),(1115,1049457474863251662),(1117,8412584594056007590023),(1120,2064508),(1121,1245208),(1124,1134987379708313724),(1125,1013423729169129617),(1131,1013430876934512797),(1132,9334921798841533825192),(1133,1785946),(1137,309519165923789306371334471709),(1140,8264852999535111446559),(1147,64986551913254707258335368),(1151,9664323631),(1152,63775449080547921094746137),(1157,1080943082251624495),(1158,115),(1160,67706967156870089911959585),(1161,37782916774043986778521632),(1162,1085491219147350155),(1164,1026942225639678146),(1166,3383583),(1167,1008911880117420065),(1170,129206509478033),(1173,8412692696941886718105),(1174,3383599),(1178,1071974922707353735),(1182,34156139382775536758947882),(1185,11806425149669892284448),(1186,10738720915),(1187,87971601784967),(1188,564568667629312569306548215953),(1189,1008911880251637793),(1199,127557778735257),(1200,981886976972283931),(1205,118208238706841),(1206,12987485177736650776608),(1208,29319845686869884500394006),(1209,3514721),(1211,1445708812874547232),(1215,3383643),(1219,1292566082363932698),(1220,68917073748282960456048834),(1221,1134992874849968189),(1222,9224435015573411848331),(1224,9335178522163108225184),(1226,1139531116141191322),(1227,29319845722916825407553568),(1228,8412728724089973891266),(1229,75566497793053148128592076),(1232,12885614656),(1233,869290946961080477),(1235,8302007728897048887441),(1236,76472970792326687528386754),(1238,102815075917963),(1245,120409073901718),(1248,14430003350),(1250,16778911919),(1253,986406526632845459),(1256,1071974922774503625),(1263,14020088509750865256508),(1264,3481969),(1265,1135030266030686301),(1273,8080646800016091431062),(1274,37783211921949166198521888),(1276,58035339139943329654644769),(1277,120409073909919),(1279,2170465435547780508135207559380998),(1281,455612715245090992391564951686),(1282,134155519664281),(1284,1071971074416238727),(1285,8781704123664878059658),(1290,8892357580805304344770),(1292,5111761502066994175337067939487770),(1297,9224358443384227455123),(1299,68916704763853643288092819),(1300,1080977169931173935),(1305,11585073225236054728730),(1306,874044004309795995606527475792),(1314,972895730905194646),(1315,1013428127551529110),(1318,13577366650333239574576),(1319,68917073748282960992985282),(1323,76473782561672416254984396),(1326,927847086018789423),(1328,8412728726839155589314),(1329,16779190479),(1330,968389382498336903),(1331,1026944424662892738),(1333,8412728729038447247554),(1335,1071971074416271499),(1343,72241619729702993593491616),(1344,106115020226720),(1346,515043509754858294182025461899),(1347,4612122915974116999197),(1351,120407261962379),(1352,123709555318944),(1354,9224241334398806630539),(1358,123705729695889),(1359,102815075917981),(1361,4612172457219889520669),(1362,87971601817739),(1365,118211594494102),(1366,79168461463583),(1367,95667175735327),(1370,1126020317460406426),(1372,1013430876196315281),(1375,11806479192865420607517),(1378,13356005721448725102666),(1384,711654513233231905),(1386,12765709902292852490266),(1387,113811198918790),(1389,29319845736440270149648410),(1391,120409476554909),(1393,1425454),(1403,71939498793112749145948328),(1410,1013416031648391321),(1412,1053944571010342955),(1416,9003092097240256929992),(1417,123709823836368),(1419,1008893188151312417),(1420,37783212016548400826384464),(1427,1013428677173059743),(1432,10671538203),(1435,9224241334399142174874),(1438,123708816728209),(1440,118208238706823),(1454,27808651527870649867649046),(1456,1860037229746470938),(1457,9335178535359059812509),(1463,1085473625619144864),(1465,5132068672287698587442025701376194),(1475,9335079443521531822237),(1476,1558361475721683018),(1477,70427898814747242860322966),(1479,14020088509751939129436),(1490,15772377263),(1495,106115020071065),(1497,1139516821147566234),(1502,1753191),(1505,72846193360509896198996128),(1507,1008905284121591904),(1509,309519165923789306921090285597),(1510,12765583798204147130397),(1511,8412683685342639022215),(1513,1026940026482163906),(1514,1026940025743884441),(1515,106114684551321),(1518,127557845917849),(1519,11806479192865622130720),(1520,11806479192865622065184),(1521,10671538209),(1522,309514329630174497402702397472),(1529,34155991763780352531103776),(1545,134154915815625),(1546,15772377295),(1553,106115489833113),(1555,104580053358461655569883162),(1559,623994626214566603730171035842),(1562,111611168940171),(1564,103916332540050),(1579,8412728726838752960706),(1583,118208171556999),(1584,6973711486325084610614),(1586,702630265709109302),(1589,309514329630138468605683433504),(1591,8781677118012179792007),(1593,309519165923712737481087778833),(1594,113253321924639),(1596,8412728729037172129949),(1599,122105197422654854925770786),(1602,98967590600758),(1603,9224358431288592777373),(1605,113259361779743),(1606,132502896590993),(1607,5111523776171343925250159546908719),(1608,981904030141407378),(1611,29319845736440270149992480),(1613,1013430876330262673),(1616,869298094323531929),(1617,106114214731921),(1618,106114483200145),(1621,869298643206905910),(1625,113253321924625),(1628,94905289007702009469853725),(1635,19647258443765338347929626),(1640,873796744135131270),(1642,8781704123664878059675),(1652,4543737650481146651058823999266847),(1656,118208238706835),(1659,968376734960574611),(1660,968361341193633816),(1661,810742502202261534),(1663,626473226745148367570164220060),(1666,16980467919),(1667,96718234826095207838384153),(1668,1008919575893114927),(1671,214),(1672,986391685037899935),(1674,117657945956491),(1679,87421443252359),(1680,113260302041135),(1683,1966192),(1684,1687630),(1689,995415378779332754),(1690,65289410570967669760229511),(1691,130854300278953),(1694,8264857502583775559738),(1695,123705729687702),(1701,968361891486474387),(1706,79170139242543),(1707,9298172442926029996188),(1708,16175194339),(1709,76170628652458287555674268),(1710,124806650757288),(1718,106114684625056),(1720,7969961829221736317074),(1721,8412728724089973784721),(1725,12987016787981905813536),(1731,1294366),(1733,12765628834750780792858),(1734,11585037196439035723823),(1737,8412697201641495560338),(1741,1013423729169260689),(1747,941344690761965702),(1748,7121294485151041167390),(1751,869296444452093982),(1755,118211594494136),(1757,106115422724249),(1758,896308694488260742),(1760,1080977166776803382),(1761,869293696008462390),(1765,12987016787981637378080),(1767,37783211921949165929889821),(1768,8043618173089700036743),(1770,7121168379410651947062),(1774,981899631557959818),(1776,309519165923789313519502458912),(1783,58337459954917691727519774),(1785,129206979256459),(1793,106115489980585),(1798,1012654900665982928595003260938),(1799,1058466323049701515),(1803,14027399352),(1810,1053941280395296874),(1811,1026919682631098536),(1822,98967590600806),(1828,11806425149670160719904),(1833,1080969473349263407),(1834,594274090083935937877033230476),(1835,869298093920878737),(1837,869298093786661009),(1842,16779141295),(1844,1013428677307007121),(1847,8781704141259211661482),(1848,16779190447),(1856,8892357587952868016288),(1857,72846193360510444545245341),(1861,8412728721890614984864),(1862,68917073748276362379264157),(1863,8412728721889943617693),(1864,14942159963120948469778),(1865,1085497268340654256),(1871,1134993977180651567),(1874,927827288299659292),(1875,87),(1881,122407096840666035289055259),(1882,132505044066449),(1883,113260301303855),(1887,279807093454708262015361998880),(1892,792357796324418850233786949664),(1896,927827294809350172),(1899,13825138766),(1901,7674768860558251925640),(1904,981886983952621703),(1906,7674750846159474008204),(1914,1753143),(1921,810742502202245148),(1927,1572928),(1930,8043645193034236928064),(1936,1139535513248047272),(1947,869297544030847121),(1951,981883686357368922),(1952,711654513232846881),(1955,16040960227),(1956,810742502202146832),(1960,106114214764689),(1976,87421711687819),(1992,5111786262684194522481567974113414),(1995,1071971074416402571),(1996,37783211944481459865616416),(1998,932341339932147846),(2002,864777996719628321),(2003,58035339135439730027274273),(2007,113263053447302),(2023,13577312604388730609711),(2025,15101255875),(2027,113261375782966),(2033,7969961829224621981831),(2035,114852565058373786924490781),(2040,1013430876934234265),(2043,1013430876934512799),(2054,534854175943384603354314457224),(2055,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x822014c5d312bd 0x24aa01bc0e7076e 0x17cc2b040518be6 0x3262f98a2680e3) (w 0x2982066c5f31331 0x17cc24840db8be6 0x3ce2f98b1081e3 0x3207cc5f314cd)) (q (w 0x17cc003400d8be6 0x3f62f98c2e800f 0x2dca07fc5f317a5 0x17cc5e141018be6) (w 0x41e2f986588207 0x1972093c5f31231 0x17cc2b141358be6 0x59e2f98bd482c7))) (q (q (w 0x2f3a0b7c5f318ad 0x17cc5c341738be6 0x5fe2f98c6e82f7 0x26a20d1c5f30f35) (w 0x17cc2c941a98be6 0x6d62f98d728367 0x28520ddc5f31311 0x17cc6c941d78be6)) (q (w 0x7c62f98af683d3 0x1bb20f9c5f30db1 0x17cc74641f98be6 0x8c62f98e8e841f) (w 0x11fa11ac5f31c4d 0x17cc20b42378be6 0x8f62f98a6a8473 0x1cda120c5f318f1)))) (q (q (q (w 0x17cc1fc42458be6 0x1262f9804884b3 0x95212dc5f30be1 0x17cc28d42558be6) (w 0x9862f9882e84bb 0x1022133c5f30fc5 0x17cc24142798be6 0xa162f9849a8503)) (q (w 0x22ea13bc5f304ed 0x17cc3c742878be6 0x9ae2f9826a851f 0x2522148c5f31091) (w 0x17cc0ad42938be6 0x462f9801082b7 0x17a202ec5f300b9 0x17cc0fb429d8be6))) (q (q (w 0x2be2f980ae83ef 0x3a0206ec5f301b9 0x17cc17242a58be6 0xade2f986be856b) (w 0x106a14bc5f3052d 0x17cc17d42b98be6 0xb262f98444857b 0x15ea165c5f31d15)) (q (w 0x17cc15742d18be6 0xb5e2f98e82855f 0x2c203ec5f300f9 0x17cc05f40b18be6) (w 0x43e2f9810e817f 0x432062c5f30189 0x17cc0a9410d8be6 0x2d62f980b482a7))))) (q (q (q (q (w 0x7c216dc5f3149d 0x7c654083ad1a6e 0x7c2047c08f095d 0x1a2445e41f19346) (w 0x109430e81a885c7 0xb8c43342e5871e 0xbae25c877e85c7 0x142c3d486c701fd)) (q (w 0x25b415f42f18a66 0xbee00b8b12857f 0x3832181c5831335 0x2c4a183c2e301aa) (w 0x5c1784309836a 0x3ac07488c885e3 0x3ec056827a8617 0x9d411a430d9066))) (q (q (w 0x9d64c38188846b 0x1f4c3d981a11019 0x7d43ea427b84f6 0x2ae406d41f59022) (w 0xb8c75981888623 0x16d411f8118862b 0x466063851103b2 0xe641cb822b0151)) (q (w 0x90211fc7330dce 0x142c3c643238a42 0x15344bb8bde864b 0x2fc191829c8653) (w 0x33425141d983b2 0x2a4470b8541036a 0x148c1978a050b42 0x38427a41b583ca)))) (q (q (q (w 0xcce17189fe8647 0x1cea19dc2e30e19 0xb8c36a434185c6 0xbf617182fc868b) (w 0x4ba1a4c2e30e1d 0xb8c129412f85c6 0x876171821c84a7 0x14321a7c2e31d21)) (q (w 0x143c35342e385c6 0xa16356828486bf 0x15ba1bbc18511d1 0xcb43cf437d830a) (w 0xe4e19687a48703 0x602012c00b0049 0x1a945b1418186ee 0xe564fc8fa686ef))) (q (q (w 0x9aa05bc0b71a65 0x122c168426b8d62 0xa9616b82a485a3 0x17207bc1d301ed) (w 0x834111405d8916 0x6c14980fa841b 0x1eba111c1970b4a 0x2194431887f18e6)) (q (w 0xe2a149c87b10f2 0xb0472b8a8103e2 0x109c0ce854683e3 0x7b4048419d81c6) (w 0x5441428df30ad6 0x2d46874285833a 0xe2e1da82d7921a 0x6760ce8151050a)))))) (q (q (q (q (q (w 0xa161e3838f0a85 0xd821cfc3810169 0x18d40bf43a189a2 0x184c4c682f4875b) (w 0x6ec2d042f58902 0x56c2cf41bb8b3a 0xebe3828ae282b7 0x152a04ac66b0129)) (q (w 0x1b6a1d8c7390c92 0x8c7ce4345868a 0xdfc1bd8f488047 0xcc40b3811c8767) (w 0xedc28880ec823b 0x83450543bb9382 0xfd4117420d84d2 0xe641cd8dcb05f2))) (q (q (w 0x842117c72b0ebe 0x36ba134c0e70056 0x142420342f9994a 0xbe617c8b16878b) (w 0x3d0417c8f511bdd 0x6942c28197162e 0x22a444187ee834b 0x6945a080190322)) (q (w 0x230c0d8803f032e 0x1be6a5806e8033 0x2d0419a8d3d0321 0x6c600c82de834b) (w 0x12602482390621 0x7fc11cc6850169 0xbe601f81971396 0x444188c50f1fed)))) (q (q (q (w 0x2b41dc88cb0d0a 0x6c401f82f902aa 0x193217cc1971682 0x65c17c8b4119ee) (w 0x3fdc342801685f3 0x355c542849301b6 0x2a7402488cb009a 0x3c61a8f71151e)) (q (w 0x6c401f819705f2 0x33406185a085f3 0x1a1418880170536 0x3c01f814b0326) (w 0x6c40cb800b0cda 0x200a061c1970322 0x5520a5c7c3035a 0x92c06685070376))) (q (q (w 0xc4606181b1032e 0x3fdc2d082d9055d 0x6c431c850f032e 0x552188c31105f2) (w 0x2bc0aa42db85b6 0x52c08182db164e 0x6c446181970622 0x1fca057c0c305f2)) (q (w 0x230c05787b5035a 0x3f4c0d840af85f2 0x44407882d88187 0x143c46b85a10ada) (w 0x65c05780c30162 0x26b2057c2f90362 0x6b445440c3832e 0x6440c980eb002a))))) (q (q (q (q (w 0x230c061819719ee 0x16a057c0af05f2 0x374734805b870e 0x40e7e981970a1e) (w 0x52e40881a10f69 0x3d220aac2d50765 0xeac1d482bb064e 0x65c4d181a102aa)) (q (w 0x2bc0818ad11186 0x268c6d783a882ab 0x64c16a8da88327 0x65c0818ad102aa) (w 0x40e00c82df015e 0x640cb8ca51141 0x5540cb8d6c82ab 0x2400983ba82ab))) (q (q (w 0x5560578155015a 0x2400980ed1381 0xb341638221015a 0x2bc00c819702aa) (w 0x16e02d859c8033 0x2b8c2878e691d49 0x65c6c381990206 0x2bc46180190302)) (q (w 0x52c0588d208033 0x6458b8ad11186 0x66057810315c6 0x2be120865b0221) (w 0x16742af85a10162 0x2c628883b70a22 0xa6c369832d0cd9 0x3340b08a7f01c2)))) (q (q (q (w 0x16842ce82af046e 0x2c41ab81570a22 0xb22058c1970032 0x6428880b10d0a) (w 0x862058c03f032e 0x81a081cbaf194a 0x452088c0e7004a 0xcac47b81110356)) (q (w 0x40c16688a7006a 0x214201ac1970032 0x3892081c37b06fe 0x1b4426881f10e82) (w 0x28cc4ef866b092e 0x1d6c4bf86e70f2e 0x4c46ae86f11036 0x65c5eb414b8bce))) (q (q (w 0x8e401f41558032 0x308c00c41619aba 0x389412682828303 0x12ac25d83a10cd6) (w 0x4c42a681570296 0x35745e381611e7e 0x4461c81030bce 0xdbc1c1837b1b52)) (q (w 0xb1c571818106aa 0x65c01a81550582 0x2f1a01ac0b1007e 0x40e7818cfb033e) (w 0x640cb88a71cb6 0x40a0a5c0350162 0x7b401f41039946 0x5541b6810282ab))))))) (q (q (q (q (q (q (w 0x52c05880350032 0x145c3428654806b 0xd601a8019007e 0x40e00c80b11222) (w 0x3c00981651021 0xc4003414b8012 0x6fa018c0e7050e 0x44c00c80e1004a)) (q (w 0x36a20b0c0b1006a 0x44c1bf832b19d2 0x3b8413e819a82cb 0x8ec1d241818062) (w 0x3220c9c32b022a 0x1914036810d1b7a 0x5840df80bb0326 0x5f40c1804d0302))) (q (q (w 0xd40898019032e 0x152026c1030162 0x13400880bb8656 0x6405880350226) (w 0x54c02a4011832e 0xc400881bf013a 0xd4089804d06fe 0x65c00c81030162)) (q (w 0x440b281148023 0x1341bf803102c2 0xd40898019032e 0x6fa008c1030162) (w 0x1360898141027a 0x59450180550229 0x65c1bf803102c2 0x2c401a81130032)))) (q (q (q (w 0x27cc30d40558206 0x14408b80330042 0x134073803100da 0x4402a817d0306) (w 0x52c0898019032e 0x4608180b1006a 0xce28a80e71a69 0xeac0df84cf02a5)) (q (w 0x5941ff84f3097a 0x5840268279022e 0x58c2b385150066 0x52c0898019032e) (w 0x4408180b1006a 0x14541ff84f88023 0x13405d803c809b 0x58401a8019032e))) (q (q (w 0xf41978114807b 0xf600c819702c2 0x9f40bc8dbb1dc1 0x40c018837f0022) (w 0x2c401a8113032e 0xdfc1d58019007a 0x44c081803d0062 0x2c401a8019032e)) (q (w 0x1c00681be8023 0xcbc0888b8a801b 0x11a018c51717ba 0x8608d84f90042) (w 0x340108025006d 0x145c1978bdd0062 0x31c081814b032e 0xd408980190022))))) (q (q (q (q (w 0x65c00c896b0162 0x460758be2801b 0x186c00383e30819 0x66004806b00d2) (w 0x65c3db85a11295 0x902010c011001a 0x20cc13d85a3005e 0x2400681970042)) (q (w 0x340db40218022 0x5d401940258022 0xbe00485a30482 0x46c08b80cb0031) (w 0xbc4a5802b04d2 0x65c010802501ce 0x169200cc011001a 0x340cb80190b42))) (q (q (w 0x3e9447940198022 0x252c0158eda8043 0x65c28880510b4a 0x640088009001a) (w 0x3ec056827a8033 0x3400c8833004b 0x167200cc0110012 0x252c00d85110482)) (q (w 0x24006819704f6 0xbe00c84050022 0xac41980ad01f5 0x44004800d005e) (w 0x240068024805f 0x2dc7f140318022 0x3342ce855f0482 0x6400480050196)))) (q (q (q (w 0xc428880e7022e 0x167200cc02f032e 0x84408b8019019e 0x65c01880e70a22) (w 0xfa002c02f000a 0x6600680210d12 0x186a002c011000a 0x1672008c9c11556)) (q (w 0xbe06d80bf015e 0x20c400a81b9004d 0x14440cb89a6804f 0x3234571403181ca) (w 0x6bc12d8f028067 0x20c41058209040e 0x65c6788005001a 0xc428788c3076e))) (q (q (w 0xd60ab841e8063 0x65c1484037801a 0x7d428883b6807b 0x369a01ec00d007a) (w 0x65c07085b50232 0x20c2023c511000a 0x563948015034e 0x23a026c5170f51)) (q (w 0x13c202ac4b50a82 0x291c1ef8069803e 0x23e25f84f480db 0x23a04ec1f50049) (w 0xb14571408f81c2 0x65c25b85f8815b 0x2be28884e30ee2 0x2bc394807d0e25)))))) (q (q (q (q (q (w 0x1400684e30ee2 0x168203ec0190a22 0x1f400d8015008e 0x1400681970a22) (w 0x64006809d0032 0x6407a8024808f 0x960068047001e 0x3401a803d0031)) (q (w 0x20343f2844a806b 0x6c05f800d006a 0x944618511006a 0x3c00c800d032e) (w 0x9ac017401b808e 0x14442d08a91006e 0x5540068197061a 0x6c023800f0032))) (q (q (w 0x6e0aa80c30033 0x55400c8cf7004d 0x96002800d032e 0x6c01280310031) (w 0x6941ca818e8037 0x340cb816d01ca 0x6c0aa8019000a 0x1bc0de8168800b)) (q (w 0x141fb82f30e9e 0x340aa80190036 0x352c0ef4005832e 0x163c7b881c31682) (w 0x6630b8588801b 0x2b8a00dc0e714c9 0xd641cc402584ae 0xbe04587b8804f)))) (q (q (q (w 0x1d52018c0b31b95 0x1e647f3403585c2 0x21e4471887a806f 0xf643588630fda) (w 0x14940b3861703e5 0x863438020808f 0x1be01f80051de9 0x1e0c238822f0c81)) (q (w 0x39c2013c72b004e 0x326c13d407d878e 0x1642045c19703b2 0x2241d7409d8a9e) (w 0xa044e8861a815f 0x2ce0eb8a6e8163 0xf1c1b088b303f9 0x144522861a816f))) (q (q (w 0x13600b804c8177 0x194430985d10579 0x30e31584d11d26 0x31e00c80ff0f51) (w 0x2252064c90d0c29 0x23041ae854d062e 0x5c0638d291a4e 0x134438c8d0f09a2)) (q (w 0x243406488db201e 0x25fc27e81588197 0x153456a83370eb6 0x11b469488c10826) (w 0x5c021900f0262 0x243446d8d0f076a 0x1de2065c2df0196 0x33e1c78533020e))))) (q (q (q (q (w 0x36e34e8255116d 0x386065856b05ad 0x8f207ac0911a1d 0x40e0f3859d070e) (w 0x6ea022ccab0089 0x148411e410783ca 0x41e0f2829d020e 0x6ec11e816f0b3d)) (q (w 0x37428f823c821b 0x370c1d540dd8206 0xd540ed83a9064e 0x286403d83910f5e) (w 0x93443f854d0c06 0x21bc4388ae308da 0x40e43d838b12c2 0x1c8c34d84bf05dd))) (q (q (w 0xe74089cd0f0223 0x24341da8103022b 0x42c106410383da 0xa7c31a83ad0532) (w 0x1cf40328c8b190a 0x380c3f6854b008a 0x21dc340835506c6 0xe2c081887f1a1e)) (q (w 0x34a41d68ad6808b 0x1141c88de1048e 0xb7c2a68d0f12c2 0x180c1c5886f0206) (w 0x11643d846d10fe 0x1e643af82fd0f71 0x1be448e847908ee 0x34c0c480590207)))) (q (q (q (w 0x21fc2a68603008a 0x21cc16f846d030a 0xe2c4b0886f10f6 0x442022c8770d02) (w 0x1a046878045073a 0x1bc0f683b510ee 0x16648686b4808b 0x2c2085c0450c66)) (q (w 0x18c403d87af124a 0x134443483c518ea 0x114085890d15c6 0x21fa022cd0f03da) (w 0x1f4437803b0096 0x114161890d03da 0x1f624782508097 0x7b41da82d712c1))) (q (q (w 0x103c10f8ad48217 0x123c3be84630c02 0x2abc1698eb70c5a 0xb5c01d886f10fe) (w 0x2b8c12681ed0216 0x6141da846d0096 0xb7c02280c9008a 0x1a405d4045a01e)) (q (w 0x12e30d83df00a2 0x21aa028c90d0ccd 0x14448681ed015e 0x2be0f680f480d3) (w 0x122c13f40bb921a 0x17417d410b808a 0x24a088cd0f00bb 0x309a08bc04503da)))))))) (q (q (q (q (q (q (q (w 0x1be44bf83d901a6 0xd8c5c786bd0f2e 0x1fb4460866b0aa2 0x236c03682b501e6) (w 0x343c807846d01a2 0x11448681ed1a4e 0x2ec08b837d00d2 0x34402d406980de)) (q (w 0x16e03480451a1e 0x16c08bc1ed1915 0x79c08b405b80d2 0x16e034804500b6) (w 0x11424e80d10b41 0x18b40ad406980b6 0x1a408b41198916 0x1a6022805b0232))) (q (q (w 0x42c57181ed1559 0x11403481e700b6 0x11403481e7022e 0x25140118cd4808b) (w 0x19b2011c6350322 0x16e34d8723017a 0x64473780530045 0x30541c540538c6a)) (q (w 0x1fb40958a1880d3 0x2a946a5882a817b 0x2b8c43f854d017a 0x199c1da805300b6) (w 0x218c687890d00c6 0x42e43780451012 0x21c208bc2a900bd 0x1c7c415410b8216)))) (q (q (q (w 0x46e022880900c6 0x1fb43b486e71971 0x20ac27e80790f72 0x18c43788630236) (w 0x2ca031c0451012 0x2c336819100aa 0x343c1bc887f00c6 0x11b40298ae3121a)) (q (w 0x114404887100a2 0x7b4034810b0c5a 0x18e25e83228017 0x1fe454082350755) (w 0x9c46b640698586 0x16c7a386ab1e42 0x1e6285805b8da6 0x4ac1b180350f25))) (q (q (w 0x1fc3d781ef0fda 0x1da43b08ae30dce 0x15346878d7b1cca 0x16c43f80f510de) (w 0x218c43d890d09a2 0x2024005886b10e2 0xd606481ed008a 0x21bc2a68a351af5)) (q (w 0x1e443f803d15be 0x21ac438887b1b82 0x16e23680451012 0x21843f640798076) (w 0x2b8c7eb8b0903de 0x21bc45680691a1e 0x16c03c887f0716 0x21ac01a846d121a))))) (q (q (q (q (w 0x2c0f6880910c6 0x1fe4571400b808a 0xad201ac247049a 0x143c024859d05b2) (w 0x1260e983c30496 0x16e29180f71fe1 0x1a628780171fed 0x1e60dd851f0219)) (q (w 0x1a447fb88050321 0x19b435b84970172 0xed41e380b5028e 0x97c57140b383a6) (w 0x2e61448636816b 0x2b8a064c63515c5 0x2b5c57140f78b56 0x4360b98ae28217))) (q (q (w 0x2b8a08dc1b315c5 0x380c57141319b36 0x5064e28ae2827b 0x1bda0a3c2891ca9) (w 0xa24423414b8512 0x556144826e82a7 0x2b8a0acc2891001 0x39bc571415b974a)) (q (w 0x7600e8ae282c3 0x2b8a0b1c22315c5 0x1f45714165841a 0x8e0118ae280fb) (w 0x1f12029c05315c5 0x6740114169800a 0x3414659405380a6 0x1fc0ad416d8fa2)))) (q (q (q (w 0x73c3d78c1510d6 0x202401f88690016 0x5ce0f68879008a 0x5d60f6805110f1) (w 0x195c17084d10ea9 0x1b9c4bf87990f26 0x16343b4875f0ec2 0xd8c0ba886b08e6)) (q (w 0x4ac2a7816d10fe 0x218c43c817310de 0x1ebc0e287ed10e2 0xfc434800b039e) (w 0x5b60f680451012 0x5ce0b685d90715 0xed4486803b0229 0x2f2a08ac16d0bb2))) (q (q (w 0x7143f6803f1baa 0x21741e0858c82eb 0x1d344b980c1179a 0xcf420887250de6) (w 0x21cc48680350516 0x155c1b181cb0f9e 0x21ec0e287ed0256 0x2c0b6887f02ea)) (q (w 0x2024438803f10d2 0x21bc0f68863008a 0x2e0f6811502e6 0x3552060c1ed067d) (w 0x376435886901ba 0x18c406e80691a1d 0x74c06086b50406 0x2c02281ed1012)))))) (q (q (q (q (q (w 0x9dc0248bbc8183 0x11440481d310d2 0x1260f688770016 0x21bc09585510465) (w 0xd8c340886b0166 0x21fc04987ed10c6 0x30443c887b0092 0x7b4022880910ee)) (q (w 0x154405e40b38016 0x2cc03c805310de 0x21a4431804910fe 0x20240e980930fda) (w 0x304005804503da 0xd4430886e8093 0xec0fb886b10fe 0x30443c80490232))) (q (q (w 0x24c3f6886910c6 0x1140f6880903a6 0x343df400b8016 0xac401c841e806b) (w 0x37c69f4039832e 0xe1432a828e8077 0x31c0678016808b 0x59c2bb80188093)) (q (w 0x2cf407d4045808a 0xe429180f904f6 0xe429181f480f3 0x774148403980f2) (w 0x65c107808a80f3 0x2fc0b782308117 0x12c09c40b3838e 0xf1407f82bd03ae)))) (q (q (q (w 0xafa05ec7190016 0x1c844b9872b0f2e 0x2b403e40bf8e4a 0x2b65048dd080fb) (w 0x3452060c48f08c9 0x22c0b140c78392 0xee409880148117 0x22c004800f0026)) (q (w 0x3e28b80628013 0x1a8c03889950201 0x44c180867a8027 0x6342c440158d36) (w 0x1104398860112e6 0x180475f40639c92 0xd5437f86ab0a92 0x7240c8406380c6))) (q (q (w 0x30631680c08117 0x3f206ec0cf05e1 0xf1c17540a18142 0x28631680a08203) (w 0x59408541138202 0x24341bc410b8192 0xec208cc0c9022b 0x91c0544139803e)) (q (w 0xab411f87a082c7 0x180c2a689130d76 0x21f4123887f06ba 0x199c43781610a16) (w 0x21ec43880770da6 0x2c432886310e6 0x59648680c903da 0x2c3d7847b0525))))) (q (q (q (q (w 0x6420b6c1ed10f6 0x65c06480231122 0xfc0b24023800a 0x103c098416583da) (w 0xe2c46d8aa30f5e 0xde443f860300ea 0x24c3f680c90242 0x218c43d8879121a)) (q (w 0x594028800b10ca 0x180c489413183da 0x1ebc43f85510566 0x1dc0e8850b10de) (w 0x4c440480530da6 0x24c43c87ed121a 0x2c432886310f6 0x1440b280c903da))) (q (q (w 0x14c011800880a7 0x260b2800b00a2 0x47c4b0857f0141 0x24341bc887f00ea) (w 0x24064807d0f5e 0x21a4431800b10ca 0x1440f683b510f2 0x3e5c02a81d68047)) (q (w 0x43419c810b05c2 0x21a42a68d0f017e 0x218c43f835d10de 0x584123800b10ca) (w 0x1b4c486850b00ee 0x1440f680231012 0x42a029c0c90012 0x122c0498915015a)))) (q (q (q (w 0x1dc0b0805310e2 0x7b40118809121a 0x2602880090192 0x16bc3f6840f0529) (w 0x22011c48b0126 0x52004c1ed007e 0xed448680158a16 0x21e410e81ed10fe)) (q (w 0x21cc431886500a2 0x7b443d800b007e 0x14458440538012 0x1fb41ad8121198e) (w 0xa9c02988710126 0xfc431886510f6 0x2c00481ed1012 0x153405f833c80a7))) (q (q (w 0xf1c1ae886f12c2 0xcfc1bc86d310fe 0xfc431800b10ca 0x1440048b090c5a) (w 0xcfc333407583da 0xc7c1a2407783da 0xa8c042808101aa 0x331c13a834b0542)) (q (w 0x9843e780771612 0xd6c090807b0f5e 0x1d443880930fda 0x21a401f880900a6) (w 0x2194431882910e6 0x14e00481ed0016 0x24f203ac1fd0e05 0xa9c14685c30b8e))))))) (q (q (q (q (q (q (w 0x1f617e858a80ef 0x11e423b89730f32 0x18f45f9878b0f0a 0xc5405385308143) (w 0x4bc1a7891d12fe 0x10fc03e4085810a 0x21403ec75f0f2e 0x2842e685cb040a)) (q (w 0x1ea2053c36706ca 0x3ca056cc911a66 0x1c8c330801f148e 0x14cc28585ad076a) (w 0x4361da81128217 0x21fa089c0eb02fd 0x21ec43c821d002a 0x2194431887310e2))) (q (q (w 0x243400481ed0016 0x2f200ac051076a 0x343c48684d105ea 0x75c3d540bd8c5a) (w 0x3634170805501fa 0x21bc2a680bf121a 0x21e4434862d033a 0x2a207ec87f06ba)) (q (w 0x153411582a1017e 0x13f4437802f17ca 0x20ac486871f0122 0x21cc316811301fa) (w 0x19e4687887f06ba 0x218c43880bd1612 0x240f6800b10ca 0x3ca00ac01500a6)))) (q (q (q (w 0x42468780d100da 0x218c43d8879054e 0x240f6800b10ca 0x26028890d002a) (w 0x1dec437802310fd 0x21944318d0f0122 0x115c31681ed0016 0xfc4868009002a)) (q (w 0x384404400983da 0x240f6800b10ca 0x202407a80ca802b 0x240f6800b10ca) (w 0x3401e4015802a 0x240f6887f02da 0xed40214015802a 0x24400b88690092))) (q (q (w 0x54011c00903da 0x56687890d075e 0x21bc635806310fd 0x21ac6e08091054e) (w 0x7b4005886510c6 0xbe00a890d0012 0xbc3e2800b1341 0x10e0048ed6807b)) (q (w 0x13fc28084e70691 0x1cc430489731b96 0xd745f087450882 0x23ec10e8c6b004e) (w 0x1a1c293888d1082 0xa9c021847100c6 0x243401787c5007a 0x21c40f6887b002a))))) (q (q (q (q (w 0x5c184401583da 0x1ebc687802787a6 0xf60ad838a805f 0x8c01380a50525) (w 0x21a41d78d0f002e 0x2400a81ed0016 0x3d2011c03d121a 0xba01ec8770d02)) (q (w 0x21dc34080bb00fe 0x540f6886910d6 0x2c4a00ac0230012 0x8e287838f0426) (w 0x560f6803f0029 0x7b406580e101e9 0x5c14b402f8012 0x21dc3408d0f015e))) (q (q (w 0x10e00a800903da 0xbc0f6800b10c9 0xbc2878043005f 0xbe0f688091a1e) (w 0xa94010404382ae 0x65c0b48043083e 0x8600a800b005e 0x2aa017c33b18fd)) (q (w 0xa7c11582ab02c6 0x1ebc239832918d6 0xd7468780bf001a 0x1a4c285887f0a9a) (w 0x243400a80210846 0x21cc431800b10ca 0x21c4004886b007e 0x10e0f680bb10de)))) (q (q (q (w 0x5406e800d191d 0x2c432890d0042 0x21c4004886b10c6 0x10c0f680bb10de) (w 0x11a406140219a1e 0x1d845f0858d053e 0x1e4c17087550e5a 0x343c06e887f017e)) (q (w 0x243400a800909a2 0xfc005886506b6 0x21bc09588710a9e 0x843f688630176) (w 0x2343d7404383da 0xcc1cc815f0b1a 0x2c2439986f50ebe 0x2743ad897f048e))) (q (q (w 0x10c43c84131b16 0x2ec437854f0256 0x21c401087ed06b6 0x218c0058865002a) (w 0x7b4004886b007e 0x243400481108017 0x2605d80150016 0x21a2005c0ad0e45)) (q (w 0xcd4004c00903da 0x243588c86802b 0xdc409e88d88043 0x22019c009042e) (w 0xdac004403f85d2 0x14e35780088087 0x22031c4e50011 0x53c004406d82a2)))))) (q (q (q (q (q (w 0x2760a18008811b 0x22054c14d0011 0xd1c00440ab8292 0x2ee1a18008815f) (w 0x2205ec13f0011 0x51400440bf826e 0x32e1b780088187 0x22070c13b0011)) (q (w 0xd4400440f5869a 0x4261a9800881fb 0x22088c01505cd 0x940044113865a) (w 0x2d605a8008804b 0x22090c3710011 0xdd4004412b85da 0x4c63c08008825f))) (q (q (w 0x2209bc0151169 0x2dbc004413b8b0e 0x4fe2608008827b 0x220a1cc610011) (w 0x19c400441458eb2 0x5365d980088293 0x220a7c01504a5 0x5469e41519a22)) (q (w 0x55e7078008802b 0x220afcdbb0011 0x3cdc004414b8296 0x58e385800882c3) (w 0x220b2ca9f0011 0x54c00441698e7e 0x5560aa800882a7 0x220b6c2590011)))) (q (q (q (w 0x27ec004416f8bca 0x5d659b800882e7 0x220acc1590011 0x98c00441798e86) (w 0x5fe1b9800882fb 0x220c0c3810011 0xe4c004418386ee 0x6363d88008830b)) (q (w 0x220c7c3950011 0x31400441939376 0x6662c78008818b 0x220c5c18b0011) (w 0x74004406180c2 0x66e4d68008803b 0x220cfca230011 0x38c0a04009952a))) (q (q (w 0xc3c05780408343 0x2d40d08d0f01c6 0x2be486815b076a 0x68448680cf1a1d) (w 0x1c436681a8816b 0x460718aab0022 0x1c605d85390dfd 0x1f7c05d8691074d)) (q (w 0x46c18183c9156a 0x472010c0e30042 0x5c432781a307fe 0xc0c07f861b025e) (w 0x2ad400180ed02ee 0x3f402081f9050a 0xc2001c38f01c6 0x230423688a51316))))) (q (q (q (q (w 0x1a4416f86891a52 0x1b403186a709fa 0x4040108003013a 0xe7c18786a90cde) (w 0xed46938091071e 0x684057890d02b6 0x1a4c0378d0f016a 0x94019402181c6)) (q (w 0x15d478a4025829a 0x104c64b87690286 0x11b446d88c31b96 0x60c1aa84fd1a52) (w 0x5c37f83f1060a 0x12ac0568d27009a 0x1a6c29987230256 0x4643e883b5121a))) (q (q (w 0x9601080251b0e 0x2ec05680170dfd 0x243434d8723064a 0x4643e883b5004a) (w 0x9b40a740258042 0x2434064813a8063 0x16610180588067 0x1784043812d0061)) (q (w 0x25fc3d1808315aa 0x15342c68de10ebe 0x236c23886030826 0x349c694846d1182) (w 0x940198d8700b2 0x8616f806f0042 0x2434012c1130d25 0x63c00a40218042)))) (q (q (q (w 0x7600e8d0e802b 0x12e42a140218042 0x2c12018c0e30ab2 0xda41cc40338086) (w 0x219404987ed10fe 0xe3c6db83bc80b3 0x1a6c03887228107 0x21e12185d680e3)) (q (w 0xabc16581050265 0xe3c0fc830f0106 0x343c011850f0b72 0x4ec07b81130282) (w 0x343a056c021121a 0xd7c68740af8046 0x2bc29c836100c6 0x4ec07b81130282))) (q (q (w 0x2b40368021121a 0x2be60980f2815b 0x94687802702b9 0x243405681130282) (w 0x9ea010cd870042 0x82012c0fb00f2 0xcc4014401d803a 0xa60f0818a8043)) (q (w 0x213a03cceb70039 0x31c0c840ad8aae 0x33440a940b5832a 0x2ee00e80e3033a) (w 0x2d02063c1cf0321 0x10940cf40c9839e 0x2ec0c9405380a6 0x348400e40bb98be))))))))) (q (q (q (q (q (q (q (w 0x38e2e2801c819f 0x44c36980b90039 0x1ea2079c90d01db 0x14cc0f586c701f2) (w 0x26207bc90d0226 0xe3c03081f902ae 0x153407740618152 0x20e467c830b1056)) (q (w 0x26607480eb02d6 0xb7c46087e711b5 0xd54724873112e6 0x266002809902fa) (w 0x1fb2074c19501c5 0x35ec0778769044e 0x278c16f88c31182 0x7404c80e9017e))) (q (q (w 0x12469380051e1e 0x34a448680e300c2 0x4940a840499a1e 0x10455a80570606) (w 0x2a41c7855b050a 0x12407640578226 0xd44c54049921a 0x25fc5c4849e806b)) (q (w 0xe5c4fa872b0cd6 0x104c2a6807f006a 0x230446d8689063a 0x44c00e846d1186) (w 0x1de204cc005121a 0x13f4335897f1712 0x2afc5438dcf0e56 0x210a074c54d000a)))) (q (q (q (w 0x36c3358437005e 0x13f428185050d32 0x2547cc402f800a 0xc6c18f802f192e) (w 0x343f6836901d2 0x104c2a6807f0f5e 0x21e43e7887f10de 0x7404c882910e6)) (q (w 0x1408986d31ab2 0x185406e804f00ae 0x343c16f8d29121a 0x160248f0f01c6) (w 0x2a40a886b90081 0x184687400d8226 0xa32017c0e3121a 0x37742fe82470436))) (q (q (w 0x13dc31f816f0c02 0x84c49689e10cbe 0x294395872f015e 0x5c68382a71626) (w 0x230c2878d27004e 0x1430a8f0f0226 0xbc48680e3003a 0x3552020c06f1a1e)) (q (w 0x21ac486801d004e 0x185401780411a1e 0x2e4013c005121a 0x243408986d3003a) (w 0x1b743138388805f 0x2a40118083001a 0x343c08986d302f2 0x9c018802f01e2))))) (q (q (q (q (w 0x1448680e30152 0x343c486805c801b 0x160068005005e 0x11ba006c90d0cce) (w 0x8e2a4854f0306 0xd5437f817b19fd 0xb7c46d8023132e 0x13f42898f0f054e)) (q (w 0x1aa400f810b0762 0x1408985330e46 0xed41df8d27003a 0x12013c90d001a) (w 0x9e68780270cf2 0x9e01380391065 0x4fc7c889351a1d 0x9c0898631084a))) (q (q (w 0xbe002819d121a 0x106423081270e2d 0x35c403180ff07ca 0x24341c78181061e) (w 0xed46878031833a 0x432017c005005e 0x14486802f00a2 0x4cc02a402f804e)) (q (w 0x249407f80b1096a 0x1a2403d87bf0073 0x1064868631003a 0x7403d80390f5d) (w 0x140208631121a 0x442024cd870073 0x8a41ee83190402 0x4b438d876d07e6)))) (q (q (q (w 0x62418a8a4d1f9e 0x1cbc48e871d13c2 0xc7468388410e56 0xa9c48680d90d12) (w 0xf6a02ec603003a 0x81456283650a56 0x3f3c12485bf0b9a 0x27840c4831500ee)) (q (w 0x1cbc48e892d0f46 0x1f2041c6030e56 0x153405080850b96 0xc7c1b38871040a) (w 0xe6c1cc80590642 0x74153890d0106 0x1f643988290c06 0xd9423e85530bb5))) (q (q (w 0x1d2c1a0807b030e 0x173418384390666 0x3f3c12785cb0b7e 0x1e644f08077149a) (w 0x1cbc496897f0f46 0xa9c1cd872b0e5a 0x20e06a80d70c06 0x1e0c2ef85bf1f9d)) (q (w 0x1dc38a892d0ee6 0x20c190831f0666 0x21dc03e80d701aa 0x180c02e882910e6) (w 0x11b446088c311b6 0x361c00e800508ae 0x3c3c6878d270092 0x38f2013c02f004e)))))) (q (q (q (q (q (w 0x854642402f842a 0x243408981490c16 0x524305802e8093 0x183c75a8041076a) (w 0x44c00e868900f6 0x4ca017c90d0c5a 0x10625a80550a12 0x2ab43168eb50091)) (q (w 0xbc01c83b50093 0x361c0028027003a 0x9441940279a1e 0x2cc456d4025804e) (w 0x236c27e82df0046 0x64c005810b0762 0x1c8c0a584ab003e 0x298c1da801d0a66))) (q (q (w 0x343a011c90d0226 0x2a40ce815518be 0x34013c90d003a 0xf6a017c005004a) (w 0xb7c02f854d006a 0x11b401188c11a1e 0xa9c01788db001a 0x140128a631a4e)) (q (w 0x74787890d0226 0x262c2a483da806b 0x11a401a80b31626 0x341c39789e1108a) (w 0x2304687801d0d12 0x349c4618f0f0046 0x11b4089802514c6 0xd64868005001a)))) (q (q (q (w 0x15340cc8c6507b5 0x8c46082df00ca 0xbc46d800d08da 0x945318d27054e) (w 0x3c3c4868113000a 0xda017c035003a 0x2c4c3f6872d0a92 0xbc04980cd00b2)) (q (w 0x11b430582a7006a 0x8c68788c11a4e 0x341da8a631e1e 0x24340028113003a) (w 0xec2002c06f004a 0x1c8c227801f03d2 0x48437f86ab0062 0x18c41da81810c5a))) (q (q (w 0x24340028d0f022a 0x3143ff400d81c6 0x3645ae822d023e 0x13f433587da803f) (w 0x7c2558d71093e 0x239408b854d0c1e 0x6040188603103e 0x230c69382df0d12)) (q (w 0x742368d0f1182 0xed40898a63001a 0x14071890d0cce 0x1ffc48088e4803f) (w 0x6040188d71103e 0x230446180d10d12 0x3400f810f1a1e 0x38c4868667076a))))) (q (q (q (q (w 0x3143f6401f800a 0x25c2011c11f0246 0x962a681890206 0x12c423b84110a5d) (w 0xbe3a8850305c6 0x1f6c56d84cb0961 0x2041838751005e 0x183c011802501aa)) (q (w 0x243400e81170a9a 0x3a9c30188731052 0x356c0f38aac8047 0x8c438809301a2) (w 0x343c020803110de 0x1f3c43f887910f6 0x199c1da801f1012 0x2434089801d14c6))) (q (q (w 0x3600680e3000a 0x109402989351f21 0x18c44868113033a 0x6440e787be803f) (w 0x1a2011c8d300fe 0x72017c05100c2 0xc602886890046 0xd639a80c911fd)) (q (w 0x1a2401880ab0186 0x144006801d1a52 0x33fa018cd0f000a 0x182c09085330d52) (w 0x2ec02b40378226 0x8a01cc90d0152 0x74002800d0d12 0x34a434480348047)))) (q (q (q (w 0x60400e80230156 0x140068031076a 0x242c0324023921a 0xd600e80c70d12) (w 0x1cd408b80c90c1d 0x2ac460868911b6 0x60400e846d006a 0xb7c4868d27076a)) (q (w 0xdc01c802314c6 0x44c00681690c16 0xc41da8005121a 0xbc68740239a1e) (w 0xaba017c90d000a 0x92c3058ff7019a 0x74c48681130a1e 0x1401783b51a1e))) (q (q (w 0x3212011c00d0046 0x73c0b086e1031a 0x21ac00e807f0c1e 0x14006802300a2) (w 0x5843708c84805f 0x298c6594031839e 0xc43d781171a4e 0x740a4803710fe)) (q (w 0x5a4438809110de 0x11b41da890d0226 0x8c002800d005e 0xb447fb402f9a1e) (w 0x2434287824b00d2 0x2434011809103a6 0x343c002800d005e 0xfc0218158800b))))))) (q (q (q (q (q (q (w 0x160378004801b 0xa3c0bf86190d55 0x1448686550c92 0x243417f80470047) (w 0x102c043402f800a 0x2434172801e8063 0x155c4bb860c803f 0xde02880e2806b)) (q (w 0x8e486802305fd 0xe6486808f0009 0xfe00285230045 0x106002890d0089) (w 0x11639c840305b9 0x1c8c14785250269 0x24340a480050002 0x295c1f080448003))) (q (q (w 0x4c4ca80630a4a 0x14cc0028113033a 0x1c8c03880f3121a 0x4e1da890d0d36) (w 0x2dc0a284430b05 0xe3c007830f00c6 0x243408080050992 0x4c1da8d0f008b)) (q (w 0x2ad402582f68027 0x740028113071e 0x343c48683b50202 0xa009c013013a) (w 0x4dc031819d0d72 0x1324007830f008a 0x4040a48529000a 0x4687890d076a)))) (q (q (q (w 0xf401b83b50026 0x145c09c804c8003 0x1a6c391812b0016 0x1932001c005121a) (w 0x25c139802b00ce 0x9408f81470136 0x744868d270072 0x2e035800503aa)) (q (w 0x12ac0c38b610e55 0x34c18984f51286 0x12c14083550016 0x34a447d87ff07b6) (w 0x1a2430180ad0a9a 0x236c03288c10112 0x182c153846d05be 0x1408985171a4e))) (q (q (w 0xc787801d121a 0xdc0008d0f076a 0x85431682f68017 0x38f400e807b0c1e) (w 0x44c010860b0d12 0x2c4868149000a 0x2e6878037076a 0x153430180a707b5)) (q (w 0x21ec00182a710fe 0x21bc4398829121a 0x1e2007c877003a 0xed40078d0f0092) (w 0x2c432887110f2 0x361c01b801d0002 0xae4687400180de 0x4002890d03c6))))) (q (q (q (q (w 0x66c3801d04ca 0x2e03181ff0e05 0x247a007c1c102c9 0x72404f401382ca) (w 0x29744cb8d088043 0x89401880211ca6 0xd540bf833104e2 0x11242288cff0a92)) (q (w 0x13f40b3851d0032 0x104017802305fe 0x14089801d00a2 0x6648685330002) (w 0xed405c80270005 0x44c00e86d30032 0x1200cc001121a 0x2a400540218116))) (q (q (w 0x2e48681130156 0x65408480df03f5 0x243403180050226 0x7240548a8f0047) (w 0x4032012c0051a3e 0x145c02784f91f5e 0x72448680e50746 0xae00281631a3e)) (q (w 0xac00580b50045 0x2e00281631a3e 0x2c318819b1f21 0x44c0e48d1f02c6) (w 0x8e0008005121a 0x1ccc764831b12bd 0x16345f987690b92 0x1400083a3003a)))) (q (q (q (w 0xe8c03089e305be 0x394c4868001000a 0x3c3c00e80190046 0x140078ed08057) (w 0x149c684801d006a 0x3c3c00e80010056 0x28a400c802310be 0x199c00e80190046)) (q (w 0x66c03a400f921a 0x347c0b180250252 0x1448681130392 0x8e00783b50002) (w 0x192012c00f01e5 0x8c729800f0032 0x9c0124019803a 0x3e000800f0032))) (q (q (w 0x3c68f80150041 0x65c0098001000a 0x2007c001001e 0x1cc772400b8016) (w 0x66c36b83eb0412 0x66431680c1091e 0x347c0b1800b0252 0x3c00080050392)) (q (w 0x183c03f8d288017 0x4ea005c01d0016 0x3c005862d121a 0x3dc01f80b88017) (w 0x2434089801d0da6 0x4005800504ce 0x3d405f838c801f 0x7ec104820b0212)))))) (q (q (q (q (q (w 0x3c4a3819b00c6 0x73401d890d0226 0x600280010016 0x243403686b90299) (w 0x4c2005c0011a1e 0x243408983a91322 0x3e0008121000a 0xc3c00880e700c5)) (q (w 0x484002838f0016 0x4687890d077e 0x1401480ce8017 0x5c00740118002) (w 0x243400881cb02e6 0x3e0008d0f000a 0x2c0898a630005 0x24340078051076a))) (q (q (w 0x5840068d5c8007 0x2434089801d1946 0x2e002800103c2 0x5b4006c0431941) (w 0x24340898ca302c2 0x3e002800103c2 0x407186210009 0x6341f38bd68023)) (q (w 0x7400281cb0d16 0x400887c501c6 0x400680048023 0x57c0058044801b) (w 0x7c0018001000a 0x1a005cd0f0022 0x7846518161001a 0x3a003c0050002)))) (q (q (q (w 0x68c0ba400b8016 0x44c05e8009030a 0x7ea004c001121a 0x18c0ba80f501c2) (w 0x4065890d0226 0x32c4538009000e 0x1e00280010016 0x554187808d03fd)) (q (w 0x6c486801d00c6 0x14486838f003e 0x260088d0f033a 0x2c6416f847b0c1d) (w 0x3a7c30185c90cd6 0x74693895f0dfa 0x1419780070006 0x4008805108da))) (q (q (w 0xc00489e31a1e 0x298c000800502be 0x28c48681130022 0x41c001c001000a) (w 0xadc6908001000a 0x1e0028003003a 0x974167813d02d9 0xcc0f2890d0226)) (q (w 0x1c00280010006 0x14001890d036a 0x7940b940078002 0x1400180070002) (w 0x58415c82448013 0xc01981e51946 0x44868113000a 0x16c00340098012))))) (q (w 0x1400180010012 0x5a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h59 h91 h95 h111 h115 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z891 18),(R u98 Z1836 98),Z2753⟩,⟨⟨(R u7 Z314 7),Z4050,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1119 82),Z2040,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,(R u82 Z1319 82),Z2228,Z3488⟩,⟨Z722,Z1541,Z2380,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z965 u91 91) u115 115),Z1887,Z2795⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,Z1184,Z2059,(R u127 Z3152 127)⟩,⟨Z621,Z1411,Z2267,Z3589⟩,⟨Z782,Z1646,(R (R Z2486 u111 111) u128 128),Z3879⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4005 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z460,Z4093,Z460,Z460⟩,Z1216,Z2109,Z3221⟩,⟨Z653,Z1478,(R Z2324 u111 111),Z3652⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),(R u59 Z2602 59),Z3913⟩⟩,⟨⟨⟨Z276,Z4033,Z276,Z276⟩,Z1064,(R (R Z2006 u71 71) u111 111),(R Z2959 u123 123)⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1235,(R u98 Z2161 98),Z3328⟩,⟨Z700,Z1509,Z2361,Z3759⟩,⟨Z820,Z1779,(R (R Z2724 u55 55) u61 61),(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3964 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),(R u98 Z1840 98),Z2767⟩,⟨⟨(R u7 Z320 7),Z4056,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1129,Z2044,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z600,(R Z4153 u115 115),Z600,Z600⟩,(R u82 Z1329 82),(R u124 Z2252 124),Z3495⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,(R Z2457 u47 47),Z3830⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3983 u91 91),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z974 18),Z1894,Z2805⟩,⟨⟨(R u1 Z423 1),Z4075,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1192,Z2063,(R u127 Z3162 127)⟩,⟨Z626,(R u124 Z1436 124),Z2276,Z3613⟩,⟨Z786,(R (R Z1655 u95 95) u128 128),Z2512,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4009,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1027,(R u98 Z1942 98),Z2904⟩,⟨⟨Z497,Z4102,Z497,Z497⟩,Z1223,(R u34 Z2119 34),(R Z3225 u128 128)⟩,⟨Z658,Z1493,Z2329,Z3684⟩,⟨Z808,(R u98 Z1735 98),Z2647,Z3918⟩⟩,⟨⟨⟨Z287,(R Z4037 u91 91),Z287,Z287⟩,Z1074,Z2011,(R Z2964 u123 123)⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,Z1268,Z2198,Z3341⟩,⟨Z704,Z1516,Z2365,Z3764⟩,⟨Z826,(R Z1795 u115 115),Z2730,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),Z1860,Z2781⟩,⟨⟨Z398,Z4061,Z398,Z398⟩,Z1168,Z2051,(R u124 Z3113 124)⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,(R u59 Z1350 59),Z2256,Z3524⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1620,(R Z2461 u64 64),Z3854⟩⟩,⟨⟨⟨Z175,Z3988,Z175,Z175⟩,(R u82 Z997 82),Z1901,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,Z2088,(R u127 Z3166 127)⟩,⟨Z634,(R u124 Z1440 124),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,(R u98 Z1949 98),(R Z2910 u128 128)⟩,⟨⟨(R Z511 u66 66),Z4107,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1227,(R u98 Z2145 98),(R u127 Z3254 127)⟩,⟨Z664,(R Z1497 u95 95),Z2339,Z3706⟩,⟨Z812,(R u98 Z1740 98),(R u124 Z2690 124),Z3924⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4041 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2019,(R u124 Z2994 124)⟩,⟨⟨(R Z562 u91 91),Z4134,(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1285 u91 91),(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨Z713,Z1530,Z2370,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2739,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 (R Z916 u66 66) 82),Z1880,Z2788⟩,⟨⟨(R Z402 u71 71),Z4067,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1179 u71 71) u95 95),Z2055,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨Z614,(R Z1362 u31 31),(R u124 Z2261 124),Z3553⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2479,Z3874⟩⟩,⟨⟨⟨Z187,Z3998,Z187,Z187⟩,(R u82 Z1007 82),(R u34 Z1906 34),Z2859⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,Z2096,(R (R Z3200 u61 61) u64 64)⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),Z2309,Z3639⟩,⟨Z794,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2583 82) 98),Z3908⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4022,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1052,(R (R Z1979 u47 47) u55 55),Z2944⟩,⟨⟨Z518,Z4113,Z518,Z518⟩,Z1231,(R u98 Z2154 98),Z3319⟩,⟨Z671,Z1502,Z2356,Z3739⟩,⟨Z816,Z1752,Z2700,Z3929⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4045 u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,(R u82 Z1109 82),Z2028,(R u124 Z3003 124)⟩,⟨⟨Z575,Z4140,Z575,Z575⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z718,Z1536,Z2376,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2748,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z894 18),(R u98 Z1837 98),Z2755⟩,⟨⟨(R u7 Z315 7),Z4052,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1120 82),Z2041,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,(R u82 Z1323 82),Z2236,Z3489⟩,⟨Z723,Z1542,Z2381,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z967 u91 91) u115 115),Z1888,Z2801⟩,⟨⟨(R u1 Z408 1),Z4072,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,Z2060,(R u127 Z3153 127)⟩,⟨Z622,(R Z1418 u60 60),(R u124 Z2268 124),Z3591⟩,⟨Z783,Z1649,(R Z2487 u128 128),Z3881⟩⟩,⟨⟨⟨Z194,(R Z4006 u115 115),Z194,Z194⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z2892⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,Z1217,Z2111,Z3222⟩,⟨Z654,Z1479,(R Z2325 u111 111),Z3661⟩,⟨Z805,(R u98 Z1730 98),(R u59 Z2603 59),Z3914⟩⟩,⟨⟨⟨Z277,(R Z4034 u91 91),Z277,Z277⟩,Z1069,(R (R Z2008 u71 71) u111 111),(R Z2960 u123 123)⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,Z1248,Z2170,Z3335⟩,⟨Z701,Z1510,Z2362,Z3761⟩,⟨Z821,Z1781,(R (R Z2726 u55 55) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3965,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u98 Z1841 98),Z2776⟩,⟨⟨(R u7 Z356 7),Z4058,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u7 Z1132 7),Z2045,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z601,(R Z4154 u115 115),Z601,Z601⟩,(R u82 Z1331 82),Z2253,Z3496⟩,⟨Z751,Z1551,(R (R Z2458 u47 47) u64 64),Z3831⟩⟩,⟨⟨⟨Z172,(R Z3984 u91 91),Z172,Z172⟩,(R u18 Z981 18),Z1898,(R u127 Z2834 127)⟩,⟨⟨(R u1 Z424 1),Z4078,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1196,Z2064,(R u127 Z3163 127)⟩,⟨Z628,Z1437,Z2285,Z3614⟩,⟨Z787,(R (R Z1656 u95 95) u128 128),(R Z2537 u115 115),Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4010,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1032,(R u98 Z1943 98),(R Z2906 u128 128)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,Z1224,(R u34 Z2125 34),(R Z3226 u128 128)⟩,⟨Z659,(R Z1494 u95 95),Z2331,Z3696⟩,⟨Z809,(R u98 Z1736 98),Z2653,Z3919⟩⟩,⟨⟨⟨Z288,(R Z4038 u91 91),Z288,Z288⟩,(R u18 Z1077 18),Z2013,Z2965⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,Z1271,Z2200,Z3380⟩,⟨Z706,Z1527,Z2367,Z3765⟩,⟨Z827,(R Z1796 u115 115),Z2732,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),Z1866,Z2782⟩,⟨⟨Z399,Z4064,Z399,Z399⟩,(R (R Z1176 u71 71) u95 95),Z2052,(R u124 Z3117 124)⟩,⟨⟨Z611,Z4161,Z611,Z611⟩,(R u59 Z1351 59),(R u124 Z2257 124),Z3536⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z1627 u31 31),Z2472,Z3866⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,(R u82 Z998 82),Z1903,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,Z2091,Z3177⟩,⟨Z645,(R Z1441 u91 91),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1044,(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨Z512,(R Z4108 u115 115),Z512,Z512⟩,Z1228,(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z666,(R Z1499 u95 95),Z2341,Z3733⟩,⟨Z813,(R u98 Z1742 98),(R u124 Z2691 124),Z3925⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4042 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2020,(R u124 Z2995 124)⟩,⟨⟨(R Z564 u91 91),(R Z4135 u115 115),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1288,(R Z2218 u111 111),Z3456⟩,⟨Z714,Z1533,Z2371,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2742,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,Z1881,Z2789⟩,⟨⟨(R Z403 u71 71),Z4068,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R Z1180 u71 71) u95 95),Z2056,(R u124 (R Z3121 u123 123) 124)⟩,⟨Z616,Z1394,Z2262,Z3560⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),(R (R Z2482 u111 111) u128 128),Z3875⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3999,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1008 82),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),Z2311,Z3641⟩,⟨Z795,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2586 82) 98),Z3909⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,Z1057,Z1990,Z2946⟩,⟨⟨Z525,(R Z4118 u115 115),Z525,Z525⟩,Z1232,(R u98 Z2157 98),Z3323⟩,⟨Z692,Z1503,Z2357,Z3741⟩,⟨Z817,Z1765,Z2710,Z3930⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4046 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1113 82),Z2031,(R u124 Z3004 124)⟩,⟨⟨Z579,(R Z4141 u115 115),Z579,Z579⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z719,Z1538,Z2377,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2750,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2761⟩,⟨⟨(R u7 Z317 7),Z4053,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1121 82),Z2042,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z597,Z4148,Z597,Z597⟩,(R u82 Z1325 82),Z2241,Z3491⟩,⟨Z724,Z1546,Z2435,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z969 u91 91) u115 115),Z1892,Z2802⟩,⟨⟨(R u1 Z420 1),(R Z4073 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,Z2061,(R u127 Z3154 127)⟩,⟨Z624,Z1432,(R u124 Z2269 124),Z3595⟩,⟨Z784,(R Z1653 u95 95),Z2488,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4007,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1021,(R u98 Z1937 98),Z2898⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,Z1218,Z2112,Z3223⟩,⟨Z656,Z1481,(R Z2326 u111 111),Z3680⟩,⟨Z806,(R u98 Z1731 98),(R u59 Z2608 59),Z3915⟩⟩,⟨⟨⟨Z281,(R Z4035 u91 91),Z281,Z281⟩,Z1070,(R (R Z2009 u71 71) u111 111),(R Z2961 u123 123)⟩,⟨⟨Z545,(R Z4127 u115 115),Z545,Z545⟩,Z1259,(R u59 Z2173 59),Z3337⟩,⟨Z702,Z1513,Z2363,Z3762⟩,⟨Z822,Z1790,Z2727,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3966,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),Z1850,Z2778⟩,⟨⟨Z369,(R Z4059 u115 115),Z369,Z369⟩,(R (R Z1151 u31 31) u55 55),Z2046,(R u124 Z3111 124)⟩,⟨⟨Z604,(R Z4155 u115 115),Z604,Z604⟩,(R u82 Z1332 82),Z2254,Z3498⟩,⟨(R (R Z772 u71 71) u111 111),Z1552,(R (R Z2459 u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨Z173,Z3986,Z173,Z173⟩,(R u18 Z983 18),Z1899,(R u127 Z2840 127)⟩,⟨⟨(R u1 Z426 1),Z4079,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1197,Z2076,(R u127 Z3164 127)⟩,⟨Z631,(R u124 Z1438 124),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),(R Z2538 u115 115),Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1038,(R u98 Z1944 98),(R Z2907 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1225,(R u34 Z2131 34),(R Z3227 u128 128)⟩,⟨Z660,(R Z1495 u95 95),Z2332,Z3697⟩,⟨Z810,(R u98 Z1737 98),Z2654,Z3921⟩⟩,⟨⟨⟨Z293,(R Z4039 u91 91),Z293,Z293⟩,(R u18 Z1081 18),Z2016,(R Z2989 u60 60)⟩,⟨⟨(R Z559 u91 91),Z4132,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1280,Z2205,Z3424⟩,⟨Z709,Z1528,Z2368,Z3799⟩,⟨Z828,Z1799,Z2733,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3970,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),Z1874,Z2783⟩,⟨⟨(R Z400 u71 71),Z4065,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1177 u95 95),Z2053,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z612,Z4164,Z612,Z612⟩,(R u59 Z1356 59),Z2258,Z3538⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2474,Z3868⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,(R u82 Z999 82),Z1904,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1210,Z2093,(R (R Z3198 u61 61) u64 64)⟩,⟨Z646,Z1447,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3905⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1046,Z1955,Z2912⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,Z1229,(R u98 Z2151 98),Z3317⟩,⟨Z669,Z1500,Z2343,Z3735⟩,⟨Z814,(R u98 (R Z1745 u66 66) 98),(R u124 Z2693 124),Z3927⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4043 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1107 82),Z2021,Z2997⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3458⟩,⟨Z715,Z1534,Z2374,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2746,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z941,Z1882,Z2793⟩,⟨⟨(R Z404 u71 71),Z4069,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1181 u71 71) u95 95),Z2057,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z617,Z1400,(R u124 Z2265 124),Z3572⟩,⟨Z780,(R Z1632 u64 64),(R (R Z2484 u111 111) u128 128),Z3877⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4000,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u34 Z1918 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z4091 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,Z2103,(R Z3202 u61 61)⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),Z2320,Z3644⟩,⟨Z796,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2587 82) 98),Z3911⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4028 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1058,Z1996,Z2948⟩,⟨⟨Z536,Z4123,Z536,Z536⟩,Z1233,(R u98 Z2158 98),Z3325⟩,⟨Z694,Z1504,Z2358,Z3756⟩,⟨Z818,Z1770,(R (R Z2721 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4047 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1114 82),Z2033,(R u124 Z3007 124)⟩,⟨⟨Z592,(R Z4142 u115 115),Z592,Z592⟩,(R u18 Z1306 18),Z2223,Z3465⟩,⟨Z720,Z1539,Z2378,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2751,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R u98 Z1839 98),Z2762⟩,⟨⟨(R u7 Z318 7),Z4055,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1126,Z2043,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R u82 Z1328 82),Z2250,Z3493⟩,⟨(R u7 Z735 7),Z1547,(R (R Z2456 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1893,Z2804⟩,⟨⟨(R u1 Z421 1),Z4074,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1191,Z2062,(R u127 Z3161 127)⟩,⟨Z625,(R u124 Z1433 124),Z2271,Z3596⟩,⟨Z785,(R (R Z1654 u95 95) u128 128),Z2499,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4008,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1023,(R u98 Z1938 98),Z2901⟩,⟨⟨Z486,Z4098,Z486,Z486⟩,Z1222,Z2115,(R Z3224 u128 128)⟩,⟨Z657,Z1490,(R Z2328 u111 111),Z3682⟩,⟨Z807,(R u98 Z1732 98),(R u59 Z2609 59),Z3917⟩⟩,⟨⟨⟨Z282,(R Z4036 u91 91),Z282,Z282⟩,Z1072,(R (R Z2010 u71 71) u111 111),(R Z2962 u123 123)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1260,(R u59 Z2178 59),Z3339⟩,⟨Z703,Z1515,Z2364,Z3763⟩,⟨Z823,(R Z1793 u115 115),Z2729,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3967,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),Z1852,Z2779⟩,⟨⟨Z395,Z4060,Z395,Z395⟩,Z1159,Z2047,(R u124 Z3112 124)⟩,⟨⟨Z605,(R Z4157 u115 115),Z605,Z605⟩,(R u59 Z1345 59),(R u124 Z2255 124),Z3521⟩,⟨(R (R Z773 u95 95) u111 111),Z1606,(R (R Z2460 u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨Z174,Z3987,Z174,Z174⟩,(R u18 Z985 18),Z1900,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,Z2083,(R u127 Z3165 127)⟩,⟨Z633,(R u124 Z1439 124),(R Z2298 u47 47),Z3617⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1039,(R u98 Z1948 98),(R Z2909 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4106,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1226,(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨Z663,(R Z1496 u95 95),Z2333,Z3703⟩,⟨Z811,(R u98 Z1739 98),(R Z2671 u60 60),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4040 u91 91),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1089 18),Z2017,(R u124 Z2992 124)⟩,⟨⟨(R Z561 u91 91),Z4133,(R Z561 u91 91),(R Z561 u91 91)⟩,(R Z1282 u91 91),Z2211,Z3451⟩,⟨Z711,Z1529,Z2369,Z3800⟩,⟨Z829,(R u34 Z1802 34),Z2738,Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R u82 Z914 82),Z1877,Z2787⟩,⟨⟨(R Z401 u71 71),Z4066,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1178 u71 71),Z2054,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z613,(R u59 Z1357 59),(R u124 Z2259 124),Z3543⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2476,Z3873⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,(R u82 Z1000 82),Z1905,(R Z2855 u115 115)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,Z2094,(R (R Z3199 u61 61) u64 64)⟩,⟨Z647,Z1455,Z2307,Z3632⟩,⟨Z793,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2577 82) 98),Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4021,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,Z1958,Z2922⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1230,(R u98 Z2152 98),Z3318⟩,⟨Z670,Z1501,Z2345,Z3738⟩,⟨Z815,Z1746,(R Z2696 u115 115),Z3928⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4044 u91 91) u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1108 82),Z2025,Z2998⟩,⟨⟨Z568,Z4137,Z568,Z568⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3460⟩,⟨Z716,Z1535,Z2375,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,Z2747,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3975 u115 115),(R u65 Z116 65),(R u65 Z116 65)⟩,Z949,Z1886,Z2794⟩,⟨⟨Z405,Z4070,Z405,Z405⟩,Z1182,Z2058,(R u127 Z3151 127)⟩,⟨Z618,Z1406,(R u124 Z2266 124),Z3582⟩,⟨Z781,Z1644,(R (R Z2485 u111 111) u128 128),Z3878⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4004,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z455,(R Z4092 u115 115),Z455,Z455⟩,Z1215,Z2106,Z3210⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R Z2323 u111 111),Z3651⟩,⟨Z797,(R u34 Z1720 34),(R u59 Z2596 59),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,Z1063,(R Z2005 u111 111),Z2958⟩,⟨⟨Z539,Z4124,Z539,Z539⟩,Z1234,(R u98 Z2160 98),Z3327⟩,⟨Z695,Z1507,Z2359,Z3758⟩,⟨Z819,Z1777,(R (R Z2722 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4049 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1115 82),Z2039,Z3016⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,(R u82 Z1316 82),Z2224,Z3467⟩,⟨Z721,Z1540,Z2379,Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2752,(R Z3955 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
