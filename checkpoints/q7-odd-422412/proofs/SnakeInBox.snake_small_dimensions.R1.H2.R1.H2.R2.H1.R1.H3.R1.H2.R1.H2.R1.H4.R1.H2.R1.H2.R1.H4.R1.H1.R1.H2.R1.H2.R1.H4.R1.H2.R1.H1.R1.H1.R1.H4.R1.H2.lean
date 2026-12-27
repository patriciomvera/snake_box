import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1764030 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14698504347) (lf 128658296356966) (lf 141838208024582)) (node (lf 100615985488019) (lf 2072763) (lf 100615985488019) (lf 100615985488019)) (node (lf 96768768688270) (lf 3318163) (lf 96768768688270) (lf 96768768688270)) (node (lf 129206509461643) (lf 1294366) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 13624270987) (lf 6375989279) (lf 13624270987) (lf 13624270987)) (node (lf 87421711769739) (lf 8658067577) (lf 87421711769739) (lf 87421711769739)) (node (lf 100617327796375) (lf 3391859) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843434513) (lf 133052584837166) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 113810124955783) (lf 15503769766) (lf 113810124955783) (lf 113810124955783)) (node (lf 720663361889681550) (lf 3359023) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1414164371814629402) (lf 113259361976336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232775721031) (lf 126456320278586) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 15944596496403) (lf 16174940336) (lf 15944596496403) (lf 15944596496403)) (node (lf 100067236438150) (lf 3293509) (lf 100067236438150) (lf 100067236438150)) (node (lf 21475885112) (lf 131951596797976) (lf 21475885112) (lf 21475885112)) (node (lf 66526426882073) (lf 1753174) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 9799024774) (lf 68725718605901) (lf 131957099724906) (lf 9799024774)) (node (lf 118208171532423) (lf 1925339) (lf 118208171532423) (lf 118208171532423)) (node (lf 16107577488) (lf 3457383) (lf 16107577488) (lf 16107577488)) (node (lf 12322848423588720623686) (lf 133051511095326) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 15944059559947) (lf 14564335777) (lf 15944059559947) (lf 15944059559947)) (node (lf 102815008776331) (lf 1056889) (lf 102815008776331) (lf 102815008776331)) (node (lf 100617260679318) (lf 3449251) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027448465) (lf 113261912113206) (lf 14027448465) (lf 14027448465))) (node (node (lf 1187857) (lf 1925227) (lf 1187857) (lf 1187857)) (node (lf 87421510402190) (lf 3359031) (lf 87421510402190) (lf 87421510402190)) (node (lf 12550824091) (lf 133050571571216) (lf 12550824091) (lf 12550824091)) (node (lf 12617996333166656897094) (lf 136351925076026) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 10470228117) (lf 1666395641519685682) (lf 10470228117) (lf 10470228117)) (node (lf 58827831894059) (lf 3408207) (lf 58827831894059) (lf 58827831894059)) (node (lf 12027664488512367419398) (lf 95667980976156) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14564384921) (lf 133055269191766) (lf 14564384921) (lf 14564384921)))) (node (node (node (lf 13355835527) (lf 16980353243) (lf 133057014022256) (lf 13355835527)) (node (lf 101715631349911) (lf 14020102025498824900700) (lf 101715631349911) (lf 101715631349911)) (node (lf 133603213631667) (lf 3285391) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300559) (lf 102266258800686) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 87420906365067) (lf 14497218720) (lf 87420906365067) (lf 87420906365067)) (node (lf 8043618172539877081226) (lf 3416479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524279136281) (lf 3375485) (lf 66524279136281) (lf 66524279136281)) (node (lf 12470404365078758055954) (lf 131953610063926) (lf 12470404365078758055954) (lf 12470404365078758055954))) (node (node (lf 10134659219) (lf 68727060930667) (lf 10134659219) (lf 10134659219)) (node (lf 10805829777) (lf 3375425) (lf 10805829777) (lf 10805829777)) (node (lf 516155) (lf 100065759117336) (lf 516155) (lf 516155)) (node (lf 119311441748167) (lf 1687630) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 47830836387863) (lf 13872528070710125199416) (lf 47830836387863) (lf 47830836387863)) (node (lf 128655344099466) (lf 3359063) (lf 128655344099466) (lf 128655344099466)) (node (lf 127008023044231) (lf 133051376877596) (lf 127008023044231) (lf 127008023044231)) (node (lf 12765570287955625001034) (lf 128657491050586) (lf 12765570287955625001034) (lf 12765570287955625001034)))) (node (node (node (lf 9664798854) (lf 6376087631) (lf 138555109113976) (lf 9664798854)) (node (lf 1269787) (lf 1056863) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947558) (lf 3457393) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 114363102478478) (lf 1425454) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 96217938911371) (lf 1612345848116297766) (lf 96217938911371) (lf 96217938911371)) (node (lf 121506572230805) (lf 3383707) (lf 121506572230805) (lf 121506572230805)) (node (lf 16644513974) (lf 3539325) (lf 16644513974) (lf 16644513974)) (node (lf 133055269986450) (lf 113262180548666) (lf 133055269986450) (lf 133055269986450))) (node (node (lf 12013756563) (lf 1657395039200706640) (lf 12013756563) (lf 12013756563)) (node (lf 56628540137479) (lf 3522881) (lf 56628540137479) (lf 56628540137479)) (node (lf 175930450886712) (lf 119856968712216) (lf 175930450886712) (lf 175930450886712)) (node (lf 118761685827734) (lf 133054732320846) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 87421443301523) (lf 2039992) (lf 87421443301523) (lf 87421443301523)) (node (lf 1360121175480778766) (lf 3391835) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1663051) (lf 102265185058846) (lf 1663051) (lf 1663051)) (node (lf 14832853203) (lf 1966192) (lf 14832853203) (lf 14832853203))))) (node (node (node (node (lf 1138823) (lf 990912328639266970) (lf 131956831289446) (lf 1138823)) (node (lf 118208171532435) (lf 1990891) (lf 118208171532435) (lf 118208171532435)) (node (lf 96768768655502) (lf 3359079) (lf 96768768655502) (lf 96768768655502)) (node (lf 128657491845258) (lf 126454441230366) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 11476885643) (lf 14832836817) (lf 11476885643) (lf 11476885643)) (node (lf 102815008792731) (lf 8658067569) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167352135846) (lf 3375481) (lf 101167352135846) (lf 101167352135846)) (node (lf 62127843418129) (lf 136351119769646) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 113811198697607) (lf 66528037642343) (lf 113811198697607) (lf 113811198697607)) (node (lf 87971601793174) (lf 3408175) (lf 87971601793174) (lf 87971601793174)) (node (lf 1414164371814563866) (lf 117657408552976) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232775720983) (lf 128655343566906) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 29139004497941) (lf 1990771) (lf 29139004497941) (lf 29139004497941)) (node (lf 126455515504774) (lf 3342661) (lf 126455515504774) (lf 126455515504774)) (node (lf 178126521466952) (lf 133051108442136) (lf 178126521466952) (lf 178126521466952)) (node (lf 66526426865689) (lf 126458199326806) (lf 66526426865689) (lf 66526426865689)))) (node (node (node (lf 1105927) (lf 68725718605853) (lf 133056611369066) (lf 1105927)) (node (lf 118209782210711) (lf 1925307) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 3309929) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623630) (lf 136350046027806) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 24740957921293) (lf 14765719760) (lf 24740957921293) (lf 24740957921293)) (node (lf 120407194820747) (lf 1056881) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515577) (lf 3473785) (lf 1515577) (lf 1515577)) (node (lf 131955422773392) (lf 117659958689846) (lf 131955422773392) (lf 131955422773392))) (node (node (lf 1225023080250851336) (lf 1630362445917470794) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 88521357631641) (lf 3408183) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550758555) (lf 85772107743256) (lf 12550758555) (lf 12550758555)) (node (lf 12617996333166656897046) (lf 138550948364346) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 1237015) (lf 16309174450) (lf 1237015) (lf 1237015)) (node (lf 102816082649227) (lf 3440975) (lf 102816082649227) (lf 102816082649227)) (node (lf 127008023109831) (lf 102265050841116) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711884953) (lf 136353804124246) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 11208417415) (lf 16980353181) (lf 136355548954736) (lf 11208417415)) (node (lf 119309428072601) (lf 1711438235534524524) (lf 119309428072601) (lf 119309428072601)) (node (lf 133602945163411) (lf 3375473) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858267791) (lf 113261375242286) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 87420906365063) (lf 63229100089443) (lf 87420906365063) (lf 87420906365063)) (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 3391869) (lf 3825541145) (lf 3825541145)) (node (lf 133605361377491) (lf 133053121708086) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 160532187676712) (lf 3408193) (lf 160532187676712) (lf 160532187676712)) (node (lf 516151) (lf 102264782405656) (lf 516151) (lf 516151)) (node (lf 119311441649815) (lf 126457662455886) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 30238247673863) (lf 13872528070710125068344) (lf 30238247673863) (lf 30238247673863)) (node (lf 1433647) (lf 3408215) (lf 1433647) (lf 1433647)) (node (lf 117661570228358) (lf 136349911810076) (lf 117661570228358) (lf 117661570228358)) (node (lf 12765570287955624935450) (lf 136354072559706) (lf 12765570287955624935450) (lf 12765570287955624935450)))) (node (node (node (lf 9597722763) (lf 6376087583) (lf 9597722763) (lf 9597722763)) (node (lf 32437539397643) (lf 1056831) (lf 32437539397643) (lf 32437539397643)) (node (lf 11437260579666835947542) (lf 3482023) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 114363102445710) (lf 126455514972206) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 113810124955787) (lf 1612345298024710182) (lf 113810124955787) (lf 113810124955787)) (node (lf 8117288054694580748428) (lf 3522833) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 136351858475160) (lf 3359103) (lf 136351858475160) (lf 136351858475160)) (node (lf 133055538421906) (lf 117660227125306) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 14161240211) (lf 1657395039200673872) (lf 14161240211) (lf 14161240211)) (node (lf 100617059360903) (lf 3547567) (lf 100617059360903) (lf 100617059360903)) (node (lf 175930450886712) (lf 1245208) (lf 175930450886712) (lf 175930450886712)) (node (lf 118211594469526) (lf 136353267253326) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 87421443301511) (lf 2072819) (lf 87421443301511) (lf 87421443301511)) (node (lf 97318524477583) (lf 3440987) (lf 97318524477583) (lf 97318524477583)) (node (lf 58829979639883) (lf 113260301500446) (lf 58829979639883) (lf 58829979639883)) (node (lf 14832853195) (lf 1982578) (lf 14832853195) (lf 14832853195))))) (node (node (node (node (lf 1204359) (lf 1810525) (lf 133056342933606) (lf 1204359)) (node (lf 118209782145171) (lf 1990875) (lf 118209782145171) (lf 118209782145171)) (node (lf 96218677297294) (lf 3408231) (lf 96218677297294) (lf 96218677297294)) (node (lf 7315628109) (lf 128653464518686) (lf 7315628109) (lf 7315628109))) (node (node (lf 13624369291) (lf 14832836769) (lf 13624369291) (lf 13624369291)) (node (lf 102815008776339) (lf 1056893) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167352135830) (lf 3408249) (lf 101167352135830) (lf 101167352135830)) (node (lf 62127843385361) (lf 138550143057966) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 113811198828687) (lf 13282160193960348811304) (lf 113811198828687) (lf 113811198828687)) (node (lf 87971601793166) (lf 3440943) (lf 87971601793166) (lf 87971601793166)) (node (lf 102816351084699) (lf 1179664) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641470535) (lf 131953878499386) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 10201768082) (lf 1666395641519816786) (lf 10201768082) (lf 10201768082)) (node (lf 126456052375686) (lf 3211591) (lf 126456052375686) (lf 126456052375686)) (node (lf 1630279) (lf 136349643374616) (lf 1630279) (lf 1630279)) (node (lf 66526426767385) (lf 128657222615126) (lf 66526426767385) (lf 66526426767385)))) (node (node (node (lf 10134610055) (lf 68725718556701) (lf 136355146301546) (lf 10134610055)) (node (lf 118209782145159) (lf 1794235) (lf 118209782145159) (lf 118209782145159)) (node (lf 63225878470707) (lf 3359083) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322848423588720590862) (lf 138549069316126) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 1171471) (lf 14765719712) (lf 1171471) (lf 1171471)) (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655833) (lf 3187075) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 1490998) (lf 1728595) (lf 1728595))) (node (node (lf 114909770817679) (lf 1630362445917470762) (lf 114909770817679) (lf 114909770817679)) (node (lf 10805829789) (lf 3359035) (lf 10805829789) (lf 10805829789)) (node (lf 846779546229620890) (lf 86871619387416) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12617969311018801217558) (lf 117661569302606) (lf 12617969311018801217558) (lf 12617969311018801217558))) (node (node (lf 30238247673875) (lf 68727597867123) (lf 30238247673875) (lf 30238247673875)) (node (lf 129205167055019) (lf 3457359) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211393151111) (lf 1277980) (lf 118211393151111) (lf 118211393151111)) (node (lf 136354006220952) (lf 138552827412566) (lf 136354006220952) (lf 136354006220952)))) (node (node (node (lf 13355901063) (lf 138553297944732) (lf 138554572243056) (lf 13355901063)) (node (lf 7969714099905612644488) (lf 1711438235534524508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 133053390676114) (lf 3408241) (lf 133053390676114) (lf 133053390676114)) (node (lf 113813078204559) (lf 117659421818926) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 113809185431687) (lf 1892455) (lf 113809185431687) (lf 113809185431687)) (node (lf 1279072873654468628) (lf 3482023) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8120639513) (lf 3416479) (lf 8120639513) (lf 8120639513)) (node (lf 120410953375891) (lf 136351656640566) (lf 120410953375891) (lf 120410953375891))) (node (node (lf 12013723795) (lf 13577380161132188991568) (lf 12013723795) (lf 12013723795)) (node (lf 1368103) (lf 3440961) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 113259898847256) (lf 516143) (lf 516143)) (node (lf 118761685926086) (lf 128656685744206) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 47832447000599) (lf 13872528070709319761976) (lf 47832447000599) (lf 47832447000599)) (node (lf 1360121175480811558) (lf 3424599) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 126457663250566) (lf 95668115193886) (lf 126457663250566) (lf 126457663250566)) (node (lf 12765570287405265141786) (lf 1884262) (lf 12765570287405265141786) (lf 12765570287405265141786)))) (node (node (node (lf 10403045515) (lf 6376054863) (lf 10403045515) (lf 10403045515)) (node (lf 50031738724379) (lf 778303) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835849238) (lf 3539313) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 113813011087502) (lf 128654538260526) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 113811198697611) (lf 1892550) (lf 113811198697611) (lf 113811198697611)) (node (lf 1302559) (lf 3522845) (lf 1302559) (lf 1302559)) (node (lf 16644513944) (lf 3383707) (lf 16644513944) (lf 16644513944)) (node (lf 1761367) (lf 119859250413626) (lf 1761367) (lf 1761367))) (node (node (lf 14161436819) (lf 1974480) (lf 14161436819) (lf 14161436819)) (node (lf 127005875364007) (lf 3195205) (lf 127005875364007) (lf 127005875364007)) (node (lf 21475885118) (lf 126454038577176) (lf 21475885118) (lf 21475885118)) (node (lf 1777753) (lf 138552290541646) (lf 1777753) (lf 1777753))) (node (node (lf 100615985504407) (lf 2072811) (lf 100615985504407) (lf 100615985504407)) (node (lf 96218744414351) (lf 3473755) (lf 96218744414351) (lf 96218744414351)) (node (lf 129207314800843) (lf 117658348077086) (lf 129207314800843) (lf 129207314800843)) (node (lf 14832853147) (lf 2031736) (lf 14832853147) (lf 14832853147))))) (node (node (node (node (lf 1204363) (lf 68725718605909) (lf 138553901154406) (lf 1204363)) (node (lf 100615985488007) (lf 1990843) (lf 100615985488007) (lf 100615985488007)) (node (lf 11879694480) (lf 3424615) (lf 11879694480) (lf 11879694480)) (node (lf 1695823) (lf 131951999451166) (lf 1695823) (lf 1695823))) (node (node (lf 13624500363) (lf 14832771233) (lf 13624500363) (lf 13624500363)) (node (lf 120407194820755) (lf 8658034801) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167352037526) (lf 3424633) (lf 101167352037526) (lf 101167352037526)) (node (lf 16174948559) (lf 102266795671606) (lf 16174948559) (lf 16174948559))) (node (node (lf 7600842263877932630150) (lf 13282196226605859799080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 87971601760398) (lf 3522863) (lf 87971601760398) (lf 87971601760398)) (node (lf 12550824107) (lf 128652524994576) (lf 12550824107) (lf 12550824107)) (node (lf 52232641470487) (lf 133053390143546) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 10470203538) (lf 1666395641519816754) (lf 10470203538) (lf 10470203538)) (node (lf 7046766631) (lf 3359055) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 138548666662936) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711885015) (lf 131955757547606) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 11208351879) (lf 68725718491165) (lf 138554169589866) (lf 11208351879)) (node (lf 48932092846089) (lf 2072701) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816619585683) (lf 3391851) (lf 102816619585683) (lf 102816619585683)) (node (lf 12322848423038629232654) (lf 100067235512366) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 43433863553039) (lf 14765654176) (lf 43433863553039) (lf 43433863553039)) (node (lf 8043618171440365453450) (lf 3326211) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639543) (lf 3219847) (lf 8120639543) (lf 8120639543)) (node (lf 63228026216531) (lf 128655075131446) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 5570453523) (lf 15772246187) (lf 5570453523) (lf 5570453523)) (node (lf 10805829785) (lf 3350935) (lf 10805829785) (lf 10805829785)) (node (lf 16912982172) (lf 95667712540696) (lf 16912982172) (lf 16912982172)) (node (lf 12617996332616565440534) (lf 119860592590926) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 30238650343447) (lf 13872528070710125199448) (lf 30238650343447) (lf 30238650343447)) (node (lf 129204361715851) (lf 3277139) (lf 129204361715851) (lf 129204361715851)) (node (lf 127007486173319) (lf 128653330300956) (lf 127007486173319) (lf 127007486173319)) (node (lf 1794139) (lf 1785946) (lf 1794139) (lf 1794139)))) (node (node (node (lf 13356032135) (lf 6376087639) (lf 138554706460786) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1711438235534458972) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 3441009) (lf 1499191) (lf 1499191)) (node (lf 114363102478534) (lf 119858445107246) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 96217938927759) (lf 1612345848116297798) (lf 96217938927759) (lf 96217938927759)) (node (lf 1279072873654468620) (lf 3547567) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12416630936) (lf 3441021) (lf 12416630936) (lf 12416630936)) (node (lf 133605092909203) (lf 138550679928886) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 14161207443) (lf 1657395039200706664) (lf 14161207443) (lf 14161207443)) (node (lf 56628540203047) (lf 3473729) (lf 56628540203047) (lf 56628540203047)) (node (lf 516127) (lf 117657945423896) (lf 516127) (lf 516127)) (node (lf 118761685926038) (lf 131955220676686) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 47832447049751) (lf 2040024) (lf 47832447049751) (lf 47832447049751)) (node (lf 1360121175480811534) (lf 3473751) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 126458200121478) (lf 100066161770526) (lf 126458200121478) (lf 126458200121478)) (node (lf 121510733439179) (lf 1917034) (lf 121510733439179) (lf 121510733439179)))) (node (node (node (lf 11476787339) (lf 6376054815) (lf 11476787339) (lf 11476787339)) (node (lf 87421711769747) (lf 210015311609918) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107859607) (lf 3359091) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 131953073193006) (lf 1712209) (lf 1712209))) (node (node (lf 96217938911367) (lf 1892518) (lf 96217938911367) (lf 96217938911367)) (node (lf 88521357582479) (lf 3178789) (lf 88521357582479) (lf 88521357582479)) (node (lf 1414164371814629418) (lf 102264245534736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232775721043) (lf 1523770) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 7748434236364146507923) (lf 1974448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127005875298439) (lf 3260741) (lf 127005875298439) (lf 127005875298439)) (node (lf 175930450886712) (lf 128653061865496) (lf 175930450886712) (lf 175930450886712)) (node (lf 48934106505241) (lf 119861129461846) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 118208171548823) (lf 2072795) (lf 118208171548823) (lf 118208171548823)) (node (lf 96768768688294) (lf 3539291) (lf 96768768688294) (lf 96768768688294)) (node (lf 120410416439435) (lf 119857371365406) (lf 120410416439435) (lf 120410416439435)) (node (lf 14698569883) (lf 2064508) (lf 14698569883) (lf 14698569883))))))
set_option maxRecDepth 65536 in
private def p1764030 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4420dc33d0605 0x107e19e82d0883b 0xc9a210c2b705b1 0x109616a84238652) (w 0x109e1938329062d 0xe3a214c33d0581 0x9ba215c15502a6 0xcf4191442d8486)) (q (w 0xacc1938272885f 0xc8a193c12f0567 0x10b411b84318836 0xcf416644338486) (w 0x10de212815e886b 0xad4184443984e6 0x10bc16443098476 0x10ee19e8312885f))) (q (q (w 0xae421ec2d102b9 0x41214fc29f0676 0x10a421e40ed81da 0xc4a21ec0f70677) (w 0xe9a21fc0f50852 0x3da220c15102a6 0x5441c8444381d2 0x344063444582aa)) (q (w 0x112604580c8888f 0xc0a08cc12f0231 0x109c12b43038876 0xa84128824304ea) (w 0xae4168815a8897 0x113e21a82d0889b 0x31a228c0dd047d 0x114062445380fe)))) (q (q (q (w 0x115e01c800888ab 0x2560f4807f0129 0x3e21c7c457071d 0x5440ae42c18582) (w 0xbb618d82ec88b3 0xb0616882b90581 0xb4e199833505a5 0x85c1bf431b82ba)) (q (w 0x11760b5819688b7 0xe5e1cb8045079d 0x117e10c821d07bd 0x252230c3330529) (w 0x10a41984095819e 0xe3410f83ec88c7 0xdec10f83cc88cb 0x88410e837c88cf))) (q (q (w 0x85c1f7446788ce 0xb22235c3e108d3 0x11be168846d867a 0xca417a411d823a) (w 0x11c619e82f085eb 0xb6412d82b70639 0xade15b82c685b3 0x4a2163c2f505d5)) (q (w 0xcd4199447381ba 0xae416681408667 0xb3622c814185a2 0x322178c41f05e1) (w 0x8441f7441f808a 0x11de01c80c488eb 0x75a23cc0790185 0x294004447b836a))))) (q (q (q (q (w 0xe4064447d8152 0x4740b0447f8152 0x1206160815c823b 0xbe2241c0a70185) (w 0xbce17982f9866a 0x12161ba821f0729 0xe04243c21f07c1 0xe4c11083748913)) (q (w 0xdf622d837c86eb 0xdf410f821b07bd 0xf7e06e810486fb 0x66c0cc8177004e) (w 0x8841ed445b807a 0x87c1f5448b8716 0xc0c12d448d8716 0xe2411983848607))) (q (q (w 0xf40758100891f 0x124e15a83188923 0xc8c24ac33d0619 0xc941588460892f) (w 0xa6421b432584e6 0xb040af4461853a 0xc32160c29d0532 0xa640ac430d8876)) (q (w 0xcf418f4499853a 0xc36186824c867b 0xa54169c2d302b5 0x5060a0815a8937) (w 0x415f832d0559 0x9b41c540d381a6 0x9cc0e1811a855b 0xae415883230596)))) (q (q (q (w 0xa7414c831f0642 0x46c21782728387 0x70c13481c7037e 0xc120e1c29d0532) (w 0xe320e3c321066a 0xa6421e4269855a 0xc52156c0e9053a 0x5dc0ce42b18666)) (q (w 0xb2215fc17f0573 0xc6c14a42c9889a 0xb26164811a852b 0xb2e096812f06c9) (w 0xe8a0a1c44f0285 0x322182c3c901d2 0x9b40e1431580d6 0x90c13a41c3821a))) (q (q (w 0xb9e21d82e68637 0x50215ac2b505ad 0xc620a0c29d0532 0x11bc08d42b5856a) (w 0xc3e19a830e85af 0x8aa18cc26d07b9 0xa6418d431f834e 0xc8612882968637)) (q (w 0x96202fc06900bd 0xca4183406984a2 0x4c00b81da860f 0xcb602281988653) (w 0x8e219ac16d03b5 0x78413943658862 0x10c608481028717 0x94407b8463052d)))))) (q (q (q (q (q (w 0x3de14e829901d2 0x4a214bc0450339 0x8641f7443b81c6 0x16c004444d87a2) (w 0x4460888128889f 0x117c1e782170799 0xf8410e83d088bf 0xf5410e83e488c7)) (q (w 0xd0c10e834088df 0xe4c10e83948683 0xf9c10e83d68687 0xc406880c48727) (w 0x56e152815a893b 0x92a21cc2a90871 0x740cc424b84a2 0xb8c0b1449f804a))) (q (q (w 0x128601d80c885c7 0x956216842704a9 0x9d2251c0cf0185 0x7740ea4437886e) (w 0x129e1218236894b 0x5ca254c0570249 0x12ae11e823f002e 0x58a0b7c16f0481)) (q (w 0x39c12342e185c2 0x10e211dc2370476 0xa9c2164247826a 0x10ce1538432885b) (w 0x208cc1530231 0xb740b14001855e 0x58e16f8162855f 0xaf215dc2db0575)))) (q (q (q (w 0xcbc15742bd85b6 0x58e1888162855f 0x216dc30105c1 0xc22d4001859e) (w 0xb760b28196859f 0x111216fc2f905d1 0x124c12b42e1850e 0x4d404e814085f3)) (q (w 0x1402b843a8603 0x96615a82588623 0x7d2197c2c7031d 0x840c141f585e6) (w 0x2ec028806488b7 0x9640ae40518186 0x2ee00280ae80cb 0x7c2032c25100c9))) (q (q (w 0xbb40c7425985be 0xce4210816085db 0xc0bb819a8673 0x20400444938042) (w 0x82c14a44ad810e 0x3c004429584da 0x9b41058324895f 0x12c61368438864b)) (q (w 0x92a019c033018d 0x9b4119842d092e 0x114e0678452892f 0x57a259c087018d) (w 0xb5c24c42d985b2 0x17418842d7821a 0x12d600881da8623 0x43408c80d5047d))))) (q (q (q (q (w 0x12de03f81d68233 0x6ea25cc2510521 0x15e0ec81d500ae 0x99c132804f0361) (w 0x6c613684b8809f 0x492133c17103b1 0x94414944b980b2 0x12f60b381c88977)) (q (w 0x99a12dc1a104b5 0x2240ec42678112 0x8f400b80e0897f 0x45409444c1847e) (w 0x130e04380df022b 0x12f2262c10f0251 0x5e416e44bd835e 0x131e0b5823c85bb))) (q (q (w 0xb9200fc01f0331 0x6040cc42af855e 0x13260db81d685cb 0x5ac22e845b0335) (w 0x76c0ca820288b7 0x80c0ca80c888bb 0x5be06f816e832b 0x73a265c0810185)) (q (w 0x762179c1f105e6 0x4d41da44cd83d2 0xad615a8068876b 0x3820a1c14308b1) (w 0x412070c00f01f6 0x3c408244cf81ca 0x28c06680c489a3 0x1356022819a89a7)))) (q (q (q (w 0xcbe0b3832f0979 0x7d60d781f50979 0x10da11cc41d0471 0xd40cd441d8486) (w 0x71c132403582da 0x10de2108498838f 0xb3217cc29905f1 0xb22166c29d0532)) (q (w 0xb2614e8299025a 0x6ec19a44bd821a 0x15602a8008866b 0x133c01180e509a1) (w 0x135e0c1829681cb 0x120a096c12d0239 0x5d40ed44838106 0x116226dc1b509b3))) (q (q (w 0x37409342b5856a 0xa64165811c89bb 0x9c267411d853a 0x66e0cd819902d6) (w 0x312267c0830185 0x38c08a44df8156 0x996119826489c3 0xfd20b4c2af02d1)) (q (w 0x9741fc42af898e 0x76c008817489c7 0x1384007811482eb 0xe7c156840883b7) (w 0x12b406442ad878a 0x48c043805489cb 0x14c0044055824e 0x3a4119824c80a7))))))) (q (q (q (q (q (q (w 0x9360d3825c8247 0x60600181810571 0x31221bc4370639 0x51409444e78142) (w 0x13a613e8214828b 0x13ae08280dd02ed 0x7840af84250635 0x109614e8299026a)) (q (w 0xa6014802b01a5 0xae03d803f018d 0x62a069c0a708f1 0x74257418b85be) (w 0xc8207fc10101fe 0xe0216fc20b0672 0x164094415782ae 0x11e625181568673))) (q (q (w 0x312251c03f0191 0x1ec03c8091071e 0x5540ab847900fa 0x33c015407982a6) (w 0x55c21583a708fa 0xae03c815302a2 0xefa03dc0cf018d 0xfc0044091814a)) (q (w 0x1f401f807a88f3 0x2a400481550732 0x1e40a88091077e 0x4f2015c1570056) (w 0x5441df407983ce 0x5d406e80468123 0x5d60d38108827b 0x31c062808908f9)))) (q (q (q (w 0x133a276c091095f 0xfc22b44cf814a 0x24426784ed08af 0xac045813689db) (w 0x4140dd832889df 0x52c06480ad050e 0x13bc06480a90012 0xd1222bc09108ae)) (q (w 0x29404180c9006e 0x128a277c09108ae 0x51c02f44a38112 0x128c00480830056) (w 0x4da02fc09101d6 0xbb417e41478056 0x51a176c1f102ca 0x20c06480fd0252))) (q (q (w 0x128c004805f00ba 0x4a202fc09101d6 0x52c02f40fd81b6 0xe3a02fc0cd0122) (w 0x12bc079803f02a6 0x11e406340f3899e 0x17c26780f30116 0x4da02fc09101d6)) (q (w 0x3ce05480390892 0x4f6002813d0989 0x75c09e81e70275 0x11407984ef0092) (w 0x20c04880a50192 0x53a024c02b08ae 0x1740a68281019a 0x13b422b80a50092))))) (q (q (q (q (w 0x11a024c09100be 0x38c06484c701a2 0x1400380a5099e 0x6ec03c81d680bf) (w 0x17c1438079851a 0x124215808b0056 0x44403c405f8122 0xac045805f098a)) (q (w 0xae024842b0122 0x12614e8259031d 0x8b202fc31907b1 0x52c0824079842a) (w 0x4460ee823081e7 0x44209dc1530759 0x4c0814111833e 0x90c12b4013801a))) (q (q (w 0x72416381888207 0x51e0e38236827b 0x132a0a5c17d0331 0x220bec0810672) (w 0x80a0c4c0a70156 0xf40cd41c782fe 0x72623e84488337 0x116212bc47d0191)) (q (w 0xa8c0344259854a 0xa8e151832080d3 0xc92081c2a70205 0x1426142c78542) (w 0x50e0a8814285fb 0xad20cdc0030335 0xa8414a42b58556 0xa86152849a852b)))) (q (q (q (w 0xbca0fac21903e9 0x55421e4217842e 0x4b60a9812c85e7 0x4f216fc2ab05bd) (w 0x55420e413d843a 0x6c615381b08633 0xcba0a1c2a50285 0xaac18c42a7843a)) (q (w 0xc8600684b48633 0xc52192c0db0229 0xc05d432f805a 0xce60bb82968177) (w 0x132a09ec1670279 0x5dc26b409f813e 0x107601180fe871f 0x10ae04084b90995))) (q (q (w 0x2221ec07d0185 0x111a02ac05501b6 0x5cc1204037806e 0xfa413683ec82e7) (w 0x4960158124888f 0x5a222bc24304b5 0x9b41ff416983c6 0x104222cc3fd07f6)) (q (w 0xa224dc41504da 0x2dc05a806100c6 0xa8c15880688053 0x3c006812680c3) (w 0x2d604584dc80c7 0x2de0ea81f7032d 0xd5a0cbc10d0785 0x40203bc07700de)))))) (q (q (q (q (q (w 0x756001800f01e2 0x7de10c821b06f5 0x1dc1a880710755 0x1de11c815880e3) (w 0x6620acc1670319 0xb4c149418d82fe 0x8e60cf82b48433 0x322151c0cf0461)) (q (w 0x3a417942b18132 0x4fe074813e85a7 0x41207ac33b01e9 0xed41a842f38086) (w 0x1d41a6433b8596 0x2c2038c1bd00e2 0x1032058c003000a 0x4bc1fe4305860a))) (q (q (w 0x5542404351875a 0xf2c074840e86f7 0x48e1288122876b 0x1014200826d0975) (w 0x137a201c403080e 0x29c26540318062 0x4960458124881f 0x110a038c11700e1)) (q (w 0x8740ac411782a2 0x4fe0a8813e82b3 0xf5c1e9805f0859 0x6ee0dd83208887) (w 0x7421580630011 0x18e04580c3018e 0x56612d82e702b1 0xdaa173c2110455)))) (q (q (q (w 0x562190c3bd0416 0xee4121802f0342 0xf241e2833f0782 0x109c216402f8776) (w 0x94413681598206 0x9441868102884f 0xd8c1b381038466 0x40c1f1430d86ba)) (q (w 0xc340f083ed07d2 0xf040f084268207 0xeec1e583c7078a 0x602186c3c306a6) (w 0x6404b403d807a 0x9c4047826e812f 0xc5c15d84230096 0x12e0d0825b063a))) (q (q (w 0x15406d80390391 0x494015810f024e 0x90c1fa40558116 0x23e1fc845904e2) (w 0x18a0c0c0db0311 0x21423d40638056 0xaee09a831884b7 0x43e08780850875)) (q (w 0x1122071c0e30989 0x20420f43178072 0x32e065843c8633 0xc2200fc027003d) (w 0x174254402781aa 0xc26083825e80bb 0x96012801d0571 0xa2408a800d09a1))))) (q (q (q (q (w 0x140018285051a 0x50c13f838c801b 0x50e144838501d2 0x12121aec0db0019) (w 0x50e04c83790286 0x45400b82010339 0x21c0208201800a 0x121c0a14427850a)) (q (w 0x11ba0a1c35d084e 0xee407a80e90512 0x4541f080d5043a 0x21c002829d0532) (w 0xa140a1834308ce 0x87416683b8884f 0x36c094810b07c2 0x50c2338087084e))) (q (q (w 0x75a0a1c28d0132 0x50c04681e703fe 0x5c0c1819c8287 0x109e0a1846a8307) (w 0x2bc05880cd018d 0x4a2058c0050006 0x5c00880b10292 0x109c04681e703b2)) (q (w 0xa1408a41438286 0x1404380c9001e 0x42c09f400f8286 0x3541688129086a) (w 0xa7414c80f502ba 0x87c1f2412981d2 0x3c244413f870a 0x79c13b400f851a)))) (q (q (q (w 0x1392007c00f02bb 0xc1be845f0082 0xf3a1f2c00f0286 0x7de0fb837f0442) (w 0x7640b6801109ca 0x3c1f2808d03ce 0xee2007c0030286 0xd0c1f0821d0252)) (q (w 0xa2408a846f01b6 0xa340438005050a 0xd7c21284088287 0xd4a1bfc40d0802) (w 0xf241e283c1084a 0xa1410043cf8252 0x50c02080c9015a 0x10941b34143810e))) (q (q (w 0x50c24442018832 0x6fc0e081468287 0x94417c832a828f 0xffc22c8243085a) (w 0xff41fa83f707f2 0x764142800f03ba 0x6fe0a1808d02da 0x7061c0822107a1)) (q (w 0xbe61c382bb0699 0x17c1ee825102b1 0xbe411083d507ae 0xe0c11083d280bf) (w 0x7640ee805e82b3 0xdd408a8017099a 0x3c245808d000a 0x9fc0df832502b2)))))))) (q (q (q (q (q (q (q (w 0xa140a1808d000a 0x8841eb400f851a 0x2b42244017870e 0x1406d803f022a) (w 0x7fc224405f811a 0x1408a81db0652 0x50c02f81bf811a 0x3e142800f051a)) (q (w 0x69c1ae80350611 0x3e00781c10286 0xd61d084b10749 0xd740078285037d) (w 0x902007c28d0286 0x50c00780df02e2 0x5a413a400f8512 0xb5420d8423046e))) (q (q (w 0x12640d181a505a2 0xa7414c824305b2 0x3c235405f826a 0xe0410d83ee8287) (w 0x11220b8c00f02d3 0x50c046800f0162 0x68e00283348163 0x2c2002c0050375)) (q (w 0x113402081a3050e 0x50c046800f02e2 0x57c17881cc801f 0xa7414c813503c2) (w 0x23605584a08083 0x2c61c6822107b9 0xa64121813505b1 0x22c0b44143853a)))) (q (q (q (w 0x9aa0b8c28508d6 0x5a2089c113036e 0x4a420641a3850a 0x4d416f41a58792) (w 0x9dc1fb83ff07fa 0xfbc1fc835b06da 0x1ec050849f0452 0x2401d8449018e)) (q (w 0x68c13d82830226 0xa142358171001e 0x5c6230831a8227 0x44e14281130899) (w 0x68e1f1821f0705 0x6de1f3821f070d 0xc8c0e2833d04c9 0x9a40a3842d0866))) (q (q (w 0x87c1218389091e 0x12920a3c13f091a 0x9941378165035a 0x106c19e8423094e) (w 0x8cc14c8331066e 0x6fe14981bb8486 0xfdc1ff82b5077d 0x6ec0d841c587f2)) (q (w 0xfdc1ff845907fa 0x76e1fc81cd87f6 0x11641fe81bb0521 0xffc12883fb0532) (w 0x7fe11083d88377 0x86e1c2822107a9 0xf820ffc1ff0711 0x44c0d181b7028e))))) (q (q (q (q (w 0xffa0a3c27f0512 0xb7421941a384fe 0xfdc22c8233092e 0xa240d1823787f6) (w 0x9520d1c1dd04fe 0xfdc1ff845904a2 0x67c12ac2430532 0x77413f82890346)) (q (w 0x44c1fa83f907fa 0x8ac0cf81c48347 0xa34144827f0346 0xa2410281da8347) (w 0x51c08981a304fe 0x9440df41a387ea 0x7fc058848b04da 0x68c0ac80170436))) (q (q (w 0xa240898299028e 0xad41bc414784fe 0x5660cf83e1043e 0x51e0a3815d0911) (w 0x129a0d1c19f0285 0x5a20dfc1650606 0x10941aa4147828e 0xfac10e83da83b7)) (q (w 0xe9424b83a083ff 0xf3c0ee839b0746 0x5e40c8837f0456 0xb41f08203055a) (w 0xc6406480cf0622 0x51c04080a7081e 0xa34089827f0512 0x94601d82be8323)))) (q (q (q (w 0x51c00781910012 0xc3416980348323 0xa7414c81e1026a 0xd6c1bf83cf0746) (w 0x20420780cf07c2 0xb401d80450012 0x64414681fb0572 0x51c089800f0512)) (q (w 0x89422e419184fe 0x24061831104b6 0x624046841f0192 0x51c00781910116) (w 0xf4c0ed83da8323 0x111c02541db843a 0xfac1e683570486 0xb41a081db07c6))) (q (q (w 0x103c06480cf01a2 0x44c14c8081014e 0x6441c9827f028e 0x1f40ed83e08097) (w 0x51c05583930192 0x644007804b0012 0x100c22b844283b7 0x11bc1c982990206)) (q (w 0xccc211831303fe 0x45c16182c50852 0x1384237807d01d2 0xa341a18289005e) (w 0xd040ed802d0072 0x12c00480ab093a 0x51c089800f0532 0x1382017c19104fe)))))) (q (q (q (q (q (w 0x12e0048317051a 0x22c0c484d9036a 0x44c0078191005e 0x3c004402f828e) (w 0x1f60a3800f04a2 0xfdc1df84950245 0xffc1fd83f50732 0xab4095815f05a2)) (q (w 0x38c064802d04f2 0x1f404080a70632 0x44c007829d0532 0xbc0a3828904fe) (w 0x23412d800880fb 0x3c03e808b03ce 0x574231802f028e 0x1f6235802f805e))) (q (q (w 0xaec1af812906a5 0xd3c180839081c7 0xda2071c0e3072e 0x38e071834b0576) (w 0xe6a081c1a50745 0x45e20083c10252 0x10241e28129073d 0xbc081811701c6)) (q (w 0x3c21d810b030e 0x38e0a3807d0116 0xd2c1ac829506c5 0xaec01a411786ce) (w 0xb3201ac117026a 0xfcc1e48373013a 0x101c2588404813b 0xb5424d82b28247)))) (q (q (q (w 0x4d4091815f006a 0x38c13e809d022e 0x33408581d703ba 0x43c21d8311019e) (w 0xa6422483190996 0xbc089800f053a 0xd60a3807d0116 0x4040cc824f01e1)) (q (w 0xdc06381090452 0x1640eb843b008a 0x2401a80a500b6 0x51c03e808b001e) (w 0x3fa01ac07d02ba 0x8c27080d10212 0xec22481c9018e 0x1f40458035000e))) (q (q (w 0x11340a38113001e 0xb1a017c24d005e 0xbc2314035826a 0x1f604284da80b7) (w 0x12a042c02f0381 0x13640c4807d0366 0x16c00780850116 0xbe017844d005e)) (q (w 0x6e40f6809300b9 0x5fc24f82028097 0x204053819480b7 0x8f4025805b0012) (w 0x47c09483988097 0xefc1fb8451047e 0x8ac117804b04f2 0x3c14682850512))))) (q (q (q (q (w 0xb02025c489005e 0x3dc1fb405b826a 0xe641fc83ff077e 0x7ec1968199005a) (w 0x81413f828d0512 0x12e244804b04ba 0x11aa02ec03b05c9 0x3a407a404b8096)) (q (w 0x35406e83b90686 0xf842378173043a 0xa7414c828d0512 0x12c007845f005e) (w 0x1f6263802e8097 0x8841bc40858096 0x2140e040938772 0x842288046813b))) (q (q (w 0x8ac11e81d10406 0x112404580c301a2 0x214025809d0312 0x75a010c00f005e) (w 0x30c010822503f2 0x3c04e808b0312 0x86042844d0096 0x11e14c837b0749)) (q (w 0x702025c29d048d 0x5a042c021034e 0x24c05880850472 0x84144821b051a) (w 0x1f40fb827f03ee 0xa7421f8068802f 0xeec10f837880fb 0x6dc0ac80208127)))) (q (q (q (w 0xa34144813f010a 0x21600b837d08ca 0x21400b827f06f9 0x96407c8390802f) (w 0x21614e8421056e 0x1a41af805b0739 0xab40818085063a 0x35402382770612)) (q (w 0x9fc1468289022a 0x33c12d8009062e 0x30c016804d0452 0x67c00781890892) (w 0x113400b808b0042 0x11e0178235055e 0x2ac0e3404d88c6 0x3c02dc0090372))) (q (q (w 0x8a4207804d008e 0xd82042c0170042 0xd4a04ec4130082 0x1f407483050082) (w 0x1034020835e80fb 0x1f41da80f48083 0x274020823f01aa 0xe64017819f053a)) (q (w 0x9dc01081a70532 0x59422881ad009a 0x5fc035819d0406 0x9fc01d808d0156) (w 0x21411683e1019e 0x1341468289008e 0x3c004802f002e 0x3240c9823c8083))))))) (q (q (q (q (q (q (w 0x840208081014e 0x106017804d002e 0x7f4062803b0011 0x3c0208227081e) (w 0x11ac010804d002e 0x1134007c285008e 0x5c15783e0802f 0xbc0078469046a)) (q (w 0x5e14e82d6801f 0x8614e82990431 0x9fc1fa823707f1 0x70412e84c703ba) (w 0x79c1fe81e70512 0x46c217831a805f 0x1054086813100de 0xedc203841906ce))) (q (q (w 0xfec01783cb071a 0xa3413f800f053a 0x97426381e903ba 0x70a017c1e70382) (w 0x87c1bb8041825e 0x12f41bb4047801e 0x1c41a6800f043e 0xe24023848d03d6)) (q (w 0x1194049821f06ee 0x9fc007802f07c2 0x9541fc4047851a 0x9541fe404d87ea) (w 0x79c26383f507f2 0x12240d3819f03ba 0xa2413f81c1008e 0xa3413f81c4808f)))) (q (q (q (w 0xc7c144822b033e 0x11e0b481c1008e 0x1be0cf843700d1 0x11e0b48285008d) (w 0x1c61fb81bb07e9 0x2da03ec1e707f9 0x9dc038408582d6 0x974042828907f2)) (q (w 0x7040178211040a 0x732017c285008e 0xfe413b82af0512 0x69c1118211040a) (w 0xa1401780470382 0x35c03b402f8912 0x4bc121829d0532 0xbe0178168808f))) (q (q (w 0x108c139827f08b1 0xff41a8849905aa 0xa140ee800f0532 0x2240194071889a) (w 0x116421c4033805e 0x8440ee8077853a 0x7a41ad8131050a 0xa8c19d408580fa)) (q (w 0x8aa049c02f001e 0x1164150409d80e2 0x8141ff82850163 0x1c4049829d013a) (w 0x120c004407184fe 0x1c6038844c8127 0xf7204ec0750591 0x33410a40b7843a))))) (q (q (q (q (w 0x112c1fc40d5805e 0x77415783f704ba 0x8c40f4833b0462 0xffc038800f01aa) (w 0x33c19d815a81ab 0x38e017800f053a 0x35613d80d507f9 0xffc1b682df09c5)) (q (w 0xcec06683ef07ee 0x8ac0f4802f045e 0x35613d800f01aa 0x2420f80a501c9) (w 0x13540cd816d03a6 0x3a6017800f008a 0x17c06c80730259 0x33c068835b068a))) (q (q (w 0x3c1d6802f0532 0x35c1b2827480bf 0x3a41ad83990262 0x17c11881dd03d2) (w 0xfd41fc82330486 0xfdc1fd845b049a 0xa6406a83fd075a 0x1c40de8187001e)) (q (w 0xbc04184c881ab 0x8c406684e88107 0x35606a802f0456 0x131c098817107e9) (w 0xeb412e835b07f2 0x3540ee81e907fa 0x2c206ac071001e 0xa141d683ff0596)))) (q (q (q (w 0x8ac1188205019e 0xbc007829d05ce 0x9841fc40b181aa 0x3a4119805f020e) (w 0xfd40de818707ee 0xa2401780d1098e 0xa1404283fb045e 0x3c05883fd075a)) (q (w 0x11ac038c0d500e2 0x7841428076810b 0x21417383e107fa 0x8c4067833b06b6) (w 0x2c6038802f001e 0x11640d88327066d 0xfe41fb828507f6 0x77414c825d0512))) (q (q (w 0x81400783ad07fa 0x33c117847507fe 0xbc058807103da 0x182038c08503de) (w 0xa7415040858342 0x2de05b83ec8163 0x3561f4821d07b1 0x33c20382010829)) (q (w 0x8741d440d7805e 0xd5a06cc00f0756 0x12fa074c355043a 0x9e2078c02f02da) (w 0xbc06780f5826e 0x3d207bc071001e 0x3dc11881eb001e 0x3d60d1807180e2)))))) (q (q (q (q (q (w 0xba037c06f00e1 0x11b408c40f784ce 0x33c11640f985a2 0xfe207fc02f03d2) (w 0x69c1fe82af01ea 0x25a080c44d00e2 0x85406080b90272 0xd6c03f84cd0326)) (q (w 0x6a4017800f0202 0x1c411180f1044e 0x50c1ad4097889a 0xbc0418067012a) (w 0xfe41578213033e 0x3c40d48019034e 0x6fa00cc0710446 0x641fd80570466))) (q (q (w 0xabc1fb83f90486 0xa64111809707fa 0x113403881a7033e 0xfe407a835a8033) (w 0x1c40d383fd055e 0x11ac00c80ff089a 0xa7414c80648033 0x62032c071033e)) (q (w 0xa1400cc46b02ba 0x38418a811c80cf 0x8fc073825f0312 0x8cc1fa824501ee) (w 0xc2c1778271009e 0xb6c0b1833d0846 0x83c16882d503ca 0x2c40718077041a)))) (q (q (q (w 0xfec22c836d06b6 0xff41d683f707f2 0x33c114833b00ce 0xbc0078299019a) (w 0x6f400c81ef00e2 0x19e10280b0809f 0x19c11681dd0961 0xd4414283fb08b2)) (q (w 0x3c14e804f07fa 0xf1a027c3ff0032 0x1032033c40b056a 0x1bc205407780ca) (w 0x3c19d806e8107 0xc40198092812b 0x94c0d5802f01a2 0x9fc00c8071009e))) (q (q (w 0x22407240318032 0x11406280c7015a 0x8cc02f80470732 0xa141fd84c707ea) (w 0xff41d683f707f2 0x3c0188187034e 0x6f400c8071005e 0xce231803182ba)) (q (w 0x67c1fb806107fd 0x69c1fc8211040a 0xce03880190066 0xf8410e80410771) (w 0x64142828d01aa 0xc40ff803101b2 0x10413f80b68083 0xfe2020c0310032))))) (q (q (q (q (w 0x11e0208071034e 0x9b41c5806f06bd 0x108c01883e10532 0x33c19d849905aa) (w 0x1dc0178047001e 0x6414280470106 0x3c01780cf0676 0xf2c07c80d6809f)) (q (w 0x13c20c83b7082e 0xbc067833b0932 0xa140388041034e 0xc400c828d07c2) (w 0x70c1e1404f801e 0xf840238083012a 0x752023c12f0062 0x16c11f84c10212))) (q (q (w 0xc40cf800f009a 0x1c402081a9034e 0x8b40ee8285051a 0x13c01780d30066) (w 0xa3414280470032 0xff400783ad0032 0x10600c827f07fe 0x354023c0750979)) (q (w 0x87406c80e90772 0x64142803107c2 0xf140238410809b 0x13e00783b106c2) (w 0x27202dc06506bd 0xf8402d8065032e 0xad41d3405b8062 0x3c033805b075e)))) (q (q (q (w 0x105a02dc071033e 0xedc1b383cb008e 0xc41f0804f00b6 0x69c00c8285001e) (w 0x641468071009a 0x8b200cc01904fe 0x33c02081eb0066 0xa0c00cc02f0032)) (q (w 0x113414480188063 0xb8c04d80008067 0x61403680730282 0x5c1b681e303ca) (w 0x33402582a10042 0xeb4086802f053a 0xa242344001801e 0x31c2738052802f))) (q (q (w 0x1e402b8193018a 0xbc113822301e2 0x11a41f0803100e2 0x41fd40218066) (w 0xffc22c83bf06b6 0x3c018833b07fa 0x131c230808e8003 0x1f41d6835b0262)) (q (w 0xa640108001045a 0xc40388033034e 0x6007846907c2 0x2007c19303b1) (w 0xa2423483e102ba 0x600c828b0032 0x7a425b8005089d 0x30c03d801d0062))))))))) (q (q (q (q (q (q (w 0xbc067845f00fe 0x1600c82890002 0x7a403f800f08a5 0x14017800100e2) (w 0x9f400c801707c2 0x5ec12540018032 0x3e000829e800b 0x75c0ec81ad05d9)) (q (w 0x62c0f840178002 0x7ca00cc00102f6 0x40f8401d8002 0xbe00081ce8043) (w 0x63a018c0010395 0xa941ff40018002 0xba020c27b0067 0x1041fd4047835a))) (q (q (w 0x12e003841c8083 0x322026c0dd0481 0x60c079404f81e6 0x36c12b40538516) (w 0x16e031813a80af 0x93402fc2ab07f1 0x19615483fc80c7 0xfd40bd81af0279)) (q (w 0x9fc25583f707de 0x79c1f083d104fa 0x18c01980650082 0x17c12e819f03ba) (w 0x7d401682b08067 0xcc13b4041854e 0xec0c6403380ca 0x3e019800e8077)))) (q (q (q (w 0xa2019c04300a5 0xa610581610266 0x22020c17b0081 0xe62009c4910026) (w 0xcc23e404382aa 0x22c16784ac8067 0x374092817680a7 0x2bc05d84d100b2)) (q (w 0x107c24f8033008a 0x135405981ef00a6 0x514179405f8492 0x18e20f847d01b6) (w 0x18c26881810779 0x1140a8841f093e 0x92402f805300c7 0xfc401d84ac80bf))) (q (q (w 0x36c23e403b80c6 0x12b41de841f01da 0x54401d805d0296 0x15c076403b808a) (w 0x494239817680af 0x15c05780bb00b2 0x11402e84ad083e 0x1960f784d50166)) (q (w 0x2c21082bd0051 0xd7c00e800905fe 0x107c03d8099014a 0x1941e1805308fe) (w 0x5e4022829b02a2 0x2e02f803b065a 0xcfc02e84ad00ad 0x54402f800b068e))))) (q (q (q (q (w 0x3bc1ef400b808a 0x11404584ad007a 0x11cc02c8008803b 0xefa014c41f02de) (w 0x1140a8801d00ae 0x164092838e8077 0x12b420f8009014e 0x11406d8430807b)) (q (w 0xf402c847280a7 0x12b420f80530012 0xf0c03083c480a7 0x11fc084801280b3) (w 0x14c00380590027 0x2c0cf81a70076 0x10c1c0813b02a2 0x1e00380128017))) (q (q (w 0x11c41f08165008d 0xc5c14b820300d6 0x2ac0bf808d0626 0xf0c1e2832100d2) (w 0x5440cf81a7000e 0x8141c0813b0086 0x7c04584ea8027 0xc00984d500c6)) (q (w 0x10c1c080450276 0x14c0d380628007 0xe0409d8003095a 0xa2419040038086) (w 0x82c001801d00ae 0x11409d81510016 0xe05980430702 0x115427380a906d5)))) (q (q (q (w 0xce2005c04502a2 0x1c1ef81a70926 0x2c066836b01d6 0x544043808b095a) (w 0x4ec0018381008a 0x36c079400b8086 0xdac23f80a50012 0x2c20f80c7019a)) (q (w 0xe0402281510006 0xca001c0430276 0x2ea005c41f015a 0x33420f80db001a) (w 0xf2006c045018e 0xf2c014800d04fa 0x127a005c1510016 0x107c005804b02ea))) (q (q (w 0x24412680068017 0x4ec001800b095a 0x92001c0430702 0x12b424e802307be) (w 0xdc02280870116 0x4ec02183810006 0x2f40ab400387a2 0x1e02480038006)) (q (w 0xe8a005c02b02ad 0x361b4834f006a 0x4400a804f05f9 0x4606e804d02e6) (w 0x54c22082870765 0x55417083a08027 0x7600580b4802b 0x4e00984510029)))))) (q (q (q (q (w 0xc0c3801d0021 0xc0c384aa8023 0x79c0f4800c802b 0xc0bd801703ba) (w 0x360aa83690416 0xb4006828b0739 0x22c09380df0392 0x4422280150016)) (q (w 0x4c131815502ae 0xa2c222400b8276 0x640888030801b 0x134c061802d00d6) (w 0xbec17a80a3019a 0x11141ca81af0042 0x46001817b02aa 0xe8400880cd00b5))) (q (q (w 0x554006839d05c2 0x4ec005815708a2 0x14400d84ac801b 0x33426980cb0186) (w 0x11e2008c4450146 0x12ca009c0c508ee 0x4c0508009007e 0x4406e80cd02fa)) (q (w 0x2c09d800d040a 0xe4269400b82ae 0x134c04f8478801b 0x24409d800d019a) (w 0x2c1fa400d82ae 0x1c19782168017 0xfe407d825e800f 0xd240048085098a)))) (q (q (q (w 0x11fc0648037007e 0x532008c1570006 0x3ac0828121029e 0x20404380090072) (w 0x5ec00381af0022 0xa1c006828f02ae 0xc00581670416 0xf82004c28b07ee)) (q (w 0x1a008c15700aa 0xd8c1af81af02f6 0x33c21e40138006 0x4c105834a802b) (w 0x11dc256401382ae 0x1411d40178186 0xbac185830f060e 0x78400082db05d2))) (q (q (w 0x324020802d03be 0x1c10382090466 0xc0bd8167035e 0x9c17b400182ae) (w 0x2fc01780eb020a 0x5c000806b095a 0xdbc1b881af0466 0xc0b380130012)) (q (w 0x2c1458287001a 0x60088157002a 0x2a423e84ad01f9 0x4ec0ab80010292) (w 0xefa000c0430122 0x41ff81510502 0x5441df828d07de 0x1e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1764030 : (runProg 5 (evenMask 217) (s1764030,get4 s1764030 0) p1764030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h95 h97 h111 h112 h114 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1764030 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u125 Z2322 125),Z4153,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z550,(R u127 (R u125 Z3154 125) 127),Z550,Z550⟩,⟨(R (R Z1179 u95 95) u119 119),Z3756,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1894,(R u114 Z3974 114),Z1894,Z1894⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z2402 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z646,(R u63 Z3265 63),Z646,Z646⟩,⟨Z1381,Z3835,Z1381,Z1381⟩,⟨Z2021,Z4031,Z2021,Z2021⟩⟩,⟨⟨Z344,(R (R (R Z2646 u113 113) u119 119) u123 123),Z344,Z344⟩,⟨(R Z772 u111 111),Z3536,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3906,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2175,Z4059,Z2175,Z2175⟩⟩,⟨⟨Z460,(R (R (R Z2910 u116 116) u119 119) u128 128),Z460,Z460⟩,⟨(R (R Z964 u81 81) u84 84),Z3639,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z3936,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32)⟩,⟨Z2233,(R u114 Z4117 114),Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2337,Z4158,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z556,(R u127 (R u125 Z3164 125) 127),Z556,Z556⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z3789,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z1979 u55 55),Z3978,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨Z249,(R u112 Z2479 112),Z249,Z249⟩,⟨Z658,(R u63 (R u32 Z3271 32) 63),Z658,Z658⟩,⟨(R (R Z1393 u95 95) u123 123),Z3861,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u112 Z2046 112),Z4038,(R u112 Z2046 112),(R u112 Z2046 112)⟩⟩,⟨⟨Z353,Z2700,Z353,Z353⟩,⟨(R (R Z776 u95 95) u111 111),Z3572,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u125 Z1492 125),Z3915,(R u125 Z1492 125),(R u125 Z1492 125)⟩,⟨(R Z2191 u59 59),Z4063,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R (R Z2935 u59 59) u61 61),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨Z1038,Z3682,Z1038,Z1038⟩,⟨(R Z1768 u33 33),Z3943,(R Z1768 u33 33),(R Z1768 u33 33)⟩,⟨(R u112 Z2256 112),Z4121,(R u112 Z2256 112),(R u112 Z2256 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u112 Z2358 112),Z4162,(R u65 Z127 65)⟩,⟨Z597,(R Z3198 u61 61),Z597,Z597⟩,⟨Z1274,Z3823,Z1274,Z1274⟩,⟨Z1988,Z4018,Z1988,Z1988⟩⟩,⟨⟨Z328,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z328,Z328⟩,⟨Z670,Z3331,Z670,Z670⟩,⟨Z1404,Z3873,Z1404,Z1404⟩,⟨(R Z2086 u33 33),Z4046,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩,⟨⟨(R u65 Z434 65),Z2755,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u112 Z812 112),Z3614,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3923,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2198,(R u114 Z4107 114),Z2198,Z2198⟩⟩,⟨⟨Z519,(R Z3093 u59 59),Z519,Z519⟩,⟨(R (R Z1074 u81 81) u86 86),Z3716,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1792,Z3958,Z1792,Z1792⟩,⟨(R Z2297 u61 61),Z4128,(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R u63 Z2396 63),Z4167,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z618,(R u63 Z3235 63),Z618,Z618⟩,⟨(R Z1363 u59 59),Z3829,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z2008 u111 111) u119 119),(R u114 Z4027 114),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z340,(R (R Z2616 u55 55) u59 59),Z340,Z340⟩,⟨Z704,Z3341,Z704,Z704⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z3879,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2114 u97 97) u106 106),Z4053,(R (R Z2114 u97 97) u106 106),(R (R Z2114 u97 97) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2883 u24 24) u55 55),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z937,Z3619,Z937,Z937⟩,⟨(R u32 (R (R Z1628 u24 24) u30 30) 32),Z3930,(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u32 (R (R Z1628 u24 24) u30 30) 32)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4111,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨Z539,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z539,Z539⟩,⟨(R (R Z1154 u24 24) u55 55),Z3735,(R (R Z1154 u24 24) u55 55),(R (R Z1154 u24 24) u55 55)⟩,⟨Z1852,Z3965,Z1852,Z1852⟩,⟨(R u125 Z2308 125),(R u114 Z4146 114),(R u125 Z2308 125),(R u125 Z2308 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2324 u111 111),Z4154,(R u65 Z24 65)⟩,⟨Z551,(R u127 (R u125 Z3161 125) 127),Z551,Z551⟩,⟨(R (R Z1180 u95 95) u119 119),Z3784,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1903 u97 97) u102 102),Z3975,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),(R u112 Z2472 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z647,(R u63 Z3266 63),Z647,Z647⟩,⟨(R (R Z1389 u95 95) u123 123),Z3858,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2027,Z4032,Z2027,Z2027⟩⟩,⟨⟨Z345,Z2652,Z345,Z345⟩,⟨(R (R Z773 u95 95) u111 111),Z3538,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3907,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2177,Z4060,Z2177,Z2177⟩⟩,⟨⟨Z471,Z2912,Z471,Z471⟩,⟨(R (R Z966 u81 81) u84 84),Z3641,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3937,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2239,Z4118,Z2239,Z2239⟩⟩⟩,⟨⟨⟨Z88,Z2339,Z4159,Z88⟩,⟨Z557,(R u127 (R u125 Z3165 125) 127),Z557,Z557⟩,⟨Z1235,Z3799,Z1235,Z1235⟩,⟨(R Z1982 u55 55),Z3979,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z261,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z261,Z261⟩,⟨Z659,(R u63 (R u32 Z3273 32) 63),Z659,Z659⟩,⟨Z1394,Z3862,Z1394,Z1394⟩,⟨(R (R Z2060 u100 100) u102 102),Z4039,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z2721 u55 55) u61 61),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z804,Z3574,Z804,Z804⟩,⟨(R u125 Z1493 125),Z3918,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨(R Z2193 u59 59),Z4064,(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩,⟨⟨Z512,(R (R (R Z2962 u113 113) u122 122) u123 123),Z512,Z512⟩,⟨Z1063,Z3683,Z1063,Z1063⟩,⟨Z1789,Z3945,Z1789,Z1789⟩,⟨(R u112 Z2268 112),Z4122,(R u112 Z2268 112),(R u112 Z2268 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u112 Z2371 112),Z4163,(R u65 Z128 65)⟩,⟨Z610,(R (R Z3199 u30 30) u61 61),Z610,Z610⟩,⟨Z1277,Z3826,Z1277,Z1277⟩,⟨Z1991,Z4022,Z1991,Z1991⟩⟩,⟨⟨Z331,Z2499,Z331,Z331⟩,⟨Z671,Z3333,Z671,Z671⟩,⟨(R u32 Z1411 32),Z3874,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2102,Z4047,Z2102,Z2102⟩⟩,⟨⟨(R u65 Z443 65),Z2859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3615,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3924,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2205,Z4108,Z2205,Z2205⟩⟩,⟨⟨Z520,(R Z3094 u59 59),Z520,Z520⟩,⟨Z1129,Z3718,Z1129,Z1129⟩,⟨(R (R Z1794 u97 97) u100 100),Z3959,(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩,⟨(R Z2300 u61 61),Z4131,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u63 Z2398 63),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z626,(R u63 Z3236 63),Z626,Z626⟩,⟨(R Z1364 u59 59),Z3830,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4028,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z341,(R (R Z2620 u55 55) u59 59),Z341,Z341⟩,⟨Z719,Z3399,Z719,Z719⟩,⟨(R (R Z1445 u84 84) u96 96),Z3880,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2115 u97 97) u106 106),Z4054,(R (R Z2115 u97 97) u106 106),(R (R Z2115 u97 97) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2884 u24 24) u55 55),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z960,Z3620,Z960,Z960⟩,⟨(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u114 Z3933 114),(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u32 (R (R Z1629 u16 16) u30 30) 32)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4112,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨Z543,(R u127 (R u125 Z3151 125) 127),Z543,Z543⟩,⟨Z1161,Z3737,Z1161,Z1161⟩,⟨Z1866,Z3969,Z1866,Z1866⟩,⟨(R u125 Z2310 125),(R u114 Z4148 114),(R u125 Z2310 125),(R u125 Z2310 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2329,Z4155,(R u65 Z25 65)⟩,⟨Z554,(R u127 (R u125 Z3162 125) 127),Z554,Z554⟩,⟨(R (R Z1181 u95 95) u119 119),Z3786,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1922 34),Z3976,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2474 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z656,(R u63 (R u32 Z3268 32) 63),Z656,Z656⟩,⟨(R (R Z1390 u95 95) u123 123),Z3859,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2030,Z4033,Z2030,Z2030⟩⟩,⟨⟨Z346,(R Z2670 u50 50),Z346,Z346⟩,⟨(R (R Z774 u95 95) u111 111),Z3539,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1490,(R u114 Z3911 114),Z1490,Z1490⟩,⟨Z2181,Z4061,Z2181,Z2181⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R Z2933 u59 59) u61 61),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R (R Z967 u81 81) u84 84),Z3644,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1746,Z3938,Z1746,Z1746⟩,⟨Z2243,Z4119,Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2348,Z4160,(R u65 Z125 65)⟩,⟨Z558,(R u127 (R u125 Z3166 125) 127),Z558,Z558⟩,⟨Z1248,Z3801,Z1248,Z1248⟩,⟨(R Z1983 u55 55),Z3980,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨Z300,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z300,Z300⟩,⟨Z660,Z3317,Z660,Z660⟩,⟨(R u32 Z1400 32),Z3866,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2064,(R u114 Z4043 114),Z2064,Z2064⟩⟩,⟨⟨Z388,(R (R Z2722 u55 55) u61 61),Z388,Z388⟩,⟨(R u112 Z807 112),Z3589,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R Z1494 u95 95),Z3919,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2194 u59 59),Z4103,(R Z2194 u59 59),(R Z2194 u59 59)⟩⟩,⟨⟨Z515,Z2966,Z515,Z515⟩,⟨Z1064,Z3684,Z1064,Z1064⟩,⟨Z1790,(R u114 Z3954 114),Z1790,Z1790⟩,⟨(R (R Z2273 u100 100) u106 106),Z4123,(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2380 u102 102) u106 106),Z4164,(R u65 Z129 65)⟩,⟨Z613,(R (R Z3200 u30 30) u61 61),Z613,Z613⟩,⟨(R (R Z1286 u81 81) u90 90),Z3827,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1997,Z4023,Z1997,Z1997⟩⟩,⟨⟨Z333,Z2594,Z333,Z333⟩,⟨(R (R Z694 u16 16) u30 30),Z3335,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u32 Z1413 32),Z3875,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2103,Z4048,Z2103,Z2103⟩⟩,⟨⟨(R u65 Z446 65),(R Z2880 u55 55),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z917,Z3616,Z917,Z917⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3928,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4109,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z522,(R Z3096 u59 59),Z522,Z522⟩,⟨(R (R Z1151 u24 24) u55 55),Z3719,(R (R Z1151 u24 24) u55 55),(R (R Z1151 u24 24) u55 55)⟩,⟨(R (R Z1795 u97 97) u100 100),Z3963,(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,⟨(R Z2302 u61 61),(R u114 Z4142 114),(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u63 Z2399 63),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z628,(R u63 Z3246 63),Z628,Z628⟩,⟨(R Z1366 u59 59),Z3832,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4029,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z342,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z342,Z342⟩,⟨Z724,Z3458,Z724,Z724⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z3881,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2170,Z4055,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z961,Z3633,Z961,Z961⟩,⟨(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z3934,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32)⟩,⟨Z2223,Z4113,Z2223,Z2223⟩⟩,⟨⟨Z544,(R u127 (R u125 Z3152 125) 127),Z544,Z544⟩,⟨Z1167,Z3738,Z1167,Z1167⟩,⟨Z1892,Z3970,Z1892,Z1892⟩,⟨(R u125 Z2312 125),(R u114 Z4150 114),(R u125 Z2312 125),(R u125 Z2312 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2335,Z4157,(R u65 Z28 65)⟩,⟨Z555,(R u127 (R u125 Z3163 125) 127),Z555,Z555⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z3787,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z1958,Z3977,Z1958,Z1958⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2476 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z657,(R u63 Z3269 63),Z657,Z657⟩,⟨(R (R Z1392 u95 95) u123 123),Z3860,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u112 Z2045 112),Z4034,(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩,⟨⟨Z349,(R Z2673 u50 50),Z349,Z349⟩,⟨(R (R Z775 u95 95) u111 111),Z3543,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u125 Z1491 125),Z3913,(R u125 Z1491 125),(R u125 Z1491 125)⟩,⟨Z2183,Z4062,Z2183,Z2183⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R Z2934 u59 59) u61 61),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u18 Z974 18),Z3680,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1763,Z3939,Z1763,Z1763⟩,⟨(R u112 Z2255 112),Z4120,(R u112 Z2255 112),(R u112 Z2255 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2349,Z4161,(R u65 Z126 65)⟩,⟨Z585,Z3177,Z585,Z585⟩,⟨Z1273,Z3803,Z1273,Z1273⟩,⟨(R Z1984 u55 55),Z4017,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨Z310,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z310,Z310⟩,⟨Z669,Z3327,Z669,Z669⟩,⟨(R u32 Z1401 32),Z3868,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2076,Z4045,Z2076,Z2076⟩⟩,⟨⟨(R u1 Z426 1),(R u125 Z2746 125),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u112 Z810 112),Z3613,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z3922,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R Z2196 u59 59),Z4104,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨Z518,(R Z3092 u59 59),Z518,Z518⟩,⟨Z1065,Z3703,Z1065,Z1065⟩,⟨Z1791,Z3956,Z1791,Z1791⟩,⟨Z2276,(R u114 Z4126 114),Z2276,Z2276⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z2394 63),Z4166,(R u65 Z130 65)⟩,⟨Z617,(R (R Z3201 u30 30) u61 61),Z617,Z617⟩,⟨Z1341,Z3828,Z1341,Z1341⟩,⟨(R (R Z2005 u111 111) u119 119),Z4024,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z334,(R (R Z2615 u55 55) u59 59),Z334,Z334⟩,⟨(R (R Z695 u16 16) u30 30),Z3339,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z3876,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2106,Z4049,Z2106,Z2106⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2881 u24 24) u55 55),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z935,Z3617,Z935,Z935⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3929,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4110,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨Z531,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z531,Z531⟩,⟨(R (R Z1153 u24 24) u55 55),Z3721,(R (R Z1153 u24 24) u55 55),(R (R Z1153 u24 24) u55 55)⟩,⟨(R (R Z1796 u97 97) u100 100),Z3964,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩,⟨Z2307,(R u114 Z4144 114),Z2307,Z2307⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u63 Z2401 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z645,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z645,Z645⟩,⟨Z1375,Z3833,Z1375,Z1375⟩,⟨Z2011,Z4030,Z2011,Z2011⟩⟩,⟨⟨Z343,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z343,Z343⟩,⟨Z755,Z3488,Z755,Z755⟩,⟨(R (R Z1469 u30 30) u61 61),Z3902,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2171,(R u114 Z4058 114),Z2171,Z2171⟩⟩,⟨⟨Z455,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),Z455,Z455⟩,⟨Z963,Z3637,Z963,Z963⟩,⟨(R u32 (R (R Z1631 u16 16) u24 24) 32),Z3935,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u32 (R (R Z1631 u16 16) u24 24) 32)⟩,⟨Z2232,Z4114,Z2232,Z2232⟩⟩,⟨⟨Z545,(R u127 (R u125 Z3153 125) 127),Z545,Z545⟩,⟨(R (R Z1177 u95 95) u119 119),Z3741,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1893,Z3971,Z1893,Z1893⟩,⟨(R u125 Z2321 125),(R u114 Z4152 114),(R u125 Z2321 125),(R u125 Z2321 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1764030 ok1764030)
