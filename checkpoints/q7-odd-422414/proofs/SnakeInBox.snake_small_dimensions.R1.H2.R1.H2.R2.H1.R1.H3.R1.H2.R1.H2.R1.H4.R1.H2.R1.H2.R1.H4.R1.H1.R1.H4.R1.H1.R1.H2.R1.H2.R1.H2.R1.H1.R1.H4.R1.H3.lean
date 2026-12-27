import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7084382990303170461848) (lf 2007229) (lf 136355146301546)) (node (lf 12013723795) (lf 5973352521) (lf 3440993) (lf 12013723795)) (node (lf 53330676293661) (lf 118211661586583) (lf 548892) (lf 53330676293661)) (node (lf 96218744414351) (lf 8855486620552901755048) (lf 128655075131446) (lf 96218744414351))) (node (node (lf 11208417415) (lf 12685107373) (lf 3522841) (lf 11208417415)) (node (lf 118208171548823) (lf 13893197963) (lf 3506545) (lf 118208171548823)) (node (lf 1482921) (lf 136903762043081) (lf 117658348077086) (lf 1482921)) (node (lf 1466419) (lf 16175177963) (lf 12885450816) (lf 1466419))) (node (node (lf 13624500363) (lf 1441187618913452080) (lf 3277107) (lf 13624500363)) (node (lf 32437673615371) (lf 113813011087502) (lf 9663905808) (lf 32437673615371)) (node (lf 7046897705) (lf 1053968771944571042) (lf 12886237248) (lf 7046897705)) (node (lf 12416622771) (lf 7852679267) (lf 16107044931) (lf 12416622771))) (node (node (lf 113811198697607) (lf 56630151012359) (lf 3342661) (lf 113811198697607)) (node (lf 10671579279) (lf 63227757748243) (lf 102264782405656) (lf 10671579279)) (node (lf 8633913990596238000266) (lf 127558852821190) (lf 1425509) (lf 8633913990596238000266)) (node (lf 66524279136309) (lf 1117027414004498612) (lf 15435874400) (lf 66524279136309)))) (node (node (node (lf 1204363) (lf 3959840795) (lf 3187075) (lf 1204363)) (node (lf 14161436819) (lf 15638012103) (lf 3539297) (lf 14161436819)) (node (lf 53330676293649) (lf 118761685827734) (lf 15435874332) (lf 53330676293649)) (node (lf 35737416605713) (lf 7315742819) (lf 105565599039546) (lf 35737416605713))) (node (node (lf 110511187435657) (lf 1581243) (lf 3440927) (lf 110511187435657)) (node (lf 118209782145171) (lf 5436448843) (lf 3375481) (lf 118209782145171)) (node (lf 1876149) (lf 119311374549144) (lf 126454441230366) (lf 1876149)) (node (lf 92487031319405306755432466) (lf 62129454063665) (lf 12885729344) (lf 92487031319405306755432466))) (node (node (lf 43432789811215) (lf 12953526449) (lf 3522871) (lf 43432789811215)) (node (lf 12550627475) (lf 62128917192783) (lf 102264245534736) (lf 12550627475)) (node (lf 12416589993) (lf 860261) (lf 1876131) (lf 12416589993)) (node (lf 16443187381) (lf 7718199347) (lf 13825212494) (lf 16443187381))) (node (node (lf 82209907429036952849072140) (lf 127007486189767) (lf 3440975) (lf 82209907429036952849072140)) (node (lf 18144022470673) (lf 133605092909203) (lf 117657945423896) (lf 18144022470673)) (node (lf 7315267629) (lf 127008761233574) (lf 16107552880) (lf 7315267629)) (node (lf 66524279136281) (lf 1693419988130136120) (lf 16643981408) (lf 66524279136281)))) (node (node (node (lf 1105927) (lf 846779546229620890) (lf 3293443) (lf 1105927)) (node (lf 47830836387863) (lf 15638143177) (lf 3457383) (lf 47830836387863)) (node (lf 417827) (lf 53332287348809) (lf 10603487262) (lf 417827)) (node (lf 62126769446929) (lf 129758144512202) (lf 12483035194) (lf 62126769446929))) (node (node (lf 1812062219) (lf 1532087) (lf 3195173) (lf 1812062219)) (node (lf 6715326495144419672198) (lf 44535523106831) (lf 3539321) (lf 6715326495144419672198)) (node (lf 10847144904496058220550) (lf 14094516378) (lf 136350046027806) (lf 10847144904496058220550)) (node (lf 133603213631667) (lf 1657386792259289136) (lf 131954281152576) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 811075) (lf 3408193) (lf 96216999387271)) (node (lf 33537051025421) (lf 132505178595529) (lf 9664462864) (lf 33537051025421)) (node (lf 10994736873683535806474) (lf 1908965) (lf 16643981347) (lf 10994736873683535806474)) (node (lf 1396146674501828630) (lf 133605831098546) (lf 133054732320846) (lf 1396146674501828630))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 3342675) (lf 7674638247921714299016)) (node (lf 53328528793625) (lf 1761367) (lf 131951596797976) (lf 53328528793625)) (node (lf 12685025453) (lf 108807456308923179341512744) (lf 105565330604086) (lf 12685025453)) (node (lf 136901614297269) (lf 136905574121656) (lf 16241279077) (lf 136901614297269)))) (node (node (node (lf 11208302727) (lf 35738222026781) (lf 3482023) (lf 11208302727)) (node (lf 30238650327047) (lf 1663051) (lf 3285391) (lf 30238650327047)) (node (lf 1466531) (lf 53332287332377) (lf 102265185058846) (lf 1466531)) (node (lf 132503030833297) (lf 129207784521898) (lf 128655343566906) (lf 132503030833297))) (node (node (lf 10403045515) (lf 1499295) (lf 3162407) (lf 10403045515)) (node (lf 17044376608787) (lf 1504245711217672206) (lf 3342715) (lf 17044376608787)) (node (lf 6715398561535624495238) (lf 1585320401054597152) (lf 12215148598) (lf 6715398561535624495238)) (node (lf 4094074931) (lf 132506990739632) (lf 14362001475) (lf 4094074931))) (node (node (lf 113811198713999) (lf 1867976) (lf 3522881) (lf 113811198713999)) (node (lf 1288047087694594070) (lf 131955422773448) (lf 10200776728) (lf 1288047087694594070)) (node (lf 129205167055019) (lf 57731273252903) (lf 1425475) (lf 129205167055019)) (node (lf 101717107957911) (lf 16712114419) (lf 15369683030) (lf 101717107957911))) (node (node (lf 3422724115) (lf 963883583378350214) (lf 3490135) (lf 3422724115)) (node (lf 35736342732825) (lf 1540279456911474758) (lf 1425436) (lf 35736342732825)) (node (lf 15906218125) (lf 136904835915945) (lf 12214599734) (lf 15906218125)) (node (lf 136901614280857) (lf 942139) (lf 128658296356966) (lf 136901614280857))))) (node (node (node (node (lf 1138823) (lf 33539064487963) (lf 1941693) (lf 133057014022256)) (node (lf 14161207443) (lf 7047159881) (lf 3473761) (lf 14161207443)) (node (lf 35736342700049) (lf 118761685926086) (lf 13825064988) (lf 35736342700049)) (node (lf 11745452175) (lf 9150634525732254580904) (lf 131953610063926) (lf 11745452175))) (node (node (lf 13355901063) (lf 12953559221) (lf 3391773) (lf 13355901063)) (node (lf 118207768879239) (lf 129206509461643) (lf 3539313) (lf 118207768879239)) (node (lf 1876137) (lf 119311441666201) (lf 10603986974) (lf 1876137)) (node (lf 32439284441139) (lf 15906726061) (lf 113262583201856) (lf 32439284441139))) (node (node (lf 11543879818) (lf 1441187618913452064) (lf 3359031) (lf 11543879818)) (node (lf 10671579283) (lf 1712209) (lf 86871082516496) (lf 10671579283)) (node (lf 11879653543) (lf 1089997568963535010) (lf 1335363) (lf 11879653543)) (node (lf 12685058227) (lf 7852679251) (lf 16241279043) (lf 12685058227))) (node (node (lf 113811198828687) (lf 56630687883271) (lf 3342663) (lf 113811198828687)) (node (lf 10671546511) (lf 12470512450370236071954) (lf 105563317338136) (lf 10671546511)) (node (lf 3020251149) (lf 127558852821158) (lf 1876142) (lf 3020251149)) (node (lf 35737953558569) (lf 2039929) (lf 15704342624) (lf 35737953558569)))) (node (node (node (lf 1335435) (lf 11584825526706189451290) (lf 3227907) (lf 1335435)) (node (lf 1237015) (lf 13490512009) (lf 3162467) (lf 1237015)) (node (lf 105563922088088) (lf 118211594469526) (lf 15704342556) (lf 105563922088088)) (node (lf 62126769446957) (lf 7315742795) (lf 12482797626) (lf 62126769446957))) (node (node (lf 1138699) (lf 1581239) (lf 3473695) (lf 1138699)) (node (lf 118208171532423) (lf 7315497035) (lf 3424633) (lf 118208171532423)) (node (lf 1026919682631073954) (lf 136354006106264) (lf 128653464518686) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 1657386792527921232) (lf 15369502784) (lf 133602945179827))) (node (node (lf 43432789794827) (lf 581699) (lf 3359035) (lf 43432789794827)) (node (lf 12550627467) (lf 53331750412305) (lf 105562780467216) (lf 12550627467)) (node (lf 15637815465) (lf 893029) (lf 15704809578) (lf 15637815465)) (node (lf 1499191) (lf 134156727894226) (lf 15369617486) (lf 1499191))) (node (node (lf 82209907429036952849072136) (lf 127008023060679) (lf 3457359) (lf 82209907429036952849072136)) (node (lf 35736342749213) (lf 16309182611) (lf 10201333784) (lf 35736342749213)) (node (lf 11879686315) (lf 1908841) (lf 16241770610) (lf 11879686315)) (node (lf 66524816023605) (lf 1693419987324829752) (lf 15704342629) (lf 66524816023605)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 3326211) (lf 1543626759)) (node (lf 47832447000599) (lf 14564270217) (lf 3506535) (lf 47832447000599)) (node (lf 811043) (lf 66526963769431) (lf 10940039198) (lf 811043)) (node (lf 132503030849709) (lf 129758144512170) (lf 12483076154) (lf 132503030849709))) (node (node (lf 5033287691) (lf 1532079) (lf 3260709) (lf 5033287691)) (node (lf 7896026205551422750854) (lf 1504246261309063238) (lf 3187075) (lf 7896026205551422750854)) (node (lf 127005338443943) (lf 193520556769360) (lf 1425443) (lf 127005338443943)) (node (lf 133602945163411) (lf 132507057856721) (lf 133053792796736) (lf 133602945163411))) (node (node (lf 113809185431687) (lf 696397) (lf 3440961) (lf 113809185431687)) (node (lf 10478020867438799962132) (lf 114912858284177) (lf 131951059927056) (lf 10478020867438799962132)) (node (lf 129204361732267) (lf 1941733) (lf 12215238710) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 2007157) (lf 136353267253326) (lf 1396146674501730326))) (node (node (lf 7674638256168252850316) (lf 118211393151111) (lf 3359063) (lf 7674638256168252850316)) (node (lf 35736342749201) (lf 48934106587159) (lf 133051108442136) (lf 35736342749201)) (node (lf 15906250925) (lf 136905372803303) (lf 12214362166) (lf 15906250925)) (node (lf 136901614297257) (lf 136905573990584) (lf 16242221170) (lf 136901614297257)))) (node (node (node (lf 10134610055) (lf 35738221977629) (lf 3547567) (lf 10134610055)) (node (lf 47830836371463) (lf 43435877294091) (lf 3375473) (lf 47830836371463)) (node (lf 1859747) (lf 66526963769417) (lf 105563719991326) (lf 1859747)) (node (lf 132504104607913) (lf 1941613) (lf 131953878499386) (lf 132504104607913))) (node (node (lf 11476787339) (lf 1433759) (lf 3211559) (lf 11476787339)) (node (lf 17044376608779) (lf 114363102478534) (lf 3416479) (lf 17044376608779)) (node (lf 8486322021408760414342) (lf 1859683) (lf 12482723875) (lf 8486322021408760414342)) (node (lf 3825639445) (lf 132506990543024) (lf 786499) (lf 3825639445))) (node (node (lf 113810124955787) (lf 1630279) (lf 3547567) (lf 113810124955787)) (node (lf 1288047087694594062) (lf 114912791167120) (lf 86871619387416) (lf 1288047087694594062)) (node (lf 129204361715851) (lf 1612345848116297798) (lf 13825851470) (lf 129204361715851)) (node (lf 12416639143) (lf 136905641320629) (lf 128657222615126) (lf 12416639143))) (node (node (lf 5570224147) (lf 1035941177416278150) (lf 3539287) (lf 5570224147)) (node (lf 53328528777241) (lf 1540279456911474710) (lf 12214255644) (lf 53328528777241)) (node (lf 11879702699) (lf 136905372803273) (lf 12214640694) (lf 11879702699)) (node (lf 136902151184553) (lf 876603) (lf 131956831289446) (lf 136902151184553))))) (node (node (node (node (lf 1204359) (lf 4094124083) (lf 16376496316) (lf 136355548954736)) (node (lf 12013756563) (lf 14027399367) (lf 3490145) (lf 12013756563)) (node (lf 53328528744465) (lf 972895731106496662) (lf 14362001436) (lf 53328528744465)) (node (lf 792729753094504590) (lf 9150666052578913616040) (lf 133053121708086) (lf 792729753094504590))) (node (node (lf 13356032135) (lf 12953559213) (lf 3359007) (lf 13356032135)) (node (lf 118209782161559) (lf 15772246155) (lf 3342709) (lf 118209782161559)) (node (lf 1482925) (lf 136903762043033) (lf 10604027934) (lf 1482925)) (node (lf 32439284424723) (lf 16175177901) (lf 117660629778496) (lf 32439284424723))) (node (node (lf 1171471) (lf 1441187618913386528) (lf 3424567) (lf 1171471)) (node (lf 10671579275) (lf 53331750412365) (lf 11678122000) (lf 10671579275)) (node (lf 12416524455) (lf 1089999767986790562) (lf 13825761358) (lf 12416524455)) (node (lf 16443154611) (lf 7852679219) (lf 16643981379) (lf 16443154611))) (node (node (lf 7600842263877932630150) (lf 98531217785703672605851654) (lf 3342667) (lf 7600842263877932630150)) (node (lf 1318945) (lf 16309215443) (lf 10201096216) (lf 1318945)) (node (lf 4094042157) (lf 1044962122311188646) (lf 15436464230) (lf 4094042157)) (node (lf 35737953558553) (lf 1693419988130267224) (lf 16107044960) (lf 35737953558553)))) (node (node (node (lf 1335443) (lf 12550824107) (lf 3260675) (lf 1335443)) (node (lf 47830433718291) (lf 14564335817) (lf 3359079) (lf 47830433718291)) (node (lf 319523) (lf 1777753) (lf 16241279004) (lf 319523)) (node (lf 35737416572945) (lf 130307900334283) (lf 113262180548666) (lf 35737416572945))) (node (node (lf 1006739467) (lf 1581231) (lf 3522847) (lf 1006739467)) (node (lf 118209782210711) (lf 5436448781) (lf 3449251) (lf 118209782210711)) (node (lf 1368103) (lf 1728715) (lf 131951999451166) (lf 1368103)) (node (lf 133603213615283) (lf 1657386792527921200) (lf 126456722931776) (lf 133603213615283))) (node (node (lf 43432789794823) (lf 614467) (lf 3350935) (lf 43432789794823)) (node (lf 837756402512576650) (lf 62127843434513) (lf 9664225296) (lf 837756402512576650)) (node (lf 12416524425) (lf 958565) (lf 16241279011) (lf 12416524425)) (node (lf 31339772698647) (lf 134156727894194) (lf 128656685744206) (lf 31339772698647))) (node (node (lf 6493974569610265067656) (lf 118210990497927) (lf 3490127) (lf 6493974569610265067656)) (node (lf 53328528793629) (lf 7852433491) (lf 126454038577176) (lf 53328528793629)) (node (lf 12684992683) (lf 66528037642343) (lf 16644423800) (lf 12684992683)) (node (lf 66524816023593) (lf 136905641238713) (lf 15705350250) (lf 66524816023593)))) (node (node (node (lf 4764852231) (lf 35738222026805) (lf 3350935) (lf 4764852231)) (node (lf 30238650327059) (lf 15638012041) (lf 3342697) (lf 30238650327059)) (node (lf 1368227) (lf 53332287348761) (lf 11678236702) (lf 1368227)) (node (lf 132503030849681) (lf 129758144315562) (lf 15369453626) (lf 132503030849681))) (node (node (lf 11476770955) (lf 1532063) (lf 3309861) (lf 11476770955)) (node (lf 84628054252200188107210772) (lf 1504246261309063182) (lf 3219847) (lf 84628054252200188107210772)) (node (lf 127005338427527) (lf 193520556769312) (lf 1425571) (lf 127005338427527)) (node (lf 133603213598867) (lf 132507057856689) (lf 136352327729216) (lf 133603213598867))) (node (node (lf 96217938927759) (lf 11953940565911115726914) (lf 3473729) (lf 96217938927759)) (node (lf 10478020867438799962124) (lf 132505178595473) (lf 133050571571216) (lf 10478020867438799962124)) (node (lf 129205167038635) (lf 2007269) (lf 12483674170) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 66528306159669) (lf 14362083414) (lf 1396146124410372118))) (node (node (lf 7674638256168252833928) (lf 127007486173319) (lf 3424599) (lf 7674638256168252833928)) (node (lf 53328528793617) (lf 48934106488855) (lf 136349643374616) (lf 53328528793617)) (node (lf 12684992653) (lf 132506789404873) (lf 113261912113206) (lf 12684992653)) (node (lf 136901614297241) (lf 136904768684216) (lf 16643981413) (lf 136901614297241)))) (node (node (node (lf 11208351879) (lf 35738221912093) (lf 3326217) (lf 11208351879)) (node (lf 47832447049751) (lf 12175328511995280900106) (lf 3457393) (lf 47832447049751)) (node (lf 10773348927599370633250) (lf 53332287234073) (lf 10603749406) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 62129722712109) (lf 133053390143546) (lf 132503030800529))) (node (node (lf 13624270987) (lf 864793395251757214) (lf 3309863) (lf 13624270987)) (node (lf 32437673631771) (lf 114363102478478) (lf 3383707) (lf 32437673631771)) (node (lf 3288670247) (lf 106994141370980030466244642) (lf 12483584058) (lf 3288670247)) (node (lf 7852204085) (lf 132506722107568) (lf 15435874371) (lf 7852204085))) (node (node (lf 113811198697611) (lf 56630687948871) (lf 3178821) (lf 113811198697611)) (node (lf 1288047087694561294) (lf 1728595) (lf 11678187544) (lf 1288047087694561294)) (node (lf 129205167022219) (lf 1612345848116297766) (lf 14362722390) (lf 129205167022219)) (node (lf 12282290327) (lf 16443662517) (lf 133055269191766) (lf 12282290327))) (node (node (lf 5570256915) (lf 1035945575462789254) (lf 3318163) (lf 5570256915)) (node (lf 35736342732817) (lf 1540279456911376406) (lf 12482723868) (lf 35736342732817)) (node (lf 11879702695) (lf 136905372803241) (lf 15369420854) (lf 11879702695)) (node (lf 136902151184537) (lf 207815348928570) (lf 133056342933606) (lf 136902151184537))))) (node (node (node (node (lf 1335431) (lf 4094124059) (lf 3162371) (lf 136355683172466)) (node (lf 14161240211) (lf 14564270279) (lf 3514795) (lf 14161240211)) (node (lf 53330676293657) (lf 118761685926038) (lf 786460) (lf 53330676293657)) (node (lf 1450033) (lf 1925227) (lf 136351656640566) (lf 1450033))) (node (node (lf 9740205152083657170950) (lf 864795044787683500) (lf 3408159) (lf 9740205152083657170950)) (node (lf 118208171532435) (lf 128656686538890) (lf 3252619) (lf 118208171532435)) (node (lf 1876141) (lf 136903761928345) (lf 15369224222) (lf 1876141)) (node (lf 63225878470707) (lf 1080994218402152620) (lf 12885688384) (lf 63225878470707))) (node (node (lf 17043571204107) (lf 1441187618644951072) (lf 3506487) (lf 17043571204107)) (node (lf 12550660251) (lf 53331750412361) (lf 100065222246416) (lf 12550660251)) (node (lf 15637749927) (lf 827491) (lf 14362001443) (lf 15637749927)) (node (lf 12685090997) (lf 64329148424243) (lf 117661569302606) (lf 12685090997))) (node (node (lf 7600842271574514024582) (lf 118211393167559) (lf 3359055) (lf 7600842271574514024582)) (node (lf 18144022470681) (lf 14430134419) (lf 113259898847256) (lf 18144022470681)) (node (lf 3288702989) (lf 127558852591782) (lf 15704899690) (lf 3288702989)) (node (lf 66524816023607) (lf 1693419988130267192) (lf 16241279072) (lf 66524816023607)))) (node (node (node (lf 89070240874630) (lf 12550758555) (lf 3285391) (lf 89070240874630)) (node (lf 30238650343447) (lf 15638077641) (lf 3424615) (lf 30238650343447)) (node (lf 352291) (lf 53332287348821) (lf 16643981340) (lf 352291)) (node (lf 62126769446953) (lf 130307900137643) (lf 117660227125306) (lf 62126769446953))) (node (node (lf 2885787659) (lf 1581215) (lf 3178789) (lf 2885787659)) (node (lf 118209782145159) (lf 1695823) (lf 3506553) (lf 118209782145159)) (node (lf 10846928731713944436742) (lf 1728667) (lf 133051511095326) (lf 10846928731713944436742)) (node (lf 133602810945683) (lf 1657386792527724592) (lf 128655746220096) (lf 133602810945683))) (node (node (lf 113809185431691) (lf 680003) (lf 3375425) (lf 113809185431691)) (node (lf 33537051025429) (lf 62128917192721) (lf 113259361976336) (lf 33537051025429)) (node (lf 15637881001) (lf 1876195) (lf 16241680498) (lf 15637881001)) (node (lf 1396146674501828646) (lf 134156727763122) (lf 131955220676686) (lf 1396146674501828646))) (node (node (lf 7674566190327676371080) (lf 127007083520135) (lf 3539279) (lf 7674566190327676371080)) (node (lf 35736342749209) (lf 5973385237) (lf 128653061865496) (lf 35736342749209)) (node (lf 15906218155) (lf 66528037642281) (lf 102266795671606) (lf 15906218155)) (node (lf 66524816023577) (lf 136905574121688) (lf 16107044965) (lf 66524816023577)))) (node (node (node (lf 4764917767) (lf 35738222026797) (lf 3449251) (lf 4764917767)) (node (lf 47830836371475) (lf 8560262142083443769480) (lf 3342701) (lf 47830836371475)) (node (lf 1400995) (lf 66526963769429) (lf 100066161770526) (lf 1400995)) (node (lf 132504104607917) (lf 1062978719843958954) (lf 126456320278586) (lf 132504104607917))) (node (node (lf 13624254603) (lf 1499311) (lf 3326245) (lf 13624254603)) (node (lf 1269787) (lf 1504246261309030414) (lf 3244411) (lf 1269787)) (node (lf 127005875298439) (lf 193520556703776) (lf 12214255651) (lf 127005875298439)) (node (lf 6863008549520194945170) (lf 132506990739664) (lf 13825065027) (lf 6863008549520194945170))) (node (node (lf 113810124972175) (lf 1876169) (lf 3506497) (lf 113810124972175)) (node (lf 1302559) (lf 132505178546321) (lf 136349106503696) (lf 1302559)) (node (lf 129204227498123) (lf 1892455) (lf 12886327360) (lf 129204227498123)) (node (lf 12416639155) (lf 13724904574675183108148) (lf 14362124374) (lf 12416639155))) (node (node (lf 1204243) (lf 127008023044231) (lf 3473751) (lf 1204243)) (node (lf 53330676293663) (lf 47834326425623) (lf 10603446300) (lf 53330676293663)) (node (lf 15906349229) (lf 136904835915977) (lf 117659958689846) (lf 15906349229)) (node (lf 136902151184565) (lf 942187) (lf 16644874360) (lf 136902151184565)))) (node (node (node (lf 13355835527) (lf 12953559227) (lf 3522833) (lf 13355835527)) (node (lf 118207768879251) (lf 15772278987) (lf 3482023) (lf 118207768879251)) (node (lf 1417385) (lf 66526963769369) (lf 113260301500446) (lf 1417385)) (node (lf 132504104607889) (lf 13429720636300764741676) (lf 136351925076026) (lf 132504104607889))) (node (node (lf 13624369291) (lf 1581121) (lf 3309867) (lf 13624369291)) (node (lf 32437673615379) (lf 114363102445710) (lf 83572547584016) (lf 32437673615379)) (node (lf 3825606697) (lf 133606435250403) (lf 12885426211) (lf 3825606697)) (node (lf 7852236853) (lf 1990771) (lf 15704342595) (lf 7852236853))) (node (node (lf 113810124955783) (lf 47834057990151) (lf 3293509) (lf 113810124955783)) (node (lf 1288046537603203086) (lf 47834460741651) (lf 100065759117336) (lf 1288046537603203086)) (node (lf 6862972516324592599178) (lf 128108608413863) (lf 1425504) (lf 6862972516324592599178)) (node (lf 1515577) (lf 16712114357) (lf 136353804124246) (lf 1515577))) (node (node (lf 10403111059) (lf 1646665) (lf 3375457) (lf 10403111059)) (node (lf 53328528777233) (lf 1540278906820018198) (lf 12885426204) (lf 53328528777233)) (node (lf 11745452199) (lf 136904835670185) (lf 126456051843126) (lf 11745452199)) (node (lf 136901614182553) (lf 2007277) (lf 133056611369066) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a304c2e50605 0x6442ab434b8696 0xaca305c4c5073f 0xa3412c460d8592) (w 0x184625e848c8c1f 0x113c212c4bd0849 0x116230ac0d90c27 0x185e12384598836)) (q (w 0x114c30cc4ad0955 0xcae146832a8c37 0x96230ec33f06c1 0x12b4240461f8646) (w 0x188619c84ab8956 0xf92311c0f70671 0x109423f462586da 0x11fa314c0dd0c4f))) (q (q (w 0x12f4225462b897a 0x117c23e84348897 0x1064248445f823a 0xe160a383848923) (w 0xafa316c01b057d 0x12f424d462f8c1e 0x18ce16982588c63 0xafa20dc41b0859)) (q (w 0x28c184442d84b6 0x3dc07984d08c6b 0x4640da800e81e7 0x18e60f381ce8c6f) (w 0x18ee142828d0611 0x37231ec28504b1 0x6da31fc0f1011e 0x5bc20246418382)))) (q (q (q (w 0xe841db464382da 0x191e1ec83ce8c8b 0xfba324c3a10721 0x8b428a464b86f6) (w 0x121c242464d845e 0xcdc328c4570c9f 0x11aa32ac2450ca7 0x121c236446b893e)) (q (w 0x105e20b844488db 0x3a222c627066d 0x14f4007449f8a82 0x150613882ba8a7b) (w 0x101232bc6510489 0x4a41a98355044e 0x15240074659824e 0x12f4221454984b2))) (q (q (w 0x197630d83e88cb7 0x11d232fc65b089d 0x19862148475895a 0x12f4239466385fa) (w 0x199620b842888e7 0x11a229cc539001d 0x79c2ef466788ea 0x161a334c5a50aee)) (q (w 0x19ae2bc85770626 0x17a2336c47308fd 0x19be2bc85a703ce 0x10cc0d4840f0881) (w 0xd4c1aa8404881f 0x47420a84368867 0x9540dd845e882b 0x10de1ec83f28377))))) (q (q (q (q (w 0x117e1a783550799 0x19c62d1805b093d 0xe4a339c3d90799 0x12f42334675867e) (w 0xfba33bc47f097b 0x11ac215467987b2 0x12b625684688cf7 0x19f628682190b39)) (q (w 0x3a33fc535001d 0xd541e545458a8a 0x18f41de4681869e 0x50c0a383bc8d07) (w 0xd441aa83f08d0b 0xa3414883bc8d0f 0x1a2e20c849c8d13 0x1a362ae83130ad9))) (q (q (w 0x5de0b681770729 0x3a347c2a70661 0x101a348c0ab014e 0x421786938966) (w 0xdac1f34695823a 0x1a6618f83e88d2f 0x101e20484070001 0x13d2204c023057d)) (q (w 0x155a34dc1e503ce 0x1a7e2a9869d83ce 0x1a62350c2d104b1 0x188618f862103d2) (w 0xd0e08d834f0685 0xe6234cc29f0581 0xfaa351c03b007a 0xe841c946a586da)))) (q (q (q (w 0x119e31884668d4f 0x106624e841908a9 0x146a24ec2cf0761 0x197c0e8463183ce) (w 0x27c182465f8486 0x99c12c46a98c3e 0x1ab61ba83b68d57 0x18e02f80630cfd)) (q (w 0x16d2357c29f0661 0xb9419846b183d2 0x84012830a8d67 0x1ade31d82588d6b) (w 0x19c62d1805f0ce1 0xedc1dd814b0705 0xe0e14382588297 0xe0235cc1c10401))) (q (q (w 0xe061f783f3029e 0x74235dc2a50661 0x1a4c22e46bd882e 0x1a52349c2550002) (w 0xd020d1c1a3034a 0x195c19a41a5869e 0x128624384a08683 0x18d232bc2e5060d)) (q (w 0x1aec2b346358c3e 0xa7c15d46bb87ee 0x1b0618a83348d7f 0x1b0e1f7814f07e5) (w 0x1b161858287060d 0xcd2207c40f0239 0x2dc06c86c78c4e 0xa141b346c98d66)))))) (q (q (q (q (q (w 0xcfc1e546cb851e 0x74433280dc8d9b 0x197632e82428d9f 0xce2368c3730779) (w 0xce2369c2fd0cda 0x1b5606d86278c4e 0xc2a36bc0bd01b1 0xe415e46d984e2)) (q (w 0x1284242403f807e 0x12860d083ce890b 0xce433bc6770565 0x7441e984a08db7) (w 0x19940e844a187d2 0x1b7e31380d88dbb 0x362370c2c90755 0x13e2331c09d0cc6))) (q (q (w 0x3c426e46e381da 0x1b9e03884c48dcb 0x952374c4850755 0x29426e446188c2) (w 0x110e31584428dd7 0x1a7c07b81d1066a 0x1b4a376c5530aae 0x11e2377c093020e)) (q (w 0x116c2244479890e 0xc0c01183068893 0x1bc616182ba890f 0x1bce15e801f0575) (w 0xcca37ac09d0a29 0xc0a37bc3ab090a 0x155a37cc48704f6 0x15c28a46fb8c9a)))) (q (q (q (w 0x1bcc13e46fd898a 0x158c12c427d8576 0x1c0604e80d88dff 0x95424584b308b9) (w 0x11761b6835a84ab 0x122e240847505f5 0xde41b1814507e9 0x1c0e0eb83cc86f3)) (q (w 0xda213ac27506d1 0xfba1c2c361070a 0xf641e5470586e6 0x1b9637285148e0f) (w 0x14d40078691013e 0x3d408486fa8a6b 0x19b633683328d23 0x12ac1f2470985fa))) (q (q (w 0x10141e983330e17 0x3dc08486fc8e1b 0xc1c04f84dc8dfb 0xcc2387c30d063e) (w 0x8d428a47118196 0x1c5611285568e27 0x1bea38bc09d03a1 0x15a238cc0f1020e)) (q (w 0x1baa38dc56508ba 0x1bae2ab869f03de 0x1c6c30684ad091d 0x18ac246448f8ad2) (w 0x12b604e8552891b 0xeda315c2710605 0x46c0d2471d86e6 0x4e608a8138834b))))) (q (q (q (q (w 0xd121f0c35507c1 0x45c0af43458236 0x58608b816082bf 0x6da09dc1150275) (w 0xd4c1d341b78232 0x190608c8640874f 0x54202dc05b00c5 0xd241b84063821e)) (q (w 0x5461a683d6821f 0x6a214ec24d0539 0x43409741a98222 0xb8e12782e2825f) (w 0x992098c10d0261 0x44c19e42658496 0xcf618a86ee8227 0x21a4c4110001))) (q (q (w 0x102c000434d8826 0x6206800086e3 0x4721ebc42f0239 0x10d408e440b8862) (w 0x103625b83fc823b 0x108a1fec4b907f9 0x116c20f44118976 0x107e22d84208827)) (q (w 0x102a210c4b30871 0x129c1b8440b896a 0x624c800086e3 0x10721a4c47d0691) (w 0x11341a6441d889a 0x45608a800e869b 0x3a08dc11b001d 0x4640074117822e)))) (q (q (q (w 0x108e2a1800e8233 0x3a217c513001d 0x152c00744318a9e 0x1e003812a801f) (w 0x4aa005c00b0255 0x944089400d801a 0xd3c1a24113868e 0x7660ec86408257)) (q (w 0xd1600580070231 0x14521a3c2190485 0x19ec06d44358472 0x1452226c2b90873) (w 0x186c1f5445b81b6 0xedc0c3836b048e 0x1c33f447d8776 0xd9a24cc00b001a))) (q (q (w 0x12ce1b584a7825a 0x12b221cc4390569 0x19fa256c64d0456 0x1552057c0a9015e) (w 0x96c15944b587f6 0x7dc0fd8498896f 0x119c15944b98ac6 0x12dc18144678756)) (q (w 0x12ee0458308896f 0xeaa289c09305f5 0xf433f45438736 0xbf4022842c8a97) (w 0x1aa4051867e885b 0x314061867e8a9f 0x91c20c83b08c37 0x1aa612e835a8833))))))) (q (q (q (q (q (q (w 0x1262377c01f0615 0x4041a044998ac6 0x1c8611885548e3f 0xcd2087c141021d) (w 0x41c26e41418e32 0x1c9608382428e47 0xdbc1d8813f07cd 0x1c9e1ba836086df)) (q (w 0xeda394c0a50271 0xee2395c289050a 0xae2396c3bb051e 0x97e12f82fd0026) (w 0xc2c2ab86eb048d 0x1cc619f83908e5f 0xf941f581bd02a1 0x6ac1ee83cc82a3))) (q (q (w 0xcc009834c8357 0x154a009c2b70566 0x40437d4435886a 0x4c23846fb81da) (w 0xbe417e807b05c6 0x1bfc1ba861c80f7 0x1cd6137867e8e67 0x43e1f2810f07d1)) (q (w 0xadc15980330539 0x2ac05186e487cb 0x1bec27c40ab8a6a 0xec03784c48a6b) (w 0x19fc16580e5006a 0xa141378333066a 0x11d437f84810516 0xbac19682f90732)))) (q (q (q (w 0xd612d833f05ba 0x1914372c37504b1 0x1ce61ff83b68e6f 0x1cee12186510669) (w 0xdd436281dd06cd 0xa4418141dd84d6 0x1cf637f826b0c3a 0xc241b381430e51)) (q (w 0x9ac1ba872d0c6a 0x50e1d0856304b2 0x1cac2a7c54f0609 0xa94196856304b2) (w 0xe840a183430722 0x1ca613582588287 0xf2417d473f8606 0x11fc224847303a2))) (q (q (w 0x11f416183390912 0x154c28a809d01ee 0x8c411a85570d3e 0xfe42aa83a10452) (w 0x1aea3a0c3f70ace 0x1aee1fc85550196 0x18e23a1c3f90e41 0xfac1e2836b094e)) (q (w 0xf162a9869f07d2 0x112411485570e86 0xccc24086190912 0xb241fc8555094f) (w 0x1cd23a1c7410ad2 0xa6419882590192 0x1aec3a1825b0c1a 0x158c199847f097a))))) (q (q (q (q (w 0x15a416483f90aaa 0x188c28a47358e82 0x12bc311c64f046a 0x8c41e285568e87) (w 0xfe42aa82290ada 0x19b417c43c58ad6 0x188c22383c504b6 0xb2439a82dd0e86)) (q (w 0x157434687410ad2 0x155411485570ada 0x18921e2c56b07f2 0x11cc30c82f90786) (w 0xb24199847f0902 0x159412e87410ad2 0x1a342ae856d078a 0x1cdc2b443c38ad6))) (q (q (w 0xf162b182c30592 0x19fc09b826f06d1 0xd8a223c33f0366 0x4e2311c3690512) (w 0x6dc0af8005023e 0x19d41528447041a 0xf2c0e283ff0e62 0x158c12c862307a2)) (q (w 0xb2437b4447867e 0x1ccc1cd836b0ad2 0xcb401a87310c3a 0xf0c346855d088e) (w 0x19b61188552806b 0x145407686c70e01 0x752363c0b7018e 0xdbc0f081310352)))) (q (q (q (w 0xb8c176810f07d2 0x11c424a8441087a 0xac41a680010692 0xbec12f82fd0172) (w 0x1a2c30c80d901ba 0x106c22484bd08e6 0x122423f84830902 0x1454076809d066a)) (q (w 0xa64153802b046a 0x8c42a986c70662 0x15b415785330ab2 0xd5c1df868d0aba) (w 0x9fc1fd85550786 0x159c27c856304b2 0x122c19a4001806a 0x1454080809d021f))) (q (q (w 0x154c11482350aae 0x13e400082dd0462 0xd42b383fb0aaa 0xd02000c68d0aba) (w 0x14542ab80ed0432 0x1cb411c822b030e 0xbb431240358742 0x11cc30c807b05f2)) (q (w 0xccc23f8481097a 0x159a0d4c25d0592 0x13e439083fb006a 0x1b6a01ac56304b2) (w 0x145407b847d0586 0x78611a85570d3e 0x97e04e81a10dd9 0x1012153c2190e3d)))))) (q (q (q (q (q (w 0x66c24c83dd0446 0x61c1538557032e 0xfec2b383a10e5a 0xe8411481e0854f) (w 0x14cc0d4856904ba 0x14520f0c5550ab2 0x8a411a83d104be 0xa640f081a50aa6)) (q (w 0xa9c2aa86c70662 0xd42a9825909f2 0x15940d485690ac6 0x1a341e183bf0002) (w 0x1564299856d0aba 0x120429a8334806b 0xd416e82f908ea 0x1574000856504ba))) (q (q (w 0x108409740018d1a 0x6a613b8308806b 0xc340f0c72b0605 0xfec2b382a70742) (w 0x54212fc3f90ad6 0x125c252834b04a6 0x5a409f81bd082a 0x18641d8862507d6)) (q (w 0x1bdc24184810d16 0x3620a8c36d0666 0x2f407682a7888a 0x137404580a10a2a) (w 0x544186831f060e 0x13e412f85690592 0xb9422382590aca 0xfe41fd856b0ace)))) (q (q (q (w 0x97e29985610ac6 0x155c37586fb08f9 0x1314148819f060a 0x1cb416182cb0c8a) (w 0x1cba0cfc3a10e56 0xa4432242b18452 0x1bec15842ed851a 0x67c199848908b2)) (q (w 0xe8439681870e56 0x67e2b583f70ace 0xe441a183c5094d 0x97c2aa819f065a) (w 0xe8439584f90ada 0xfdc2b3856304b2 0x137418f80010ad6 0x42b682ed0286))) (q (q (w 0x15ac12c83f70ace 0x1a7409741438ac6 0xf5c3868421043e 0x5a41cd813f04c2) (w 0xeac1f5871b06ba 0xdb41e083d50762 0x158425385650c4a 0x4be2b482c90a66)) (q (w 0x1c6c2b283c10c49 0x1864097825b04d6 0x120c24086110d16 0xb24097c33308fe) (w 0x158c2a741698ad2 0x9b4387867e833f 0xc3418f84dd033e 0x15aa0b4c6bb02d2))))) (q (q (q (q (w 0x4be2b482c9025e 0x67e22481a103a1 0xcdc20184890422 0x5742a98101072a) (w 0x22c05286eb0aae 0x18d418482290cfe 0x8a42ab42118ac6 0x150c1cb42618202)) (q (w 0x15941a1815d06da 0x844136826b0cfe 0x98419b84830d16 0x4bc186831f09ba) (w 0x5a4173832d065e 0x13e40a185690592 0x15ac1fb856704b2 0x412f85550ac6))) (q (q (w 0xbb40f0412f8ada 0x7a40e841438742 0x5a60d081b10aa6 0x11240b48739079d) (w 0x137438c83350912 0xc8c14682910116 0x1caa0f0c3030616 0x9ac0d283cb07fe)) (q (w 0x782108c2e50286 0x9641088303061a 0x786172856d0ac6 0xf3c1e986210cd9) (w 0x122407d844902d2 0xc8c045833309ba 0xb24181830b061a 0xe2c1c4848e82d3)))) (q (q (q (w 0x14cc2b081510dee 0x15a42b2836d0592 0x119c1c485668423 0x1acc14c82a5091e) (w 0x844387867f0196 0x9b4135856506da 0x96427c816904b6 0xb940f085690592)) (q (w 0x97c2aa812f077e 0x6000856d0ac6 0x4be051809f0cfd 0x1912000c0010abd) (w 0xb0c164856906f6 0xd84012813882d3 0x8d42aa41e186c6 0x8462b5851507f2))) (q (q (w 0xde41fa81db03c1 0x25c17f425f86c6 0xdec12c426185c2 0xac6190825884db) (w 0xc0a170c37706c1 0x96433f826b05ce 0x962182c563054a 0xcb425b434b864e)) (q (w 0x841b3436f8532 0x9640d4827706ee 0x155a0d4c563060a 0x5241238499032e) (w 0xc160ef872d030e 0xe2e1ef81f107e1 0x102c026843b0261 0x62c10d80dd03a6)))))))) (q (q (q (q (q (q (q (w 0x91c121809d031e 0x8a411885570aa6 0x77c1ab85330ac2 0xc142b484490836) (w 0x5a419b848908b2 0x158c12c84f901da 0x4bc05841318002 0xb9c118815d0042)) (q (w 0x1cfc1ca830906ce 0x4c42ae81a904d6 0xfd41f781c907fe 0x35c2b1825906ee) (w 0xcf42a941318002 0x7fc0f9855709ba 0x1b426241a98972 0x15a2182c0450092))) (q (q (w 0xcf61b5837b0756 0xe5c0aa81a90931 0xfbc1fa83df07fe 0x11941f282ab067a) (w 0xa64025804d069a 0x97415982b704c2 0x4c42b285330ab2 0x1a2c23f8473097a)) (q (w 0x13e407683370906 0x159c2b1825902d2 0x10c37341a98002 0x5540ae80450092) (w 0x22c1cb818701ba 0x15a4184839b0762 0xa2414a828f067a 0x986000836b06f6)))) (q (q (q (w 0x42c2a983050c7d 0x7cc0a4814d09ba 0x126425c804303fe 0xffc1cb815502ba) (w 0x9841f783f507be 0x1a2c0d4855d06de 0x11fc241841b097a 0x13e407683370912)) (q (w 0x4c41a1825902d2 0x84406b855f0ac6 0xfdc2b383f90aaa 0x1b4a098c0010ad6) (w 0x19b20aac0f10122 0x15941b3812d03aa 0x11cc17d825d0792 0x11fc04881550892))) (q (q (w 0xccc26e855d0912 0xa1c19382910642 0x4c4186825902d2 0xfe41fb85550ace) (w 0x42b1855f0422 0x5241fa41318ad6 0x5561d0837d0772 0x1bfa0aec7230aad)) (q (w 0xc0a0d4c61d050e 0x84617286ff0512 0xcda130c2eb07a1 0x4042ab42ab890a) (w 0x71c24c84f9044a 0xcf604780d8860b 0x158c1b7c29104b1 0xf0e07685148783))))) (q (q (q (q (w 0xf161ed81ad079d 0x41eac3210dfd 0x119412983e48817 0x12f4239801300f6) (w 0xccc384847f011a 0x13740d4856504ba 0x1bfc193829102d2 0x15641c3840b0aba)) (q (w 0xc342af83bf0a66 0x1c4a046c1310002 0x6c42a981d1013a 0x10d20b4c1df0342) (w 0xc9c26e80930122 0xf3c16e82fb0dfe 0x11fc224847302d2 0x15741ec830d0912))) (q (q (w 0x12620d4c5630562 0x13741d2819d03f2 0x131438c83b7077a 0xb0c16482cb0ad2) (w 0x15540d48333066a 0x157c1e083f107f6 0x409883d9061a 0xfc2046c08d0ace)) (q (w 0x7e40ae41a986de 0x44a0aec4990972 0x3dc389411384aa 0x90c38a849884ab) (w 0x10141098305038e 0x1bdc244839b08b2 0x90a1b7c1df0666 0x77c10983050ca6)))) (q (q (q (w 0xeac08082aa8783 0xf04202839b09f2 0xc5426e81fd0aae 0xb24108855d06de) (w 0xdac1f986c30abe 0x4c404683d907de 0xe9420242ab8002 0xfbc1bd86fe86df)) (q (w 0x9b42b443c187b2 0xf641f785630556 0x60008131011a 0xcc405b80e108b5) (w 0x106c23982f905ba 0x11419a848908fe 0x158c1c182ba811b 0x116a098c0010ab6))) (q (q (w 0x4c2155c04500b6 0x4c6000855b053e 0x4c4205c3f70acd 0x4c62b1860f0ad6) (w 0xcc405b861b08b5 0x96c02282f905ba 0x108615d82bd0de6 0xc2221ac16f02bd)) (q (w 0x19fa139c2730c5a 0xe42027c053009e 0x1012029c3a10686 0x10ee0ae83050746) (w 0x155a0a0c3150281 0x18a419b443d8dfa 0x38c262851501ea 0xb041618045009e)))))) (q (q (q (q (q (w 0x42ad829f0576 0x9a437f44418116 0x144a222c29f0576 0x76c09c4447862a) (w 0xb041fa801d028a 0x1bfc13486cb06ee 0x42ad829f088a 0xddc12c41db8262)) (q (w 0x76c095825f088b 0xcc20edc1310ac6 0x19fc0af82e7041e 0x83e13982bd0076) (w 0xffc12fc28f07dd 0x5bc107825908b7 0x158c14f83910732 0x42ad855d0816))) (q (q (w 0xffc1f7420f8ad6 0xe4413e82bb0512 0x1bfa13ec343053e 0xa7c1c8827d08b6) (w 0x83c178840b0686 0x42ad81db0686 0xafa098c1310ad6 0x9c42a082730a96)) (q (w 0x83e06e851483b7 0x9c40ed80830611 0x38c10741db8c56 0xc22107c0450116) (w 0xec15e40ab8156 0x116e151839904fb 0x18ac18482e70881 0xb9e000855b04e2)))) (q (q (q (w 0x119e14f86ab0575 0x18ec18180830881 0x119c307825904ce 0x1106000855b0ac6) (w 0x155c233c6e30c99 0xaf412d808d0dfa 0x1574000855b0576 0x374070851488fb)) (q (w 0x11416e82f70662 0x7bc0f6802681c3 0x118c123806b083a 0x12b41328557073e) (w 0x23407082fb002e 0xb0426280450d22 0x1bfc13f826905a6 0x116420d841308e6))) (q (q (w 0xb0c199848908fe 0x15742b4835708fa 0x42ad829f0d1a 0x5e2af81310ada) (w 0x96c02b83c30119 0xb3c15d82bd098a 0xe6c37b84f90586 0x15941a1836d0722)) (q (w 0x11042ae868d002e 0x4c42b6855f0ad2 0x5e000855b053e 0x1504173861f0655) (w 0x156c14f855f0ac6 0xa7c09880530002 0x9e00b80010ab6 0xa7c2b186a108f9))))) (q (q (q (q (w 0x9c34680010ab6 0x5e098855f002e 0xc7c184812f09b9 0x9cc33f4027861a) (w 0x5c205405388b6 0x12ac19a40178ad6 0xa8430f80aa80d7 0x1c6426e85630576)) (q (w 0x62c0c78414811b 0x3861e381d08157 0x1372097c09d01b9 0x4c638c81db064a) (w 0x158c158821107dd 0x183c12f41db87b2 0x84614f85630842 0xb4c233843d0579))) (q (q (w 0xa7c1088691098a 0x11cc0ed855d0dfe 0xf64244847f0836 0x10ea0edc0010ab6) (w 0x1bfa108c3f30d86 0x1c6426e8211064e 0x76e1ec81db066a 0x18ac36c820f0c5d)) (q (w 0x1312108c2710ac6 0x158c34881310c66 0x97c172821084bf 0x846244841b0abe) (w 0x69412fc2e50795 0xf64000855b0422 0x157c00b856d03b6 0x13c0bc806e8423)))) (q (q (q (w 0xc1414a82e9080a 0x1b0c1c083cb02ba 0xc940d283f307de 0xb3c26e8131098a) (w 0xccc07287190586 0x156c2b18211066a 0x76c1ec85690002 0x1be2af80170ada)) (q (w 0xf3c0b4862f07e5 0x37416e825b008a 0x145404e82fb05fa 0x155411882350aa6) (w 0x159c1ec856307f6 0x1224224841b03b6 0x42ad847f08e6 0x8a412a85568263))) (q (q (w 0x5a61fd855502bb 0x4c60ed85670262 0x157409881690669 0x15b40ed856700de) (w 0x1b22037c0170abe 0x137415085150e32 0x156c05280af015a 0xcca052c08b0002)) (q (w 0x14a056c08d0586 0xe14174828f0522 0x158c19f873d0c3a 0x1a7c250405384e2) (w 0x18641fd85550452 0x154c24484810892 0x2bc0568334815f 0xb9436c808b014a))))))) (q (q (q (q (q (q (w 0x157c13880530ace 0x156c00b806f07c6 0xa3c15d40538002 0xa7c37f82690c3a) (w 0x154c37a80ae814b 0x156c31b81b100be 0x1a7c1f440ad8002 0x2be1e7823107a6)) (q (w 0x8a42408619015a 0x1272098c3fb0aaa 0x1314305836706d6 0xbac33f804f003a) (w 0x108415f82a10262 0x1a2c23984890836 0x8a42ab82550906 0x159c23f83fb0aaa))) (q (q (w 0x4c6000855b014a 0x1a7c31c84b307d5 0x155c0d081b10aa6 0xd0406884f882f3) (w 0xaac262860b00d2 0x9541608045009e 0x1a7c12340698aae 0x1b2c16981370c16)) (q (w 0x1a415082590cfe 0xb0c0bc80af05d6 0x106c22c85630262 0x186424484490826) (w 0x8a42ab82550902 0x2942b383fb0aaa 0x962034c0010ab6 0x158c03480af84d2)))) (q (q (q (w 0x1452034c0010ab6 0xafa02bc0570dc6 0xb3c2628057015e 0x1a419a83330586) (w 0x156c2b180530aba 0x1bc2b4855f0002 0x1bc40a84053802e 0x1c6c1c3829f04b6)) (q (w 0xf4c1e5833b034a 0x120430886190c4a 0xefc299856108fe 0x232034c5650ad2) (w 0xcd419982c30d56 0x156c172856300d2 0x73401a408d8002 0xe7409f835d07ae))) (q (q (w 0x5441d583b10712 0xd61b685330ac2 0xb3c15f804f0989 0x96c13180350586) (w 0xfac17d82f9037a 0x186416e82eb0c4a 0x1a423986110d16 0x156c23f84830902)) (q (w 0x15941b683bf0002 0xfec2b340358ad2 0x57415e8555053e 0xb0c16784c500ae) (w 0x156c01a83350666 0x2342ae85690002 0x5c2af806f00a6 0xa2414786be806b))))) (q (q (q (q (w 0x156c2b180a50702 0x5c1ec83ef0002 0x13e2b68035061a 0xc341f785630889) (w 0x15b400b83d9006a 0xf2c19682ba80a7 0xe040d28289051e 0xf641f7804f00a6)) (q (w 0x42ad85630ada 0x13e01a830d002e 0x1a342b186ab0c11 0xd4186804f07c6) (w 0x5c2af80010ab6 0x13e1768258806b 0x155c029c6170911 0x77c12487190282))) (q (q (w 0xc9c1f8818709ba 0xef2034c37b0d12 0x1a437f406f8292 0xf041ec83d50aba) (w 0xd400b855f0ada 0x2360e181b680d3 0x1934256842d01b9 0x83c17286c4814b)) (q (w 0x9c19a84890836 0x99c15f82bb007a 0x42ad86ff05a2 0x435f855a804f) (w 0xf740d783ce81a3 0x1a1400e84990cfe 0xdd41db8367074a 0xf4405684b48263)))) (q (q (q (w 0xaec01e8131034a 0x42ad82d1057e 0x8c425a40ad8ace 0x145404e85530263) (w 0xb7417582fb00b6 0xafc0688567015a 0xb4419a847f08e6 0x15741f1868d0dfe)) (q (w 0x16e000855b004e 0x61c12381310d3d 0xa2432286830ace 0x11cc052855700b6) (w 0x122423f84590836 0x9c2ae868d066a 0x1bfc16883e30ac6 0x1cb2013c0010ab6))) (q (q (w 0x15c15f405b8742 0x5a42b3405785a2 0x131402b82890c8a 0x1bfc16880270d22) (w 0x42ad803500d2 0xce2000c0170abe 0xce200bc3ab090a 0x9a417040278e16)) (q (w 0xb941338302806b 0x1a61ef83f280af 0x8601080830229 0x59c15682ef0375) (w 0x29606a80d3027e 0x161a056c1010af1 0xe0c18540d183de 0xcfc1cc4115860e)))))) (q (q (q (q (q (w 0x2fc060834c8263 0x4de0be8366817f 0x145a09fc05d0581 0x51c09d4141845e) (w 0x14e431b82608277 0x1fc01f853882a3 0xc0c010830882bb 0x46604081188043)) (q (w 0xf420b3c28704f5 0x7141e8416985ca 0xf420bcc2e50796 0x6c61728179036e) (w 0xd841b481470271 0xe6421a83908377 0xb0431e82bc837b 0x73614f83988387))) (q (q (w 0xd9a0edc6870bed 0x7c0b341ef84e2 0xda20b3c30b060e 0xc2a107c01d003e) (w 0xdec1db42118e52 0xe4c1d183448493 0x19040e08351041a 0x9561f986c307de)) (q (w 0xf34106832d0731 0x6a2130c3d90796 0x9840db86410252 0xf341e5808904aa) (w 0xb2400b41a987b2 0x95604e82fa802f 0xad2130c09d0d9d 0xd2421f42638592)))) (q (q (q (w 0x2c003843084cb 0x1c29e42678be6 0x9ce00685950016 0x149c003800b085d) (w 0x127a13dc527001a 0x16ac003800b001a 0xaee16583368557 0x9e2035c06b07d1)) (q (w 0xcfc1b442d38c46 0x16b412e85a485c3 0xba619f836285cf 0xbde0a983a30725) (w 0xc1616582cf0b9d 0xee2183c4bd0569 0xf6420243258742 0x1b6021806c8657))) (q (q (w 0xb621a0c3a70809 0xcda16cc28f0766 0xdcc1dc435d8592 0xe1613683bc86c3) (w 0x14ba037c37d00dd 0x149c12c438987f2 0xe7e1d08404873b 0x6a21d3c2d704b1)) (q (w 0x18721d5c33f0e06 0x2ba1d8c291050e 0x84413c40af8a4e 0x57c099862304f3) (w 0x2bc19f852704f6 0xa2413c43b38082 0xecc08f815303c2 0x2240d781b30102))))) (q (q (q (q (w 0x2bc19f8527000a 0x10bc1378258800b 0x8340208527000a 0x9bc175842e800b) (w 0x10400283d104b2 0x10ba002c33f0a4e 0xf2a057c2eb054a 0x9bc05781af87fe)) (q (w 0x96419f80050726 0x56c28a40058a4e 0x6ce19f80050732 0x6cc21782eb035d) (w 0x14398839d04de 0x6ac13d4005867e 0xc0ad81570376 0x187419f8369028e))) (q (q (w 0x4d40af4157800a 0xf3404481ad085e 0xda409283dd0796 0x55e0ab8005067e) (w 0x55c13d81530a29 0x187419f8369028e 0x4d40574157800a 0x9ec1ee83cb0a2a)) (q (w 0x18741b481470746 0x55c1c98399000a 0xa7c15e4005867e 0xc0c14486f8815f) (w 0x55e18985b4828f 0xcf2002c0050a5d 0xca41f741ab81ce 0x6b612b835506a2)))) (q (q (q (w 0x3cc26181090a45 0x6be01b804281e7 0x19520d9c3f90b09 0xd120f0c2190202) (w 0x1654139420d801a 0x9ce00d86ee84df 0x4ea13cc29f0385 0xee2012c02506be)) (q (w 0xfc209dc35106a6 0x3ec27f427b87b2 0xe44020815e867b 0xb342e4415f8726) (w 0xdb430342cd89a2 0xb4c1b443458bfa 0xd7e1f0836e85a7 0x1c005800d0235))) (q (q (w 0xdb41f3439d869e 0xf0617284868767 0xd9a1e1c2a50e21 0x1ea13bc1a504ee) (w 0x7cc1ce407b84ba 0x1c00743c783e2 0xf562f6800d0016 0x3400580070a89)) (q (w 0x183c1de43dd8b96 0x66c1be83e187ea 0x76c1f0419b8246 0xf8c0ed826d07c6) (w 0x10141da83f087c3 0xfdc1ea43b587c2 0x1c13381170d4e 0xf7c1ce800d0016))))))))) (q (q (q (q (q (q (q (q (w 0x66c1da835507b2 0x12621dac3e1032e 0xfe413743e1845a 0x8343398267043e) (w 0xf8c0ed800d073a 0x66c1da8223044a 0xfec114826e8337 0x7dc1d083a507aa)) (q (w 0x1012111c19b03f6 0x7dc1f0421f843e 0xdba1dac19b03f6 0x65c0cd83b907da) (w 0x65e11183b5044a 0x66e1fc83f70b31 0x88e04e808f09d1 0x88c26f80910aed))) (q (q (w 0x99e0068266876b 0x4521dcc2d50779 0xa4430443e185ca 0xa3430443ed8512) (w 0xfb412c440b850a 0x6ae05e81aa8827 0x10560f280ef0485 0x10761aa835107dd)) (q (w 0x10860fc81ff07b9 0xe62216c25d056d 0x4d413a442f854a 0x9d607b85d4826b) (w 0x10c61ed81f707e5 0x1a5a21ac099080d 0x1cb412c443b87a6 0x109410480d8887b)))) (q (q (q (w 0x10a410286bc8883 0x184c392420581b2 0x8640f285d50356 0xbbc15686928357) (w 0xcd404a8099005a 0x36c06a80d3066e 0x1094208864f0dae 0x2f4227845108ae)) (q (w 0x19a419383f2805b 0x9fc016824303be 0x175c2dc85d504b2 0x14842bb85470bb2) (w 0x1752069c5a50432 0x151c2eb85b9005a 0x114c30c83e70506 0x177c334865d0486))) (q (q (w 0x15dc06983d307b2 0x163c28282190a42 0x6ac274402d8b4a 0x15dc2c78505005a) (w 0x1772016c5210b4a 0x6ae2c780d387f2 0x17720e7c12d039d 0x15dc2c781a7005a)) (q (w 0x25404c8264805b 0x58c01786d700c6 0x104410580d507f6 0x113c22884250896) (w 0xd2c1f9402f817a 0x34c2ec809987b2 0x169412181df0cd2 0x151c2dc8505005e))))) (q (q (q (q (w 0x1412017c5210aee 0xbe2d2802f0432 0x79428282190cbd 0xb401784e9076a) (w 0x14842d285770b1e 0x8ec2d2852104ea 0x1a8c0e1402d845a 0x34e14f81bd005f)) (q (w 0x10d206ac68904b1 0xb42ae4163812a 0x69e19f81a8805b 0xeea132c3a10879) (w 0xed4290427f8742 0xab60b183d68507 0xbbe1e582eb036d 0x10121c2c3a70709))) (q (q (w 0x15720e4c1c9038e 0x1ab21f3c02d046e 0xfec2c7443585ae 0xb5c1de443d8bb6) (w 0xf7c1a042d786ea 0x11460f384fa8683 0x116e125824f05fd 0x1c02231c18d048d)) (q (w 0x952233c09d0dba 0xb24269447d88e6 0xca2182c305099e 0xca61f983f10522) (w 0x34634d80d109bd 0x120e34d86b109c5 0xbc41da809309b5 0xf7c0fc83f2890f)))) (q (q (q (w 0x6640ce820c8917 0x123e34085f2833b 0x12562e683f70ba1 0x1b82133c5f304cd) (w 0xfd2242c35d090a 0xfe42e8437386e6 0x92c126844c892f 0x12761ae85828933)) (q (w 0x128608081090981 0x1ee25e847300f5 0x12960f3831307d5 0x143a253c65106b9) (w 0x79c2e9445188a2 0x40428144ab8aea 0xf6e1ed83f0895b 0x16221f8c0ed09fd))) (q (q (w 0xfec1ea44b387f2 0xfec2ff44b584de 0x17320cdc19b0b3a 0x167a25bc58d07f6) (w 0xece2cb859b0766 0x12e62cf83fb0c01 0x130629583fb0a31 0x130e2b783fb0b01)) (q (w 0x131627881070b61 0x134e07b80f109c5 0x137607b810709b5 0x3c607880ed09b1) (w 0x3c426d80fb09ed 0x3ee12e85fa81e3 0x57a106c20d0ce5 0xfec2fc44e98742)))))) (q (q (q (q (q (w 0xb2c18344f18b2e 0x9c4184430788fe 0xb9434083e084e3 0x104e1a884128613) (w 0xd7a243c1cb090d 0x4440d1435f824a 0x68e09383848223 0x68a06ac13b01a9)) (q (w 0xb2c15a413b8332 0x68e1fc84c88333 0xfe4270438589aa 0xfec27044f989e6) (w 0x24436b44ef89de 0x140e22d85b88123 0x14162c783130b21 0x1462289c0e70a0d))) (q (q (w 0xfe413343898712 0xfe42f3426f84de 0xfe42cd45158b22 0xfe42cf45278c06) (w 0x1416282859e8a67 0x164429ac3fb0bc5 0x134c26e851a8a87 0x41608284ca89a7)) (q (w 0x13762c4810709c1 0x138619882dd021d 0x16322a2c3f90b65 0x4142714497892e) (w 0x151e1fd85ae820b 0x10ba1f8c3f10a35 0xfe42c6442f82b6 0x153e11b80008a97)))) (q (q (q (w 0x155608080f709ed 0x10413e43f187e2 0x7b60f684628083 0x13a4353816d06bd) (w 0x9f617385a282db 0xf42173c23b0001 0x12fa043c085010e 0x16221afc109020e)) (q (w 0x3fc26544638a8a 0xf8207fc4a109fe 0xd4c1db40a98152 0x121c141435186a2) (w 0x5f400c81388507 0xef41b382970d0a 0x1ca4304401986ea 0x1b0c35c83cc852f))) (q (q (w 0xa1418143f387e6 0x120e2418570890f 0x14ac2f180f70b5d 0x10540478614897f) (w 0xc1e1838336882b 0xd7c275810309a1 0xd7e11680008207 0xe020ecc08103b1)) (q (w 0x3ac2914381883a 0x14ae1f885a70a0e 0x151628f82c90a59 0xeaa0f5c1eb07ad) (w 0x4142d343ab87b2 0x12b42d141038206 0x12b616484c4820b 0x832082c1050b91))))) (q (q (q (q (w 0x4b40c2420d873a 0x3740e98187008a 0x116420d8449048e 0xed41418516898b) (w 0xed60eb86408507 0x147a2afc66105fd 0x15862e3857504c2 0x179a2b1c04901b9)) (q (w 0xc7423045658592 0x15942e843198632 0x159e11785b2863b 0x91a2b4c67b04c5) (w 0x2f406d456d8ca6 0x1c740b986d08aef 0x159c080850c82e7 0x14bc076850c8acf))) (q (q (w 0x372297c5e70ace 0x17cc12c45678836 0xa3414386be8b03 0x165633382b88b1f) (w 0x165e06480830d1d 0x37a183c2cb060d 0x5d403a40df8abe 0x344241407582e2)) (q (w 0x120e119800081a3 0x19e41bc81550255 0x64c2ad412b86fa 0x4ac1ee83a506c2) (w 0x15220aac70507be 0x340058007006a 0x5543508173073a 0x1c14095835507be)))) (q (q (q (w 0xf541fb8266800f 0xfbc1d2806f07be 0x19e432283b707ea 0x962005c35104da) (w 0x2e00582d1083a 0x169c2c883470a0d 0xd613683ee801b 0x8c42c6406f8b96)) (q (w 0x1bc1ec85d107f2 0x8840db406f8016 0x122c210808906de 0xf641f983cb079a) (w 0x226005806f086e 0xfe42c681590ab5 0x4ae0d486a70ba2 0x4ac1a183d90069))) (q (q (w 0x1c005806f0b96 0x6940448494806b 0x1e003800b006a 0x12dc005c2330ab5) (w 0x190c1968396806b 0x7c40a783dd0746 0x19e41ec83cb0352 0x2c2c6406f886e)) (q (w 0xd403785d107f2 0x147c0d087168017 0x8ec1e785c70aea 0xcb432d83ed046e) (w 0xe741208177089e 0xf6419581c90426 0x91a044c14f03be 0xeb42518459020a))))))) (q (q (q (q (q (q (w 0x77c2d180890736 0xc54270408986d6 0x88c07785c70b92 0xf3c28f83ed065e) (w 0x7042ba823b09ce 0xe341ce83c70842 0x53c1a183d90746 0xf3c0d085608257)) (q (w 0xfb40228055046e 0x5dc0828071065a 0xcac0e4839d02ea 0x61c0c884cf0256) (w 0xa54147855b0112 0xf640ef814f0702 0x2c1a184370cf2 0x1c2e785a3006a))) (q (q (w 0x2e19f806e800f 0x17441fc82330b19 0x8cc25b400b8016 0x111433c400b8016) (w 0x1c005855a806b 0x2e0778414800f 0xeea037c4ab0b45 0x8d4290408985aa)) (q (w 0xb2077c27507ce 0x3bc2d282290456 0x91c1d4833881df 0x1864227847f07d6) (w 0xf6a095c429084a 0xb3c19b414f83ee 0x5ce164833882ab 0x1572092c1250681)))) (q (q (q (w 0x1a9a016c02d0466 0x37428b417782b2 0x88e22e85ac8443 0x906187831108c1) (w 0x99e2c386a50afd 0xb7c1f2801308c9 0x11cc03d82f904a6 0xce423f83fb097a)) (q (w 0x6340f5407b84ba 0x62612282430312 0x90a0c6c383057d 0x79c2c441eb8c2a) (w 0xe3c0b0426d8b3e 0x1060c2804102de 0x115c327835d0bcd 0x1afc16181e082c3))) (q (q (w 0x9642f382690a1a 0x4720b7c59d0be6 0x94020411d842a 0xee404482bd057e) (w 0xb5411b819500b2 0x16c1ba8136804b 0x1602020c3a10e56 0x8b42b5405b80b6)) (q (w 0x15ac02082588113 0x66a020c19b0be6 0x5ec274405b80b6 0xd0c353805b02d6) (w 0x362020c19b0082 0x78c02dc04b055a 0xad41038217042a 0x106c25e8245048e))))) (q (q (q (q (w 0xebc251849b08b2 0xe6c2e88565026f 0xe4c2c28299053e 0x15ac0bd82370732) (w 0x17c42e1854d030e 0x16cc17383890a5e 0x66c02086030112 0xc8425d416b8b3a)) (q (w 0x96412d85dd03a6 0xd14159825d06b2 0xd8c32d84bd0bfa 0x1064123836b089e) (w 0x9ba0bdc52f0be6 0x96403483f506fe 0x79c27986070696 0x5fc0bd81df03ca))) (q (q (w 0x4dc1cd839302a6 0x17cc2f885c30a9a 0x16140cd80410c06 0x2242d9856b046e) (w 0x167429782e70712 0x78c02d80da826f 0x91c1038217042a 0x128c22c841b048a)) (q (w 0xa641c8839b075e 0x8dc2c2831d026e 0x17c42e1854d0ad6 0x16cc17383890a5e) (w 0x66c02086030112 0x42a02dc5d10b3a 0x10c03980710052 0xb9c2f9818304b2)))) (q (q (q (w 0xbdc217816b0112 0xa412c40438336 0x13cc21c804500e2 0x19f40d780bd0016) (w 0x5ac29785f30a1a 0xe6414c82f70ba2 0x8dc2c2831d0086 0x13542ce82e70712)) (q (w 0x16c2b5819b0322 0x2242d980410c06 0x177404e82a68053 0x14341428303017a) (w 0x183c12c832d0bce 0xe24161852f0be6 0x10e2ce82e70052 0xfbc19b83450dd1))) (q (q (w 0xffc2f382d90d96 0x5fc1cd860f04b2 0x8f402183990722 0x14bc17385f30396) (w 0x66c02086030112 0x15aa014c0290586 0xa60148585046e 0x70a017c29f005d)) (q (w 0xe6401781bd0306 0x66c2f98029053e 0xbe2f981c28053 0x16426a819102dd) (w 0x180c04485b3005e 0xa7c01483430082 0x18a014c56b0336 0x4441a4820b087e)))))) (q (q (q (q (q (w 0x364025804d012a 0xbe212844b01b6 0x10e044867d0b65 0xcdc05e802f08fd) (w 0x10c2f3850d0592 0xfec2f885c30a9a 0x63c0c582370b0a 0x180c01485d10ad6)) (q (w 0xe2404485b30082 0xbe2ce852f05ce 0x10e29781610489 0x16e20d808b01b1) (w 0xa42e8867d0085 0x2242d980410c06 0x157c0974029805e 0x44c1ad402f813a))) (q (q (w 0x124415b82c7058a 0xb342f2404188d6 0x5641c94043860a 0x1ce241819a80c7) (w 0xef2044c3130669 0xc4c19c4095832a 0x1c5c1e482548223 0x14602880008227)) (q (w 0x1622030c0610001 0x14d428241378a8e 0x5661f183e70626 0x6920b0c6c10019) (w 0x18241a7816b8e52 0x8bc260416f82d2 0x5fe16e847c82f7 0x62e27e83fb0a15)))) (q (q (q (w 0x40409b80ed02f5 0x66e2a1818b02f7 0x6be11a82290a55 0x39c048419b8336) (w 0x2600485968123 0x150a073c3510295 0xc3401a414b866a 0x11cc23f814a806b)) (q (w 0x43e189810e8297 0x6f62f583fb0b25 0x7862df83fb0b15 0x150a0f1c31300d5) (w 0x2740cd82dd021e 0x153c26182e70982 0x5661788158821f 0x5408681b90d29))) (q (q (w 0x59409e807d0062 0x74c0e8825505fa 0x11cc1238701025e 0x12a422c841b0892) (w 0x56432e83e90962 0x79c08783cf07a6 0x7840de819b00e6 0x130404e835f026e)) (q (w 0x562a784c305ce 0xd404e814b05f5 0x117c1e781a505ba 0x5425c867307b2) (w 0x153c03984c30982 0x5624182e70336 0x145a018c56901b9 0xb941e740358c62))))) (q (q (q (q (w 0x12a41f4807d87a6 0x1cc2a78015005a 0x1cc0d28168821b 0x43e2a78015005a) (w 0x22c08782e50421 0x66c086842501b2 0x153c00a802d08be 0x22c1f0410d80e6)) (q (w 0x1972097c0d9021f 0xb40cd821900fa 0x1f6039854f002a 0x153c00a816f0059) (w 0x434186814b80e6 0x34430f814a821b 0x153c00a802d08be 0x56611f83e300e6))) (q (q (w 0x1e405a861f09b5 0x74c0e8813d081e 0x1444224841f061a 0x8d428b810f0a4a) (w 0x1e4207410f877e 0x744277813d016a 0xf8404580a103a6 0x130c0de84c10a76)) (q (w 0x107c2248247021e 0x12c410d821d08b2 0xf4c03e83e90cba 0xb940a583cf061a) (w 0xb422f819b077e 0x434039854f002a 0x8d40c5407982b2 0x106c09784f680fb)))) (q (q (q (w 0xc341e983e90962 0x66c172814b079e 0x153c00a802d08be 0x1e403e815900e6) (w 0x187c068806a80f3 0x117c0cd82290b4e 0x52c186807907c6 0xb417283cf07a6)) (q (w 0x1f6039854f002a 0x1e403e835f026d 0x191c24184b880f3 0x153c00a802d05ca) (w 0x1e603c807d80e6 0x2d42d380cf0485 0x13ac22c841f0452 0x1ac25885430a0e))) (q (q (w 0xc3403e819b07d2 0x117c30f83e10116 0xf3c1e9814b00f2 0x153c00a802d05ca) (w 0x7a4277407980e6 0x1e406882290986 0x52c03e86470c3e 0x54016845f05ca)) (q (w 0x164200ac0730a9e 0x144c275407989ba 0xd4298407d81e2 0x2d6136856e806b) (w 0x160c2d881e70c09 0x4360c8856c819f 0x127a087c25d05f1 0x173a097c0c50186)))))))) (q (q (q (q (q (q (q (w 0x7ec11340fb81f6 0x52e0d9856e827b 0x4a4091812704dd 0x44c11d838882b3) (w 0x11fc22484730002 0x1e40b981e50912 0x6ac28a859b09f2 0x1624158804f0696)) (q (w 0xfe4186815900e6 0xd7c2a7814b0052 0x44e2c7825880f3 0x5640398079092e) (w 0x14bc1fc84dc80f3 0x1afc24b8527090a 0xe6c28a828f0512 0x7dc1b58259073e))) (q (q (w 0x1a41f781c70392 0x1e40ac80730916 0x56412c406987be 0x9bc17b800082cb) (w 0x5941bb837f0686 0x20b2c06900e6 0x1cc034826f02a6 0x12241ae851482a7)) (q (w 0x840d5809d098a 0x1452010c0eb06ce 0x274262846f0c1a 0x8412d826b0356) (w 0x8b41c4858901d6 0xfe427e80010476 0x59429380790052 0xa9414c815904b2)))) (q (q (q (w 0x54c1ca829f092e 0x1cc034826f0746 0xd0c1c940218296 0x9bc1d1802102a6) (w 0x153c0ef807300d2 0x860b2807907ea 0x12f40c2804504c5 0x125c1ae800108fe)) (q (w 0x1cc1ca8299053e 0xb3c08640698a2a 0x56c085806c821b 0x1cc000823b0306) (w 0x13e4083810d070a 0x41c03484630a2a 0xffc23184f90a2a 0x594293807907de))) (q (q (w 0x7ec0ff814503be 0x8408f814d0292 0x8603c816507ea 0x116412381df07e9) (w 0x145425083370912 0x1cb416183a7030e 0x118c12c837b0492 0x1e401081970742)) (q (w 0x352010c07302b2 0x122422c8247030e 0x13bc21e81070d82 0xc9c19081370a86) (w 0x65c33c81df009e 0xdec12b802104f6 0x9641a7825e809f 0x65c32c825880d3))))) (q (q (q (q (w 0x7f4113404f809e 0x49c0d6843303b6 0xf8c12c80690252 0xe72034c02107b2) (w 0x1b638386470382 0x11e417f82e70505 0x1e612e835b0926 0x178428481010909)) (q (w 0xcec03c85fb0b5a 0x7c40fc80070352 0x1afc16e820d0862 0xa3c144806d07ce) (w 0x1b0c1b583ed06ee 0x841ec8679086e 0x24c270407984ae 0x4142e4857509ce))) (q (q (w 0xcd4256833281ab 0x13ac07c800c820b 0x11fc08285070b4e 0x41623d847308b2) (w 0xbec2bf809309d9 0xcbc06a8105021e 0x1b416e832d0127 0x84090814f0716)) (q (w 0xed2036c1df009e 0x2163238331010a 0xe3404282dd0125 0x8340f981fb0352) (w 0xf9c19481df00da 0xc9c19082910b1e 0xe8c03c830d0762 0x95c01083d9009e)))) (q (q (q (w 0x130a036c39b00d2 0x11fc239844703ae 0xf9a03cc0150d82 0x95c0ec807907c2) (w 0x62c0bd8069002a 0x84195806d0a86 0x9ec1f6832880f3 0x73c261408587b2)) (q (w 0xa1c22481d706ce 0xddc36086790912 0x1c1c08a81a507ce 0x77c0ec807905ba) (w 0x1a412b84ef010a 0x62c0bd80150342 0x84195806d0a86 0xbac0d2870680f3))) (q (q (w 0x7d433c81b706ee 0x49403c83270132 0x95c027806d002a 0x1b6010832b00d2) (w 0x724010813d0419 0x8e429140798806 0xcd42c885070122 0x113c22b84250c9e)) (q (w 0x21619083e7061a 0x9f4164807b05f9 0x163c23985ad0b46 0x162429f847f0756) (w 0x5842d885a1026e 0xefc0428243001a 0xf9c18681df0042 0x1d4081400d8642)))))) (q (q (q (q (q (w 0x1cec275408581ca 0x804042800d09c6 0xa4c03c811f044a 0x13c1868327051a) (w 0x77c109806904ae 0x3603684030392 0x834112854f0401 0x100c0e483d90d86)) (q (w 0x34034806d04ae 0x12341ad40798042 0xcec003827d06ba 0x4dc2d681a90d7e) (w 0x19e41b585b10b4e 0x11402040858042 0x17bc2e085fb01f6 0x1c02182c900e2))) (q (q (w 0xbba020c3870d7e 0x10e0108015034a 0xcd419b830f0081 0x10435485e08083) (w 0x115422b86110c9e 0xefc0428243089e 0xcec1f3867906d6 0x1afc00380210352)) (q (w 0x169c07e84d0800f 0x1d4020c0ff0a0e 0x7d4021800701ca 0x84c02783ed00f2) (w 0xa24147837703be 0x5d40b88679052a 0x34361820d044a 0x95c20181c907b2)))) (q (q (q (w 0x1e036802100d2 0x10da006c09d07cd 0x1a4003827b0522 0xb242d140078042) (w 0xa0405240218b62 0x13e07885228087 0x1a610683d90d85 0x90c19b80430669)) (q (w 0x1044227847f048a 0x10e10c8427084a 0x4e2036c33f010d 0x5f417286b503ba) (w 0xdd434483670d0a 0x10cc307825904d6 0x13ac08084e280eb 0x3e4283407989b2))) (q (q (w 0x27c051849e810b 0xbac06186ae810f 0x10d2048c5a30ce2 0xae42d8827d0742) (w 0x1a2049c2af04c6 0x16d400383c50276 0xcdc044830d0042 0x24c25e847f066a)) (q (w 0xbc42d583070996 0x9cc0974069855e 0x192049c6b305ca 0xec1b4820f0302) (w 0x24c13e8131067e 0xcda01dc2af04b6 0xadc25e847f0082 0x132c16580450076))))) (q (q (q (q (w 0x104183403b8b4e 0x114265803b0532 0x154000403b8b4e 0x169201dc0910076) (w 0x1b54216830d0c12 0x10606d842b08d6 0x132a02ac2e504e5 0x11402082cb00a2)) (q (w 0x168c2d6803b0a36 0x18400e801f05c2 0xa742ca810e8083 0x55a028c4650482) (w 0x11a423a810f000e 0x30402882c5085a 0x15c41188589017e 0x14fc2d085a9005e))) (q (q (w 0x374179833480a3 0x11bc25e841b08fe 0xb7419882990572 0x11402080b700a2) (w 0xec28d8011070e 0x9f42d185ad0b4a 0x7400f82e100aa 0xec29585a700c2)) (q (w 0x7602e80008023 0xa7423582a90859 0x2f42bb844d0856 0x26c1a684650a56) (w 0x168405e80df012e 0x7e27f851b0a7e 0x8c42b8852b005d 0x168c13e801f0b12)))) (q (q (q (w 0xf419882dd003a 0x146c1c380450056 0x761ab82f10076 0x169c12c83f100d1) (w 0x1abc19885a30532 0x11400e849f05d6 0x7601d80110b56 0x1c2d380890b69)) (q (w 0x16242bb842508fe 0x13fc28d80450a56 0x7401c849f0192 0xaaa00ec03b0022) (w 0x60409986750746 0xf441698067038a 0xbac03686af0d9a 0x16b419f86a3093e))) (q (q (w 0xec00882f1003a 0x127c04083e0803b 0x16ac19f86a302d2 0x7e00e85a50022) (w 0x1fc32b811302cd 0x442d58039093e 0x7c00e85a505ca 0xc7c269806a803f)) (q (w 0xf4c2da80d10b4e 0x2a427183cf000e 0x127c04381190466 0x1acc357803d00ce) (w 0x1694172801f07c2 0x442d5803b003a 0x76151813e8023 0xb6a00fc3b104b1))))))) (q (q (q (q (q (w 0x6c204402b8816 0x48c09384b48073 0xfec0e6800e8077 0xbe2007c11b0a7a) (w 0x1fc357404188e6 0x10041e740518106 0x121c37c4061811a 0xa6119802880cb)) (q (w 0x19e12e831305f9 0x155a014c0290ad5 0xa2034c22b046e 0x6a4014408785c2) (w 0x24e0b480288123 0x26626b80490ba5 0xa2051c2230b61 0xf3401440a585ca))) (q (q (w 0x2fe1e780288153 0xa2060c33f0051 0xbac01440c987b2 0x3760da802881ab) (w 0xd0a06fc6b30051 0x187401440e5877e 0x3e6398802881e3 0xa207dc6090051)) (q (w 0x6c4014405780ae 0x3fe0bc802881fb 0xa2081c1510051 0x97c01441058782) (w 0x43620980288217 0xa2087c40b0051 0xfb4014411f87c2 0x48e0d380288243)))) (q (q (q (w 0xa2092c1310051 0xc24014412f8d9a 0x4ce1df85148263 0xe2209cc3bf02d9) (w 0xa5c014413b877e 0x4fe1748028827b 0xa2039c3bf00e5 0xefc0a5414588be)) (q (w 0x52e1df81588293 0xa203ac0750051 0x7c014406d80da 0x460088028803f) (w 0xa2030c0610051 0xac014414d8cae 0xa602a80288057 0x15e202ac0a50d1d))) (q (q (w 0x2b42b8814101da 0x64c00040ad89f6 0x49c12c83a50e5a 0x13f4080859081db) (w 0x1cac39341018b12 0xc39481ba824f 0x1f606b807c8283 0x169a042c1070109)) (q (w 0x1e603c8085067a 0x1e403e822f009d 0xcec1e9810a809f 0x96c2bf845d0c4a) (w 0x1e62be80fb027a 0x87c202808100c1 0x5c1e9839b017e 0x15d4068836d0c4a))))) (q (w 0x44c30f857f04ce 0x50c2c18079003e 0x15f412c80a5022a 0x120430c847f0c22) (w 0x7e2c380ad066a 0x3f40498081023d 0xc3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(2,1058472916629209118),(3,2039994),(4,1053955575052951699),(5,2398346975798534291481),(6,963872578529910807),(7,7637789809514732667014),(8,1058451475145834560),(9,8296332496021207130562548075782162),(10,1917106),(11,34156139369260888915304480),(12,72846304000435343800713398),(14,1058459725174530187),(15,614089291810370645319941292086),(16,8855365002463449587776),(18,1085481322133446801),(19,36574286156395326617550880),(20,118207097659506),(21,968388832675364978),(22,14362787926),(23,26297162157928485549760526),(24,279803768244540444497489870862),(26,9150449851754554531870),(28,114363102060679),(29,128658229903540),(31,114363102093451),(32,1860035030454779974),(33,47688082829924539403196348378600677402),(39,1245217),(40,129206509035667),(41,1589806406348177440),(42,8634044613675988369522),(43,972895730905194610),(45,1950141653927059482),(48,8412733229337324994674),(49,1062978719843836079),(50,8486475169637500330190),(51,103367622153040725921095702),(52,1499200),(53,4464634536726706454560),(54,1058472916428152946),(55,9150512907648506642489),(57,1917043),(58,8892371094353368023154),(61,1271282688770091462077457424766480533688680471),(67,1058472919313989746),(68,1585333595798167584),(70,851282596369686674),(72,1121525514999611506),(73,124259243802738),(74,1085495067505189009),(76,9150512881256066441231),(81,886437612163876186140134916160),(82,14430134386),(84,134155586650226),(85,123616834470152191827386402),(86,12214255649),(87,129206576603278),(90,9150449853955188408377),(95,134154512908402),(96,129208120270962),(100,16712114290),(103,9150666030035837517881),(104,1116998272919207993),(105,8670996659617236730030),(106,14161174642),(110,102816350888050),(111,118211057238130),(112,93696068076206599713513494),(114,15436898419),(115,9150670557827942711496),(118,1974445),(119,14362001441),(120,1058473471284658290),(121,86871082803233),(124,1062978720179503218),(125,118761685827698),(127,124259243827314),(128,105565598990369),(129,68311208710241123220471862),(130,118761685311602),(133,134155586953330),(134,15638126706),(135,118211527385202),(136,12987052816778589241376),(137,129207918862543),(138,125358755692694),(139,94018043199622),(140,98416425255046),(141,124804368777350),(142,1000285777286429109445917474850),(143,125358755201138),(144,128107534688370),(145,1121525515335155826),(146,1058472919582457970),(147,1085497268072366281),(149,710614156725252678529719926816),(151,1099007517198532722),(152,14429634674),(153,12483190880),(154,1040455772629491847),(155,128655746875456),(156,74962293205220706565341299),(157,102265185525790),(158,1040456872745427058),(159,1058473471284396146),(160,69823878815974171895775371),(161,1085496717242679497),(162,15369388146),(163,8597218685024632193230),(164,102266796138550),(165,15369453683),(166,118761685434482),(170,1585329197751205905),(174,62871780391747587306209334),(175,8707921672960638042284),(177,117570471175457090184601610),(181,1053967672365736135),(185,12987016787981637378080),(187,1085496717980688559),(191,15237960912789815353375),(196,7870367244415686452791706793541649),(197,15704997916),(198,1026940026012426382),(204,12322861933837510909966),(206,8892357563211104788625),(207,1950157048700657686),(209,102264246001680),(210,15705358563),(215,1531937),(219,837769598330101906),(225,125358218756238),(240,15704997955),(241,4464634536726639345696),(245,19647258430245742634549270),(246,11806461178465904492561),(247,1044962121573064870),(258,151046518514938761147261861910),(272,86444911428887246354432014),(304,26296202859679909463449614),(306,132506923598000),(312,1040450275608486038),(315,8634121186418619629703),(316,129207918780558),(319,132506923434160),(334,1486246156249423882),(339,3579028655864109285398),(344,136904500256983),(349,1585320400450224145),(363,1085494517279621265),(369,1522279351851835410),(371,159),(374,132506923507913),(396,123314123386405014953541657),(402,132506923630768),(420,14942159955973048975366),(422,15089733908562725388294),(430,1585329197751590944),(431,193),(440,14647012050793696149510),(441,1121528813870317752),(467,132506453680273),(473,931005871798895159290219675704),(481,129206710657163),(491,14315123789751604543522),(499,14362820694),(510,224308023345210),(515,14351864145614343323654),(518,217710953578554),(523,3449143),(525,3547423),(529,80273610948675),(530,3383583),(535,129207784300683),(538,1085497268072161425),(540,24181431311140196295327758),(541,1693488165703065656),(544,15237276345301798739990),(545,2892087),(548,3547447),(552,1116992767508553756),(556,3547457),(557,188022327369750),(558,13208413754460270772294),(560,15052993570294320398402),(563,26296202859679909463449626),(565,3481935),(566,3514703),(570,3449175),(577,187),(583,15369650290),(584,3481959),(588,2914887322415409610766),(590,106394327382951211756339232),(594,113643491624268673533354039),(595,1445717609303105568),(601,105565599457344),(604,136355146842232),(606,3383631),(607,1053947876525031457),(608,128655343992862),(609,128655344189494),(632,128658297012326),(641,188030850195478),(661,12886196257),(665,136351925076083),(668,819735405792378934),(672,1040449725382910154),(673,15704997984),(674,8855364983771751915550),(677,113262180851790),(679,183),(682,86867928686625),(689,10551893412126692392977),(691,1950076232918024206),(699,10551803340134145040398),(711,129207180583113),(774,12322934001327489499206),(775,15302598865),(776,3383655),(780,3449209),(783,125358889951385),(787,1292586425275514912),(789,1040450275608510671),(791,1026940025945243790),(793,125358353014929),(802,132506923630800),(804,132506923581642),(805,1121530463808848073),(807,3514721),(813,3383607),(815,19647258430258388293386262),(817,26599578080272879938953242),(818,2547999),(821,1117010367546597430),(823,1116998272918749241),(827,1589814654229102662),(844,129206509420686),(848,132506453680335),(855,129206710821018),(858,118211594215559),(859,125358755684502),(863,129206576603334),(873,29319698144468883111936022),(874,29319698112917294823981070),(875,10551803340134145040406),(876,1040449725517127830),(877,29319698112943136233275424),(879,29319698112917294823981078),(882,132506789404900),(896,10551929453568162258970),(907,11437373169657520209951),(917,132506990485703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e4035822901a1 0xc3430f82b10b0e 0x18408583d3015a 0x1c2035c1a50afa) (w 0xb2c2c184c7033a 0xcda038c57d0592 0x15e405680710cee 0xa2c2ba803d006e)) (q (w 0x3ec02b853904b6 0xa64087806b020a 0x37407f80df04b2 0x15f40d280610126) (w 0x4f429c83c3006f 0x37405282b1020a 0xf62be80610126 0xcd4244805b0229))) (q (q (w 0x145c082830d0af2 0x2b406580c70206 0x16e2be8061014a 0xc341b2801f006d) (w 0x43408286b50046 0xf42bc857d023e 0x50401b403d814a 0xf429c82330786)) (q (w 0x18404980dd014a 0x2dc02d40378afa 0x15f412c4037806e 0x46c35a8276807b) (w 0x8ec2a9405b8196 0x16c02a80030162 0x15e401b801f0012 0xc841918121061a)))) (q (q (q (w 0x15f4052803d022a 0x15e400f84c28007 0xc01e8321061a 0x2636b84fa8007) (w 0x46c04580a70441 0x106c01b82a1023e 0x15f42bc83350912 0x114001830d015a)) (q (w 0x30c28b401f8052 0x2dc01f80db0236 0x114014801f01be 0x106c3078037031a) (w 0x15f42bc83350912 0xe001830d015a 0x31416182a70a2d 0x14405b853902ba))) (q (q (w 0x18ac0d285790d5e 0x41401b80a5015a 0x7e001814d0116 0x11fc322849d0af1) (w 0x145c27d86d7084a 0x14e41e180c50ade 0x22c08280ad00fe 0x1940a38575029a)) (q (w 0xc00f80370182 0xd3418c4029814a 0xcd4162804d0096 0x11ac23f82b30572) (w 0x15ba01ec42b084a 0xf42a982330012 0x2b42b985370af6 0x3ec2ba808b04b6))))) (q (q (q (q (w 0x137c03b8299003e 0x46c0538517013e 0xa406f82a5006e 0x15e40018105029a) (w 0x3ec01b857d02d6 0x1c33540038006 0x15cc29b807b0013 0x15bc001802d015a)) (q (w 0x19ac020401f8592 0xb8c1ae809108fe 0x1194238829d04a6 0x183415b80130066) (w 0xb405685730a6e 0x30416483870006 0x11fc00481728027 0x7c2bf8013097a))) (q (q (w 0x962004c003015a 0x4e06083a1024e 0xbb4325401f8afa 0x154a014c2590192) (w 0xb2c13f84c7032a 0xa4335807b0586 0x242c1801f0afe 0x15f405685730a6e)) (q (w 0xc01680970ade 0xcb409740098af2 0x9c1cd83d301f2 0x161c2bc82c9002e) (w 0xbd405685830246 0x9742bf80f106d6 0x2412d8003005a 0x9742bf80f10dca)))) (q (q (q (w 0xb42be800904b6 0x79c12140098006 0xd3c0318000802f 0x153c0db401f86a6) (w 0x52c0a2848f01aa 0xea00fc129003e 0x7e00f81290906 0x8e011832d0581)) (q (w 0x153c04180b30036 0x7600e8000804f 0x7408b811b0731 0x20c34c829f0036) (w 0x29200dc0270602 0x6e00d802700e6 0x7600f86a10071 0x7c00d80e30385))) (q (q (w 0x45c11a800e804f 0x8a007c01b0106 0x3e00d800f00be 0x3e00782a1004d) (w 0x183a00dc01f04b1 0x7c30f4023803e 0xa600f86b6804f 0x452019c01f0c5d)) (q (w 0x7c0e14037803e 0xee00f86a08073 0xe9a01ec01f0279 0x7c3194041803e) (w 0x15600f827880a3 0x34a02dc01f04c9 0x7c089405f803e 0x18600f806080c7)))))) (q (q (q (q (q (w 0x140a009c01f0025 0x9c200fc5b9013a 0x782007c62b001e 0x1c61c3806b8466) (w 0x203bc2350a39 0xc4c2dd407180e2 0x1f611d851c80f3 0x3dc38082030485)) (q (w 0x20e2d087170b76 0x1262042c027001d 0x3a4119858b017a 0x9fc2df40918092) (w 0x13340ca804100e2 0x16a048c5010122 0x24e0f38247030e 0x171204fc22d0b41))) (q (q (w 0x20c0ef81e706e6 0x11ec22c841b0892 0x3c2dc809d08b6 0x2142dc40838b42) (w 0x2c18684e50cc6 0x162c05e80830432 0x168428080eb0466 0x8b404885b70496)) (q (w 0x20e07a85ba8017 0x1dc005c00b0ab1 0x304076815e80ef 0x1c42df823b00ee) (w 0x16fc1d0800b0a3a 0x162a005c3f900e2 0x152005c00b00ee 0x92c0178071808a)))) (q (q (q (w 0xec057402f849e 0x16404184cc80ef 0x8ec28e802f00ee 0x254266402f8b72) (w 0xd6c02482c306d6 0x11ac24882b90566 0x92c04e850308ee 0x16f42dc8251049a)) (q (w 0xbc2db807d0016 0x65401d802a805f 0x1f601783250c8a 0x22c153408386d6) (w 0x16ec07980b70052 0xb0c28e80250d5e 0x16ec07b86da804b 0x942db8065061a))) (q (q (w 0x1474126824b014a 0x96161822d0b42 0xfc066807f006d 0x1712014c0a50d5e) (w 0x12a41f5803f800e 0xd6c0a38611061a 0x94052802900fa 0xbc11d82330106)) (q (w 0x2c2de82510496 0x162a014c3f9004b 0x94072802902ee 0xfe42c5400b8016) (w 0x2e0058558804b 0xfa014c2330ab1 0xa4005809f03ce 0x2e2ac806b0ab2))))) (q (q (q (q (w 0x11b4017c60d0b75 0x92c017403f8926 0x1e417c402f849a 0x1962dc824f0496) (w 0x1e600d858f00ad 0x78202bc0570035 0x15e02b80630052 0x1a031c23b0ab1)) (q (w 0x124422e85c50466 0x18c28e801f08ee 0x1564128824b00ae 0x7e00585c10b7a) (w 0x7c012c0290049 0x171401f845c803f 0x944126824b000e 0x16dc00585c10b7a))) (q (q (w 0x7e2ac8233003e 0xa603680d50d5d 0xbc2db81350846 0x10bc032847708d6) (w 0x8cc00385c500c2 0x2c2e081cb0182 0x7c012806b0ab2 0x8cc030400b8ab2)) (q (w 0x8dc2ac401f8182 0x1502005c00b0ae6 0xeea011c00f0046 0xa7c06f40258082) (w 0x4240298154805f 0x4fc21d80a8807f 0x68409680150182 0x105c30c81d103a6)))) (q (q (q (w 0x14e11b81488083 0x15e0e8866501b1 0xdc2031c0890bc9 0x2c1a440658016) (w 0x1b6005846080d7 0x58a03ec00b080d 0x2c03d407f8016 0x2e005804280f7)) (q (w 0xf4c244819f017d 0x17415080388087 0x3841f4405d8002 0x3dc28c408383ce) (w 0xc4c31340858b12 0x25609681d48123 0x12fc2a183fb0109 0x13c0508130810b))) (q (q (w 0x13c1fc8100809f 0x6bc1af852b06be 0xcd402181e2809f 0x27e02084808087) (w 0x11fc224844103a1 0x20c17d40a18912 0x20e30c841708ea 0x10e021817f08fd)) (q (w 0x15d2012c1950049 0x174a004c09d0012 0x158a053c35d0112 0x1b2048c2cb0122) (w 0x4c41f3406d862e 0x15d2054c08b013a 0x2b62d185d30126 0x6240f682170239))))))) (q (q (q (q (q (q (w 0x5a035c07d00d6 0x10406c8453040e 0xaec0d140b18256 0x6a059c54b0266) (w 0x14c00040bf886a 0x193c05940c38396 0x167c2b7809308ae 0x2fa059c3f90186)) (q (w 0x159a059c0b30742 0x1fc03e8489009a 0x1f605d80b906ba 0x1b5414d831b00d9) (w 0xa9c03f804b0872 0x63c05583d700fa 0x5c123821d0436 0x15bc05a84fd094e))) (q (q (w 0x14ec2c9804b8a9e 0x16342c882c90b3e 0x1b61fc80b30b36 0x27c088407d8026) (w 0x2d403fc3e70152 0x411b801f0ade 0x164403e859b0592 0x1c0200fc06d0b3e)) (q (w 0x114c2148017040e 0xa9c05e850e813f 0x18a059c6050592 0xf9c2c180cf0142) (w 0x13ea031c0c100c2 0x2f41038459002e 0xb240b986df0912 0xf9c059831300c6)))) (q (q (q (w 0xf9c00480c100c2 0x30403e854f00c2 0xf9a031c01f00da 0x1840548041013e) (w 0x17a42a785790cde 0x1b4060801f00c6 0xf9c18980b0803f 0x15d403780610152)) (q (w 0x172400985cf0a9e 0x30400f858d0ba6 0x274041401f80da 0x13ec038857680c7) (w 0x120420d80630ade 0xf9c18980890912 0x14cc099829f0046 0x45a011c01f0a9e))) (q (q (w 0x49402f81350052 0xa7c02e80230182 0x8e259801f803e 0x7c03440138026) (w 0x112404a80868053 0x1b7c244825b0412 0xf9c18981110da6 0xa42b880610152)) (q (w 0x4c01080230182 0x7c2d385b50b12 0x8c00880388027 0x4e00f8013053e) (w 0x7e00b804108a5 0x10410384290e01 0x14aa00fc1e7003e 0x4e009802381ae))))) (q (q (q (q (w 0xa604480a70c09 0x12e2031c01300e5 0x1d400c40698026 0x23400d826b021e) (w 0x1b600a81310102 0x13240ca82d70035 0x1b41f3809d0122 0x1a4009858d0ade)) (q (w 0x15a036c0630a9e 0x62c0d0808b017a 0xc0f380150262 0x7e04e801e80af) (w 0x15e02b83e70986 0x4c031806900da 0x153c06b823d0a9e 0xf2036c0130a86))) (q (q (w 0x22c020403d861a 0xf40b981310902 0xb2403f80b50ade 0x16342b780b50b36) (w 0x1b42a7806900c6 0x153c034806300ae 0x21400985430026 0x46201ec01301ae)) (q (w 0x7602e8131003a 0x9a416880330031 0xf9c13080450036 0x2d400a81a1003a) (w 0xf42a780130ade 0x741f3401980c6 0x642618015003e 0x153c01e80690026)))) (q (q (q (w 0x10c044401980c6 0x74a00ec09d0626 0x7bc09683350886 0x79c36c808b021a) (w 0x3c00180a5061a 0x153c00984c2801f 0xea425484a48067 0x1c5c12381110cb6)) (q (w 0x1040d084530902 0x79c00f859b002a 0x3c1f38033013a 0x1a42a7803d0026) (w 0x4c2a1801900c6 0x4dc06b8013010a 0x14c09c400f8026 0x66039800f01ca))) (q (q (w 0x65426480490331 0x24c22784bd00b6 0x642c6859f0b22 0xe841c882990272) (w 0x1cc1fc800f01ca 0x39414f86488033 0x660398019001e 0x14cc2c682c90095)) (q (w 0x642cd853b0b26 0x13240c8803e803f 0x153c05a803900b2 0x166c00f805f053e) (w 0xfe4007801901ca 0x6625980730266 0xc03080930349 0x1940268030803f)))))) (q (q (q (q (q (w 0x50c206858d0b36 0x1840d28387005e 0x13f405d80b90a9e 0x6c04582990b22) (w 0x2dc052813101be 0x742c8402f8a76 0x2d42b783e70b3e 0x64007802f0a9e)) (q (w 0x13ec054865e803b 0x824103854f08a2 0x7600c801d017a 0x39a017c4a7002d) (w 0x11c03540318512 0xe8401886448067 0xe60ca805a8063 0x39a01ec20503d5))) (q (q (w 0x6a01fc3a10286 0x143a020c0a50286 0xf4337800b8016 0x36c02083e7013a) (w 0x15442fa8019003a 0x153c2c384b90b3e 0x26401280008083 0xabc25c83a10082)) (q (w 0x15fc03385788083 0x11d415780930012 0x113c00f83e70852 0x10e0078019084a) (w 0x130c2a1809d00cd 0x7c1f3804309e2 0x10a42128475089e 0xfa021c019001e)))) (q (q (q (w 0xe4015c0a50056 0x64007800907ce 0x184006403f855e 0xfc006c1a50986) (w 0x10402180d90002 0x153c00e8019001e 0xec01886be807f 0x10625c85d30063)) (q (w 0x119a018c0310159 0x5426181a103ce 0x10400f83e70062 0x2200fc00f0032) (w 0x22c09883e700ee 0x36c022800d0063 0x7c227842501b2 0x7400c800f007e))) (q (q (w 0x9c27a400d8a9e 0x364045808f029a 0x17a41ae84890836 0xd742cd401f8c0a) (w 0x4c4045803d0b22 0xfe00181e708fe 0x109406c808b006d 0x294001801f007e)) (q (w 0x3401485e8803f 0x364212847f055e 0x5cc2fd4029803a 0xf201bc31300ce) (w 0xdc2c885790cde 0x109423a847f0052 0xf9c00480d90852 0x7400782af003e))))) (q (q (q (q (w 0x7e00680190a9e 0x17a42a885f50015 0x174c03c83e70e02 0x139a005c59f0b0e) (w 0x22c047814d004e 0x1e40f3858d007a 0x2401e40038006 0x642ba858d00de)) (q (w 0x91c0df80aa8013 0x166c1fe83b3002e 0x164c29d856f016a 0x109422784290c32) (w 0x11fc0448578802f 0xf2013c0d9084a 0x36400b802703ce 0x5e1c38019001e))) (q (q (w 0xcc0578051098d 0x116420d80db008a 0x14dc2bc80890912 0x27404b856f0af6) (w 0xf9c00480170136 0x7400f800b0006 0xe00680190a9e 0x6840f3846707cd)) (q (w 0x12e400a84c300c2 0x742a78003034a 0x13fa001c019001e 0x8f2004c589017a) (w 0x19c1f3802b004a 0xc406c842908ea 0x35c1d080090a9e 0x4400785ad0b6a)))) (q (q (q (w 0xc2d185a70032 0xcec12d80a28017 0x8dc04580610616 0x106c308800101b2) (w 0x2941ae848908fe 0x168c2d880190012 0x3600185b5001e 0x56189807b0dbd)) (q (w 0x2400a800d07cd 0x642d1800b0042 0x16b42da85890a7e 0x2600185a7001e) (w 0x64004801100a9 0x8c00181370006 0xe8439586be8007 0x2004c03b0036))) (q (q (w 0x13c07740018072 0x193c2aa80888017 0x1e401684a5095e 0xd7c28d85230396) (w 0x14b409d852906da 0x361af80030a62 0xfac257864f0665 0x86427b400f86da)) (q (w 0x3c189800b005e 0x14b4006851f0a8a 0x14a429885230a32 0xd7c00180350a36) (w 0xc09d400b8396 0x1554291400d86be 0x224016400f8a36 0x193c29180010056)))))))) (q (q (w 0x24007809308ae 0x146c0e5800b001a 0xb9c1af80030a62 0x4c09d4001800e) (w 0x26173835f0002 0xd7c00982e70009 0x130400380090002 0x1c173835f0006)) (q (w 0x42a785168003 0x1c173835f0006 0x906 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h95 h97 h109 h110 h112 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1441,(R u126 (R u110 Z3222 110) 126),Z4160⟩,⟨(R u65 Z446 65),(R u34 Z1810 34),Z3760,(R u65 Z446 65)⟩,⟨Z793,Z2211,(R Z3947 u78 78),Z793⟩,⟨Z1167,Z2696,Z4045,Z1167⟩⟩,⟨⟨(R u65 Z128 65),(R u126 Z1535 126),Z3439,(R u65 Z128 65)⟩,⟨Z545,(R u109 Z1893 109),Z3831,Z545⟩,⟨(R u82 Z907 82),Z2257,Z3970,(R u82 Z907 82)⟩,⟨Z1235,(R u126 Z2781 126),Z4065,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1628 u31 31) u64 64),Z3559,(R u65 Z239 65)⟩,⟨Z632,(R (R Z2010 u111 111) u119 119),(R Z3896 u78 78),Z632⟩,⟨(R u18 Z985 18),(R Z2537 u97 97),Z3988,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R u61 Z2917 61),Z4095,(R u82 Z1316 82)⟩⟩,⟨⟨Z345,Z1765,Z3641,Z345⟩,⟨(R u95 Z764 95),Z2080,Z3924,(R u95 Z764 95)⟩,⟨Z1074,(R (R Z2641 u119 119) u123 123),(R Z4026 u23 23),Z1074⟩,⟨Z1398,(R Z3015 u106 106),(R Z4135 u112 112),Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u61 Z1466 61),Z3318,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3764,(R u65 Z452 65)⟩,⟨Z797,(R (R Z2221 u111 111) u123 123),(R Z3955 u78 78),Z797⟩,⟨Z1196,(R u61 Z2705 61),Z4050,Z1196⟩⟩,⟨⟨Z185,(R u127 (R u95 Z1583 95) 127),Z3463,Z185⟩,⟨Z554,(R u34 Z1906 34),Z3858,Z554⟩,⟨(R u82 Z914 82),(R (R Z2271 u106 106) u112 112),Z3975,(R u82 Z914 82)⟩,⟨Z1260,Z2878,Z4071,Z1260⟩⟩,⟨⟨Z309,(R u95 Z1637 95),Z3579,Z309⟩,⟨(R u109 Z663 109),Z2019,Z3902,(R u109 Z663 109)⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2557 18) 34),Z4004,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R u61 Z2931 61),(R Z4105 u112 112),(R u82 Z1329 82)⟩⟩,⟨⟨Z377,Z1778,Z3683,Z377⟩,⟨Z779,Z2106,Z3929,Z779⟩,⟨(R u18 Z1089 18),(R (R Z2646 u119 119) u123 123),(R Z4030 u23 23),(R u18 Z1089 18)⟩,⟨Z1404,(R (R Z3094 u59 59) u64 64),(R Z4139 u112 112),Z1404⟩⟩⟩,⟨⟨⟨Z88,(R Z1498 u125 125),Z3325,Z88⟩,⟨Z519,(R u98 Z1839 98),Z3789,Z519⟩,⟨(R u18 (R u1 Z838 1) 18),Z2228,Z3961,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,(R (R Z2747 u119 119) u125 125),(R Z4056 u112 112),Z1202⟩⟩,⟨⟨(R u1 Z205 1),(R u127 (R u95 Z1592 95) 127),Z3489,(R u1 Z205 1)⟩,⟨Z559,Z1965,Z3864,Z559⟩,⟨(R Z940 u23 23),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3979,(R Z940 u23 23)⟩,⟨Z1274,(R (R Z2884 u55 55) u64 64),Z4075,Z1274⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1669 1) 34),Z3615,Z332⟩,⟨Z679,Z2043,(R Z3909 u112 112),Z679⟩,⟨(R Z1046 u23 23),(R u98 (R u82 Z2583 82) 98),Z4013,(R Z1046 u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),Z4111,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z402,Z1789,Z3706,Z402⟩,⟨Z784,Z2170,Z3936,Z784⟩,⟨(R u82 Z1113 82),Z2670,Z4035,(R u82 Z1113 82)⟩,⟨Z1424,(R (R Z3119 u123 123) u128 128),Z4147,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1503,Z3335,(R u65 Z117 65)⟩,⟨Z529,Z1852,Z3823,Z529⟩,⟨(R u82 (R u65 Z864 65) 82),Z2236,Z3965,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1224,(R (R Z2752 u119 119) u125 125),Z4060,Z1224⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1598 95) 127),Z3498,(R u65 Z231 65)⟩,⟨Z619,(R (R Z1984 u47 47) u55 55),Z3872,Z619⟩,⟨Z964,(R (R Z2460 u47 47) u64 64),Z3984,Z964⟩,⟨(R u18 Z1293 18),(R (R Z2907 u119 119) u128 128),Z4081,(R u18 Z1293 18)⟩⟩,⟨⟨Z336,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3619,Z336⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2058 u102 102) u112 112),(R Z3918 u78 78),(R (R Z747 u31 31) u47 47)⟩,⟨Z1064,Z2604,(R Z4020 u23 23),Z1064⟩,⟨Z1370,(R u126 Z2992 126),Z4117,Z1370⟩⟩,⟨⟨(R u1 Z414 1),(R Z1794 u97 97),Z3722,(R u1 Z414 1)⟩,⟨Z789,(R (R Z2191 u47 47) u59 59),(R (R Z3943 u23 23) u78 78),Z789⟩,⟨(R u82 Z1121 82),Z2682,(R Z4041 u112 112),(R u82 Z1121 82)⟩,⟨Z1436,(R u63 (R u61 Z3137 61) 63),Z4153,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1453,(R u126 (R u110 Z3223 110) 126),Z4162⟩,⟨(R u65 Z447 65),(R u34 Z1813 34),Z3761,(R u65 Z447 65)⟩,⟨Z794,(R (R Z2217 u111 111) u123 123),(R Z3949 u78 78),Z794⟩,⟨(R u95 Z1169 95),Z2697,Z4046,(R u95 Z1169 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u126 Z1539 126),Z3452,(R u65 Z129 65)⟩,⟨Z547,Z1894,Z3832,Z547⟩,⟨(R u82 Z909 82),Z2258,(R Z3972 u112 112),(R u82 Z909 82)⟩,⟨Z1236,(R u126 Z2788 126),Z4067,Z1236⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R Z1629 u31 31) u64 64),Z3572,(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨(R u109 Z657 109),Z2011,Z3897,(R u109 Z657 109)⟩,⟨(R u82 Z997 82),(R Z2538 u97 97),Z3991,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R u61 Z2918 61),Z4097,(R u82 Z1319 82)⟩⟩,⟨⟨Z346,Z1766,Z3651,Z346⟩,⟨(R u95 Z767 95),(R Z2089 u45 45),Z3925,(R u95 Z767 95)⟩,⟨(R u18 Z1082 18),(R (R Z2642 u119 119) u123 123),(R Z4027 u23 23),(R u18 Z1082 18)⟩,⟨Z1399,Z3071,(R Z4136 u112 112),Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1468 u31 31),Z3321,(R u65 Z29 65)⟩,⟨Z512,(R u98 Z1829 98),Z3765,Z512⟩,⟨(R (R Z826 u78 78) u112 112),(R (R Z2222 u111 111) u123 123),(R Z3956 u78 78),(R (R Z826 u78 78) u112 112)⟩,⟨Z1197,(R u61 Z2708 61),Z4051,Z1197⟩⟩,⟨⟨Z194,(R u127 (R u95 Z1586 95) 127),Z3464,Z194⟩,⟨Z556,(R u34 Z1911 34),Z3860,Z556⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2275 u106 106) u112 112),Z3976,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,(R (R Z2880 u55 55) u64 64),Z4072,Z1265⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1663 1) 34),Z3589,Z315⟩,⟨(R u109 Z664 109),Z2020,Z3903,(R u109 Z664 109)⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2560 18) 34),Z4008,(R u82 Z1009 82)⟩,⟨Z1341,(R (R Z2959 u123 123) u125 125),Z4107,Z1341⟩⟩,⟨⟨Z378,Z1780,Z3684,Z378⟩,⟨Z780,(R u109 Z2109 109),(R Z3931 u112 112),Z780⟩,⟨(R u82 Z1103 82),Z2647,(R Z4031 u23 23),(R u82 Z1103 82)⟩,⟨Z1407,(R (R Z3096 u59 59) u64 64),Z4143,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,Z3327,(R u1 Z99 1)⟩,⟨Z522,(R u98 Z1840 98),Z3791,Z522⟩,⟨(R u18 (R u1 Z840 1) 18),Z2229,Z3962,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1212,(R (R Z2748 u119 119) u125 125),Z4057,Z1212⟩⟩,⟨⟨(R u1 Z207 1),(R u127 (R u95 Z1594 95) 127),Z3493,(R u1 Z207 1)⟩,⟨Z564,(R (R Z1979 u47 47) u55 55),Z3866,Z564⟩,⟨Z950,(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z3981 u23 23),Z950⟩,⟨Z1277,Z2897,Z4076,Z1277⟩⟩,⟨⟨Z333,(R u34 Z1723 34),Z3616,Z333⟩,⟨(R Z694 u46 46),Z2044,Z3914,(R Z694 u46 46)⟩,⟨Z1053,(R u98 (R u82 Z2586 82) 98),(R Z4017 u23 23),Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),Z2965,Z4112,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z403,Z1790,Z3716,Z403⟩,⟨Z785,Z2174,Z3937,Z785⟩,⟨(R u82 Z1115 82),Z2678,Z4036,(R u82 Z1115 82)⟩,⟨Z1429,(R (R Z3120 u123 123) u128 128),Z4148,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1512,Z3339,(R u65 Z125 65)⟩,⟨Z530,Z1856,Z3826,Z530⟩,⟨(R u82 (R u65 Z866 65) 82),Z2240,Z3966,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z2753,Z4061,Z1226⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1599 95) 127),Z3500,(R u65 Z232 65)⟩,⟨Z620,(R (R Z2005 u111 111) u119 119),Z3875,Z620⟩,⟨Z967,Z2488,Z3985,Z967⟩,⟨(R u18 Z1302 18),(R (R Z2909 u119 119) u128 128),(R Z4085 u112 112),(R u18 Z1302 18)⟩⟩,⟨⟨Z341,Z1746,Z3620,Z341⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2059 u102 102) u112 112),Z3919,(R (R Z748 u31 31) u47 47)⟩,⟨Z1065,(R (R Z2615 u55 55) u59 59),(R Z4022 u23 23),Z1065⟩,⟨(R u95 Z1372 95),Z2995,Z4119,(R u95 Z1372 95)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1795 u97 97),Z3724,(R u1 Z421 1)⟩,⟨Z790,(R (R Z2193 u47 47) u59 59),(R Z3944 u78 78),Z790⟩,⟨(R u95 Z1157 95),Z2690,Z4042,(R u95 Z1157 95)⟩,⟨Z1438,(R u63 (R u61 Z3139 61) 63),Z4154,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z1454 61),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4163⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z3762,(R u65 Z449 65)⟩,⟨Z795,(R Z2218 u111 111),(R Z3950 u78 78),Z795⟩,⟨(R Z1178 u119 119),Z2699,Z4047,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R u126 Z1541 126),Z3460,(R u65 Z130 65)⟩,⟨Z548,(R u109 Z1898 109),Z3849,Z548⟩,⟨(R u82 Z910 82),Z2259,Z3973,(R u82 Z910 82)⟩,⟨Z1247,(R u126 Z2794 126),Z4068,Z1247⟩⟩,⟨⟨Z300,(R (R Z1630 u31 31) u64 64),Z3575,Z300⟩,⟨(R u109 Z659 109),Z2013,(R Z3900 u23 23),(R u109 Z659 109)⟩,⟨(R u82 Z998 82),(R Z2539 u97 97),Z3994,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u61 Z2919 61),Z4099,(R u82 Z1323 82)⟩⟩,⟨⟨Z349,Z1769,Z3670,Z349⟩,⟨Z777,(R u109 Z2102 109),Z3926,Z777⟩,⟨(R u18 Z1087 18),(R Z2644 u123 123),(R Z4028 u23 23),(R u18 Z1087 18)⟩,⟨Z1400,(R (R Z3092 u59 59) u64 64),(R Z4137 u112 112),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1484 95),Z3323,(R u65 Z31 65)⟩,⟨Z516,(R u98 Z1836 98),Z3784,Z516⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,(R Z3958 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1199,Z2732,Z4053,Z1199⟩⟩,⟨⟨(R u1 Z195 1),(R u127 (R u95 Z1588 95) 127),Z3467,(R u1 Z195 1)⟩,⟨Z557,(R u34 Z1918 34),Z3861,Z557⟩,⟨Z917,(R u110 (R u109 Z2307 109) 110),Z3977,Z917⟩,⟨Z1268,(R (R Z2881 u55 55) u64 64),Z4073,Z1268⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1666 1) 34),Z3613,Z318⟩,⟨(R Z665 u78 78),Z2021,Z3904,(R Z665 u78 78)⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2561 18) 34),Z4011,(R u82 Z1010 82)⟩,⟨Z1349,(R (R Z2960 u123 123) u125 125),Z4109,Z1349⟩⟩,⟨⟨Z400,Z1781,Z3686,Z400⟩,⟨Z781,(R u34 Z2125 34),Z3934,Z781⟩,⟨(R u82 Z1107 82),Z2652,(R Z4032 u23 23),(R u82 Z1107 82)⟩,⟨Z1412,Z3112,Z4144,Z1412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1501,Z3328,(R u1 Z101 1)⟩,⟨Z524,(R u98 Z1841 98),Z3800,Z524⟩,⟨(R u82 (R u65 Z859 65) 82),Z2230,(R Z3963 u23 23),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,(R (R Z2750 u119 119) u125 125),Z4058,Z1218⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R u95 Z1595 95) 127),Z3495,(R u65 Z226 65)⟩,⟨Z588,(R (R Z1982 u47 47) u55 55),Z3868,Z588⟩,⟨Z962,(R (R (R Z2458 u46 46) u47 47) u64 64),(R Z3982 u23 23),Z962⟩,⟨Z1280,Z2898,Z4077,Z1280⟩⟩,⟨⟨Z334,(R u34 (R Z1729 u2 2) 34),Z3617,Z334⟩,⟨(R Z695 u46 46),Z2047,Z3915,(R Z695 u46 46)⟩,⟨Z1058,(R u98 (R u82 Z2587 82) 98),(R Z4018 u23 23),Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),Z2969,(R Z4115 u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z405,Z1791,Z3719,Z405⟩,⟨Z786,Z2179,Z3938,Z786⟩,⟨(R u82 Z1119 82),Z2679,Z4038,(R u82 Z1119 82)⟩,⟨Z1430,(R (R Z3122 u123 123) u128 128),Z4149,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1514,Z3359,(R u65 Z126 65)⟩,⟨Z531,(R Z1877 u45 45),Z3829,Z531⟩,⟨(R u18 (R Z900 u2 2) 18),Z2241,Z3967,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,Z2757,Z4062,Z1227⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1600 95),Z3505,(R u65 Z233 65)⟩,⟨Z621,(R (R Z2008 u111 111) u119 119),Z3881,Z621⟩,⟨(R u18 Z971 18),Z2513,Z3986,(R u18 Z971 18)⟩,⟨(R u18 Z1303 18),(R (R Z2910 u119 119) u128 128),Z4091,(R u18 Z1303 18)⟩⟩,⟨⟨Z342,Z1763,Z3632,Z342⟩,⟨(R (R Z749 u31 31) u47 47),Z2064,(R Z3922 u23 23),(R (R Z749 u31 31) u47 47)⟩,⟨Z1069,(R (R Z2616 u55 55) u59 59),(R Z4023 u23 23),Z1069⟩,⟨(R u95 Z1384 95),(R u126 Z2998 126),Z4121,(R u95 Z1384 95)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1796 u97 97),Z3756,(R u1 Z424 1)⟩,⟨Z791,(R (R Z2195 u47 47) u59 59),(R Z3945 u78 78),Z791⟩,⟨(R u95 Z1160 95),Z2691,Z4043,(R u95 Z1160 95)⟩,⟨Z1439,(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4155,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 Z1457 61),Z3317,Z4165⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3763,(R u65 Z450 65)⟩,⟨Z796,(R (R Z2219 u111 111) u123 123),(R (R Z3952 u78 78) u112 112),Z796⟩,⟨Z1182,Z2700,Z4048,Z1182⟩⟩,⟨⟨(R Z165 u2 2),(R Z1547 u78 78),Z3462,(R Z165 u2 2)⟩,⟨Z551,(R (R Z1901 u97 97) u102 102),Z3854,Z551⟩,⟨(R u82 Z912 82),Z2269,Z3974,(R u82 Z912 82)⟩,⟨Z1248,(R Z2802 u102 102),(R Z4070 u112 112),Z1248⟩⟩,⟨⟨Z302,(R (R Z1631 u31 31) u64 64),Z3578,Z302⟩,⟨(R u109 Z660 109),Z2016,Z3901,(R u109 Z660 109)⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2551 18) 34),Z3995,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2922,Z4103,(R u82 Z1325 82)⟩⟩,⟨⟨Z352,Z1777,Z3680,Z352⟩,⟨Z778,(R u109 Z2103 109),Z3928,Z778⟩,⟨(R u18 Z1088 18),(R (R Z2645 u119 119) u123 123),(R Z4029 u23 23),(R u18 Z1088 18)⟩,⟨Z1401,(R (R Z3093 u59 59) u64 64),(R Z4138 u112 112),Z1401⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1487 95),Z3324,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z518,(R u98 Z1837 98),Z3787,Z518⟩,⟨(R u18 (R u1 Z836 1) 18),Z2224,(R Z3959 u78 78),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1200,Z2736,Z4054,Z1200⟩⟩,⟨⟨(R u1 Z200 1),(R u127 (R u95 Z1589 95) 127),Z3488,(R u1 Z200 1)⟩,⟨Z558,Z1958,Z3863,Z558⟩,⟨(R Z938 u23 23),(R u110 (R u109 Z2309 109) 110),Z3978,(R Z938 u23 23)⟩,⟨Z1271,(R (R Z2883 u55 55) u64 64),Z4074,Z1271⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1668 1) 34),Z3614,Z330⟩,⟨Z677,Z2031,Z3906,Z677⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2577 82) 98),Z4012,(R u82 Z1011 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),Z4110,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z401,Z1782,Z3688,Z401⟩,⟨Z783,(R u34 Z2132 34),Z3935,Z783⟩,⟨(R u82 Z1109 82),Z2665,Z4034,(R u82 Z1109 82)⟩,⟨Z1413,(R (R Z3118 u123 123) u128 128),Z4145,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1502,Z3333,(R u1 Z103 1)⟩,⟨Z525,Z1850,Z3817,Z525⟩,⟨(R u82 (R u65 Z862 65) 82),Z2235,Z3964,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,(R Z2751 u125 125),Z4059,Z1223⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u95 Z1597 95) 127),Z3496,(R u65 Z227 65)⟩,⟨Z618,(R (R Z1983 u47 47) u55 55),Z3869,Z618⟩,⟨Z963,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3983,Z963⟩,⟨Z1282,(R (R Z2906 u119 119) u128 128),Z4079,Z1282⟩⟩,⟨⟨Z335,(R u98 Z1737 98),Z3618,Z335⟩,⟨Z724,Z2056,Z3916,Z724⟩,⟨Z1059,Z2594,(R Z4019 u23 23),Z1059⟩,⟨(R u95 Z1368 95),(R Z2990 u62 62),Z4116,(R u95 Z1368 95)⟩⟩,⟨⟨Z406,Z1792,Z3721,Z406⟩,⟨Z787,Z2185,(R Z3940 u78 78),Z787⟩,⟨(R u82 Z1120 82),Z2681,Z4039,(R u82 Z1120 82)⟩,⟨Z1433,(R u63 (R u61 Z3135 61) 63),Z4150,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z1530 126),Z3399,(R u65 Z127 65)⟩,⟨Z542,(R u109 Z1892 109),Z3830,Z542⟩,⟨(R u82 Z906 82),Z2242,Z3969,(R u82 Z906 82)⟩,⟨Z1228,(R Z2778 u62 62),Z4063,Z1228⟩⟩,⟨⟨(R u65 Z238 65),Z1606,Z3524,(R u65 Z238 65)⟩,⟨Z630,(R (R Z2009 u111 111) u119 119),Z3895,Z630⟩,⟨(R u18 Z981 18),Z2525,Z3987,(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z2912,Z4093,(R u18 Z1306 18)⟩⟩,⟨⟨Z344,Z1764,Z3639,Z344⟩,⟨(R (R Z750 u31 31) u47 47),Z2068,Z3923,(R (R Z750 u31 31) u47 47)⟩,⟨Z1070,Z2630,(R (R Z4025 u23 23) u112 112),Z1070⟩,⟨Z1394,(R u126 Z3004 126),Z4122,Z1394⟩⟩,⟨⟨(R u65 Z443 65),Z1799,Z3758,(R u65 Z443 65)⟩,⟨Z792,(R (R Z2196 u47 47) u59 59),(R Z3946 u78 78),Z792⟩,⟨(R u95 Z1166 95),Z2693,Z4044,(R u95 Z1166 95)⟩,⟨Z1440,(R u126 (R u110 Z3220 110) 126),Z4159,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
