import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2404177 : Store4 := (node (node (node (node (node (lf 155655) (lf 12550840499) (lf 1585320401323098192) (lf 113262180548666)) (node (lf 7674638247921714299016) (lf 139101174472885) (lf 132506990739664) (lf 7674638247921714299016)) (node (lf 1288047087694594070) (lf 14027432139) (lf 3490077) (lf 1288047087694594070)) (node (lf 15637749897) (lf 16443416725) (lf 3309933) (lf 15637749897))) (node (node (lf 13356032135) (lf 12416622741) (lf 1925347) (lf 138552290541646)) (node (lf 14161240211) (lf 869298094524989600) (lf 8389566549) (lf 14161240211)) (node (lf 35736342749201) (lf 999912930287337614) (lf 3506479) (lf 35736342749201)) (node (lf 11879686315) (lf 6510288969) (lf 3539325) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 12953526453) (lf 1630362445917470794) (lf 7453250302387237781643)) (node (lf 50031738707987) (lf 13893165191) (lf 2056427) (lf 50031738707987)) (node (lf 123708011454609) (lf 132506252353743) (lf 3227973) (lf 123708011454609)) (node (lf 792729753094504590) (lf 68725987057755) (lf 1425454) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 139104396091627) (lf 96216999387271)) (node (lf 1286173) (lf 1663051) (lf 2048222) (lf 1286173)) (node (lf 1384615) (lf 14295916691) (lf 3490139) (lf 1384615)) (node (lf 106114751783081) (lf 139103053652125) (lf 131951865233436) (lf 106114751783081)))) (node (node (node (lf 1204363) (lf 1532083) (lf 12986944727638820388896) (lf 131953878499386)) (node (lf 1543675923) (lf 139100905906333) (lf 16443531443) (lf 1543675923)) (node (lf 88521357615255) (lf 15906513101) (lf 3490079) (lf 88521357615255)) (node (lf 102816082665643) (lf 14967054535) (lf 3457393) (lf 102816082665643))) (node (node (lf 1812062219) (lf 9002857885867424759956) (lf 15571108038) (lf 138553095848026)) (node (lf 10671546515) (lf 106115221553312) (lf 138554908508340) (lf 10671546515)) (node (lf 53328528777233) (lf 44535523123217) (lf 3359035) (lf 53328528777233)) (node (lf 11879686285) (lf 1794139) (lf 86871082516496) (lf 11879686285))) (node (node (lf 95118293082253) (lf 1414163272303001642) (lf 130307900334251) (lf 95118293082253)) (node (lf 87421711769739) (lf 5973352521) (lf 1711436585663037532) (lf 87421711769739)) (node (lf 1008911880453079184) (lf 123709085556881) (lf 3162443) (lf 1008911880453079184)) (node (lf 96218677297294) (lf 68725987057741) (lf 1785946) (lf 96218677297294))) (node (node (lf 113810124955787) (lf 68723839311917) (lf 139104396091597) (lf 113810124955787)) (node (lf 121508719730843) (lf 50033081278475) (lf 3260675) (lf 121508719730843)) (node (lf 1368199) (lf 1744981) (lf 3408225) (lf 1368199)) (node (lf 132503030849681) (lf 9298167940976811278492) (lf 113260301500446) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 123709890896033) (lf 123158187999296)) (node (lf 3422773267) (lf 1581121) (lf 16846053555) (lf 3422773267)) (node (lf 999887088878043286) (lf 15906480269) (lf 3260709) (lf 999887088878043286)) (node (lf 129204227498123) (lf 14966907031) (lf 3252619) (lf 129204227498123))) (node (node (lf 10403029131) (lf 12013854871) (lf 15168225446) (lf 131957099724906)) (node (lf 10671546503) (lf 1745101) (lf 860249) (lf 10671546503)) (node (lf 106113677910173) (lf 62128917192777) (lf 3522875) (lf 106113677910173)) (node (lf 15906218125) (lf 1558295504352788506) (lf 113259361976336) (lf 15906218125))) (node (node (lf 43432789811215) (lf 138001394393259) (lf 1126029114627145898) (lf 43432789811215)) (node (lf 102815008776339) (lf 15638012103) (lf 139104664527069) (lf 102815008776339)) (node (lf 1482921) (lf 132505178546321) (lf 3490127) (lf 1482921)) (node (lf 62126769446959) (lf 139103322218715) (lf 2064508) (lf 62126769446959))) (node (node (lf 113811198697607) (lf 106115557187741) (lf 1135037413930401964) (lf 113811198697607)) (node (lf 121508719730829) (lf 113813212455051) (lf 3350935) (lf 121508719730829)) (node (lf 3825606697) (lf 14564368595) (lf 3539297) (lf 3825606697)) (node (lf 106114751733905) (lf 15101321375) (lf 131951999451166) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 1013431976714698912) (lf 119860592590926)) (node (lf 10403111059) (lf 1441187618644951072) (lf 137455329755314) (lf 10403111059)) (node (lf 1318945) (lf 1504246261309030414) (lf 3326251) (lf 1318945)) (node (lf 1053944578930204810) (lf 122060287819926) (lf 3391869) (lf 1053944578930204810))) (node (node (lf 13624270987) (lf 12349390998) (lf 16175145129) (lf 13624270987)) (node (lf 32437673631771) (lf 179225227747334) (lf 7047159865) (lf 32437673631771)) (node (lf 123708011454623) (lf 114912858316945) (lf 3473729) (lf 123708011454623)) (node (lf 1360113478899417102) (lf 9224371956382669815962) (lf 131951059927056) (lf 1360113478899417102))) (node (node (lf 87420906365067) (lf 1126003273486385306) (lf 68727060930637) (lf 87420906365067)) (node (lf 8043618172539944263826) (lf 14027399305) (lf 1139548161054572732) (lf 8043618172539944263826)) (node (lf 161630893957126) (lf 8855378520966094717072) (lf 3342675) (lf 161630893957126)) (node (lf 62126769446929) (lf 123709890928797) (lf 113260167282716) (lf 62126769446929))) (node (node (lf 1187857) (lf 103916399599773) (lf 1657386792527921200) (lf 1187857)) (node (lf 8117414157133615939724) (lf 1053962173263995018) (lf 3547567) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 16443449557) (lf 3457387) (lf 12416589993)) (node (lf 7084346957107568115856) (lf 1827023) (lf 123156980039726) (lf 7084346957107568115856))))) (node (node (node (node (lf 141838208024582) (lf 1482931) (lf 1585320401323098144) (lf 119859250413626)) (node (lf 7674638256168252850316) (lf 106115557073053) (lf 132506990739632) (lf 7674638256168252850316)) (node (lf 1288047087694594062) (lf 14832738507) (lf 3359007) (lf 1288047087694594062)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3285391) (lf 1400875))) (node (node (lf 109962438189190) (lf 16443187381) (lf 15638225063) (lf 123159932829786)) (node (lf 1220629) (lf 106115490054320) (lf 8389566517) (lf 1220629)) (node (lf 53328528793617) (lf 1712209) (lf 3522863) (lf 53328528793617)) (node (lf 12684992683) (lf 15101272277) (lf 3383707) (lf 12684992683))) (node (node (lf 86321394720907) (lf 12953526441) (lf 1630362445917470762) (lf 86321394720907)) (node (lf 50031738707979) (lf 13893165191) (lf 2056411) (lf 50031738707979)) (node (lf 864779649745649808) (lf 123709085573265) (lf 3293509) (lf 864779649745649808)) (node (lf 96768768688294) (lf 53332555816989) (lf 1523770) (lf 96768768688294))) (node (node (lf 113809185431687) (lf 68723570860077) (lf 132507057873101) (lf 113809185431687)) (node (lf 85837127663781805736280084) (lf 50033081294923) (lf 3162371) (lf 85837127663781805736280084)) (node (lf 11745419399) (lf 14698586323) (lf 3539291) (lf 11745419399)) (node (lf 132503030849705) (lf 9298167940976811344076) (lf 138548935098396) (lf 132503030849705)))) (node (node (node (lf 9799024774) (lf 1466515) (lf 123710025212121) (lf 138550948364346)) (node (lf 1812127763) (lf 7084401006900703232156) (lf 16443400371) (lf 1812127763)) (node (lf 88521357615247) (lf 14027432077) (lf 3522847) (lf 88521357615247)) (node (lf 96218878664843) (lf 14967005383) (lf 3482023) (lf 96218878664843))) (node (node (lf 5033287691) (lf 12416606375) (lf 15571108006) (lf 128657893703776)) (node (lf 10671546515) (lf 178126521466952) (lf 958569) (lf 10671546515)) (node (lf 53330676293661) (lf 62128917192783) (lf 3391803) (lf 53330676293661)) (node (lf 15906250925) (lf 1558296054712647754) (lf 95667175669776) (lf 15906250925))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 1126029664987136202) (lf 1171471)) (node (lf 120407194837147) (lf 7047159881) (lf 1711436585663037500) (lf 120407194837147)) (node (lf 434217) (lf 132505178579089) (lf 3359055) (lf 434217)) (node (lf 1450033) (lf 68725987057693) (lf 1835104) (lf 1450033))) (node (node (lf 113811198697611) (lf 68723839311901) (lf 139104396091565) (lf 113811198697611)) (node (lf 103914654638229) (lf 12175256455500821782538) (lf 3285391) (lf 103914654638229)) (node (lf 1384489) (lf 5973385299) (lf 3473761) (lf 1384489)) (node (lf 106114751766673) (lf 9298154428528259072156) (lf 119857371365406) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 123709622460577) (lf 128655746220096)) (node (lf 5570256915) (lf 1441187618913452080) (lf 15235440819) (lf 5570256915)) (node (lf 999887088878043278) (lf 1695823) (lf 3326245) (lf 999887088878043278)) (node (lf 102816082649227) (lf 122060287918278) (lf 3187075) (lf 102816082649227))) (node (node (lf 13624254603) (lf 12349489318) (lf 1908841) (lf 138554169589866)) (node (lf 1302679) (lf 14228750536) (lf 860217) (lf 1302679)) (node (lf 123705863954589) (lf 62128917192721) (lf 3350935) (lf 123705863954589)) (node (lf 8707709976289488486540) (lf 9224371956933029675210) (lf 119856431841296) (lf 8707709976289488486540))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 1941613) (lf 43433863553039)) (node (lf 102815008776331) (lf 13490512009) (lf 139104664395965) (lf 102815008776331)) (node (lf 1482925) (lf 132506252353681) (lf 3539279) (lf 1482925)) (node (lf 62125695688721) (lf 139103053766869) (lf 86871887822876) (lf 62125695688721))) (node (node (lf 6420178585566483398790) (lf 139101174472891) (lf 1135039063399170220) (lf 6420178585566483398790)) (node (lf 6936696433977169445004) (lf 120410416439435) (lf 3416479) (lf 6936696433977169445004)) (node (lf 11879653543) (lf 14832804051) (lf 3342691) (lf 11879653543)) (node (lf 132504104607913) (lf 1827035) (lf 138549069316126) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 1013431976446263456) (lf 123159127523406)) (node (lf 12013723795) (lf 106115557171377) (lf 134155586912434) (lf 12013723795)) (node (lf 18144022470673) (lf 1504245711217672206) (lf 3359023) (lf 18144022470673)) (node (lf 3288703019) (lf 122059885166742) (lf 3416479) (lf 3288703019))) (node (node (lf 11476885643) (lf 11946737814) (lf 131957033337000) (lf 11476885643)) (node (lf 50029859676187) (lf 13893181639) (lf 2072827) (lf 50029859676187)) (node (lf 106113677893777) (lf 123709085573321) (lf 3506497) (lf 106113677893777)) (node (lf 1360113478899384334) (lf 1810525) (lf 138548129792016) (lf 1360113478899384334))) (node (node (lf 96216999387275) (lf 1126002723126591642) (lf 68727060930605) (lf 96216999387275)) (node (lf 8043618172539944263818) (lf 15638143177) (lf 1139548160517701820) (lf 8043618172539944263818)) (node (lf 11745435815) (lf 1728595) (lf 3359067) (lf 11745435815)) (node (lf 106114751783085) (lf 139103322218701) (lf 119857237147676) (lf 106114751783085))) (node (node (lf 97317584773263) (lf 139100906021037) (lf 1657386792527724592) (lf 97317584773263)) (node (lf 8117414155484147122316) (lf 1679437) (lf 3383707) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 14564368533) (lf 3506539) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 1826975) (lf 131953073193006) (lf 8855234388183685070992))))) (node (node (node (node (lf 1138823) (lf 12550840499) (lf 1585320401323032608) (lf 123157785346106)) (node (lf 7674638256168252850312) (lf 139101174472877) (lf 132506990543024) (lf 7674638256168252850312)) (node (lf 1288047087694561294) (lf 15906480331) (lf 3408159) (lf 1288047087694561294)) (node (lf 58827831894059) (lf 14967054547) (lf 3375473) (lf 58827831894059))) (node (node (lf 1138699) (lf 16443220149) (lf 15637995687) (lf 128657491050586)) (node (lf 116560313360530) (lf 106115490054304) (lf 16980549845) (lf 116560313360530)) (node (lf 53330676293663) (lf 53331750412365) (lf 3162419) (lf 53330676293663)) (node (lf 15906218155) (lf 15101272265) (lf 1179664) (lf 15906218155))) (node (node (lf 95117487743115) (lf 105565532881064) (lf 1630362445917274154) (lf 95117487743115)) (node (lf 85231410240267290920763402) (lf 1630343) (lf 2056379) (lf 85231410240267290920763402)) (node (lf 1008894837821505680) (lf 132505178595473) (lf 3342661) (lf 1008894837821505680)) (node (lf 96768768688270) (lf 68725718605853) (lf 1572928) (lf 96768768688270))) (node (node (lf 96217938927759) (lf 68723570860061) (lf 132507057873069) (lf 96217938927759)) (node (lf 85837127663781805736280076) (lf 58829979623499) (lf 3195139) (lf 85837127663781805736280076)) (node (lf 1433767) (lf 1794259) (lf 3318163) (lf 1433767)) (node (lf 106114751783057) (lf 8265136760400524181660) (lf 102265185058846) (lf 106114751783057)))) (node (node (node (lf 1543626759) (lf 12550824083) (lf 123709890961617) (lf 113262583201856)) (node (lf 3422740499) (lf 9298023808194401697964) (lf 16846184659) (lf 3422740499)) (node (lf 122606352326811) (lf 15906611405) (lf 3178789) (lf 122606352326811)) (node (lf 129204361732267) (lf 14967005335) (lf 3506545) (lf 129204361732267))) (node (node (lf 2885902347) (lf 12416606359) (lf 127558517047462) (lf 131956428636256)) (node (lf 1237139) (lf 1679561) (lf 958553) (lf 1237139)) (node (lf 53330676293649) (lf 53331750412305) (lf 3473723) (lf 53330676293649)) (node (lf 12684992653) (lf 1558296054712647706) (lf 102264245534736) (lf 12684992653))) (node (node (lf 43431850270727) (lf 1414163272302936090) (lf 1126029664987136170) (lf 43431850270727)) (node (lf 102814874558611) (lf 14027399367) (lf 1711436585662906428) (lf 102814874558611)) (node (lf 160532187676712) (lf 132506252353737) (lf 3408207) (lf 160532187676712)) (node (lf 26941189333009) (lf 123709890978005) (lf 1917034) (lf 26941189333009))) (node (node (lf 96217938911367) (lf 106115557187765) (lf 139104127393965) (lf 96217938911367)) (node (lf 103914654638221) (lf 120410416455883) (lf 3293443) (lf 103914654638221)) (node (lf 3288670247) (lf 7852433491) (lf 3490145) (lf 3288670247)) (node (lf 132504104607917) (lf 1843423) (lf 123155906297886) (lf 132504104607917)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 1013431976714764496) (lf 131954281152576)) (node (lf 5570453523) (lf 1441187618913452064) (lf 137455329886418) (lf 5570453523)) (node (lf 999887088878010510) (lf 1504246261309063238) (lf 3211559) (lf 999887088878010510)) (node (lf 129205167022219) (lf 122060287918230) (lf 3219847) (lf 129205167022219))) (node (node (lf 10403045515) (lf 12349489302) (lf 7584161833) (lf 138554572243056)) (node (lf 1237127) (lf 1630279) (lf 729145) (lf 1237127)) (node (lf 106113677910161) (lf 123709085573325) (lf 3375425) (lf 106113677910161)) (node (lf 1433647) (lf 8191345281055680184474) (lf 123154966773776) (lf 1433647))) (node (node (lf 43432789794823) (lf 1126003273486450858) (lf 68727060930667) (lf 43432789794823)) (node (lf 120407194820747) (lf 14564335817) (lf 1139548161054703836) (lf 120407194820747)) (node (lf 12081004712) (lf 8855446076609906966728) (lf 3162451) (lf 12081004712)) (node (lf 62126769446957) (lf 139103053766861) (lf 102265050841116) (lf 62126769446957))) (node (node (lf 7600770206283894702214) (lf 103916399665309) (lf 1974385) (lf 7600770206283894702214)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 3482023) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 16443416787) (lf 3359083) (lf 12416524455)) (node (lf 132503030800529) (lf 14967070927) (lf 105564793733166) (lf 132503030800529)))) (node (node (node (lf 13355835527) (lf 16443154611) (lf 1859683) (lf 128656685744206)) (node (lf 14161207443) (lf 106115557171361) (lf 137454121795762) (lf 14161207443)) (node (lf 35736342749213) (lf 999913480378728646) (lf 3408175) (lf 35736342749213)) (node (lf 4094009387) (lf 1777753) (lf 3473789) (lf 4094009387))) (node (node (lf 13624369291) (lf 1515577) (lf 1925227) (lf 13624369291)) (node (lf 50031738724379) (lf 1646791) (lf 16980599019) (lf 50031738724379)) (node (lf 123705863938193) (lf 132505178595529) (lf 3522881) (lf 123705863938193)) (node (lf 1360112928808026126) (lf 53332555817045) (lf 1277980) (lf 1360112928808026126))) (node (node (lf 113809185431691) (lf 1548349) (lf 13429734148749316948012) (lf 113809185431691)) (node (lf 8043618171440365453450) (lf 14564270217) (lf 1139544861982818492) (lf 8043618171440365453450)) (node (lf 11745435815) (lf 185823102918674) (lf 3391835) (lf 11745435815)) (node (lf 97318524526737) (lf 123709890863261) (lf 123155772080156) (lf 97318524526737))) (node (node (lf 114909770817679) (lf 139100906021021) (lf 1657386792259289136) (lf 114909770817679)) (node (lf 8117414157133615890572) (lf 5436448781) (lf 3244315) (lf 8117414157133615890572)) (node (lf 12416524425) (lf 16443482325) (lf 3539307) (lf 12416524425)) (node (lf 1466419) (lf 14966972575) (lf 138550143057966) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 12550824083) (lf 1585320401054597152) (lf 128655343566906)) (node (lf 7674638256168252833928) (lf 139101174472861) (lf 132506722107568) (lf 7674638256168252833928)) (node (lf 1288046537603203086) (lf 14832771277) (lf 3473695) (lf 1288046537603203086)) (node (lf 10994520702001000833034) (lf 14564352151) (lf 3408241) (lf 10994520702001000833034))) (node (node (lf 1006739467) (lf 16443154581) (lf 15235342503) (lf 131956025983066)) (node (lf 1237015) (lf 106115489988768) (lf 16980549813) (lf 1237015)) (node (lf 35736342732817) (lf 53331750412361) (lf 3309875) (lf 35736342732817)) (node (lf 12685025453) (lf 123159866671304) (lf 85771570872336) (lf 12685025453))) (node (node (lf 95118293049483) (lf 1531963) (lf 1630361895557480490) (lf 95118293049483)) (node (lf 87421711769747) (lf 1646665) (lf 16846250171) (lf 87421711769747)) (node (lf 1008911880453079196) (lf 132506252353741) (lf 3342663) (lf 1008911880453079196)) (node (lf 96768768655502) (lf 68725987057749) (lf 1687630) (lf 96768768655502))) (node (node (lf 96217938911371) (lf 68723839311925) (lf 139104127639725) (lf 96217938911371)) (node (lf 121506840682651) (lf 58829979639883) (lf 3227907) (lf 121506840682651)) (node (lf 11745419399) (lf 1728659) (lf 3375457) (lf 11745419399)) (node (lf 132504104607919) (lf 9298167940976811344028) (lf 105563719991326) (lf 132504104607919)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 123709890961569) (lf 119859653066816)) (node (lf 5570224147) (lf 9298010295745849426076) (lf 16846184627) (lf 5570224147)) (node (lf 88521357582479) (lf 14832738445) (lf 3195173) (lf 88521357582479)) (node (lf 102815948431499) (lf 14161600663) (lf 3539313) (lf 102815948431499))) (node (node (lf 9597722763) (lf 12416508055) (lf 15570878630) (lf 138553498501216)) (node (lf 10671546503) (lf 1745097) (lf 958521) (lf 10671546503)) (node (lf 88521357631633) (lf 62127843434513) (lf 3506491) (lf 88521357631633)) (node (lf 15906349229) (lf 1558296054712582170) (lf 105562780467216) (lf 15906349229))) (node (node (lf 25840603766799) (lf 1414162721943142426) (lf 1126029664986939562) (lf 25840603766799)) (node (lf 102814874558603) (lf 14564270279) (lf 1711436585126035516) (lf 102814874558603)) (node (lf 1417385) (lf 123709085524113) (lf 3457359) (lf 1417385)) (node (lf 35737416622097) (lf 123709890977997) (lf 1966192) (lf 35737416622097))) (node (node (lf 113810124955783) (lf 106115557187757) (lf 1080994218401956012) (lf 113810124955783)) (node (lf 121508719763613) (lf 129206509478091) (lf 3326211) (lf 121508719763613)) (node (lf 3825541159) (lf 7852433429) (lf 3514795) (lf 3825541159)) (node (lf 132503030833297) (lf 15101321423) (lf 128653464518686) (lf 132503030833297)))) (node (node (node (lf 13355786375) (lf 7852204085) (lf 1013431976714764448) (lf 138551351017536)) (node (lf 10403094675) (lf 1441187618913386528) (lf 137455329886386) (lf 10403094675)) (node (lf 999886538786652302) (lf 1504246261309063182) (lf 3309863) (lf 999886538786652302)) (node (lf 1053937981860438154) (lf 118761350283414) (lf 3375485) (lf 1053937981860438154))) (node (node (lf 11476787339) (lf 101167016493206) (lf 16175145161) (lf 11476787339)) (node (lf 1269787) (lf 43435608825863) (lf 7852597337) (lf 1269787)) (node (lf 123705863954577) (lf 132505178595533) (lf 3408193) (lf 123705863954577)) (node (lf 1360113478899417126) (lf 9224371956933029675162) (lf 128652524994576) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 1126003273486450842) (lf 68726792478765) (lf 43433863667727)) (node (lf 8043492070650799079562) (lf 15638077641) (lf 1139548161054703804) (lf 8043492070650799079562)) (node (lf 1368103) (lf 8265082710607389065360) (lf 3277139) (lf 1368103)) (node (lf 62126769446953) (lf 139103322218709) (lf 105563585773596) (lf 62126769446953))) (node (node (lf 7600842263877932630150) (lf 139100906021045) (lf 1657386792527921232) (lf 7600842263877932630150)) (node (lf 8117414157133615939732) (lf 1053955576194228362) (lf 3514795) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 14832836821) (lf 3391851) (lf 15637749927)) (node (lf 132504104607889) (lf 14967070879) (lf 119858445107246) (lf 132504104607889)))) (node (node (node (lf 11208417415) (lf 12685090997) (lf 2900067) (lf 131955220676686)) (node (lf 12013756563) (lf 106115288670369) (lf 2007157) (lf 12013756563)) (node (lf 53328528793629) (lf 999913480378695822) (lf 3457327) (lf 53328528793629)) (node (lf 4094042157) (lf 6510288981) (lf 3506557) (lf 4094042157))) (node (node (lf 13624500363) (lf 4362543145) (lf 59930564976683) (lf 13624500363)) (node (lf 50031738740763) (lf 1695943) (lf 16980598971) (lf 50031738740763)) (node (lf 123708011454621) (lf 114912858284177) (lf 3178821) (lf 123708011454621)) (node (lf 97318524510375) (lf 53332555817037) (lf 1294366) (lf 97318524510375))) (node (node (lf 87420906365063) (lf 35738222026781) (lf 13429788191944845393964) (lf 87420906365063)) (node (lf 8043618172539877081226) (lf 15638012041) (lf 2056415) (lf 8043618172539877081226)) (node (lf 11342766215) (lf 1745107) (lf 3473755) (lf 11342766215)) (node (lf 132503030849709) (lf 139103053717661) (lf 128653330300956) (lf 132503030849709))) (node (node (lf 6493974569610265067656) (lf 106115557138589) (lf 132507057856721) (lf 6493974569610265067656)) (node (lf 1302559) (lf 7315628109) (lf 3391773) (lf 1302559)) (node (lf 15637881001) (lf 14832803989) (lf 3244397) (lf 15637881001)) (node (lf 168228769128466) (lf 1843297) (lf 105565599039546) (lf 168228769128466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e62da81d30bf1 0x17d60e981d90be9 0x17d42d581d10b5d 0x17d616a82b28b57) (w 0x14d4281c5a30a05 0x18e62d185348c6f 0x1ca31dc0bf0201 0x13e429e463d806e)) (q (w 0xa6427b853a8a7b 0x2dc12b463f8a12 0x190e05f86048c83 0x146a322c4210851) (w 0x140c2b346478b46 0x14a62d185288c93 0x8d231cc6390a35 0xb5c21d464b847a))) (q (q (w 0x193e0bb843a8c9b 0x2a328c019063d 0xc042fa46538072 0x161232bc31f0cab) (w 0xcfc15946598b46 0x13e428543398672 0x15042c8857e867f 0x161222fc2ab08be)) (q (w 0x74414c450b8c8e 0x15fe12282348a83 0x196e28f858b0a0d 0x197614a825f0bb5) (w 0x49432fc0bf0205 0x195e32b83208cc3 0x16d2331c1850371 0x11f2332c1250242)))) (q (q (q (w 0x161414c84070972 0x2a25cc5350ace 0x164c292420d841a 0x14960a681ff0a1a) (w 0x12a2333c0b3022d 0xc2424146698446 0xb541cc466b890e 0x196c081466d859a)) (q (w 0x40c12e86408cdf 0x13d429a8507052a 0x146e28d851f09f6 0x532320c5290a69) (w 0x1952275c4eb0a22 0x594215451186e2 0x16642cd85688cab 0x19ce2b7856c8ce3))) (q (q (w 0x19de20286758a76 0x15422a7c58b0a9d 0x5522a8c5210ade 0x192420246798502) (w 0x16642cd85368cf7 0x334067800a8cfb 0x1a062d1855a8cff 0x13dc29746838ace)) (q (w 0x1a1e2cd852a8d0b 0x1a142b046898a0a 0x1a2e34085968d0b 0x144c15584f10a89) (w 0x1a3615f831c8a8b 0x1a3e1ed83d70565 0x79c348c1650385 0x1a561b283928d27))))) (q (q (q (q (w 0x6ec28fc4f50a3d 0x2406c46978a72 0xcd415940d981b6 0x1a660fe824a81b7) (w 0xa9a291c4f90a45 0x59411d469b83b6 0xf561ea82b28d3b 0x14222ccc59b0b31)) (q (w 0x76c0aa469f89ee 0x6ec27b85208d43 0x13c428944f78a12 0x19c08944f1829a) (w 0x144e0f086a08a13 0x9bc15181a104a9 0x143e287814c8d43 0x1a8e12b803b04a9))) (q (q (w 0x1a9606980d10015 0x34c353c067022d 0x1aae0f382a28d53 0xa5a356c4210899) (w 0x5940e346af8d2e 0x152a359c1e70d63 0x1ade2b386b58b46 0xc7a35cc59b0ab9)) (q (w 0x153c28346bb857e 0xa9a35fc3190d7b 0xe403946c183da 0xaca361c31f063a) (w 0x1b1620c831d0606 0x1b12363c21b0465 0x3640204335866a 0x144a020c303079e)))) (q (q (q (w 0x10ba362c1650d8e 0x5940e446c782ca 0x98412f85e28d93 0x177405d86228d97) (w 0x6ec32d81048d9b 0x9b410082548d9f 0xb5416d84868da3 0x1b5627a85888da7)) (q (w 0x177431783c50c45 0x68c0d7844e8daf 0x15d62d18574889f 0x932161c2c3063d) (w 0xbe22d1c265030a 0xc2423846d98602 0x2a36dc4870906 0x19f414a46dd80de))) (q (q (w 0x87c147467d899a 0x1b86055800a8dbf 0x6840aa46e38162 0xa54320824a8dcb) (w 0x96c0d181968dcf 0x164c27146e984ae 0x534001850d09c7 0x1bae031800a8a1b)) (q (w 0xa5a376c1cb0909 0x161a377c1b90c72 0x6840cc45878b32 0x14ac2cd851c8de3) (w 0x72437881c68de7 0x1906320824c8de3 0x14c219ec33d0565 0x14a42cb44f989f2)))))) (q (q (q (q (q (w 0xec01e84508a63 0x121416b83568deb 0xe422846f78906 0x19642a546f9806e) (w 0x162427a85388a97 0x1626036800a89eb 0x5521e9c3d307a9 0x162c2bc43d584f6)) (q (w 0x712296c52d0cb3 0x111237dc1a3034e 0x14b412646fd830a 0x166c2bb452d888a) (w 0x1bfe12182a28aef 0x13cc12e852b0499 0x142e28581b889e7 0x14ae29f85930aa9))) (q (q (w 0xbac29f85930a91 0xb7404342eb8556 0x17ec0e785b885bb 0x15560da81d10a93) (w 0x133a2a4c5ab0a91 0x12a424b459388aa 0x1c0622a847a8bf7 0xaca381c2bf0641)) (q (w 0x9942eb43cf879e 0x1c1e1bb82b28e0b 0xaca288c5110731 0x1062384c3a3074a) (w 0x114c376470b8266 0x1c360fe823a8ddb 0xf3a387c14f0489 0x6bc23743cf879a)))) (q (q (q (w 0x1c4e26a871189b2 0xc7206dc33b01b5 0x87c15347158682 0x165c26747178552) (w 0x138c29f44fb89f6 0x12a2271c2ab0006 0x105a29fc4d3044a 0xaca38cc39506e6)) (q (w 0x164089471b869a 0x1c7e104823a8e3b 0x1c8620d8307082d 0x5321a7c34f0565) (w 0xb5420b414d8a8a 0x4dc08945458832 0xac41f4472380b2 0xccc20343e787ce))) (q (q (w 0x16362b7858c87d3 0x1252392c3650729 0x6c005472786fa 0x7940e24729806a) (w 0x1cb605a800a8e57 0x1924201472f815a 0xee418183b68e63 0x1cce2cd85048773)) (q (w 0x1cd60a083490831 0xb8e17182e909c5 0xba616b82cd085d 0xedc1d9803d05ed) (w 0x105c09e835885ef 0x1cde15882af082a 0x156a39cc30d08e1 0x110227dc3ab09f6))))) (q (q (q (q (w 0xfbc38a455b88aa 0x5c16980228e2b 0xb4e399855c802f 0x157605f83af0c76) (w 0xeba1a3c3470e35 0x1ce238dc2e70176 0x1cce24384810356 0x15e62bc858b0abd)) (q (w 0x162e10e822504a9 0x402324c649080d 0x1314270473b8172 0x169408d85bc8e7b) (w 0x1d0625d84d48e7f 0x21c04180150045 0xfe415f839a802b 0x1d161e083ae8e87))) (q (q (w 0x1d1e18f801b0d85 0x1d261d686830805 0x11e22b6c58d0ad9 0x40221ac43503ae) (w 0xcac23b458d8c92 0x58421c842a8c93 0xc9e19384068e97 0x1d3623981a508a1)) (q (w 0x1d3e23b856d0801 0x10123a8c32b08f5 0x5e411c47538d06 0x1d5e12182328eab) (w 0x1d6623b85870991 0x193e214864f0861 0x93a3adc5670809 0x2fc1d7424f817e)))) (q (q (q (w 0x1d7e1d383928ebb 0x12a22a1c5430555 0x1d8624a849d043a 0x14418b86b70809) (w 0xaae29582aa8d6f 0xbd2295c56f0ac1 0x1586226844b007e 0x5523a0c3d70e81)) (q (w 0x5fc151476383da 0x1d9e04d800a8ecb 0x40a3b4c2bf0725 0xad418c476b80a2) (w 0x8d400f82328edb 0x14435f81028edf 0x1a361fc868c8d7f 0x1ab22a4c2910a91))) (q (q (w 0xdf429f46ad8982 0x1c8e1f887228a7f 0x1cda14dc29b0d89 0xf7402046c587b2) (w 0xcd615683348083 0xa276c4ed0005 0x139400144ef89de 0x139e273800289cb)) (q (w 0x13fa001c4e90005 0x15bc28044e98b36 0x13962ca84e489ff 0x139a280c5950a1d) (w 0x160c00144e78b22 0x13b62b284ec8007 0x1462287c5650a85 0x14cc27745198a66))))))) (q (q (q (q (q (q (w 0x106187804089df 0x1212299c6b90a99 0xec06b4543861a 0x13d423d454d84ae) (w 0x15be0f981548acb 0x12722c1c3730e4d 0x40a1bac49706ea 0x2dc08945918d7a)) (q (w 0xbe22cac3af0096 0xbe618f831d0072 0x120424381ab08e1 0x166e388874088e3) (w 0x2f4267868b075d 0x2a388c265078a 0xa0c153472782d2 0x1d061e2871a8e6f))) (q (q (w 0xf741a4813d0831 0x1dce01b81968ee3 0x12622b2c565052d 0x1dde0fe877586b6) (w 0x1c7c11a81610489 0x16462c883168ef3 0x16423bdc00701b9 0x8d23bec051065e)) (q (w 0x2a3bfc20b0152 0x7f43254781815e 0x1e0e162839a8c97 0x13ee22a82e709f5) (w 0x1e1626784530909 0x5e43c3c1eb02a9 0x1e2615282a70482 0x1e2e02f80590015)))) (q (q (q (w 0x117622e850f0b01 0x552287c05f0229 0x11640a6458184fe 0x69c0fd414d88b6) (w 0xa9a22cc2a9054a 0x11da22dc1ed04de 0xd6c1ca478d88aa 0x2ec1e283ac8f1f)) (q (w 0x3e404b80a48f23 0x1e4e00e839a812f 0xeaa155c2ab06b9 0x129c0aa479585ce) (w 0xae600882b88f2f 0x151a3ccc6730801 0xaca008c01109de 0x136a1efc3df07c2))) (q (q (w 0xd6c1c94547834e 0x10a23cdc3ab056a 0xa9a3cec2bd086e 0xb5c241479f83ee) (w 0xae418a47a1890a 0x72c14c42b9862e 0x1e960fb84868f47 0x12523d3c4210895)) (q (w 0x1ea625d84a506be 0x13ba3d5c4a7092d 0xc6418a802b001a 0x13be10181548057) (w 0x1e0a3d6c09d0015 0xb3c1d34783816a 0x1ec615e83928f5f 0x19d614a86750805))))) (q (q (q (q (w 0xb4621882d10855 0x15823d9c1690e3d 0x1ed621087a70606 0x4023dbc2c50731) (w 0x33c12c47b98cf6 0x1ef604f82348f77 0xa4a3dfc3470831 0x12840a6823f03ae)) (q (w 0x53626784cd0946 0xfb43df83a3082d 0xab421b847083af 0x11c61048232847f) (w 0x1eda250c1f70551 0x19c426747c18162 0x1f0e0fb84848ce3 0x1db2370c6e10729))) (q (q (w 0x1db608b83990096 0x1eda225c4630895 0xc1c2fa4463816a 0x113c26d45f586ee) (w 0x98414a444f88ce 0x1f1e13082968f8b 0x8ea3e4c4330851 0xa2426d4207840e)) (q (w 0x80610081548f97 0x1d3a341c683075d 0x13623a7c32b08aa 0x6a407e47cd835e) (w 0x1f4610482568f9f 0x135a3c6c32b0f19 0x9bc15147d388d6 0xb0432883988fab)))) (q (q (q (w 0x18c02e800a8ca3 0x112e177844a8faf 0x19e23ecc0ad0e85 0xabc1f24679850a) (w 0x1f7618187068fb7 0x1f7e1b380ad0729 0xe5219bc3370679 0x1304270433d86ce)) (q (w 0x1f8e15f82f88fc3 0x125a15dc2bb05f1 0x15b420342f983fa 0xe6404e87688fcb) (w 0x1d0a3f3c2bf07f2 0x193a3f4c0a10132 0x11f23f5c42905b6 0xccc1f487ed8ada))) (q (q (w 0x1fbe106825687d3 0x9323f8c0a90221 0x7f411946858d0a 0x15be0f6856e8fe7) (w 0xeb23fac26d02a9 0x10cc23e47f7817a 0x1eb600f87ac8ff3 0xc623fdc2c10731)) (q (w 0x19dc3e347fd8d6a 0x108422846778782 0x20060f281c68fff 0x1c02401c265099d) (w 0x85c266480589ea 0x1f1a10bc267052a 0xaca133c2610c82 0x1054403c3dd07b2)))))) (q (q (q (q (q (w 0x1f2620e87c89013 0xdc61bc83710929 0x552030c061038d 0x1002405c27f0506) (w 0xdc2406c0bf0d06 0x574215480f8842 0x20461a1841882bb 0xa9239bc1eb0e6d)) (q (w 0x10843a6481384fe 0x12dc264474d8f4e 0x45400e8398896f 0x205e09a82a8902b) (w 0x9523fac26f0fe9 0x6e240cc259013e 0x2f42d1481b83a6 0x207e05d8102903b))) (q (q (w 0x164a410c1290ba5 0x14c613285a30a62 0x18e1608063063d 0xc842fa80350769) (w 0x11ea160c2f3063a 0x1eb41cc43b588a6 0x61428547ad8726 0x190414b450b8e02)) (q (w 0x1b6636c831e8c83 0xc7a411c1a502a9 0x67428645118a22 0x76440287c68a1b) (w 0x20960b28238900b 0xa5a379c6f30499 0x16d2093c25f024e 0x7440e7862d068a)))) (q (q (q (w 0x20a615f8430904f 0x1382415c2bd0565 0x12f4270482d8976 0x1c042b68408905f) (w 0x135c18683e48813 0x74c2d6483189b2 0x1c0c28887429067 0x6da41ac2bf0a23)) (q (w 0xb8422346398c72 0x20e615f842e906f 0x11ca41dc2650bc1 0x74218483d835e) (w 0xddc1ca483f8036 0x19b415d436186c2 0x55c3f942bb855a 0x148c27c81b70492))) (q (q (w 0x1be03782c28fe7 0x552161c46d09b5 0x14540ac48418366 0xc1422844e589ca) (w 0xcbc35f4451889a 0x14c02b85a89087 0x17a402785b0908b 0xcbc23e4847908a)) (q (w 0x179c09185ae9093 0xf042e8484b8c22 0x17a405c85d8909b 0x2e42f0484f8c02) (w 0x1132428c6090be2 0x1994425485388ca 0xc5a42ac119010e 0x20f412c48578656))))) (q (q (q (q (w 0x662226c451089a 0x70a228c1c30346 0x552394c1c50e52 0x2064394483d84de) (w 0x152c18b472984b2 0x55242cc7010a97 0x19c2c4485b8312 0x71c0c5858890bb)) (q (w 0x95a0c5c1df0386 0x10aa2c4c25b0346 0x87c12a485f8842 0x5e40ba81c290c3) (w 0x27e04f823a90c7 0x702430c21910c1 0x187a0e0c17902ea 0x178a432c32d0666))) (q (q (w 0x372433c3c10786 0x9040aa486986ca 0x18141e185d490d7 0x21be35a831690db) (w 0x13c62788573083d 0x1fc218ac2e70629 0xc2c07e4871818e 0x1fc2185c3dd0832)) (q (w 0x8ea20cc3fb01a2 0x74005487382c6 0x21de03b811690eb 0x18a2435c24310d5) (w 0x21e643385db0796 0x21ee20b872107d5 0x1b9243ec4c7032d 0xddc1f546e582f2)))) (q (q (q (w 0x11be186846e90ff 0x5523bac49f0ee9 0xabc1f5488190c6 0x21e436b4883855a) (w 0x151644185448daf 0x136243cc4550bdd 0x2a237c4d708de 0xd241a7488380b6)) (q (w 0xb5c23f8354869f 0x7c0e3447f8612 0x1d9e3b388858032 0x78e0f181df02a9) (w 0xc1c34783d307c9 0x214a1e9c37d07be 0xac41ab418d831a 0x162c01d825690a7))) (q (q (w 0x162e26f821d044a 0x221e0d281ab0385 0x662444c32b0809 0x53c43181c7006e) (w 0x8fa0bcc17902ea 0x136a11fc2af068e 0xeba1e9c4d707a6 0xd44159486385ce)) (q (w 0x5fc16d843a9117 0x5640a581fe911b 0x24427685170a4e 0x6e4124824d001e) (w 0x14d43238529036e 0x932007c1850526 0x191c29481b90052 0xa4c00785350297)))))))) (q (q (q (q (q (q (q (w 0x6140a5400f830a 0x6de1e085ea8297 0x7fe16d82cf0c89 0x1eb201ec03d01bd) (w 0x90c15440218042 0x1fc228bc1e109db 0x18ca04fc0a9013e 0x2b4005452785ce)) (q (w 0x223e14281548f5b 0x552448c0370385 0x22440e3489382b6 0xd041a988469123) (w 0x5ec0bb81c6912b 0x1a963528666912f 0x19942d4812d0bd9 0x2266384841a8ccb))) (q (q (w 0x28c0fe849f0451 0x1664071824b099a 0x28e13284e90d0e 0x1e9a114c32b080d) (w 0xfcc34a44e98982 0x1e9e260880e8d2b 0x1c0a333c3fb0ccd 0x1994425470387f2)) (q (w 0x1be1fe806e8ccb 0x18a1fec3f90ed1 0x2d4439406387f2 0x19461fc86508ed3) (w 0xcd2227c4bd089d 0xfe43f143358562 0x1f8e07f8854897b 0x20d215dc3f90575)))) (q (q (q (w 0x13043a6480f87f2 0x1ed626087b48e9b 0x1db22cdc4bb0b35 0xfbc19a476d87f6) (w 0x1a961fd86a4866b 0x17ea160c3f50581 0x643c943f586ea 0x1dee002877a8bf7)) (q (w 0xa8a3c9c6730805 0x16ea41ac2410502 0x662425c621065a 0x21560e18891034a) (w 0x21aa439c2e70e21 0x6411c489b8506 0x227e105823a913b 0x115422148a18152))) (q (q (w 0x10ac168843a9147 0x2a43de87f0914b 0x229e26184e08f7b 0xcbc30d43f787ee) (w 0xb9c22348a98b6a 0x1eae25d87aa9157 0x8a456c09901ad 0x33400542df85be)) (q (w 0x94c43e8256915f 0x1bfa04cc0090132 0x131412a425383e6 0x111e2bc84468dff) (w 0x11c22bcc46b09b5 0x69412a487d82c2 0x22ce1ee87089163 0xa8a3eac1db0fa9))))) (q (q (q (q (w 0x6fe13686d1037e 0x1c02368c1e10545 0x7122c3c5930b0e 0x7c410048b583d2) (w 0x82437f48b783d6 0x11c400f82348dff 0x12fc26b48b98412 0xe6c16787069177)) (q (w 0xc40d94707872a 0x1eb63b487ac917b 0x227245fc2c5085d 0xd437d489d8036) (w 0x2a460c25504b6 0x74c2d4489d913a 0x231605682349187 0x1332463c1650465))) (q (q (w 0x13823bac3ad0eea 0xfe427048c987e6 0x220643088809197 0x1862466c7e70015) (w 0x176a467c3f307f2 0x40c32f88d18172 0x95246ac4f711a7 0x2e42ef48d7897e)) (q (w 0x1a1c124824b030a 0x14b246cc8d30a0a 0xb9c311452d830a 0x2fc46848db8c36) (w 0x2376173855c91a3 0x169246bc27311ad 0x1401041298252 0x2fc2e9402189be)))) (q (q (q (w 0x2ec2ea48df817a 0x6e432d865e91c3 0x239614082a491c7 0x15460dc8551062d) (w 0x48c471c04f11c5 0x1c1c1db48e7830a 0xede1f983650772 0xb5616682d50d29)) (q (w 0x19a21dcc2050f55 0x74414b466986f2 0xc4618884728e0f 0x54c2c580990015) (w 0x8cc11a801f044a 0x1e4200fc21d0446 0xbc420421d85a6 0x16ac30a4037806e))) (q (q (w 0x6fc11945558aaa 0x1f540f081550402 0xa9a0dfc4df0546 0x8ac0e1458b83ca) (w 0x63c37f422b84aa 0x82424c418f84de 0x23a60f582a69083 0x1f0a387c1530e1d)) (q (w 0x1a141d748eb88c2 0x23b60b288868d0b 0x2fc477c04f0205 0x238e0c288e291e3) (w 0xc9a17cc49f05f1 0x128c27843278742 0x11dc16584068947 0x12dc20042cb8662)))))) (q (q (q (q (q (w 0xf1c19582ea8663 0x2302175c3c10792 0xb2c17543c78326 0x1b5433985930e02) (w 0x14dc29c853b0b32 0x402165c455052e 0x12bc26542eb814e 0xbfe17f845e8793)) (q (w 0x1bc222fc70f0331 0x32438e407180e2 0x12de25684cc88ef 0x19f42cf84b50f25) (w 0x12b433a44cb899a 0xa5a257c4cb095e 0x106a265c4cf0dda 0x1caa278c3ef0686))) (q (q (w 0x1ae43ba46758306 0x1bec36f467d8b32 0x93434481068ddb 0x1bc60e582968d13) (w 0x22400682c909c5 0x133417e802706de 0x40c0808403080a 0x19cc2cb80e501c6)) (q (w 0x14bc29484ff0d3e 0x99405c83cb0496 0x2fc1e087b8801b 0x86c10c86aa804f) (w 0x136c3d083de8113 0xb4c38d40e388d6 0xbf606d841481cb 0x14b21b7c37b01f9)))) (q (q (q (w 0xc3415944e385ce 0x1ffa27fc4850da6 0xf0426646ab8982 0x1bee23084848da7) (w 0x13fa38ec1411021 0x15c34444ff86ee 0x1cae32d81b88d13 0x1a641e080bf0cf9)) (q (w 0xb9c3ae4699817e 0x52c16584448eeb 0x14d42ba818508aa 0x52e13081d1052e) (w 0x922165c34b1115 0x29c31d4249830a 0x8cc44887668f27 0x135a3b3c165104a))) (q (q (w 0x70a3ffc223043e 0x1eaa0ccc8910332 0xd4424347ab8406 0x12cc23c4351886e) (w 0x86c10f82329023 0x230625584789117 0x1bf2479c0570cbd 0x29c11c46fd85ce)) (q (w 0x198a47ac10502ae 0x23c2379c1850de6 0x1eea398c3c10e62 0x196c0de47bb8326) (w 0x55c0538183020a 0x137c119823504b6 0x6bc0d282588cb7 0x23e613585d891ef))))) (q (q (q (q (w 0x21942d8832b0b71 0x1a8e26f86a290cb 0x137c07780e704ad 0x1e8e11e87a291f7) (w 0x1a8a47ec0570209 0x9ec45843d587aa 0x7c45d48b189be 0x1a8c0cb401f84ee)) (q (w 0x1bba45dc4df04aa 0x15e247fc1cf00a6 0x1d422bcc4df04f6 0x14c2d7475183a2) (w 0x137c3e849018c1a 0x196e02b865a9207 0x15b63a8856d1111 0x1fb619587ed1111))) (q (q (w 0x16ca482c2e70e89 0x23da483c5bb0782 0x6dc2f948f789be 0x20401a80d6836f) (w 0x12141a583e49213 0x396072881e8697 0xdf41a5490b8786 0x137c3e9846b0af2)) (q (w 0xeec202434b83de 0x1f4e19f881e8af3 0x243630c80bd0bb1 0xa640ab823d0471) (w 0x1c06b490f8376 0xf841614911800a 0x238a161c28909be 0x1dbc00543e1839e)))) (q (q (q (w 0x5d421549138d46 0x13f4062417582fe 0x177a049c09309ce 0x1c9a062c5d905ce) (w 0x115430f44e781a2 0xf0431244fd8c3a 0x6b407a49158c66 0x14cc3ae40f5851a)) (q (w 0x245e08f85d6851b 0x1c6a127c185049d 0x111c3ae49198786 0x6bc2414447830a) (w 0x247602b861c9237 0x20f626f883d04ad 0x47c3e9c7d30ac5 0x2ec3be491f9232))) (q (q (w 0x23c42d8492185ce 0x47c46949238bd2 0x18642f585db00ae 0x19ec40f49258c06) (w 0x48c2d349278786 0x230c2f84929823e 0x249640f89249187 0x24ae30086630c39)) (q (w 0x24b630481850c61 0x16d445480530a15 0x1f4c3a0492f8c36 0x5440a981fa8fa7) (w 0x15e62bc84da9263 0x208649488210b51 0x24a630080570bc9 0x16c2419c8330c11))))))) (q (q (q (q (q (q (w 0x1752499c61f03a6 0x24d64698925924a 0x169a49bc11b0bb9 0x21440e985ad0172) (w 0x24ee2cb85929273 0x137c0a984a708dd 0x95c35180d688df 0x1cc6091873081af)) (q (w 0x16fa49ec1250b89 0x23cc2df493f824a 0x171c2e485c31283 0x1e2609d87889287) (w 0x251609187870b49 0x95c35188ad0469 0xa8c1528145116e 0x47c2de48b789be))) (q (q (w 0x5124a3c5bf023f 0x252615282a303ee 0xd2e22d834b0289 0x15c19589270b91) (w 0x116e2de85cf0b8e 0xffc1f981550696 0x16921a5c2430482 0xcb42e785cd11d6)) (q (w 0x246449388890646 0x1ae42b385c90786 0x15c49a85050a06 0xfcc1a585bd0b8e) (w 0xd2e1208243111e 0xffc1f9894908b5 0x1bec2e6434b8696 0xc8c19585cf03e6)))) (q (q (q (w 0x172402b890b124e 0xd2c33c85bd0b8e 0xd2e4a385bf07e6 0x2c22dc0b50f65) (w 0xa1c48180cd019e 0x33e09d88e8819b 0x15c437dc33f1285 0x11ac0f686f68f67)) (q (w 0xb0e14382c3019e 0xb9c1dd844f0b99 0x173c18b888905c2 0xffc06782c310ca) (w 0x159c0aa85c7050e 0x250c28385030a9e 0x3342e385c900ae 0xd2c120824307e6))) (q (q (w 0xcfc47a81ba819b 0x21942bc40cf8a46 0x137c1ff82c30356 0x129c26c42c3850e) (w 0xcb42d2444f89be 0x113a2bcc4050b8e 0xb0c0aa85790776 0xa8c152813b0ae2)) (q (w 0xed42e742c3850e 0x219420283bb09b6 0x15c42c782c303e6 0x4ec0e58847019e) (w 0x137c06682a50546 0x2512066c34b050e 0xa9415382410486 0xd2c14380cd0232))))) (q (q (q (q (w 0x3361fc85c50b7e 0x332094c1290b79 0x69427440cd87f6 0xfe449142c38d56) (w 0xed61fc86008697 0x1e242bc83a90f65 0x113e1fc85d10782 0x1bde2b8833f1281)) (q (w 0xcfc2f289291249 0x1bde1d485710dee 0x99426786fb0b41 0x173a37dc5bd0752) (w 0x222422983230f86 0x1bdc37d8579080a 0x17442e183f90b8e 0x1bde1d483ff0dae))) (q (q (w 0xfcc2e4444f889e 0x1882227c44f0df7 0x16fa3e1c5d90796 0x464153888f928a) (w 0x16fa227c241089e 0x33e2b88845019e 0xcfc067834b0769 0xf042bc40cf8ae2)) (q (w 0x33e2e883f9019e 0x46409d86fb0396 0xd2e22782a3054a 0x1bea1dac0570b8d) (w 0x4641a586f78dee 0x1bea1a5c44f054a 0x4640e581f1019e 0xd2c12182a50546)))) (q (q (q (w 0xd2e4268578819f 0xea41a5813b116d 0xa9406783ff0df6 0xb7c484444f87f2) (w 0x6940d889111032 0x1e94242815511ee 0x10142e787870646 0x1e242e388671112)) (q (w 0x137c37d83a90696 0xfe42278241019e 0x5540d086fe834b 0xed408141a1854e) (w 0x40c05b87d0889f 0xcfc2df83b509be 0xfe406781a50ae2 0xa8c0b98470834b))) (q (q (w 0x33e06781a50486 0xa9c1208243111d 0x33e0678119054a 0x696067827f0ded) (w 0x6940aa82830ded 0x69606787f5019e 0x33c0d2880b128d 0x15e609d82a8834b)) (q (w 0x1ecc1a546f783e2 0x33c13886fb0752 0xfe40d282430dee 0x1e2602b881e8753) (w 0x1e123d2c5e30c42 0x159c20285d10646 0x1e1628285030b32 0x113c05b82090cb5)))))) (q (q (q (q (q (w 0x1e242de444f8c32 0x7cc3c286fb0b8e 0x33c0d285bf04ba 0xea41ff83f30dae) (w 0x1e1619585ce8cb7 0x19f23c4c4050b8e 0x137c2ec80bb0412 0x29c10482348f67)) (q (w 0x1e943d98057020a 0x15c42b4833f089e 0xfcc36b865b0f12 0xa3c2df824304ba) (w 0x6940a781510752 0x33e1fc80cf07fe 0xea62d281230b7d 0x90c06789470dee))) (q (q (w 0x1d8c15340cf834a 0x13bc11a41a59016 0x186402985b2889f 0x196c0e981ba8cb7) (w 0x33a32dc6270b66 0x13f426740cf87f6 0xdfc05244fd8c42 0x1712079c0f301f2)) (q (w 0xa82066c0cd019e 0x1282067c13b03d6 0x15c42740f98276 0x142a150c1050202) (w 0x13c199837f83a6 0x2b4160800a8943 0x1e0c3a182bf07fa 0xa8c0f881448583)))) (q (q (q (w 0x53c0a8828f054a 0xd2e1a585c8828b 0xe6a067c283019d 0x246c15146f7884a) (w 0x1094335476383da 0x7b41d382b30732 0xde424d466b8f3a 0x7c42bc814486f3)) (q (w 0x182c05f8628828b 0x1a3418284848af3 0xd140fb8305897a 0x4ec2c082a48f3b) (w 0x74c20440cf819e 0x160618383e28813 0x193a39bc13b0e6d 0xafc15d87b3891a))) (q (q (w 0xaee3f084e10e86 0x13c2d980bf0b59 0x14c23fac1050202 0x18ca40cc3cb0172) (w 0x242a427c60b030a 0xcb4437486780ae 0xafc1cc486f8ace 0xa44066882c911f)) (q (w 0x24a405f8618916f 0x23a6082810100ae 0x1ebe1ca87af0735 0x2a436c86d0c05) (w 0x10e436d48eb88c6 0x23de0a781f311eb 0x1bca160c3650581 0x17842dc8265009e))))) (q (q (q (q (w 0x18d4304863110a2 0x55413f89469207 0x69c1ff85a5028a 0x9fe08c82a50552) (w 0x20642d280cf0b79 0x17442e785cd0942 0x13cc15140cf8b86 0x238c47881cb0a0a)) (q (w 0x13ce05f81850246 0x1e742de88670b8d 0x13cc13f85a501f2 0x130c2e185cd0b92) (w 0xa4406684e10fc2 0xa4406687e084ff 0x173425085a489e7 0x12862e185d10b9e))) (q (q (w 0x12841ff8145019d 0x1722067c27f09e6 0x33c2df4145914e 0xb9404a82aa819f) (w 0x1ae41278745075a 0xe7c1d085050d0e 0xf0439880bf11e2 0xa9c2d28119028a)) (q (w 0x1f840f687370b9a 0x17442df8291019a 0x9040aa82830b86 0x12820a2c0cf0486) (w 0xa4406687e10e6e 0x90c12081550b7e 0x100a0a2c0cf028a 0x14a43398597096e)))) (q (q (q (w 0x9941e585a30a5e 0x130421083f484ff 0x2e40fe827f0b9a 0x51408f85bd001a) (w 0x9042df85c30ba2 0xfa2006c8b7019e 0x18ec2ed40cf83a6 0x33439e411f8e76)) (q (w 0x10aa006c00d0522 0x6e20a2c16102f6 0x2cc227427f8cde 0x1d8c24886f685cb) (w 0x2cc17282350472 0x343f088f709c2 0x512172c291019a 0xaa43ab84e1091e))) (q (q (w 0xb940a2c45902c2 0x3340068131036a 0x14c1bf439f8522 0xf2c3e185a70bc2) (w 0x1c0441d437f90ca 0x14921d0c1850fe6 0x2442dc8457039a 0x9342c984cf0426)) (q (w 0xa8c12e84cd0492 0x6141bf83a10396 0x1022048c4f910ca 0x16b42ea86090796) (w 0x206a048c8650122 0x213c310863500a6 0x164c31341cd8b76 0xa8e25584cc8427))))))))) (q (q (q (q (q (q (q (q (w 0x177c06783cb04ca 0x24430386310b6e 0x16642b586d50ae2 0x73443284070ad2) (w 0x219420385710a46 0x130c05982ba8123 0xa44066800d09c2 0xe5424884e0819f)) (q (w 0x2441ce80b3046a 0x1f84172800d019e 0xe7c0948291019a 0x454064889c8123) (w 0x11dc3bf87810222 0x2cc11a41cd826a 0xaa40f5828f0406 0x2440e68135054a))) (q (q (w 0x24614880cd001a 0x2a0e6c0af0a1d 0x7ae0e6887108ee 0x1e2c172c0b30229) (w 0x4c4438800a86ff 0xe7e0068291019a 0x44c017889b01e5 0x4c443882410192)) (q (w 0x1384247883e805f 0xa0c3e782a681e7 0x29415683e302aa 0xe642fd835f074e) (w 0x21c4121824107fe 0x45400e81110196 0xbc1cf8131015e 0xa44066800d0122)))) (q (q (q (w 0x32e059800c805f 0xe6c3d7842706f1 0xd9c3ef823b0227 0x32c1ff800b0416) (w 0x17621bcc291019a 0xe7e2ed85df0dfa 0x18cc31486fd0c41 0x159c2ba839f1006)) (q (w 0x19aa1d0c5690b32 0x120c1ab84230562 0xe8422984850f42 0x1a440743cb8dae) (w 0xd5c15887ae87d3 0x8ec24287a10922 0xa7c1d083cb08a6 0x138426186d70fc2))) (q (q (w 0x5541f4834b0b86 0x341ff84e10986 0xbc09482430482 0x3341bc80cb0122) (w 0x3541db43cb8522 0xec45e44098986 0x114c0aa80370cce 0x102436b834b0742)) (q (w 0xffc3f085c3019e 0x9040068291019a 0xa7401781290486 0xde40658091053e) (w 0x12443c140378796 0x8ec14880cd09c2 0x3401b80af02d2 0x246249842c806f))))) (q (q (q (q (w 0x3743f4800700ed 0x2cc0888115006a 0x3340da84e10986 0xdc017800d0522) (w 0x1dc3f4800a805f 0xb640114037806a 0x27a011c07f0106 0x82c1b387df0226)) (q (w 0x3341ff80b306fe 0x3401781350522 0x20e14186c0805f 0x2cc08880370229) (w 0x32e0c082de806f 0x2102067c1b10621 0x6d42aa4113898a 0xa7626188c88303))) (q (q (w 0x11da16cc3ef0e39 0x26c04c42df825e 0x26e1fd837e8133 0x2482188c3d70b35) (w 0x24e4461411b8236 0xdfe263844c86f3 0xc421d0c4c3076d 0xa240714311894a)) (q (w 0xede196831681c7 0x95a1e5c2af10a5 0x21ac137818f09ce 0x1314104871f046a) (w 0xbe006802f0166 0x13b20c7c2df0015 0x90447241f183e2 0x102645b802e87af)))) (q (q (q (w 0x45401a87bd1139 0x172a216c0b30222 0x20742f5444d8812 0x113e26284c30bca) (w 0x61449681d30b6d 0x9742828687049a 0x116605e85e288af 0x11de30183c50ba9)) (q (w 0xdbe1ec836f082d 0x14c2250c73f0b7d 0xb7400a44b7817a 0x9cc0d042dd8836) (w 0x59445241a187ae 0x131e3b385c087af 0xa6c273c2410549 0xa6e0ed81e102aa))) (q (q (w 0x20842da89370bd9 0xa0e141869a89db 0x224422844f382aa 0x114614d8165054e) (w 0x62e371889f0315 0x71c44280f30475 0x18b2079c1e702ca 0x143e09a81390bf2)) (q (w 0x17022aac1850fe5 0x1ddc3fb444d889a 0x15ae29486810496 0xe942a282d50835) (w 0xf7404b830a85ab 0x130c1d940978e12 0x1b5c17083b386ca 0x1154298852d0776)))))) (q (q (q (q (q (w 0x17b431582650172 0x19f2296c5dd0c0a 0x168c0fe8625078a 0x1a1c13280b911b2) (w 0xe7a298c8d30a0a 0x15dc29885df08aa 0x92a298c8d30a0a 0x12da2a2c2650172)) (q (w 0x17bc2e985eb078a 0x230426444b78bca 0x141428385990daa 0x180c22a804f103e) (w 0x181c41985ad08ee 0x1ecc1fe459b8baa 0x2d436184130676 0xcee26182bf0576))) (q (q (w 0x14bc2dc869f11dd 0x17c431685a30282 0x18242f0863110a2 0x74c027827e8827) (w 0x17cc05c81410b76 0x24bc16082ba8bf3 0x143c31686050c56 0x1f840598139026a)) (q (w 0x1384261859a826b 0x1f842e085bf0232 0xe7c1bc85a28a1f 0x19ae42384550cc6) (w 0x74c42483c50545 0x16dc30e862504ca 0x1b5428f866b0bbe 0x141c34385770b32)))) (q (q (q (w 0xcec42388d30a0a 0x16fc28784e10986 0x1f8408c852d0282 0x1cf42e08409026a) (w 0x1f8408c81350826 0x4d639e85c10812 0x213c31781390bf1 0x4d431a860b0bc6)) (q (w 0x1f8408c85c10812 0x78445241358e7a 0x5941198767091e 0x123c397823a8547) (w 0x90c14f83d71122 0x4d427081650546 0x155448e81ba826b 0x15c379433b8a46))) (q (q (w 0xd3c38487188827 0x12dc2f8450f8692 0x13c419a887e896f 0x14b431642d985b2) (w 0xafc16c43358c5e 0x173420985c685b3 0x1782209c5c30172 0xcec2be839f08aa)) (q (w 0x12dc20985d50bbe 0x188405c86888677 0x182c2f1884f0be6 0x29c19a82d90676) (w 0x24c411a88a702ae 0x69c14782031116 0xa94154825d0396 0x170420487e1085a))))) (q (q (q (q (w 0x1c43485fa851f 0x19a424d42d9806a 0x1f7c105839b084e 0xb640058367013e) (w 0x2cc0888115006a 0x10bc11782ba85b3 0x210a15dc2bf0582 0x177c2db82b50172)) (q (w 0x147c335892b085e 0x141428386870aee 0x12dc42382a10b36 0x14c424788a48173) (w 0x2e4053823b0b36 0x2e625b88471206 0xde4153845711a5 0x2352150c1cb1066))) (q (q (w 0x240c05c859b02ae 0x211c25b84a10542 0x16ec08d86288173 0x18cc2f185f30c42) (w 0x13f205cc0b90c6a 0x141c2cc854f0632 0x234408342a18a0a 0xeec15a85c30542)) (q (w 0x1c241af84170726 0x2d4011804b069e 0xc8c1a4850f014e 0x97436f81ad05ba) (w 0x90425b8787054e 0x170420483350486 0xaec14e80b90ba2 0xb6419a82d50876)))) (q (q (q (w 0x1704204828f0486 0x2e609a87e10e7a 0x70c12881a30dbd 0x138414d82a9054e) (w 0x2e609a80b902ca 0x102405c813f0b95 0x139c0aa41078b82 0x6b639b81359016)) (q (w 0x24644680910475 0x17ec3db8169058a 0x44406481150016 0x946059842d10e2) (w 0xa3e302892f0c55 0x10ec32682ad0979 0xa6e3f082c10576 0x1c24150c7b10565))) (q (q (w 0x2294052848d0616 0x20aa117c22f015a 0x8bc04b83990e42 0x7ec0d484e106de) (w 0x904147880b054e 0x10240a282430536 0x138a04bc5c10fc2 0x16cc12e8455017e)) (q (w 0x24cc0e982a70b6e 0xa7404b81cb1066 0x514121829b0b7e 0x17442e087e104a2) (w 0x7c40d640978b9e 0x2e439e8107012e 0x90c0f08766812f 0x41e448872e8173))))))) (q (q (q (q (q (q (w 0xa8c11d8451053e 0xf5c210848f0e7a 0x25c0b284e10172 0x10b412882d8812f) (w 0x17f4204862e828b 0x6b647885b48353 0x4d20e9c2411025 0x1aec42341358106)) (q (w 0x1c520f8c04b112a 0x8be17081fb857e 0x1b7a128c33f0f25 0xaa400a84850362) (w 0x1e7c0fb835106a6 0x16b4027881e802b 0x1d82147c6030baa 0xd6c3fb429b8b06))) (q (q (w 0x14bc46d852b0e86 0x99405e881d0d0a 0x18ac31186d7030a 0x4c430281a90bba) (w 0x170420480b30272 0x1a7c3ce81ac8263 0x2074342852f11b6 0x1b5c366818504ca)) (q (w 0x17b42ee862b0c46 0x170420486050352 0x248a0d6c1310232 0x1a7c17082e703f6) (w 0x237c1e2852f0d0a 0x17ac0c28265089e 0x17942e985f30bde 0xebc117860083f7)))) (q (q (q (w 0x2ec28286b90e82 0x11dc2ea8607051e 0x562117c60b0c06 0x140429285150002) (w 0x6f40cf821102da 0x614331824f049a 0x176a0acc5cd0003 0x56431486250b46)) (q (w 0x141c343851f11a2 0x56611788d30a0a 0x6b40a081f103f6 0x1f8409881190b82) (w 0x1a1c28f80008283 0x23c40b6c5050a0e 0x188c2da80bf009e 0x4ec30285ed0c56))) (q (q (w 0x4640988141027e 0x4c62e084090fc2 0x10b412081a505b1 0x23c20a0c7e111ee) (w 0x1a7c3ce85b509da 0x614342852f11b6 0x1b5c3668265103a 0x17b42ee862b0c46)) (q (w 0x170420486050352 0x16fc2508158833f 0x23dc0cf801503e2 0x229c09885c10fc2) (w 0x2fc0b6401589c2 0x50409a801482b3 0x1cf447b88a70262 0x5604b87e109c2))))) (q (q (q (q (w 0x1d4098c3670fb1 0x1f4079818b0016 0x208c0d18485054e 0x2e43b3824102aa) (w 0x5940e181c71122 0x5604b801503ce 0x179203ac1fd049d 0x564479407d851e)) (q (w 0x90c0d0409780ae 0x52079c273054a 0x82c4624015905a 0x24f449f85e68283) (w 0x214076808082db 0x62e1e085c881db 0x11c20cfc12f0fe1 0xd40aa815b0382))) (q (q (w 0x1bfc12d827704f6 0x68610484bf0326 0x95c0c1825d0ddd 0x18e414b41a584b6) (w 0x6b629e85408353 0x6b20e0c7e508f9 0x101c0e085710966 0x13d42a041ad83a2)) (q (w 0x74425884b508fa 0x7c648b85e68383 0x11f2108c63b0b91 0x174a117c2990966) (w 0x7c60f8812b024a 0x93e30681250bd1 0x19a212bc5330629 0x9de24e849b0976)))) (q (q (q (w 0x198a147c05b1169 0x984257429f839e 0x1692154c3c10547 0xc7214fc5cd053e) (w 0x4b42d242bb866e 0x17bc43185e88583 0xc2e2c183e285ab 0xcd634382610d31)) (q (w 0x14bc14a864b0495 0x4cc08a433b8a76 0x9260fe82488693 0x8da038c16300e1) (w 0x20a4249842f111a 0xdbe01c831e86a3 0xde610583670939 0x7160e581c50a91))) (q (q (w 0x101e2a081d10d2d 0xe6424884250475 0x15143004413872a 0xff2212c5e90bb2) (w 0x26c01b444f86be 0x1a3418184bc806f 0x11de197880488af 0x130c158836305ed)) (q (w 0xd8e20c800a85ef 0x161a19ec0ab0679 0x9ac2c9441983b2 0x123e415869488fb) (w 0x181c304847d0c15 0x1b2c2e1447d8baa 0x2c605888148937 0xbda259c4f50525)))))) (q (q (q (q (q (w 0x104c39942f7879e 0x12d626f84c10976 0x191c34083ad0cb5 0x8f40ab82990a6a) (w 0x1b2411a823b0b82 0xd6c1dd84b5038a 0x71626f83950922 0x1a140c286c90b81)) (q (w 0x183430b826505ce 0x17fc30785d70c26 0x130425d83bb038a 0xd9c06e803b098a) (w 0x4e40858109072a 0x106c08c8133026e 0x42605b84c509be 0x21ec06e80ab06c1))) (q (q (w 0x1e0433682b28157 0x104405583d9018e 0xd417240ab860e 0x131425d84df0156) (w 0x218a055c1090822 0x180430380dd84ae 0x6142e641098c06 0x188443186288217)) (q (w 0xd9c43a41c58c66 0x1b8c1ca8399022e 0x18a212bc0ab09be 0x1fdc2eb42e588b2) (w 0x14d414c85ff0c1e 0x6ec28e86470d72 0x1ccc11e81570302 0x170420982350476)))) (q (q (q (w 0x1a9c1ad84910096 0xeec0598395022e 0x1c8c26284c109be 0x4e420881190976) (w 0x84e109862486c3 0x95e12b80ab06c1 0x95c1b0c0b30221 0x84a12bc0ab09be)) (q (w 0x1ae40e28459875a 0x4cc1b044b58b32 0x2ae26f80ab04ae 0x13aa12bc8550909) (w 0x85c0cd855702e2 0x13341b6835d0f8e 0x641cc419b852a 0x23cc30e4019803a))) (q (q (w 0x14d40c285030c4a 0x21ca10bc29704ce 0x183430b826788aa 0x18542eb860f0c26) (w 0x176c43185de896f 0x1ae412682650bb2 0x234408f85050d0e 0x174c13385f08987)) (q (w 0x138e2f585e90bde 0x12d412580950335 0x166434386cb049a 0x25628285030a6a) (w 0x139e27188d111a6 0x1060c1804107d5 0x14a4295859708b1 0xdcc020824d0a5e))))) (q (q (q (q (w 0x211c2e0404186b6 0x104e26f841288b3 0x2c24880210475 0x137c3ef872d072a) (w 0x166436584ca8043 0x13ae28185350a0a 0x50a276c10b0b81 0x60c276828f0d26)) (q (w 0x104c05385bf0986 0x50e08c80210982 0x18cc31088dd0c51 0x104c0a180a70be6) (w 0x104425d84c10e66 0x50e1dd80ab0232 0x47c05380410729 0x1b2c273804b012a))) (q (q (w 0x131425d84df0776 0x10626084e311a2 0x12dc04ac4df0029 0x8426084bb0082) (w 0x124434e40218232 0x29c3d283950b82 0xb9c2b1855d067e 0x188431482e5038a)) (q (w 0x50c01085f30c66 0x2ac26084df0776 0x104a010c1190976 0x1ccc26285e505d6) (w 0x104408c84c10976 0x11f404a85fe8083 0x1a0419f85970082 0x175405d871b0ac6)))) (q (q (q (w 0x179430186010c0e 0x131426083bb0042 0x1872010c4bb0156 0x141c0c2854f0632) (w 0x22540fd87f50986 0xc8c26284c10976 0x99c2e4404186a6 0x50e2e785cd0b8e)) (q (w 0x12c02b88010b81 0x175405d810883f7 0x1832084c5e50c06 0x1f1c3078613062a) (w 0x153c29a81cb03ce 0x140c0c181650386 0x47c26185c10a0e 0xc8c08485bf0082))) (q (q (w 0x16ea020c4c1098a 0x17cc31082e50d7e 0x12ec1a984a10082 0x130426283230212) (w 0x176c06e85de8083 0x138c46881430bb2 0x29c08480410ba2 0xdcc1c98395056a)) (q (w 0x8420d887b0646 0x130425d84df0776 0x179a010c0ab098a 0x17bc2f885a908ee) (w 0x2fc1d640418bd2 0x4f43be85ba8213 0x1442dd42678232 0x106c191834f062e)))))))) (q (q (q (q (q (q (q (w 0xebc2af854f04ce 0x18a431a82e7017e 0x99e2f986330c42 0x10443998437100d) (w 0xa3e1ec83470836 0x184c31882610299 0x140c17385990a6a 0x53631d855d0a0a)) (q (w 0x16e42d782610b25 0xcfc2cb876b0b6e 0xd6c08485630d02 0x2fc0a680a7072a) (w 0x189c23b860e829b 0x171c0a686250b66 0x4f40208809058e 0xeec08c8411027e))) (q (q (w 0x13040558021051e 0x10a2020c4df0976 0xb5c1668393091a 0xd3c26f8359029b) (w 0xf741ec80410836 0x12ec2608021051e 0xeec147826709be 0x2ac26084bb09be)) (q (w 0x201a020c02107b2 0xcbc42c423f847e 0x17fc2d681d900a2 0x106a133c13f027a) (w 0x8fc3048267029a 0x181c305880705ce 0x1042f286030c02 0x12ec26f80ab0042)))) (q (q (q (w 0x104a010c4c50982 0xcb433b40418166 0x2ae31586130b6e 0x12ec26080410e65) (w 0x5361e585808083 0x841f3812f0082 0x165418d42678976 0xa3e26f86b50d02)) (q (w 0x1b82058c4df0161 0xf8c1e5837305be 0x99c0588041060e 0x12ec01083e709be) (w 0x1a043cd83148083 0x99e17384df0d6a 0xb7c058833d0015 0x84020814885af))) (q (q (w 0xbae1e583e285cb 0xb9626f801505c9 0x237431182a30c1d 0x173420980a70b7e) (w 0xeec2e386650982 0x840a687330082 0x16c218dc4c10976 0x17a430e861911ce)) (q (w 0xea42e543598c36 0x12140e9856e8753 0xb9418d80830e72 0x12ec010814d07ce) (w 0xa341db42e58982 0x18a42dd82e700a2 0x18bc2f986330c42 0x130425d83bb05ca))))) (q (q (q (q (w 0x186a146c0410042 0x494309424f849e 0x49430742e58c56 0x37605f80dc8637) (w 0x173405388dd0b91 0xeec2e384c10826 0x16fc26084bb0e66 0x5b42e543b78082)) (q (w 0x10401083b70823 0x172406e85c6876f 0xe4c15a85cd0b7e 0xc8c18383e306e6) (w 0x12ec26f83bb076e 0x10602080210982 0x1c5c36d817f02a9 0x7dc39b80f90276))) (q (q (w 0xa3402084c10976 0x10625d802107ce 0x18b42da88a91009 0x99c3ad40dd8c22) (w 0x37606e886501f3 0x18c42db81d90155 0x201206ec0dd0c26 0x16cc313860f10ca)) (q (w 0x37606e86230c4a 0x4bc16f80b10015 0x37626f85c701ba 0x186c306812d0b61) (w 0x984454841883ef 0x1844316862b0b6a 0x4b42c985b8851b 0x14242d543b784c2)))) (q (q (q (w 0x185400587010192 0x137c2c28597076e 0x4b430743b78232 0x99c1db44138b66) (w 0x16da1dbc1190162 0x104c1db8613025a 0x7de0fb828d10ca 0x7da133c2671275)) (q (w 0x137c08c80b1031e 0x137c1dd833d01ba 0x12ec02083e70982 0x23429240b18042) (w 0x92c0b881d5041e 0x13e43e382950c76 0x13f42d0853d067e 0x186430680bf04c2))) (q (q (w 0x164a046c5e90c3e 0x17b4130875d0d16 0x18b4311862b11b6 0x14ac19d40dd8c22) (w 0x1d741308171814e 0x185405f818f91ba 0xb9c07c832b0be2 0x1154130867083ef)) (q (w 0x7dc313860f1112 0x29c3c784b483ef 0xcac44487b90ad2 0x184c31880bf04c2) (w 0x2340fb85ef0c4a 0x130406e84bb09be 0x17c4195826683ef 0x1e32107c261024a)))))) (q (q (q (q (q (w 0x159c133c5970662 0x11542af86810daa 0x179c30a875d0656 0x17aa107c2e7041e) (w 0xb942f7428d8636 0x93c146820f0637 0xeec05880dd03ee 0x2c601080410982)) (q (w 0x4942dd82d70be5 0xcac07c8119025a 0x188431486350c2e 0xeec058862f0c66) (w 0x841f384c109be 0x1702010c0410976 0x23cc222804b0cea 0xcfc32c85b50cbe))) (q (q (w 0x2fc2b1855f0efa 0x236c2f684550eba 0x10631686230c56 0x13142e180950041) (w 0x2c626285c28043 0x3e640382d90859 0x137c096c3a5081e 0x7de01084c50976)) (q (w 0xa3c194812f0b69 0x155c00182b7062a 0x3041b6835d0556 0x218c1d584cd0186) (w 0x14dc35a86810b32 0x13fc0e587c70a6a 0x184417d830704c2 0x7dc1f383e30c5e)))) (q (q (q (w 0x171c1bb83bb05ce 0x188a001c4bb0042 0x131426f8003025a 0x1732001c4bb0042) (w 0x16ba001c0030982 0x20743b585c103d2 0x72c3e385d70bce 0x97c14b412d91be)) (q (w 0x13e409685e30c2e 0x218c2b1853d067e 0x16ca096c1cb11be 0x85c3b585c103d2) (w 0x183c468826109d6 0x7de0e585eb0c52 0x1dac2e081e90b6d 0x184c13084eb042e))) (q (q (w 0x237c09685ef0c66 0x13fc40381cb03ee 0x4b61dd840d074a 0x158c0e5853d0f8d) (w 0x17b4183875d09fe 0x188c315861111b6 0xc09683e30c5e 0x842e383770776)) (q (w 0x218a001c4bb0982 0x2cc3408111016e 0x4b626f87c70a6a 0x2dc08885090dc5) (w 0x2cc19d41f789be 0x15240fb88630a56 0x10b20fbc12d04c2 0x7dc16e808702fa))))) (q (q (q (q (w 0x12dc187812d0396 0x201c26f83bb07d6 0x103c1d2840d06ee 0x12ec2e685c90ba2) (w 0x171c2e584c10042 0x237c0c740878006 0x201c17384b709c6 0x17342e485d10776)) (q (w 0x8426084bb074a 0x63e06e862e825b 0x171c0018087025a 0xe26084bb0776) (w 0x12ec26f83a501f1 0x172c08c8021098a 0x237c34240878006 0x4742ed40f985ce))) (q (q (w 0x1b2c07c812d8bd6 0x4742ef41f7830a 0x17042e281f70bde 0x13fc40384a103d2) (w 0x7de1dd840d074a 0x1a140f481850b81 0xc1c13080bf09fe 0x184446d85ed0cca)) (q (w 0xf8c31786230c56 0x171c1bb83bb03ee 0x17440a185bc83ef 0x7dc0c783a5100e) (w 0x12ec1dd8003010e 0x1a12001c0210982 0x21e17380bd04ca 0x50e1f182ad074d)))) (q (q (q (w 0x50a001c0950005 0x173204ac37707fe 0x254010418f90c6 0x84a001c4bb0006) (w 0x167a010c60f04c2 0x8419580958f32 0x93c04640218c4e 0xaa42f3408d8c42)) (q (w 0x159c34082e70eba 0x23c0cd41f78806 0x18ec0848261049a 0x7dc2f78613017e) (w 0xcfc27c86810b32 0x15c42b385690a7a 0x2542c9419b8806 0x98409285f10656))) (q (q (w 0x179c195880c812b 0xc6c17380950c2a 0x861ff80210336 0x25631387750be1) (w 0x1384001c0030161 0xfaa0cdc3ed0163 0x1ed4210830d0b06 0x83e0c2808683ef)) (q (w 0x3e2109c3ed09c1 0x2fc2d440f9830a 0xb9c130868511fe 0xb4c3ae428f830a) (w 0xb9c14785e70cbe 0x9840e78216851f 0x17bc30985b7017e 0x23fa10bc847051e))))))) (q (q (q (q (q (q (w 0x16cc147c18504c2 0x85e10b86250c1e 0xf8a155c0190015 0x138215bc2ad055e) (w 0xb6600182d787f6 0x16cc16ec18511fd 0xc3e437840485f7 0x172a18dc32d00a6)) (q (w 0x73c1ac42c18582 0x199410b860d0b62 0xca6257861a842f 0x1d742df433184c2) (w 0x2ac29a82e70d02 0xcc412b81cb0f8e 0x199412383bb02ca 0xeec10b85c1029a))) (q (q (w 0x85e16988628157 0x16bc05f83318ed6 0x2ac30685e70c26 0x132a055c6650776) (w 0x15c42b4853d0b32 0x16cc130832d080a 0x2ac46786230c1e 0xeec0a686650162)) (q (w 0x17b2055c19b05b2 0xcd428242a98552 0xca404b88f30c56 0x95a154c2610552) (w 0xaa42e081e902ca 0xe5a19dc2470776 0x8b40e3889110ea 0x17040f4876702ca)))) (q (q (q (w 0xdf424c82a90416 0xcec18383e306e6 0xb640cd80030776 0x12bc311422d8156) (w 0x66c1dd8261045a 0x114c25684c8845b 0x170419181e9090a 0x165c47984050806)) (q (w 0x158c340833f0ace 0x179c30980bf10c6 0x8b4307860d0c22 0x2ac0cd82d90776) (w 0xaa60b685ec845b 0x1264183837307c5 0x7f424f8453090a 0x92c26684cf03d2))) (q (q (w 0x61427c85970b82 0x218c34285630d02 0xeec17280bf05ce 0x93c05580030552) (w 0x9840cd82d9045a 0xb640b686108157 0x2ae11680ab0336 0x8b4055828d0c45)) (q (w 0xc2a055c2d90336 0x8b63da8421061a 0xa36196867b0ed5 0x2aa154c3070a85) (w 0x2ae001819b045a 0x18ac46e817110c5 0x4ec1754171817e 0x59415382a904ae))))) (q (q (q (q (w 0x79c1f388f71016 0x17b4172c02f0b82 0x107414d42eb848e 0xb640cd82ea8537) (w 0x12c35942d98156 0xcfc479865f0b82 0x186c31588630ac6 0xeec12382e5017e)) (q (w 0x4d608c813485cb 0xb641f388f705ca 0x66c11680ab0336 0x2ae2e885c90006) (w 0xb6612582f90999 0xca41fd81190289 0x2361308247011a 0xcac25684b10eb1))) (q (q (w 0x5162f785f108aa 0x840a28125095d 0x98404682d701ba 0x66c2e283bb0006) (w 0xfb400a40218156 0x1e2206ec021011b 0x17042b384510232 0x18b404a802f0d02)) (q (w 0x196437e42d7848e 0x1d74228855f0b82 0x91c02085ed0232 0x514200404185ce) (w 0x167c34086730eba 0x12b43a741458b2e 0xcac0a284c90956 0xb9c16b84550082)))) (q (q (q (w 0xa342db40418b8e 0x170422881190276 0x18ac2f7802f017e 0x171c00a83fb0082) (w 0x91c1dd80dd07ce 0x1ff2020c0210156 0x16cc15a856700a2 0x46409d86c71112)) (q (w 0x2e422885eb0876 0x5401783fb0b82 0xf9c15b86230656 0x10430c8627011a) (w 0x2ac12383bb0042 0x10600181f70043 0xe640a9823107e9 0x108415e847305a2))) (q (q (w 0x1041ee88070f6a 0xc055802107da 0x860108003045a 0x1f22020c3ed0fc1) (w 0xc54220878d056a 0x167435a85750daa 0x164c22a832b0b2e 0xfec3e040ab85ce)) (q (w 0x4ee343869881bb 0x1d424b41458a0a 0x111c2b1841d09f2 0x1d605f82e710c6) (w 0x17420fbc8790be1 0x1d4c3ae40218042 0x4742de4125824a 0xb963ca85ee85af)))))) (q (q (q (q (q (w 0xddc058840b0285 0x25431840218042 0x50e173855a812b 0x17b2175c8250b81) (w 0x1a1217cc62311e6 0xc2e05e830784be 0x17742f6825f02e1 0x1a040c741718c22)) (q (w 0x17b20c7c7890ace 0x7c430885dd023a 0x236c3ae85ec823b 0x42417241f18c56) (w 0x5c60b8861a85cb 0x14f40b287a304ad 0x158c2e08323104a 0x218c04b8125014e))) (q (q (w 0x91c2e682e711ba 0x71a092c3fb11be 0x12c0b2833b83d2 0x16bc066891f0b82) (w 0xa3409286130bae 0xeec0b885c70b7e 0x4961fd88df07da 0x4940b8818f0b8d)) (q (w 0xfec46f83ed0776 0x15c41288396824b 0x2fc3a4840306b6 0x8ec249843082e3) (w 0x170415e839702ca 0xf7c46e8097014e 0x63e1dd862b0bda 0x1732128c3fb0b7d)))) (q (q (q (w 0x10dc36385c1012e 0xb8a1acc251057a 0x1d7402a836b011e 0x1a043dc865f0212) (w 0x15c42b3832b067e 0x2fc0b887890b9e 0xb1c15e835904a2 0x171c0c783bb07be)) (q (w 0x8409283ed07f6 0xfb42e540558162 0xfec02a816d0213 0x8202ac5c90162) (w 0x11843d04171905a 0xc343d483e485c7 0x841acc7b50842 0x5dc3d5815486db))) (q (q (w 0xaf423382d10c8a 0xf7c01087b50842 0x5c41f6836d05a3 0x1f6a02ac0550042) (w 0xcac2f8436d855a 0x1e143dc43998bd2 0x5c21dbc0bf014e 0x1d42f643eb8212)) (q (w 0x1d631586230c36 0x129c1f2856f0551 0x162c1d443f5894a 0x10063c483ff8232) (w 0x135c0f981ed0f2d 0x95a0f6c46105c6 0x19e40aa888707a6 0x79c41a80b902ca))))) (q (q (q (w 0x1d20f9c3ed06da 0x7cc2e083f50812 0xfec12380030776 0x188a03ac3ed0042) (w 0xd6403a41f38812 0x234a03ac3ed0042 0x16d419f816503f6 0x17b40f8811b0ac6)) (q (w 0x18ac30d85dd0c5a 0x7ee28986b08237 0x1a0416a88d30096 0x1e242b88567067e) (w 0x237c23783ff0236 0xeba08dc3ed07f6 0x159c340856b018a 0x134c2e589470f12))) (q (q (w 0x237c001811b04ba 0x1bec1dd83ed07f6 0x170406685ca818b 0xd641f68291018a) (w 0xfb402a802100ea 0x38c0aa407582e2 0xa1c12981e7106a 0x186c09a818e818b)) (q (w 0xfec1f68291019a 0xc06285c104a6 0x5c402a8075050e 0x7b41ef40e38042) (w 0x38c0f9411b850e 0xc06285c10236 0x5c41f680550042 0xc580ea)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6369424363672476130656440155324430),(1,138003542130894),(6,106113476075567),(7,32341164021669329658839087),(8,1472716112021020682),(10,1818817),(11,13356040329),(12,122060287369351),(15,9335115473417189892270),(16,1135028616763654203),(17,53198934889708114599313542),(19,309514329630138465305336471574),(21,123624987840968476690931730),(23,138551417905199),(27,8191138083033805111430),(30,8043694749126906568850),(32,1925345),(42,8154442784059470381115),(48,792729752825897095),(49,114363102011527),(55,114363102126215),(56,8634008573885262413959),(58,8154442784059470086203),(62,5801308944722386652897029327806496),(65,1085473624679514269),(67,309517351981630540618521722909),(68,1085473625216540847),(70,1843393),(72,72543556014174125870596246),(73,25087350714439489479065606),(74,7018308004812538888719964559761467),(75,32342123337929554871451679),(76,6936818040514165268627),(77,87971601727633),(79,999890387480076435),(81,69289822828910869351608530264234631194),(85,309519165923789313520307920956),(88,122060623528142),(92,12953444521),(98,8892326058906917388347),(101,15637487750),(102,122602056581167),(103,138554573168781),(107,5071154588063832872629420101435538),(108,981886983952629915),(109,123709286916303),(110,14496817287),(114,264946977058585738679398146062),(118,62871116281940435107168392),(121,139101174456480),(122,41875144472763757057525538908229812372),(124,3205006987011381251101328037863471),(131,96768768655511),(132,1826912),(133,128646820257835),(137,16376283323),(142,1008911880251736097),(143,86446239585456102966550550),(146,4746636035312764615849788517605408),(147,11806208973588706598929),(148,85771571437601),(150,8043492070646436339745),(152,1695891),(157,1032517555239855981212337659935),(160,1507475),(161,109412398870107956041179215),(162,710653145025657109738565361695),(165,309519165923789298674753200160),(166,76170591772482038329360528),(172,86744375570441421967319054),(174,127558516859049),(182,105563720261665),(184,999920627942539323),(186,15168118953),(188,1053944579802652841),(192,1080969473349263407),(197,119855156830301),(198,9224457533572756398253),(199,2821362809132428655143976874461955246866784288),(204,8633913992795529773222),(205,123709890969806),(207,8191070527389791576209),(208,139100771704971),(210,5071065444290491200995693122813966),(212,19647258394225192691089440),(214,34155733468824325874638880),(219,9298140884736309698590),(223,8228117154969186402479),(224,4169365025010022211616),(226,856730678146176996341057290266),(230,999887088877969543),(233,106115020095645),(235,132506252443808),(241,132503232192687),(245,999887088878067857),(248,57493857456207897651758399350947668027),(251,8855491084563197567006),(253,106114953109646),(255,15772360905),(256,102816351092904),(259,102815478497427),(262,102816350814342),(263,309517351981630540618521763869),(264,10552519427318371049494),(265,2048225),(267,10588913034053053702170),(270,10588994098295986184221),(276,12987016787981637378080),(277,75564800543960885166989482),(278,76171551066227565349519566),(279,111232981829703800906448928),(287,9298244509317772058781),(292,11585361481450796834863),(295,8265069192108837552161),(296,1826846),(307,560846492313230393569143645242172207923279),(315,1017932826891722930),(319,14508844018487257410519054),(321,869290946961080477),(326,29319845682366284873023505),(327,309517351501898090115840081937),(333,1135044559883616355),(334,219),(335,91282533105685083189534734),(336,999917878760849612),(337,4612122918173140279328),(340,132505983885488),(341,999917874331115658),(347,1135030266232520905),(348,12323893258702270578760),(349,8892330559207405863110),(352,123154966519841),(353,15772237997),(357,132505379938449),(360,76473229055755317031444539),(361,2842911),(362,856725236946700783730016108570),(363,85766269313055),(364,7708093151298508197148767258370074),(366,264943047090355745753244368913),(367,999886538987937931),(370,856725235175516114528133308475),(372,14027399334),(373,12349259822),(379,70730462482208504113905864),(380,5801323809674264364125649811922976),(381,36224383817068255530060829392864927776),(382,8302034753247350784207),(383,37480722275694266527842348),(386,8892384605701536342192),(387,227808473021317092718367973402),(389,27808651491859996669722653),(391,240188175867049786649616719886),(392,9335133493865563726028),(394,12322906976431257542726),(397,29319845682389375690997777),(403,1585320400450560032),(404,554659401891660909035727061024),(408,264946977058585738679398121489),(410,1032517555239855981212673204255),(411,132505379938511),(412,116562259992721),(413,1085463728604979342),(414,122060287500435),(415,3547423),(419,132506252378321),(420,8302034719708286206094),(421,106394770266998495117058080),(423,123709286916241),(424,72543556014179074545336470),(428,76473229069267765986705564),(432,122056529404058),(433,842261101919944838),(438,1008927827197239452),(439,8191291231262612177035),(440,137454121853141),(442,137454121820338),(444,16779067539),(447,76171182131347188388020378),(460,8855364983771751915550),(463,7342811698354348181614135569932316),(464,14698102934),(468,123155906691105),(473,122060556427466),(474,113252852031503),(475,4868152192088110823025680647979039),(476,139103389049013),(483,9224214307853374431371),(484,1711436585125773369),(485,1008923428546789520),(487,123709890977992),(490,76472786180754268071723147),(491,131956563370152),(495,139103053611165),(496,264946673867810079443064709137),(499,1135030266232520860),(500,113810125013131),(501,995415378241519675),(507,1794207),(510,14497235151),(511,8265010643115799986209),(512,58490900147500579209519759949652828252),(515,34154552733070276633559054),(520,123158188507169),(530,777488611213829415970521333810),(534,122058140024991),(538,1657386792527601705),(549,9224457533572756660429),(550,15033966766),(551,14497259727),(555,1053963823471001807),(556,927837191354318863),(557,1532039),(558,33853944816845430664527916),(559,8633941019891523215498),(561,14899937415),(568,12550865062),(575,1067481219825541326),(583,120411020493004),(589,1135009371148263485),(593,563014281495674920),(599,4612122918173140287520),(601,1661864000654606384),(604,124523528821360612035919904),(606,1053962173532463308),(611,12349472814),(626,180165426779602950),(628,15839617226),(631,12013895848),(633,7121253956603356643485),(634,3023169),(635,1292559484488826894),(636,3547451),(637,309519165923766794971811274812),(639,1085489020795486384),(641,3383583),(645,309519165923712734181814820878),(646,18438037404183536125165574),(648,999912930018508942),(651,106114617516192),(652,3350827),(653,6146189136449948229232385472061454),(657,3547439),(659,9298212923638247186507),(660,3383611),(670,3547457),(671,16443482301),(675,9335178530961013219501),(676,1080959577744744497),(677,1661872248267030542),(678,5071142199596459437692559943762066),(680,24181431311148993462222862),(685,13356005721448725102666),(688,75566571647587286204924108),(690,34156139261156903793066016),(694,279807093454708262015361998880),(698,3383659),(699,3416427),(700,9298140900131283918875),(703,864790096448389270),(705,137454121885909),(708,1126002723126616218),(709,869298093920878737),(710,29319698112917294823981078),(712,24181431311140196295327758),(716,3416445),(762,14832836817),(795,2629919),(797,10551947470165694996502),(798,6420237140058287759494),(799,1292568830941724704),(800,19647258443765338347929626),(801,8264979067335235330075),(803,3383599),(804,13577312604388730871887),(807,131956563574982),(808,118761216139399),(809,111610229284998),(810,15571108015),(811,8191331766408306016398),(812,3481963),(814,792347517355601883927392223264),(815,10551947470165694996494),(816,86441775180659589822799886),(818,1008911880251637793),(819,10671571086),(825,3514721),(827,309514329630138468605683433504),(831,102814874558598),(832,3383643),(833,1589821252104175642),(835,3416379),(838,13960339658),(839,139103322218696),(840,11812593834),(842,14698610886),(846,11946811542),(847,3514655),(848,9224241334399545000109),(849,1004406083547447435),(850,102815008669830),(851,8191142586083341156491),(852,8191196638075298168971),(853,15772237994),(854,15839617194),(855,19647258394225192422604814),(858,3383631),(859,240188175867049786649616834577),(860,3416411),(862,2744607),(865,549708249223172657682385600646),(866,72543851211628798608523421),(867,15570878639),(868,11745443982),(869,1134992872366907451),(871,14508844000472858901004302),(872,869298094524981417),(873,14020088509750865256508),(874,3481969),(875,1135030266030686301),(876,579423041812259353445935464586),(878,932332543839166602),(881,10671546506),(882,101716906614955),(883,19647258443769736931311642),(884,75566497644411818020651146),(885,932325396946477194),(886,76169300342752747478810766),(888,1441249191900184608),(890,1126029114626760843),(892,1126029114626662539),(893,1826906),(895,12617998506),(897,13893189774),(898,7084252354570109820987),(899,11806425149670160719904),(900,15101272268),(901,8302034753246813479069),(902,11141300275),(903,12886417581),(904,4612172457219889520669),(905,76473782561672416254984396),(911,12550717590),(913,1013397337668722827),(914,122060489293974),(915,11208376458),(916,9224218816400871252138),(917,1292559484488859662),(919,1237130),(920,309514329630174494103362068497),(921,9298244509318241820880),(922,8302034753246612430993),(923,106114483200145),(926,1818811),(929,14094557334),(931,549708249223172657682989695120),(933,16175087785),(934,1135039063264952522),(936,111225344855148633803726895),(938,97318121816214),(942,12765561280205473407007),(943,8265141260701482418374),(944,1135044560219177170),(946,1049444828667314345),(947,12349472943),(948,11946811527),(949,10551893412126692425745),(950,100953275647418391828496463),(951,12349489287),(952,1013431975707648145),(953,1053937981860438159),(956,864793944873386134),(957,981886983818403975),(961,14899888263),(964,12987588805058301231136),(968,12765709898993713274909),(979,15772360917),(980,16980394197),(982,97868280160394),(987,122060287426695),(988,29319845686869884500394006),(989,9224218816400803995787),(990,999900283084726419),(991,8892344075504718610592),(994,11806479192865622130720),(995,11806479192865622065184),(997,9335178530961013186717),(998,9335178535360200933549),(1000,137451571470490),(1001,309517351944682983435171766286),(1002,869297544769167533),(1003,113809252556943),(1006,121510599155912),(1007,14899937427),(1008,1925342),(1009,554660008826812758685718421535),(1011,14497210515),(1013,131956563714246),(1014,34155991763780352463994912),(1015,9224218816399394553990),(1019,12765561280206010277917),(1020,1657452763560935472),(1021,999917878424813703),(1023,1139548160517415093),(1026,309519165923712737481087778833),(1027,123709890822301),(1031,13892763790),(1032,1657386792527536176),(1035,869295894964723857),(1042,12349464726),(1043,67707557569739948162424879),(1044,15168299174),(1046,2072798),(1047,16980467934),(1048,626473226745148367570164220060),(1051,1630414672719790122),(1052,15570952358),(1054,67404735729000126688329882),(1058,711647911263723535),(1059,927828394320977935),(1061,9298086833846011830353),(1062,138544975421531),(1063,9298212957725321977899),(1067,12322934001327489499150),(1069,842272098110234792),(1070,96217938935951),(1071,15772483750),(1072,1126002723596443818),(1073,12765628834750780792858),(1074,1080977169931051089),(1077,12953526444),(1078,8265123232005697019962),(1080,999887088878067859),(1083,4503205015900996322278172613755014),(1086,12550865065),(1088,9224214311701665120426),(1089,788210208870621318),(1092,12987016787981905813536),(1095,122060287893654),(1096,96768768655499),(1097,98967791960231),(1099,128104850071694),(1100,1013431975909359776),(1104,11141374099),(1105,13356005721448725102634),(1106,131956563312806),(1107,1818843),(1108,8265069165717538734161),(1109,13355924648408021327914),(1110,8043492070650799120522),(1111,842259452384067718),(1112,9335119977016817238189),(1113,123709890961565),(1116,12550865031),(1117,70730388542092227409985708),(1119,15570616455),(1123,12349489327),(1125,2048207),(1126,118761148465286),(1128,981870484633411611),(1129,86446239585456102966550542),(1131,1139516821147631786),(1134,264946977058585753522872246294),(1135,711654509138894875),(1136,6862891406993494630427),(1137,264946673646399610962649014289),(1140,5801308950768048777592174132060182),(1141,122060287393930),(1142,15906234541),(1145,86441553765684210439553055),(1146,9298244509314483323049),(1147,1135039612953567401),(1148,7600761188634916823101),(1149,8228243255208392794269),(1150,10551893420373096783894),(1151,23878683284360327426474001),(1152,7600923328665922953231),(1154,104576695564622343550132250),(1155,9298140877039728304144),(1158,8043708243427744768027),(1159,792372904576340262918207832078),(1161,8228094636421092360338),(1162,9298212975316300472413),(1172,7600896314764337471503),(1174,8855491099955487432747),(1183,86867928686625),(1187,86871888371745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404177,get4 s2404177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30442b80110571 0xb5417383150186 0xe5a008c32b0bde 0xb1c00883b7057a) (w 0xb9404a835b07be 0x10042b386b50d02 0xeec1ff85c7031e 0x1d414383ed07f6)) (q (w 0x840b880c500aa 0x148c27c80008183 0x7c405f80570ac6 0x334315861b0bda) (w 0xa441dd80c10b82 0x5c41f683fb00aa 0x416880208003 0x1a3a000c5c900ea))) (q (q (w 0xdb41d34055874a 0x84000805506ee 0x841ac812480ab 0xfec000840b023a) (w 0x13ba03ac5c90162 0x6ac24c842f02e6 0x17d427f848109a2 0x30e36385c08183)) (q (w 0x171c04a801111e6 0xcfc16d82c70182 0x159c34086b50ae2 0x172c1ce816d0806) (w 0xc1c2807507be 0x2c41c4840b07f6 0x7fc1dd80210002 0x4010807507be)))) (q (q (q (w 0x33406140118b92 0xf7c16d82cf002a 0x44148800100aa 0xf9a000c3eb0042) (w 0x16fa008c0030426 0x1cf2010c5c505ae 0x23e4310405587da 0x25600085c280eb)) (q (w 0x1f2060c18304fd 0x182c2ea85e5043a 0x1e442f4407d8c06 0x1e442f740c38bb2) (w 0xeac06182e70bbe 0x316173831a8187 0x181c2e085ad0c0a 0x81442d40e38c02))) (q (q (w 0x3bc27088fb04b2 0xcb435b411b81ce 0x16b430282e7024b 0x46c30086070bca) (w 0xeec0a687330872 0x53c47a41358232 0x5c63dd87ee829b 0x400187d10b85)) (q (w 0x3be00880e701de 0x218c014804d0125 0x1ad434083170756 0xb9c19684050ace) (w 0x2202014c5ef0b52 0x2b4005870f0326 0x5943b4823b08e2 0x13600180950412))))) (q (q (q (q (w 0x38a030c16700c1 0x1cf2049c3bb047e 0x2dc19840e387f6 0x17b40e78209034a) (w 0x186c31586110b6a 0x2dc060418f908e 0x73c12e81a50dfe 0x211c2f485b10652)) (q (w 0x85c2db40c18412 0x12ba0c9c28d0206 0x2dc3e881a584ba 0x211c06080290326) (w 0x184c06285ae8053 0x3142dd40c18c1a 0x30401486210c66 0x38407185c1031e))) (q (q (w 0xc1dd8093047e 0xa602680110002 0x1ba2049c2170205 0xec45740c1841a) (w 0x1fa062c6ff0fa2 0x1dcc43e81f502fa 0x3c413c825b02aa 0x116c06280e904ea)) (q (w 0x3bc00880030412 0xa604a8029009a 0x180c22d81a50189 0x18a4307823f0c46) (w 0x400183bb0052 0x8fc2e540298022 0x134071816c809b 0x4401480010b86)))) (q (q (q (w 0x1cdc09a82828053 0x126404488f702aa 0xaa41f1837306fa 0x13840f383ed07f6) (w 0x1812026c0010006 0x1342e0823f005e 0x22600080110052 0x1f42070c2011175)) (q (w 0x1384070808301ce 0x224041c27111ee 0x44014804d0006 0x79c08d82a6809b) (w 0xc13888f70106 0xa4000804d0c06 0x10d425140298022 0x19642cb81430992))) (q (q (w 0x9a42af86810daa 0x115417384fb0756 0xf7445982a0809b 0x99a041c3ed07b2) (w 0x15ec2ba86730b0a 0x50a044c32b08aa 0x20c30280890536 0x17fc304804d06b6)) (q (w 0xeec30086070c16 0x1eec4578170809b 0x5841c6871e8107 0x14fc0aa80e18226) (w 0x116c062827504f2 0x44014804d0162 0x10c2026c0030002 0x15b2071c2c502ce)))))) (q (q (q (q (q (w 0x7443f640e783ee 0x13602685c881d3 0x14640058025030d 0x1d84071857306ce) (w 0x107420f819d0b06 0x2ac044855b088a 0x182430282e708aa 0xeec30086070c16)) (q (w 0x7843b240ab836a 0xb140b3842f0876 0x84c05582710106 0x181401785c08157) (w 0x3bc13880c481df 0xa410982b70156 0x4402680030002 0xadc05580ef08b6))) (q (q (w 0x4400080030426 0x1ca2055c04d0052 0x10ec22181e10306 0x59c07188bf083a) (w 0x17da041c2710106 0x188c0448083005e 0x189c22a808d056e 0x186431486030c4a)) (q (w 0x400183bb0156 0x602680290022 0x44a008c1230249 0x8b2014c37306fa) (w 0x600180010336 0x235a017c0570125 0x122c026c2730a9a 0x11243ff408386ce)))) (q (q (q (w 0x1c3c45c40898772 0xec37f408d832e 0x1cbc38f40ab8fa2 0x382077c1650342) (w 0x82435183d509a6 0x22b4104877881c3 0x3bc00f80e10182 0xf9418683fb08b6)) (q (w 0xc058802907da 0x23200fc0950002 0x31437f80ab0ed2 0x254104801f04fa) (w 0x20bc00fc0010006 0xd64000408d8002 0x22412240ab87da 0x2d445c871f02be))) (q (q (w 0x2ac13e80c50dfe 0xc00f8095011a 0xe9c1cb401f8002 0x2b41bc8207084e) (w 0x20c41b6804d0106 0xa613980290412 0xfec01488fb01e5 0x7c00180b107da)) (q (w 0x604a82090002 0x1b9a001c7ad0475 0x209411d823d03fa 0x218411a401f82ca) (w 0xa626f81550402 0x17ac2f780f90bc9 0x3942ea404d8bd2 0x20e30186010c0e))))) (q (q (q (q (w 0x226080863b11c1 0x1542046c0510209 0x1f1204ac2e7030a 0x131a055c65f0c6e) (w 0x1c1c14a823d0396 0x17418f40b1852e 0x20402481468183 0xfe405a87fa8093)) (q (w 0x39602b831881c3 0x3be19283bf0809 0x1432078c72b0209 0x22c016801302de) (w 0x41408181bb0372 0xb610a833f0a46 0x223a024c0490109 0x7040d6408587f2))) (q (q (w 0xa64016829681e7 0x148c487402d8a7a 0x1b6419040f98a7a 0x46e196830e8227) (w 0xec2066c0cd0c21 0x238c2f6412585a6 0x1daa09ac5b50c56 0x1f2a0a3c3170d7a)) (q (w 0x49432f415f88d6 0x2243014125817e 0x137c2c4411f823e 0x89410d849882cf) (w 0x90c368416f89be 0x61e13681be82e3 0x420c7c4bf09b5 0x21b4041401185ce)))) (q (q (q (w 0x65e32e860e8327 0x20b20a3c051028d 0x1b94152419b87da 0x4b4307419d854e) (w 0x176c3ae85d4825b 0x4b40cb41a18ba6 0x2fc304412d8c06 0x9040c341978c4e)) (q (w 0x624137822a830f 0x62626f87d503b6 0x11ea0d2c4f50ea1 0x69438341ad8a96) (w 0x6e63628354834b 0x10c20dfc04f0d9d 0x3a42f341c18722 0x6dc2f885e90bda))) (q (q (w 0x6dc2f640e98bda 0x2194454862c836f 0x17cc0db80e683c3 0x17c42f485ed0bce) (w 0x65437a837e81cf 0x114011419589be 0xfb40664023800a 0x3600685ca808b)) (q (w 0x2a0c3c1871125 0x137c35086a30132 0x266104876f046a 0x264136816102a9) (w 0x8cc26f86a1030e 0x6240aa40998412 0x320c3c2430482 0x137c12a819d021a))))))) (q (q (q (q (q (q (w 0x90441e886b04de 0x170404c82430412 0x170c006c099030e 0xa7446580008133) (w 0x137c26d810d89be 0x62605c8154830f 0x61c0cec2850502 0x9041018232830f)) (q (w 0x5c40aa81e782ca 0x5c60c388ed033a 0x1942c586ed102d 0x464094894703ca) (w 0x1940e984f280cb 0x1962e081190a2e 0x4a62e081e70311 0x12120c3c15303f5))) (q (q (w 0x159c202832311da 0x76c2df865f0a06 0x17340c188a28313 0x70c20e85cf0ba2) (w 0xb840b283d70586 0x141435c85770eba 0x6240ed80b90cbe 0x5c41fd81870096)) (q (w 0x5c442683fb0b7e 0x5c403281290132 0x6d437d800d0b82 0xf04008400d8b96) (w 0x36006844c8023 0x18bc30d820f0bb9 0x1b5c30286230c56 0x26609b809a80cb)))) (q (q (q (w 0x2e605f81590205 0x4a634e83c71159 0x5660aa815b0331 0x56e1908301063d) (w 0xebc0d082650c51 0x141434386b90496 0xe6a0b8c8d111a6 0x2b615f8367015a)) (q (w 0x1b0a0c3c51b0379 0xfcc1d940c18182 0x6661fd833c8313 0x10b20cec2b10621) (w 0x31c0cf41a187f6 0x31626280c4833f 0x8a043c3c5010d 0x3fc4744023829e))) (q (q (w 0xde1fd8036837b 0x2262091c1230519 0x1406041d387da 0x6e615781b88183) (w 0x6e20edc3510e85 0xafc0ed41b98562 0x18e19c806283b7 0x932006c00d0029)) (q (w 0xfb4006410b8216 0xb9c301400d802a 0x8e01a8022802b 0x61416c89150c55) (w 0x1a1c2cc824d109e 0x183a0f2c1030a0a 0x79e312861905f6 0x2520f2c0bf03c9))))) (q (q (q (q (w 0x179c2f485a9039e 0x211c0f381e50bde 0x342e241e58cca 0x101c00984e483cf) (w 0x6f408181970116 0x20c2f240138a06 0x1ae425781c48107 0x13446888d30a0a)) (q (w 0x1b5c03280830d96 0x1141f983ed023a 0xfe41fd800d0b82 0x136c229839e809b) (w 0x15dc085825d04be 0x234446985050d0e 0xfcc1fc84df0326 0xfb41fd811d021a))) (q (q (w 0xc1a045c00d008a 0x237c0c282e70786 0x17b42f785d30bca 0x132085c5e90bd6) (w 0x1704022810b0116 0xfcc1fd83ed001a 0x24c2ec404587f2 0x172409d82650bbe)) (q (w 0x14142e586b9038a 0x13646886d711a6 0x20a045c9470b95 0x16fc36b808b009a) (w 0x55421c815c809b 0x10841eb84df031a 0x1f1c09d85368107 0x514330410b84c2)))) (q (q (q (w 0x1d2c0aa413b84c2 0xfcc26f856108ca 0x170a0a2c2b107f2 0x5c024884702e2) (w 0x170436b808b001a 0x1bd40ca808301f6 0x53c0d581af0df2 0xd5406782e105ea)) (q (w 0x514327874d08e6 0xabc08683fb0b7e 0xfb43d4837503fa 0x15841af84950702) (w 0xac41fc83f309be 0x46407b8020802f 0x1340ef84588093 0x97422980f7090a))) (q (q (w 0x712026c4cd0992 0x552041c5f30af2 0x13626f874b009a 0xad402688650055) (w 0x23c1ae83970ab2 0x22421280c3014e 0x43407b8251025a 0xdd40fe837106d2)) (q (w 0x14f40a483cb0702 0x1ad42b884f9067e 0x1a0404184cd04ba 0x15a42cc80170ace) (w 0xfcc3d483ed0696 0x127c1fd816d07f2 0xae26f835f092a 0x37c06c803101f9)))))) (q (q (q (q (q (w 0xad407282ea8063 0x193c432823d014e 0xac128811f084a 0x97401880f7009a) (w 0x1a042cc8083099a 0x15a419f84f90d6a 0x5241a585710ace 0xabc08683f90796)) (q (w 0x127c1f6837503fa 0x5c1af84950702 0xfec0b687a907e6 0x112015c4df06f2) (w 0x11612885c100ae 0x209402d88970489 0x59400581c10caa 0x3d407b404d81c6))) (q (q (w 0x18a404b860a80b7 0x20e31085f30c66 0xfb406682a30b85 0xfec0b685c10106) (w 0xac02683f907e6 0x137c1bc87a9002e 0x5b40c580828057 0x20940bd8244809b)) (q (w 0x59400581c11122 0x1342e080e30caa 0xfcc1fc83790056 0x5c26f87a907f6) (w 0x8241f685cb001a 0xe5a00bc4df06ea 0xacc24582bd0fd6 0xae08684df0e26)))) (q (q (q (w 0x13613d88b1031d 0x10c40bb81550952 0x127424b838b0852 0x5c08684df0412) (w 0x16ec33b85b28113 0x179a045c5ad0b5e 0x17ac2f285f30cee 0x5dc006857e811f)) (q (w 0xe341c584290862 0x5c2061c4df093a 0x20436b807d108e 0x6ac23f804901f6) (w 0xcc3568467035e 0x1bd437c819105c2 0x522024c5bf0586 0x3ec07e80350102))) (q (q (w 0x1d436b84ae80fb 0x20c03e8065008a 0x6c423f85bf0fc6 0x4341fd83f90356) (w 0x341f685c1019a 0x1d4257407d87e6 0x194022811d0c42 0x3341fd83f90dae)) (q (w 0xfcc00683ed0b82 0x186c085860080eb 0x13dc08140818c32 0x7bc074808100ae) (w 0x5240d980830396 0x3f405b803b0232 0xfe426f807d01f6 0x10cc08683fb07e6))))) (q (q (q (q (w 0x341f685c1019a 0x182201dc075008e 0x11e3138631012e 0xc8c16581e50b59) (w 0x7440e78047090a 0x1f62e380570d5e 0x4641d4802300b5 0x8c03e85be8047)) (q (w 0xec12e81a7035e 0x124066815700ea 0x2c00b80a50196 0x17040b0815502d2) (w 0xd9c006843102ca 0x7f41ad838b0852 0xfb408680890186 0x137c1fc83f307f6))) (q (q (w 0x8c3e684d48047 0x122c218816102aa 0x30c08684df0716 0x2294118802a8047) (w 0x53c235846d08ce 0xfe402285c68057 0x69c35686910077 0xac26d82890346)) (q (w 0x8e2015c10d09be 0x5540ba81610382 0x22400b84a90056 0x137c01184950186) (w 0x182409d8614802f 0x1d52011c6350c4e 0x52c30f402b82e6 0x186c30e8621049e)))) (q (q (q (w 0x522024c0571252 0x3dc07d800b0086 0x148434f8103016e 0x8c316405b8376) (w 0x181c09d86128047 0x18a203ac5ef0c4a 0x137c06b407d8a4e 0xb2c16683568113)) (q (w 0x296241848708d2 0x18b42da88a9028d 0x18ac17385ed0c36 0x241a061c6230c36) (w 0x1012065c1b7028e 0x32e17380cb0d06 0x18aa067c421002d 0xbe311861b005e))) (q (q (w 0x7142de826b095d 0x15c08185050d72 0x3342e386d7005e 0x47409485c104a2) (w 0x137c006845b0cfe 0x2dc1f683fb07f2 0x82402683f302ce 0xbe067810d02aa)) (q (w 0x61428285771155 0x186c302862b05f2 0x204306404d8c46 0x52040c5e90c42) (w 0x1d422a81ad100a 0x219404580510046 0x30a00ac6650102 0x22e3118605017e)))))))) (q (q (q (q (q (q (q (w 0x183c30980bf0195 0x18ca06bc6650bfe 0x5431485790196 0x204045886501ae) (w 0xe6404740158cca 0x77433280150bda 0x183200ac1cb03be 0x15d40a18601066a)) (q (w 0xf0444485670ad2 0x151a045c6030c0e 0x23e26f876711da 0x18c419580f30199) (w 0x1704022809702be 0x1c3c20884df011e 0xfec1f6810d0b96 0x171c2e485c30842))) (q (q (w 0xfec1f983f90b7e 0x23e00a8766808b 0x204195850b0115 0x12403a802303a2) (w 0x104405c85c88047 0x12402b86188093 0x98425789150782 0x170406680830b86)) (q (w 0x104426f870f011e 0xfec1f685bf0842 0x41a03ac3f907e6 0x170400f8165002a) (w 0x184402680bf04c2 0x1d4311862f0c0a 0x104402284210b7e 0xfb41f983f909be)))) (q (q (q (w 0xbc00683fb083a 0x20a00ac01702aa 0x8e02680e70046 0x4c02580ed108d) (w 0xa2c14a85350b7e 0x135426c830904ba 0x171a009c0230e26 0x14d402586b50632)) (q (w 0x10c075829500fe 0xf2c1c1825d0516 0x121c05284d90646 0x2c0128013029a) (w 0x10bc15a8389058a 0x8f40bf817d019a 0x124c10581590b82 0x8ec38f82390912))) (q (q (w 0xfcc1fc84df0056 0x5ac0a7841d021a 0x104400b80cf02c2 0x4e1fd83ed002a) (w 0x962f880470c3d 0x97401281a50b8d 0x8c26a84d908a6 0x1704244804d019a)) (q (w 0x5fc448823308e2 0x1cbc217843902f6 0x58420880130722 0xfb41f983f909be) (w 0xfec00a841d021a 0x1882009c017019e 0x3400940158782 0x88c1c684988027))))) (q (q (q (q (w 0x80c26f88c70d3a 0xc407b40178026 0x5600a8618804b 0x3342df83b5030d) (w 0x3140c181630b82 0x54c0a883f90052 0xfec1f6800d0822 0x87c11d8157047a)) (q (w 0x4c101838d046a 0x15c02d402989be 0xb2c24381cb0102 0x108c2e080cd0046) (w 0xfe400b842102d2 0xfb4006841107e6 0x8841af836707f6 0x87c26c823b02ae))) (q (q (w 0x88c24b841d021a 0x80c26f838d046a 0x16fc0a480290026 0xfec1f98029004a) (w 0x8841b3800d07da 0x80c1c68235043e 0xea011c10d0026 0x88c24b80170842)) (q (w 0x87c011808909be 0x4c101838d046a 0x8e1f983fb06ce 0x942b8833f023d) (w 0x9620881490696 0x170c2e880bb0145 0x47c28285bd0df6 0x98c22e40298dae)))) (q (q (q (w 0x3bc46e84c906d6 0x174423a83ad0da6 0xb2437d85c30b8e 0x1ae43dc84030f12) (w 0x140c2b385050b32 0x1242e1402b8202 0x10842e0891500ae 0x2dc0158015002e)) (q (w 0x94014804301f6 0x244c053872f0b7e 0x89c2538141046a 0x126424e849f0446) (w 0x80c208802302de 0x4340098109001a 0xfe41f983fb07da 0x4bc0e6401389be))) (q (q (w 0x8e05985be802f 0x14f436a88110525 0x6e2012c5a10b3a 0x1c241a1834f06a6) (w 0x1a32014c77103a6 0xff41b980db06de 0x97c306402b857e 0x61430e402f8bb2)) (q (w 0xee259847a8063 0x2332021c1d108f5 0x1944346831f0072 0x4643df86648073) (w 0x172c09585c4808b 0x201c38540478b7a 0x1e9c0ff82b28093 0x73c027802c809b)))))) (q (q (q (q (q (w 0x1cbc0ed87b680b7 0x1d60b4800507f2 0x1fe3e286370c75 0x2292038c00500e1) (w 0xaca040c42b02fe 0x7fc3ee408982b6 0x4c18e803908ae 0x113a045c001057e)) (q (w 0x404583370bea 0xd7c15f8088811f 0x21c2044c01307fa 0x4f401440a387f6) (w 0x29610c869c8053 0x2ee190803f0225 0x2aa062c165040d 0x3422f40ab80a2))) (q (q (w 0x1d9c10181e28197 0xbbc34640cd918e 0xf82067c5c70e12 0x17042df85a5008a) (w 0x1c4037806300ea 0x2b42e285c30016 0x171c2e6800d0e7a 0xbc417683030b92)) (q (w 0x36c38483ed0d1a 0x36c06783a30b8e 0x229a022c3a30b8e 0xa42d2406387da) (w 0x21c47f85bd00df 0x173402283ed030a 0x1f4a03ac2610082 0x16942de85bf00a2)))) (q (q (q (w 0x46439a813f0272 0x121429e86f0810f 0x2f41d784530ac6 0x2b613083c50e22) (w 0x1bc055823d0199 0x2b42de80490b7e 0x21c2e280750b82 0xe941f681d70232)) (q (w 0xb9c02a85c30e12 0x173402280630b92 0xd1c0cd85d10082 0xe8c1a3808b0746) (w 0xf2401d404980c6 0x79c13081d9004a 0x16f401485a5065e 0x1242e784550e22))) (q (q (w 0x1724173819b0ba2 0xfb402a85c300c6 0x9602280410b9a 0xd04014c2bf0071) (w 0x1a54047403b87da 0x22a020c3ed082a 0x105402082bd079e 0x231a020c02507da)) (q (w 0x234011404583fa 0x105c2a98119067e 0xbdc2e48001062a 0x171c01283ed0b9a) (w 0xe4c15a87e1014e 0xd342d2835f072a 0x1041918353068e 0x8e01283ed0076))))) (q (q (q (q (w 0x2cc35480c511d5 0x2a020c3ed004a 0x94068804981ba 0x2c3f3807680c7) (w 0x1e403181170032 0xfb401280410dc6 0x4dc0e6836280c7 0x18e1f680630b4a)) (q (w 0x18c06983ed06c1 0x3e42a9876c80eb 0x43c03485c7065e 0x34c2e281d10096) (w 0x169403a86a50232 0x18c00280d30e46 0x173c01280410b82 0xf3424740058046))) (q (q (w 0xae1f6802b0002 0x159421f882f0b99 0xf142e884150646 0x1a041d887f70776) (w 0x49c12f85350c82 0xd6c2e485bd03b2 0x35406485a50232 0x26408a8395016e)) (q (w 0x170c2e280b30cce 0x8c2e78009000a 0x154a002c3ed004a 0x4443b6811901f2) (w 0x17042a4832f0166 0x19c01a85a50b8e 0x14025805900d2 0x8c2e7802507da)))) (q (q (q (w 0x66415540058b8a 0x45c002802507da 0xd61f680050dc6 0x1b8c1ca80a10091) (w 0xd41f68025000a 0x16fc090806e800b 0x1714002802107da 0x115421085cc8043)) (q (w 0x72c0bd847907ae 0x2c29c88910daa 0x9843ef80b102ca 0xd621985cf0b8a) (w 0x118c01a819b0ba1 0x942e180210046 0x10843d4404187da 0x6242e44049833a))) (q (q (w 0x171c2ad814305c2 0x20e420e85750b9a 0x59432a853510be 0x66c2e882610162) (w 0x842e185c50082 0x2020c0230b9e 0x1b1c41c82bd079e 0x8c231803502ca)) (q (w 0xfb401285c30042 0x233400040358082 0xae1ed83d10056 0x118c02080350ba2) (w 0xa7a01ac3ed004a 0x14d422984e90c8e 0xc5c117804305c2 0x211402d85530b1e))))))) (q (q (q (q (q (q (w 0xc8c1a785c70b4a 0x124015841505fa 0x16fc2e1802108c6 0x7441f68025000a) (w 0x173c2e280350b82 0x29c392402b8046 0x10647988fd0b92 0xff405383650421)) (q (w 0x140c02085c7010a 0xac2e887c70a6a 0x171401a85c103a2 0x842e180050b7e) (w 0xfb401280230b9e 0x86006800580aa 0x962e583fb127d 0x9449f811903d5))) (q (q (w 0xb042e58291008e 0x98412540258b8a 0x324353402b817e 0x224406581c2806b) (w 0xe41af80da8083 0x25201cc3ef0726 0x1c1430b404380a6 0xe1c01c40478936)) (q (w 0xfe41904039857e 0x1cba024c09d0fae 0x1fe441c405580d6 0x141c0ab892d0daa) (w 0xc8c08286cf01e2 0xe401486ab0822 0x18f402580a70e7a 0x17040c0838701c2)))) (q (q (q (w 0x16fc024800d00aa 0xc841af83f90576 0x84332402987f2 0x49439e85fe8073) (w 0xd6c2d7860f009e 0xe446682f305c2 0x3842df83f9001a 0x222024c029070e)) (q (w 0x73c0df404f85d2 0x12402781570b4a 0xe1c18f800d0072 0xe61fc80a70b7e) (w 0x384005803f0d91 0xe42e0809d070e 0x38404e86530052 0xce2014c029070e))) (q (q (w 0x1741fc831f06be 0xe1c070800b0052 0x17fa014c38f013a 0xa201cc0470936) (w 0xa61fe80850166 0xafc01483a30cad 0x4c3f0403f87de 0x12631f8102808f)) (q (w 0x26a027c05f022d 0x21da02ac12f0146 0x31c0048007033e 0x59445040078152) (w 0x16600987de8013 0x16e00984930f05 0xd2202ec35b0249 0x294412405f87e2))))) (q (q (q (q (w 0x19e01085ca80c7 0x92034c9070b69 0x722012c00d0042 0x9da037c1c70dca) (w 0x1d604f87bd084e 0x10ba03bc0130a21 0x188a03cc17302f6 0x1bc41240858c86)) (q (w 0x20b2043c16500c6 0x2fc2e140898026 0x2c10580028117 0x16b40f480611122) (w 0x59402386070022 0xe04280bf0af2 0x16b4049804b0675 0xf0402381230c0e))) (q (q (w 0x46302860b02ca 0x8f402481cb0081 0x16dc03488dc8083 0x144043833b014e) (w 0x33402380410096 0xc008816503ce 0x4ec2e840038112 0x170c03384c10b8a)) (q (w 0x2414303401180ae 0x245415140418c0a 0x10404b862b0c26 0x141435c80110106) (w 0x15c044808b0206 0xc4c07f80030b82 0x7a001c5c9004a 0x840014011814e)))) (q (q (q (w 0xac11e80448007 0x18ec282868700fe 0x4605f82610022 0xafc182807b0e8d) (w 0x4c1a0803f1052 0x8422b87be8043 0x4c1a0803b0746 0xe00185c68043)) (q (w 0x563108015095d 0x1304225804d0051 0x2ec364402b8842 0x4c038800b00d6) (w 0x12c02e875e8077 0xc7c15682b105c2 0x4c15f84bd0d1a 0x163441381348083))) (q (q (w 0xcdc1af8743014e 0x3fc0208323068a 0x116014839d017e 0x1cbc387805b046d) (w 0x1e403d81f900e6 0x75c18280c10e4e 0xac1a0803f0042 0x4c0478131057e)) (q (w 0x16bc39886108043 0x10402283450c2e 0xe7401d85c10042 0x3fc01482bf0262) (w 0x170c04480030056 0x4c401d40038b92 0x940014021857e 0x21a015c5cf0007)))))) (q (q (q (q (q (w 0x25c2c885c10096 0x170201dc0bf05ce 0x10f40654045810e 0x1d9c17f81c31122) (w 0x72c0ea864902ca 0x12e41de84b10b82 0x8a419380f3004e 0x141c36a832b1112)) (q (w 0x19c31d85030ace 0x6ac44840278b86 0x55402d800b09ba 0x2040bc820b0912) (w 0x18c34e863304ba 0x594008801f104a 0xcac079803b0b82 0x220a008c047017e))) (q (q (w 0x21c040820b00b6 0x17040b288250d3a 0x4431580c3012e 0x3fc01380a7008e) (w 0x171c2e18001017e 0x1401580030b92 0x12c05380768003 0x170419180b90b1a)) (q (w 0x108431880210082 0xa415f839d0fd6 0x4630481970c5a 0xc7c06086eb0b59) (w 0x170407983230666 0x4c43f584210042 0x4c3028029057e 0xcc07d85dc803f)))) (q (q (q (w 0x44c12e825f007a 0xdec02586410e06 0x18ac19c80b9030a 0x74407985f5026a) (w 0x8402085c10646 0x11c01482bf0262 0x3fc008801f017e 0x1400980010006)) (q (w 0xc7c37585b2800b 0x3cc19183330182 0x20da008c0130b82 0x36c016868d0afa) (w 0x188c01f83a30096 0x17040e881850022 0x107421086250042 0xa415f81310fd6))) (q (q (w 0x3fc00286030c4e 0x940f380010006 0xe05b86408003 0xc2a000c29d0001) (w 0x80c03740058786 0x2d40b187690472 0x7e009839a8023 0x1e0a010c0130e79)) (q (w 0x4c16f40278026 0xae009819e8053 0x5a00cc0130031 0x4c01a40178026) (w 0x1e0098006805b 0x1d2019c013009d 0x1b42e040138026 0xee42e85c0806b))))) (q (q (q (q (w 0x170201bc1b5006d 0x6d4003402d805a 0x2600485c0800f 0x16fa008c0110b81) (w 0x1dea000c00d0002 0x5e0578033002e 0x4c41f486dd101d 0x2a019c0010166)) (q (w 0x1802014c0290056 0x1902015c0330062 0x1804486802b005e 0x42018c033001a) (w 0xec0224011806a 0xd600080b30012 0xc401780030741 0xac07981e100aa))) (q (q (w 0x744019800d0c02 0xd40f380b3008e 0xcac07940038002 0x173c01a81e70006) (w 0x92411940038b96 0x14d411e81570a52 0x744383800f0352 0x154c18b400f830a)) (q (w 0x16b4197805301f2 0xae0e880330c02 0x1641b38013003d 0x4dc009c0990416) (w 0x11c30382e70056 0x18041fb80b30c06 0x2cc009401f8066 0x4e0018001026e)))) (q (q (q (w 0x14a40ab870d0495 0x2f402985350d5e 0x16dc312825f024e 0xcbc021402b8bbe) (w 0x3c12f85a70bb6 0x3e0e880310056 0x7400d8091004d 0x17c01b81a10032)) (q (w 0x2cc00780070266 0x4c001803307ee 0xc0f3801f008e 0x942e78001006a) (w 0x400b80288007 0xb4008800a800f 0x10a005c0010166 0xfdc000400f839e))) (q (q (w 0x4004800a8023 0xb9c02386128003 0x16bc48083c10236 0x1834308860f0c2e) (w 0x1c0448033001a 0x52004c0010022 0xcc300862104c2 0xb9c1e0831a8017)) (q (w 0x180c303860b0b5a 0x16ec425800e8027 0x241a007c6290c66 0x984257891505ba) (w 0xcc0058013001e 0x16d4147862a801f 0x3c302861b0c5e 0x1c0008009008e))))))))) (q (q (w 0x600880890066 0x12003c4af0c15 0x178c314807d109e 0x1940058007095e) (w 0x1b5c01a81e7008e 0x22400880010072 0xc0118033001a 0x21004a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h59 h61 h76 h95 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have u91 := (R (R (R Z3923 u12 12) u27 27) u76 76)
  have u107 := (R (R (R Z3929 u12 12) u43 43) u76 76)
  have u115 := (R (R (R Z3934 u12 12) u51 51) u76 76)
  have u121 := (R (R (R Z3937 u12 12) u57 57) u76 76)
  have good : Claims4 f s2404177 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1262 91),(R (R Z2456 u47 47) u64 64),Z4053⟩,⟨Z402,Z1539,(R (R Z2906 u119 119) u128 128),Z402⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),Z3456,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3816,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R u121 (R u115 Z2525 115) 121),Z4113⟩,⟨(R u65 Z450 65),(R Z1653 u95 95),(R u60 Z2977 60),(R u65 Z450 65)⟩,⟨Z785,(R Z2010 u119 119),Z3542,Z785⟩,⟨(R u82 Z1103 82),(R u60 Z2240 60),Z3879,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,(R u91 Z1421 91),(R (R Z2721 u55 55) u61 61),Z244⟩,⟨Z637,(R u107 Z1790 107),(R u127 (R u121 Z3161 121) 127),Z637⟩,⟨Z823,Z2045,Z3635,Z823⟩,⟨(R Z1176 u95 95),Z2332,(R (R Z3922 u12 12) u76 76),(R Z1176 u95 95)⟩⟩,⟨⟨Z332,Z1504,Z2781,Z332⟩,⟨Z671,Z1852,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z671⟩,⟨(R u115 (R u91 Z952 91) 115),(R u107 Z2094 107),Z3739,(R u115 (R u91 Z952 91) 115)⟩,⟨Z1213,Z2375,Z3957,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u91 Z1274 91) 121),(R Z2461 u64 64),Z4061⟩,⟨(R u1 Z408 1),Z1546,(R u121 Z2947 121),(R u1 Z408 1)⟩,⟨Z751,(R u98 Z1943 98),Z3465,Z751⟩,⟨Z1051,(R u107 Z2201 107),Z3829,Z1051⟩⟩,⟨⟨(R u1 Z205 1),Z1337,(R (R (R u115 Z2641 115) u119 119) u123 123),Z4132⟩,⟨(R u91 Z550 91),(R (R Z1657 u95 95) u128 128),(R (R Z3017 u114 114) u124 124),(R u91 Z550 91)⟩,⟨Z792,Z2018,Z3589,Z792⟩,⟨(R u82 Z1114 82),Z2276,Z3897,(R u82 Z1114 82)⟩⟩,⟨⟨Z287,(R (R Z1469 u31 31) u61 61),Z2733,Z287⟩,⟨Z646,(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),Z646⟩,⟨(R Z828 u76 76),Z2052,Z3661,(R Z828 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2343,(R (R Z3930 u12 12) u76 76),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z341,Z1515,Z2793,Z341⟩,⟨Z707,Z1867,Z3323,Z707⟩,⟨(R u115 (R u91 Z963 91) 115),Z2117,Z3759,(R u115 (R u91 Z963 91) 115)⟩,⟨Z1218,Z2379,Z3969,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),Z2476,Z4070⟩,⟨(R u1 Z423 1),Z1606,(R u121 Z2957 121),(R u1 Z423 1)⟩,⟨(R Z773 u95 95),(R u98 Z1950 98),Z3493,(R Z773 u95 95)⟩,⟨Z1059,(R u107 Z2214 107),Z3854,Z1059⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1381 91),(R (R (R u115 Z2646 115) u119 119) u123 123),Z4158⟩,⟨(R u107 Z556 107),(R u98 Z1739 98),(R u60 (R u59 Z3079 59) 60),(R u107 Z556 107)⟩,⟨Z806,Z2028,Z3596,Z806⟩,⟨(R u82 Z1121 82),(R (R Z2302 u47 47) u61 61),Z3906,(R u82 Z1121 82)⟩⟩,⟨⟨Z309,Z1482,(R Z2752 u119 119),Z309⟩,⟨Z656,(R u98 Z1828 98),Z3220,Z656⟩,⟨(R u82 Z907 82),Z2056,Z3686,(R u82 Z907 82)⟩,⟨Z1191,Z2358,(R (R Z3939 u12 12) u76 76),Z1191⟩⟩,⟨⟨Z345,Z1529,(R Z2804 u114 114),Z345⟩,⟨Z717,Z1882,Z3328,Z717⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3764,(R u18 Z981 18)⟩,⟨Z1225,(R u127 Z2418 127),Z3977,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R Z2485 u128 128),Z4104⟩,⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),(R (R u121 Z2961 121) u123 123),(R u65 Z443 65)⟩,⟨Z777,(R (R Z1983 u47 47) u55 55),Z3525,Z777⟩,⟨(R Z1074 u81 81),(R (R u107 Z2221 107) u123 123),Z3874,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u91 Z1392 91) u95 95) u123 123),(R u115 Z2680 115),(R u65 Z233 65)⟩,⟨Z621,(R (R (R Z1770 u33 33) u43 43) u51 51),(R u60 Z3091 60),Z621⟩,⟨Z813,Z2041,Z3617,Z813⟩,⟨(R (R Z1153 u31 31) u55 55),Z2328,Z3914,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z328,(R Z1497 u95 95),Z2767,Z328⟩,⟨Z667,(R u98 Z1838 98),(R Z3226 u128 128),Z667⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),Z2060,Z3706,(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨Z1202,Z2368,Z3949,Z1202⟩⟩,⟨⟨Z353,Z1534,(R (R Z2881 u55 55) u64 64),Z353⟩,⟨Z721,(R Z1903 u97 97),Z3339,Z721⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3806,(R u82 Z1007 82)⟩,⟨Z1229,(R u127 (R u107 Z2425 107) 127),Z4025,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u121 (R u91 Z1265 91) 121),(R (R Z2458 u47 47) u64 64),Z4055⟩,⟨Z403,Z1540,(R (R Z2907 u119 119) u128 128),Z403⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),Z3460,(R (R Z748 u31 31) u47 47)⟩,⟨Z1023,Z2166,Z3823,Z1023⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1329 82),(R u115 Z2624 115),Z4124⟩,⟨Z459,(R (R Z1654 u95 95) u128 128),(R u60 Z2978 60),Z459⟩,⟨Z786,Z2011,Z3543,Z786⟩,⟨(R u82 Z1107 82),(R u107 Z2250 107),Z3881,(R u82 Z1107 82)⟩⟩,⟨⟨Z275,(R u91 Z1425 91),(R (R Z2722 u55 55) u61 61),Z275⟩,⟨Z638,(R u115 Z1791 115),(R u127 (R u121 Z3162 121) 127),Z638⟩,⟨(R Z824 u76 76),Z2046,Z3639,(R Z824 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2333,(R (R Z3924 u12 12) u76 76),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1509,Z2782,Z333⟩,⟨Z694,Z1854,Z3317,Z694⟩,⟨(R u91 Z960 91),(R u121 Z2096 121),Z3741,(R u91 Z960 91)⟩,⟨Z1215,Z2376,Z3960,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u121 (R u91 Z1277 91) 121),Z2462,Z4064⟩,⟨(R u1 Z417 1),Z1547,(R u121 Z2948 121),(R u1 Z417 1)⟩,⟨Z752,(R u98 Z1944 98),Z3467,Z752⟩,⟨Z1052,(R u107 Z2207 107),Z3830,Z1052⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1369 91),(R (R (R u115 Z2642 115) u119 119) u123 123),Z4136⟩,⟨(R u107 Z551 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u60 (R u59 Z3073 59) 60),(R u107 Z551 107)⟩,⟨Z793,Z2019,Z3591,Z793⟩,⟨(R u82 Z1115 82),(R (R Z2297 u47 47) u61 61),Z3900,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),(R Z2747 u119 119),Z300⟩,⟨Z648,(R u34 Z1813 34),(R (R Z3199 u61 61) u64 64),Z648⟩,⟨(R u18 Z891 18),Z2053,Z3680,(R u18 Z891 18)⟩,⟨Z1182,Z2345,(R (R Z3931 u12 12) u76 76),Z1182⟩⟩,⟨⟨Z342,Z1516,Z2794,Z342⟩,⟨Z709,(R Z1874 u33 33),Z3324,Z709⟩,⟨Z970,(R u34 Z2119 34),Z3761,Z970⟩,⟨Z1222,Z2380,Z3971,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),Z2479,Z4074⟩,⟨(R u1 Z424 1),(R (R Z1628 u31 31) u64 64),(R u121 Z2958 121),(R u1 Z424 1)⟩,⟨(R Z774 u95 95),Z1958,Z3496,(R Z774 u95 95)⟩,⟨Z1063,(R (R u107 Z2217 107) u123 123),Z3866,Z1063⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2647,Z4161⟩,⟨(R u107 (R u91 Z557 91) 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 (R u59 Z3080 59) 60),(R u107 (R u91 Z557 91) 107)⟩,⟨Z807,Z2031,Z3613,Z807⟩,⟨Z1126,Z2323,Z3908,Z1126⟩⟩,⟨⟨Z310,(R Z1494 u95 95),Z2753,Z310⟩,⟨Z658,(R u98 Z1829 98),Z3222,Z658⟩,⟨(R u82 Z910 82),Z2057,Z3688,(R u82 Z910 82)⟩,⟨Z1192,Z2361,Z3940,Z1192⟩⟩,⟨⟨Z347,Z1530,(R Z2805 u114 114),Z347⟩,⟨Z718,Z1893,Z3331,Z718⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3774,(R u82 Z997 82)⟩,⟨Z1226,(R u127 (R u107 Z2420 107) 127),Z3980,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R Z2486 u128 128),Z4105⟩,⟨(R u65 Z446 65),Z1643,(R (R u121 Z2962 121) u123 123),(R u65 Z446 65)⟩,⟨Z779,(R (R Z1984 u47 47) u55 55),Z3536,Z779⟩,⟨(R u18 Z1077 18),(R (R u107 Z2222 107) u123 123),Z3875,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2699 u114 114) u124 124),(R u65 Z237 65)⟩,⟨Z622,(R u107 Z1777 107),(R u127 (R u121 Z3151 121) 127),Z622⟩,⟨Z817,Z2042,Z3618,Z817⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3917,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z329,(R Z1499 u95 95),Z2768,Z329⟩,⟨Z668,(R u98 Z1839 98),(R Z3227 u128 128),Z668⟩,⟨(R u91 Z948 91),Z2064,Z3733,(R u91 Z948 91)⟩,⟨Z1210,Z2369,Z3951,Z1210⟩⟩,⟨⟨Z387,Z1535,(R (R Z2883 u55 55) u64 64),Z387⟩,⟨Z722,Z1905,Z3341,Z722⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3808,(R u82 Z1009 82)⟩,⟨Z1231,(R u127 (R u107 Z2427 107) 127),Z4030,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z1268 121),(R (R Z2459 u47 47) u64 64),Z4056⟩,⟨Z404,Z1541,(R (R Z2909 u119 119) u128 128),Z404⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),Z3462,(R (R Z749 u31 31) u47 47)⟩,⟨Z1038,(R u107 Z2197 107),Z3826,Z1038⟩⟩,⟨⟨Z194,(R u82 Z1332 82),(R u115 Z2630 115),Z4128⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1655 u95 95) u128 128),(R u121 Z2997 121),(R (R Z509 u66 66) u76 76)⟩,⟨Z787,Z2013,Z3553,Z787⟩,⟨(R u82 Z1109 82),(R u107 Z2254 107),(R (R Z3895 u12 12) u76 76),(R u82 Z1109 82)⟩⟩,⟨⟨Z276,(R (R Z1446 u76 76) u124 124),(R (R Z2724 u55 55) u61 61),Z276⟩,⟨Z639,(R u115 (R u107 Z1792 107) 115),(R u127 (R u121 Z3163 121) 127),Z639⟩,⟨(R Z825 u76 76),Z2047,Z3641,(R Z825 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2339,(R (R Z3925 u12 12) u76 76),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z334,Z1510,Z2783,Z334⟩,⟨Z695,Z1860,Z3319,Z695⟩,⟨(R u115 (R u91 Z961 91) 115),(R u121 (R u107 Z2102 107) 121),Z3756,(R u115 (R u91 Z961 91) 115)⟩,⟨Z1216,Z2377,Z3965,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u121 Z1280 121),Z2472,Z4067⟩,⟨(R u1 Z420 1),Z1548,(R u121 Z2955 121),(R u1 Z420 1)⟩,⟨Z754,(R u98 Z1948 98),Z3488,Z754⟩,⟨Z1053,(R u107 Z2209 107),Z3831,Z1053⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1370 91),(R (R u115 Z2644 115) u123 123),Z4137⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1735 98),(R u60 (R u59 Z3074 59) 60),(R u107 (R u91 Z554 91) 107)⟩,⟨Z797,Z2020,Z3594,Z797⟩,⟨(R u82 Z1119 82),(R (R Z2299 u47 47) u61 61),Z3902,(R u82 Z1119 82)⟩⟩,⟨⟨Z307,(R (R Z1471 u31 31) u61 61),(R Z2748 u119 119),Z307⟩,⟨Z650,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z650⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2054,Z3682,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1188,Z2356,(R (R Z3935 u12 12) u76 76),Z1188⟩⟩,⟨⟨Z343,Z1527,Z2799,Z343⟩,⟨Z711,Z1880,Z3325,Z711⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3762,(R u18 Z971 18)⟩,⟨Z1223,(R u127 (R u107 Z2414 107) 127),Z3972,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),(R Z2482 u128 128),Z4075⟩,⟨(R u1 Z426 1),(R (R Z1629 u31 31) u64 64),(R (R u121 Z2959 121) u123 123),(R u1 Z426 1)⟩,⟨(R Z775 u95 95),(R (R Z1979 u47 47) u55 55),Z3500,(R Z775 u95 95)⟩,⟨Z1069,(R (R u107 Z2219 107) u123 123),Z3868,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u91 Z1390 91) u95 95) u123 123),(R u60 Z2665 60),Z4164⟩,⟨(R u107 (R u91 Z558 91) 107),Z1746,(R u60 (R u59 Z3081 59) 60),(R u107 (R u91 Z558 91) 107)⟩,⟨Z811,Z2039,Z3614,Z811⟩,⟨Z1129,Z2324,Z3909,Z1129⟩⟩,⟨⟨Z318,(R Z1495 u95 95),Z2755,Z318⟩,⟨Z659,(R u98 Z1836 98),(R Z3224 u128 128),Z659⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2058,Z3697,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,Z2363,Z3945,Z1197⟩⟩,⟨⟨Z348,Z1532,Z2859,Z348⟩,⟨Z719,(R Z1900 u97 97),Z3335,Z719⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3801,(R u82 Z998 82)⟩,⟨Z1227,(R u127 Z2422 127),Z4019,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2488,Z4109⟩,⟨(R u65 Z447 65),Z1644,(R (R u121 Z2964 121) u123 123),(R u65 Z447 65)⟩,⟨Z780,(R Z2005 u119 119),Z3538,Z780⟩,⟨(R u18 Z1081 18),Z2223,Z3877,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2700,(R u65 Z238 65)⟩,⟨Z628,(R u115 (R u107 Z1780 107) 115),(R u127 Z3152 127),Z628⟩,⟨Z818,Z2043,Z3619,Z818⟩,⟨(R (R Z1155 u31 31) u55 55),Z2330,(R (R Z3918 u12 12) u76 76),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z330,Z1500,(R Z2776 u50 50),Z330⟩,⟨Z669,(R u98 Z1840 98),(R Z3229 u128 128),Z669⟩,⟨(R u115 Z950 115),(R (R (R Z2088 u33 33) u43 43) u57 57),Z3735,(R u115 Z950 115)⟩,⟨Z1211,Z2370,Z3952,Z1211⟩⟩,⟨⟨Z388,Z1536,(R (R Z2884 u55 55) u64 64),Z388⟩,⟨Z723,(R u34 Z1918 34),Z3445,Z723⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3809,(R u82 Z1010 82)⟩,⟨Z1235,(R u127 Z2428 127),Z4033,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1273 91),(R (R Z2460 u47 47) u64 64),Z4060⟩,⟨Z405,Z1542,(R (R Z2910 u119 119) u128 128),Z405⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1942 98),Z3464,(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1044 u17 17),(R u107 Z2200 107),Z3827,(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1334 82),(R u115 Z2636 115),Z4129⟩,⟨Z512,(R (R Z1656 u95 95) u128 128),(R u121 Z2998 121),Z512⟩,⟨Z791,Z2016,Z3560,Z791⟩,⟨(R u82 Z1113 82),(R (R Z2275 u76 76) u124 124),Z3896,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,Z1447,(R (R Z2726 u55 55) u61 61),Z281⟩,⟨Z645,Z1799,(R u127 Z3165 127),Z645⟩,⟨(R Z826 u76 76),Z2051,Z3651,(R Z826 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2341,(R (R Z3928 u12 12) u76 76),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1513,Z2788,Z340⟩,⟨Z701,Z1866,Z3321,Z701⟩,⟨(R u115 Z962 115),(R u121 (R u107 Z2106 107) 121),Z3758,(R u115 Z962 115)⟩,⟨Z1217,Z2378,Z3966,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),Z2474,Z4069⟩,⟨(R u1 Z421 1),Z1551,(R u121 Z2956 121),(R u1 Z421 1)⟩,⟨Z755,(R u98 Z1949 98),Z3489,Z755⟩,⟨Z1057,(R u107 Z2211 107),Z3832,Z1057⟩⟩,⟨⟨(R u65 Z221 65),(R u91 Z1375 91),(R (R (R u115 Z2645 115) u119 119) u123 123),Z4140⟩,⟨(R u91 Z555 91),(R u98 Z1736 98),(R u60 (R u59 Z3075 59) 60),(R u91 Z555 91)⟩,⟨Z805,Z2021,Z3595,Z805⟩,⟨(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3903,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,(R (R Z1473 u31 31) u61 61),(R Z2750 u119 119),Z308⟩,⟨Z652,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z652⟩,⟨(R u82 Z906 82),Z2055,Z3684,(R u82 Z906 82)⟩,⟨Z1190,Z2357,(R (R Z3936 u12 12) u76 76),Z1190⟩⟩,⟨⟨Z344,Z1528,(R Z2802 u114 114),Z344⟩,⟨Z713,Z1881,Z3327,Z713⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3763,(R u18 Z972 18)⟩,⟨Z1224,(R u127 Z2416 127),Z3976,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R Z2484 u128 128),Z4078⟩,⟨(R u65 Z437 65),(R (R Z1630 u31 31) u64 64),(R (R u121 Z2960 121) u123 123),(R u65 Z437 65)⟩,⟨(R Z776 u95 95),(R (R Z1982 u47 47) u55 55),Z3505,(R Z776 u95 95)⟩,⟨(R Z1072 u81 81),(R (R u107 Z2220 107) u123 123),Z3873,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u91 Z1391 91) u123 123),(R u115 Z2679 115),(R u65 Z232 65)⟩,⟨Z618,Z1753,(R u60 Z3085 60),Z618⟩,⟨Z812,Z2040,Z3615,Z812⟩,⟨(R (R Z1151 u31 31) u55 55),Z2325,Z3913,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R Z1496 u95 95),Z2762,Z320⟩,⟨Z666,(R u98 Z1837 98),(R Z3225 u128 128),Z666⟩,⟨Z917,Z2059,Z3703,Z917⟩,⟨Z1200,Z2367,Z3946,Z1200⟩⟩,⟨⟨Z349,Z1533,(R (R Z2880 u55 55) u64 64),Z349⟩,⟨Z720,(R Z1901 u97 97),Z3337,Z720⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3803,(R u82 Z1000 82)⟩,⟨Z1228,(R u127 Z2424 127),Z4024,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57),Z4110⟩,⟨(R u65 Z449 65),Z1649,Z2965,(R u65 Z449 65)⟩,⟨Z781,(R Z2009 u119 119),Z3540,Z781⟩,⟨(R u18 Z1087 18),(R u60 Z2235 60),Z3878,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u60 Z1412 60),Z2710,(R u65 Z239 65)⟩,⟨Z634,(R u115 (R u107 Z1789 107) 115),(R u127 Z3154 127),Z634⟩,⟨Z819,Z2044,Z3632,Z819⟩,⟨Z1156,Z2331,(R (R Z3919 u12 12) u76 76),Z1156⟩⟩,⟨⟨Z331,Z1503,(R Z2778 u50 50),Z331⟩,⟨Z670,(R u98 Z1841 98),(R u127 Z3255 127),Z670⟩,⟨(R u91 Z951 91),(R u121 (R u107 Z2093 107) 121),Z3738,(R u91 Z951 91)⟩,⟨Z1212,Z2374,Z3956,Z1212⟩⟩,⟨⟨Z400,Z1538,Z2897,Z400⟩,⟨Z724,(R u34 Z1922 34),Z3452,Z724⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3813,(R u82 Z1011 82)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),Z2435,Z4050,(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
