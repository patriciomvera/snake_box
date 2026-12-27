import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664225296) (lf 90119) (lf 90119)) (lf 1400995) (lf 12550758555) (lf 7449960551)) (node (node (lf 9887797121270329483274) (lf 12885426211) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96218878664843) (lf 1630279) (lf 14020102025498824900668)) (node (node (lf 46731190542357) (lf 136352327729216) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 1761367) (lf 3178789)) (node (lf 50031738740763) (lf 65424633258007) (lf 128108608643239) (lf 3359067))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 106115557187765) (lf 16443662515)) (node (node (lf 9731956875) (lf 16643981347) (lf 9731956875) (lf 9731956875)) (lf 90673421238059478307651596) (lf 1646791) (lf 909375)) (node (node (lf 47830836371475) (lf 16242098262) (lf 47830836371475) (lf 47830836371475)) (lf 7084346957107568115856) (lf 16711868569) (lf 3408175)) (node (lf 120409073868947) (lf 1515577) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 8486322021408760414342) (lf 4362592287) (lf 8121147479)) (node (node (lf 44531361898509) (lf 138550143057966) (lf 44531361898509) (lf 44531361898509)) (lf 61026184060943) (lf 1053962173263995018) (lf 3326211)) (node (node (lf 100615985488007) (lf 128658296356966) (lf 100615985488007) (lf 100615985488007)) (lf 6863008549520194945170) (lf 2072795) (lf 3211577)) (node (lf 1302559) (lf 94298575369917379513745432) (lf 59930564976683) (lf 3539313))) (node (node (node (lf 2885804043) (lf 10603749406) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 106115557171377) (lf 16712114361)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 96218677297294) (lf 13557612686) (lf 3424537)) (node (lf 10268893321) (lf 16443154611) (lf 133056612294818) (lf 3195205)) (node (lf 18144022470673) (lf 9150449853405433594008) (lf 62129722712109) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 128652524994576) (lf 548875) (lf 548875)) (lf 10773348927599370633250) (lf 35738222026797) (lf 62129722695761)) (node (node (lf 918828891648401546) (lf 14362001443) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 12027736542807803314182) (lf 2072813)) (node (node (lf 99516339626131) (lf 827459) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 12617996332616565440534) (lf 3309861)) (node (lf 87421711769739) (lf 93696104730989123407757334) (lf 127558852821158) (lf 3490139))) (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 106115557138589) (lf 133605898215603)) (node (node (lf 10671497359) (lf 100067235512366) (lf 10671497359) (lf 10671497359)) (lf 12685025453) (lf 1646729) (lf 8658067569)) (node (node (lf 47832446984199) (lf 126458467762266) (lf 47832446984199) (lf 47832446984199)) (lf 1466419) (lf 16711753881) (lf 3522863)) (node (lf 1286173) (lf 35737953558553) (lf 136904835915977) (lf 3457387))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 3825541159) (lf 4228309039) (lf 7986667575)) (node (node (lf 26939175837705) (lf 117659958689846) (lf 26939175837705) (lf 26939175837705)) (lf 91277957943850287122169894) (lf 7315529805) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 2072733) (lf 3473723)) (node (lf 86441664369572614550798358) (lf 136901614297269) (lf 13355938164705535279146) (lf 3342709))) (node (node (node (lf 5033517067) (lf 126454441230366) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 12953551024) (lf 2072811)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 62125695688749) (lf 50033618231379) (lf 3391773)) (node (lf 1269787) (lf 12685058197) (lf 958565) (lf 3293511)) (node (lf 35736342749201) (lf 1531963) (lf 68727060930605) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 33539064438813) (lf 111225898279995991730552880)) (node (node (lf 17043571204103) (lf 15435874339) (lf 17043571204103) (lf 17043571204103)) (lf 3288703019) (lf 15503909063) (lf 1056887)) (node (node (lf 1237015) (lf 1982531) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 14430134471) (lf 3309863)) (node (lf 120407060603027) (lf 101717107859607) (lf 1908841) (lf 3162467))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 139101174472861) (lf 68727597867061)) (node (node (lf 11745222795) (lf 117659421818926) (lf 11745222795) (lf 11745222795)) (lf 15906349229) (lf 58829979607051) (lf 8657969217)) (node (node (lf 87421443301511) (lf 136354072559706) (lf 87421443301511) (lf 87421443301511)) (lf 11289668610479358230546) (lf 1558297154224275482) (lf 3309875)) (node (lf 10478020867438799912972) (lf 66524279136281) (lf 132506789159081) (lf 3260781))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 35738222010417) (lf 66528440295481)) (node (node (lf 792713258540826760) (lf 128655075131446) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524510351) (lf 13758980237) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 138554169589866) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852171315) (lf 6376087583) (lf 3375425)) (node (lf 87421577519247) (lf 136901614297257) (lf 130307900137643) (lf 3424633))) (node (node (node (lf 10403045515) (lf 136350046027806) (lf 10403045515) (lf 10403045515)) (lf 58827831877675) (lf 680003) (lf 1990875)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 120410953375891) (lf 3408159)) (node (lf 32437539397651) (lf 31339772796967) (lf 65427989127207) (lf 3342667)) (node (lf 35736342700049) (lf 11584834534455804051498) (lf 132507057873101) (lf 3539327)))) (node (node (node (node (lf 89070240874630) (lf 95667712540696) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 68723839311917) (lf 16175169712)) (node (node (lf 25840603750407) (lf 16107044899) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 1646665) (lf 974959)) (node (node (lf 47830836387863) (lf 14362124374) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 1761481) (lf 3244331)) (node (lf 120407194820755) (lf 101167352135830) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 11208417415) (lf 95667980976156) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 9298010295745849426076) (lf 139104933028021)) (node (node (lf 11745353871) (lf 128654538260526) (lf 11745353871) (lf 11745353871)) (lf 26941189349391) (lf 13758980235) (lf 3227907)) (node (node (lf 118209782161559) (lf 16107044965) (lf 118209782161559) (lf 118209782161559)) (lf 102816485367955) (lf 14698504347) (lf 3424567)) (node (lf 10537312397) (lf 35737953443865) (lf 1925227) (lf 3408241))) (node (node (node (lf 1138699) (lf 95668115193886) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 96718788228421268288241712) (lf 13872528070710259515448)) (node (node (lf 96766755176584) (lf 138550679928886) (lf 96766755176584) (lf 96766755176584)) (lf 96768768688294) (lf 1654982) (lf 3227925)) (node (node (lf 10330428896601853558792) (lf 16644980856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7852236853) (lf 13060772240729089523746) (lf 3506497)) (node (lf 10671571086) (lf 136901614280857) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 58827831861259) (lf 696387) (lf 1794235)) (node (node (lf 14161436819) (lf 126456722931776) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 133055538421906) (lf 3522847)) (node (lf 32437673615379) (lf 65424767508519) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 352291) (lf 103916399648923) (lf 1135037413930401964) (lf 95667175669776))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 1466531) (lf 846779546229620890) (lf 7449960495)) (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 129204361732267) (lf 56630687899719) (lf 1711438235534524476)) (node (node (lf 10182981059645284720658) (lf 138551351017536) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751783085) (lf 47834326425623) (lf 3195173)) (node (lf 50031738707987) (lf 65424633159703) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 56628540203047) (lf 106115557187757) (lf 16309313747)) (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 15638012103) (lf 778303)) (node (node (lf 30238650327047) (lf 136353804124246) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497320616) (lf 2040009) (lf 3440943)) (node (lf 8043618172539944263826) (lf 35737953558581) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 40133315338247) (lf 117658213859356) (lf 40133315338247) (lf 40133315338247)) (lf 8486322024707295297670) (lf 4228341815) (lf 8121147447)) (node (node (lf 26940249612303) (lf 102266795671606) (lf 26940249612303) (lf 26940249612303)) (lf 61026049810471) (lf 1679437) (lf 3350935)) (node (node (lf 118208171532423) (lf 131956831289446) (lf 118208171532423) (lf 118208171532423)) (lf 8929061901273753084066) (lf 1794205) (lf 3359035)) (node (lf 18144022454287) (lf 94300641405253634983526424) (lf 61030076604459) (lf 3178869))) (node (node (node (lf 5033287691) (lf 117658348077086) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 106115490054320) (lf 16712016057)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 62127843418129) (lf 3490073)) (node (lf 12416393367) (lf 12685090997) (lf 827491) (lf 3293509)) (node (lf 35736342749213) (lf 9150418326558640242840) (lf 68726792478797) (lf 3539325)))) (node (node (node (node (lf 9518817198302440800262) (lf 131951059927056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 35738222026781) (lf 111225898279995991999184976)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 8633859947400709554314) (lf 14430052551) (lf 2072765)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 12618104422856248672278) (lf 3326245)) (node (lf 102815008792731) (lf 93696104730988573316399126) (lf 1044962122311188646) (lf 3539291))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 88859811120682653817520134) (lf 139101174472885) (lf 1099011914909499570)) (node (node (lf 11745239183) (lf 102266258800686) (lf 11745239183) (lf 11745239183)) (lf 11879686285) (lf 15638012041) (lf 8658067521)) (node (node (lf 84023517546404981246148614) (lf 128657491050586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 32439284441139) (lf 136353804779672) (lf 3162419)) (node (lf 85835946946058649289785356) (lf 66524816023607) (lf 136904835915945) (lf 3506539))) (node (node (node (lf 9740205152083120300038) (lf 128653330300956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046766631) (lf 4228309023) (lf 2039929)) (node (node (lf 44533509529617) (lf 119858981978166) (lf 44533509529617) (lf 44533509529617)) (lf 91277957943850287122169870) (lf 7315496973) (lf 3514795)) (node (node (lf 7896026205551489900690) (lf 131957099724906) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 3825639475) (lf 16980222109) (lf 3506491)) (node (lf 86441664369572614550798350) (lf 106115288719529) (lf 13355938164155175485482) (lf 3252619))) (node (node (node (lf 9597722763) (lf 128653464518686) (lf 9597722763) (lf 9597722763)) (lf 32438747504683) (lf 12953518256) (lf 2072795)) (node (node (lf 10403094675) (lf 16241868858) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 50033618214931) (lf 3490077)) (node (lf 17044376608787) (lf 16443220149) (lf 1892455) (lf 3424585)) (node (lf 18143888220177) (lf 33539064487963) (lf 110016382146554406048989228) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 68723570860077) (lf 132507057856689)) (node (node (lf 25839664226311) (lf 15436374118) (lf 25839664226311) (lf 25839664226311)) (lf 4094009387) (lf 14430036103) (lf 1056879)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849681) (lf 14430134423) (lf 3326247)) (node (lf 102814874558603) (lf 100617327796375) (lf 66528037642343) (lf 3309923))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 9298023808194401697964) (lf 13724918087123332661300)) (node (node (lf 96217938911367) (lf 119858445107246) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 12175328511995280900106) (lf 3162371)) (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 102816619602099) (lf 1558297154224209946) (lf 3326259)) (node (lf 103914386186389) (lf 35737953542169) (lf 1080992019110232232) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 35738222010401) (lf 66528306077753)) (node (node (lf 79724123619464) (lf 131953610063926) (lf 79724123619464) (lf 79724123619464)) (lf 97318524477583) (lf 1941709) (lf 3244301)) (node (node (lf 1253401) (lf 16242311280) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 6376054815) (lf 3408193)) (node (lf 87421510402190) (lf 136901614297241) (lf 15772442827) (lf 3449251))) (node (node (node (lf 11476787339) (lf 138549069316126) (lf 11476787339) (lf 11476787339)) (lf 32438747488267) (lf 811075) (lf 1990843)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 133605092909203) (lf 3440927)) (node (lf 50029725442067) (lf 31339772796951) (lf 57731273252903) (lf 3293523)) (node (lf 10625612834976808796176) (lf 11584834534455804051482) (lf 132507057873069) (lf 83572547584016)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 68723839311901) (lf 16175136944)) (node (node (lf 9961448974183116652550) (lf 16107462768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7315267629) (lf 7047028807) (lf 974943)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 2040023) (lf 3326251)) (node (lf 102815008776331) (lf 828762948696850582) (lf 66528037642313) (lf 3457383))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 4362592315) (lf 138554908754100)) (node (node (lf 6420178585566483398790) (lf 131953073193006) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 61026184060971) (lf 15772377291) (lf 3260675)) (node (node (lf 100615985488019) (lf 1982565) (lf 100615985488019) (lf 100615985488019)) (lf 102816619585683) (lf 120410684874907) (lf 3473719)) (node (lf 12684861589) (lf 66524816023593) (lf 61030211084363) (lf 3441009))) (node (node (node (lf 1006739467) (lf 100066161770526) (lf 1006739467) (lf 1006739467)) (lf 15637749927) (lf 96718788228421268288241696) (lf 13872528070710259417144)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 792729753094504590) (lf 13557612686) (lf 3293461)) (node (node (lf 10330428900450345598984) (lf 16913416316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7852171285) (lf 133606435250403) (lf 3522881)) (node (lf 10671538318) (lf 106115288604825) (lf 1941613) (lf 3391869))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 90067113590792198824411146) (lf 11953940565911115726914) (lf 1135040162709586106)) (node (node (lf 7748434236364146507923) (lf 128655746220096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672337) (lf 7852433491) (lf 3178785)) (node (lf 50029859659795) (lf 65424767508503) (lf 108203214782563847118569510) (lf 3473751)) (node (lf 417827) (lf 12685107379) (lf 7584211051) (lf 100065222246416))))) (node (node (node (node (node (lf 286727) (lf 119856431841296) (lf 286727) (lf 286727)) (lf 1859747) (lf 1548349) (lf 7449927727)) (node (node (lf 95118293082253) (lf 548899) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 47833655336967) (lf 1711438235534458940)) (node (node (lf 10182981059645553156114) (lf 14362001475) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524526737) (lf 65426781003799) (lf 3227941)) (node (lf 50031738707979) (lf 93696104730989123407855654) (lf 127008828350631) (lf 3440987))) (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 56628003266567) (lf 106115557187741) (lf 16309313715)) (node (node (lf 9731956871) (lf 16912449571) (lf 9731956871) (lf 9731956871)) (lf 12684992683) (lf 13490512009) (lf 14093888997944969642046)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 8855234388183685070992) (lf 1646745) (lf 3457327)) (node (lf 8043618172539944263818) (lf 31339772813337) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 22541666230281) (lf 119857237147676) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 4228341807) (lf 7986798679)) (node (node (lf 44532435656719) (lf 105565330604086) (lf 44532435656719) (lf 44532435656719)) (lf 61026049810447) (lf 5436448843) (lf 3416479)) (node (node (lf 118209782210711) (lf 16242229350) (lf 118209782210711) (lf 118209782210711)) (lf 8929043885775664726162) (lf 2072781) (lf 3391803)) (node (lf 18144022421519) (lf 106115288719541) (lf 13355938164705535475786) (lf 3277173))) (node (node (node (lf 2885902347) (lf 119857371365406) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 106115490054320) (lf 136905574121656)) (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 62127843385361) (lf 3522841)) (node (lf 12416393353) (lf 12416622741) (lf 860261) (lf 3342661)) (node (lf 18144022437905) (lf 9150449853405433495704) (lf 68726792478765) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 16241524752) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 68723839311931) (lf 111225898279995991999184944)) (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 8633913990596238000266) (lf 15503794375) (lf 16980549869)) (node (node (lf 98966248267922) (lf 15704342595) (lf 98966248267922) (lf 98966248267922)) (lf 132503030849705) (lf 12618104422856248573974) (lf 3162407)) (node (lf 120407194837147) (lf 101717107957927) (lf 127558852591782) (lf 3318163))) (node (node (node (lf 10134560903) (lf 16241590296) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 106115557073053) (lf 2007157)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (lf 15906250925) (lf 1663051) (lf 8658034801)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 32439284424723) (lf 1794139) (lf 3195187)) (node (lf 10478020867438799962132) (lf 31339772715033) (lf 136905372803273) (lf 3539307))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 4228243487) (lf 66528440393833)) (node (node (lf 97316511015053) (lf 12214640694) (lf 97316511015053) (lf 97316511015053)) (lf 91277957943850287122137102) (lf 1679563) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 16242262122) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094074931) (lf 138553096503452) (lf 3522875)) (node (lf 86441664369572614550765582) (lf 106115288719513) (lf 15906726091) (lf 3375481))) (node (node (node (lf 10403029131) (lf 131951999451166) (lf 10403029131) (lf 10403029131)) (lf 25841543503883) (lf 581699) (lf 2072763)) (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 12470386349580669698066) (lf 3522845)) (node (lf 32437673631771) (lf 9002857885867424759956) (lf 65427989127267) (lf 3162443)) (node (lf 35736342732825) (lf 33539064422427) (lf 110016824868412175078228012) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 68723570860061) (lf 16175169768)) (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 3020251149) (lf 15503777927) (lf 1056863)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 14430036119) (lf 3375401)) (node (lf 120407060603019) (lf 828762948696850582) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 9298023808194401697948) (lf 139104933028083)) (node (node (lf 10671480967) (lf 11677769774) (lf 10671480967) (lf 10671480967)) (lf 1433647) (lf 14698520779) (lf 3187075)) (node (node (lf 118208171548823) (lf 15435874405) (lf 118208171548823) (lf 118208171548823)) (lf 100617462112403) (lf 12765570287405265141786) (lf 3359031)) (node (lf 103914386186381) (lf 66524816023605) (lf 1117020816129196200) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 10603487262) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 35738221944865) (lf 13872528070710259515496)) (node (node (lf 96766755192972) (lf 16241836086) (lf 96766755192972) (lf 96766755192972)) (lf 96218744414351) (lf 1679501) (lf 3244303)) (node (node (lf 13745439023113) (lf 136355548954736) (lf 13745439023113) (lf 13745439023113)) (lf 7852204085) (lf 1859683) (lf 3440961)) (node (lf 87421510402190) (lf 106115288703129) (lf 15772442795) (lf 3187075))) (node (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (lf 58827831894059) (lf 598083) (lf 1925339)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 133055538446547) (lf 3473695)) (node (lf 32437539397643) (lf 65424767508531) (lf 61029808136231) (lf 3359063)) (node (lf 10625612834976808763408) (lf 11584834534455803985946) (lf 139104396091597) (lf 85771570872336)))) (node (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (lf 56628003282983) (lf 68723570810909) (lf 132506990739632)) (node (node (lf 87420906365067) (lf 1982499) (lf 87420906365067) (lf 87420906365067)) (lf 7315365933) (lf 7047094345) (lf 974911)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 1761433) (lf 3457325)) (node (lf 120407194820747) (lf 101167352037526) (lf 66528037642281) (lf 3178857))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 4362592311) (lf 138555110105268)) (node (node (lf 1187857) (lf 16241770542) (lf 1187857) (lf 1187857)) (lf 26941189316623) (lf 14698504331) (lf 3285391)) (node (node (lf 118208171532435) (lf 16643981413) (lf 118208171532435) (lf 118208171532435)) (lf 133603213631667) (lf 14698504347) (lf 3506487)) (node (lf 12684861581) (lf 66524816023577) (lf 61030211084331) (lf 3457393))) (node (node (node (lf 2885787659) (lf 102265185058846) (lf 2885787659) (lf 2885787659)) (lf 12416589993) (lf 96718788228421268288176160) (lf 16712114409)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 96768768688270) (lf 1654926) (lf 3211543)) (node (node (lf 10330428900450345582600) (lf 138555109113976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416622771) (lf 128658297348258) (lf 3547567)) (node (lf 87421510402190) (lf 136902151184553) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884478223274941366282) (lf 1679561) (lf 2072701)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 5704933397) (lf 3244321)) (node (lf 32437673615371) (lf 30239992635415) (lf 108203214782563297027211302) (lf 3490135)) (node (lf 811043) (lf 12685107371) (lf 7584211047) (lf 102264245534736))))) (node (node (node (node (node (lf 548871) (lf 126453501706256) (lf 548871) (lf 548871)) (lf 434217) (lf 35738222026805) (lf 1974385)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 56630687883271) (lf 16980549821)) (node (node (lf 99516071190675) (lf 14630469699) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 12618104422856248672326) (lf 3260709)) (node (lf 87421711769747) (lf 93696104730989123407855638) (lf 127558852821190) (lf 3473755))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 139101174472891) (lf 16309182643)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 15906218155) (lf 1908937) (lf 8658067577)) (node (node (lf 47832447049751) (lf 14630559834) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827363070096) (lf 2039961) (lf 3506479)) (node (lf 8043618171440365453450) (lf 35737953558569) (lf 132506789404841) (lf 3441003))) (node (node (node (lf 40133852274697) (lf 10469810204) (lf 40133852274697) (lf 40133852274697)) (lf 3288670247) (lf 4228341791) (lf 7986798647)) (node (node (lf 44533509398543) (lf 12214362166) (lf 44533509398543) (lf 44533509398543)) (lf 61026049777679) (lf 7315497035) (lf 3449251)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 8929061900174174208146) (lf 1679517) (lf 3440955)) (node (lf 17044242358287) (lf 101717107974297) (lf 13355938164705535475754) (lf 3309941))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 12953551032) (lf 2072819)) (node (node (lf 3422773267) (lf 128655343566906) (lf 3422773267) (lf 3422773267)) (lf 26941189365777) (lf 1728595) (lf 3375389)) (node (lf 828746454143238280) (lf 16443187381) (lf 893029) (lf 3162439)) (node (lf 35736342749209) (lf 9150449853405299277976) (lf 68727060930637) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 68723570860085) (lf 111225898279995991998988336)) (node (node (lf 25839664226315) (lf 14631067738) (lf 25839664226315) (lf 25839664226315)) (lf 1417261) (lf 13490512007) (lf 16980549821)) (node (node (lf 98966516703378) (lf 16107044931) (lf 98966516703378) (lf 98966516703378)) (lf 106114751783057) (lf 103367511432038389123694614) (lf 3211559)) (node (lf 102814874558611) (lf 101717107957911) (lf 127008761233574) (lf 3514795))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 139101174472877) (lf 68727597867093)) (node (node (lf 10671480971) (lf 11677491246) (lf 10671480971) (lf 10671480971)) (lf 12684992653) (lf 58829979623499) (lf 8658034753)) (node (node (lf 100615582834835) (lf 16242131034) (lf 100615582834835) (lf 100615582834835)) (lf 11289650596080848748562) (lf 1558297154224275530) (lf 3277107)) (node (lf 10478020867438799962124) (lf 66524279136297) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 16241623068) (lf 92919001325703) (lf 92919001325703)) (lf 7046832169) (lf 1581121) (lf 66528440393785)) (node (node (lf 97316511015049) (lf 126456051843126) (lf 97316511015049) (lf 97316511015049)) (lf 91277957943849737030778894) (lf 15906480331) (lf 3383707)) (node (node (lf 7896026205551489900678) (lf 136355146301546) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557187605) (lf 6376087639) (lf 3350935)) (node (lf 86441664369572064459407374) (lf 136902151184567) (lf 15906726059) (lf 3408249))) (node (node (node (lf 13624254603) (lf 16241639454) (lf 13624254603) (lf 13624254603)) (lf 58827026571307) (lf 614467) (lf 1990891)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 133605361377491) (lf 3359007)) (node (lf 50029859676187) (lf 1499191) (lf 57731273482279) (lf 3260747)) (node (lf 35736342732817) (lf 32439015923739) (lf 139104396091627) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 98967590600866) (lf 68723839311925) (lf 132506990739632)) (node (node (lf 25840603750411) (lf 15704809578) (lf 25840603750411) (lf 25840603750411)) (lf 7315234859) (lf 1035945575462789254) (lf 1056831)) (node (node (lf 30238650343447) (lf 119861129461846) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 118211594469526) (lf 3162411)) (node (lf 102815008776339) (lf 101167352135846) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 9298023808194401632412) (lf 136905641320629)) (node (node (lf 11745222791) (lf 126455514972206) (lf 11745222791) (lf 11745222791)) (lf 26941189349415) (lf 15772262603) (lf 3195139)) (node (node (lf 100615582834823) (lf 15704342629) (lf 100615582834823) (lf 100615582834823)) (lf 133602945179827) (lf 1794251) (lf 3408183)) (node (lf 10537361549) (lf 66524279119897) (lf 1117024664621220008) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 10940039198) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 35737953509409) (lf 113643749955258445950943288)) (node (node (lf 96766755192968) (lf 136351656640566) (lf 96766755192968) (lf 96766755192968)) (lf 792729753094504590) (lf 13624729743) (lf 3178773)) (node (node (lf 10330428900450345598996) (lf 138554572243056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4094074901) (lf 13060754226330580041762) (lf 3473729)) (node (lf 10671571094) (lf 136902151184565) (lf 15772246187) (lf 3219847))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 58827026554891) (lf 630851) (lf 1925307)) (node (node (lf 14161240211) (lf 12885729344) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 119861130453138) (lf 3490079)) (node (lf 50031738724379) (lf 31339772698647) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 319523) (lf 11584834533905444192282) (lf 132507057627309) (lf 86871082516496)))) (node (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 68723570745373) (lf 16443662563)) (node (node (lf 96216999387275) (lf 1982627) (lf 96216999387275) (lf 96216999387275)) (lf 7315234829) (lf 12101532530700077023240) (lf 909407)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607889) (lf 16711868617) (lf 3359023)) (node (lf 120409073901723) (lf 100617260679318) (lf 108807456308923179341512744) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 4362592303) (lf 8121147495)) (node (node (lf 26939175854093) (lf 136351119769646) (lf 26939175854093) (lf 26939175854093)) (lf 61026184060967) (lf 15772246155) (lf 3293443)) (node (node (lf 118209782145171) (lf 16912449637) (lf 118209782145171) (lf 118209782145171)) (lf 133602945163411) (lf 1794253) (lf 3522871)) (node (lf 846763051944411276) (lf 66524279021593) (lf 59930565173291) (lf 3482023))) (node (node (node (lf 1812062219) (lf 105563719991326) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 96718788228421268019740704) (lf 136905641238713)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 96768768655502) (lf 1622158) (lf 3375385)) (node (lf 10268893333) (lf 12685058227) (lf 133056343859362) (lf 3178821)) (node (lf 18144022470681) (lf 136902151184537) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 12483584058) (lf 42333143965709) (lf 42333143965709)) (lf 102816082665643) (lf 1671368) (lf 1711438235534524524)) (node (node (lf 29139004497941) (lf 16241918016) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 7852433429) (lf 3293473)) (node (lf 50029859659787) (lf 65424633258023) (lf 128108608643271) (lf 3539287)) (node (lf 1368227) (lf 12550824091) (lf 7584210991) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e17a83011159 0x257c3fc82f30ffd 0x7dc0fe857892c3 0x259631f857692c7) (w 0x259e4a185ff116d 0x259c2fe86051175 0x25a63f3879692cf 0x1d444b5c7e70ddd)) (q (w 0x1c8a4b7c1c912db 0x1f9c3a849718fa6 0x25d64b6845c92e7 0x1d6a4bbc0ab09b9) (w 0x1b2c3ac475b8d9a 0x1f424bcc6f708be 0x25f63aa897b8fa6 0x1eee3e887d30f75))) (q (q (w 0x1c7a3e8c55b0b0d 0x10f4454497f8fce 0x18fc32a4981887e 0x1f9435249838b26) (w 0x1f9c3f249858d9e 0x26263f38742930f 0x1f324c5c6c90f35 0x26363528987930e)) (q (w 0xe624c7c9730e3d 0x96c2db49918742 0x11fc25c80189327 0x1eda4cac48b0926) (w 0x1be24cbc7e50fce 0x1f2c3d749998d9a 0xb222f6c5ed0e0a 0xbcc22f499b8446)))) (q (q (q (w 0x267e3f786a4933b 0x1be435286cd0fe1 0x1c943df86f48df3 0x268e205884c9343) (w 0x22b24d2c1110731 0x2e416f49a7888a 0x2314225885e9353 0x18fc320891a9357)) (q (w 0x17ec3008942935b 0x251c3228922935f 0x6040e549ad935a 0x22fc32088b09363) (w 0x190432488d69367 0x248c32188c8936b 0x190c46749b7936a 0x191c4a349b98c7e))) (q (q (w 0xb2a4dcc9b911ae 0x216442e89bb84ea 0x10fc21d88aa937b 0x1cae3ea872a937f) (w 0x2706104832f0e02 0xe124e1c14503b9 0x160c2da49c58756 0x12e426c49c78946)) (q (w 0x272e20684589393 0x272a4e6c3670c79 0x111417982c9131e 0x18c42078680939f) (w 0x167430649d18d4e 0x1eec30649d385de 0x1eee2ee85930cb6 0x275631f86010d4e))))) (q (q (q (q (w 0xd024ebc9a10395 0x26243a849d986ba 0x27762f7861493b7 0x1b624efc5a30c2d) (w 0x1b4e36986d98f96 0x7324f0c2370b11 0x278e220845d12da 0x23224f2c3d5042d)) (q (w 0x279e0eb8133026a 0x624f4c0b903b1 0x2e445449eb9116 0x27be36787d893db) (w 0x11aa4f8c43b08b9 0x1b1c39c49f3863a 0x1bba4fbc38913eb 0x1f743a946ef93de))) (q (q (w 0x27e622e89ef8fb6 0x21724fdc54f10c9 0x65400c49fd8886 0x1f9c3c041918322) (w 0x1e06365874a832b 0x1bc44ffc7dd0e89 0x1e063c087889403 0x1f62447c88f0031)) (q (w 0x153c4924a03832a 0x229c00c4a059266 0x28264418018940f 0x624505c87f0031) (w 0xaa421c4a0d830e 0x2846233846b141f 0x11ec509c6c30ec9 0x124426c4a158e16)))) (q (q (q (w 0x1fae3f586a4942f 0x149450cc54508fd 0x27961ed89e49437 0x223a50ec0b91165) (w 0x1b243924a1f815e 0x288e3ab82cd1443 0xe22512c97f0fb1 0x4c0d14a278742)) (q (w 0x154c47941a3834a 0x153c46541a590be 0x1f9c39a4a299192 0x28b61c487511457) (w 0x1bdc1c486cb0e79 0x1de63e987788e7b 0x28c62868a2f8de6 0x25723bac7e70ee9))) (q (q (w 0x1bca519c9250c82 0x111c42f4a3593ea 0x19244624a378876 0x19244314a3991e6) (w 0x21ec00c4a3b90b6 0x1c943df87ec947b 0x28fe16687258d4a 0x29061e6813302cd)) (q (w 0xb34394c6cd0e51 0x291618184689487 0xeac4914a47885e 0xe7a524c8f31192) (w 0x1f743ed4a4b846e 0x1b2e36586f6949b 0x236237bc0af03b1 0xc0c10b4a4f9436)))))) (q (q (q (q (q (w 0x294e45388c114a3 0x230c43d842313c9 0x295605c82dc90f7 0x279422483031155) (w 0x1cba43fc87f1186 0x1af638383310d7a 0x279652983091181 0x11ea445c88b042d)) (q (w 0x229c10b4a538ebe 0x237c32088ec914f 0x218c320887094af 0x147429389b694b3) (w 0x216c321887094b7 0x17fc302859e94bb 0x824361870a8b3f 0x1c2e05681d88d87))) (q (q (w 0x2824224819b115a 0x75a52fc8db118a 0x298e0cb8a61825a 0x294252fc8db14be) (w 0x2bc5044a518612 0x7fc101839e94cb 0x66c0cb888e94cf 0x11244564a69833e)) (q (w 0x66c0cb801894d7 0x29be05c81dc94db 0x29c646286431201 0x822539c31108c9) (w 0x27fc39b45ed8bda 0x288c22e4a7587e6 0x29e63ee878294ef 0x1a9c4394a7b8eee)))) (q (q (q (w 0x1aac353890094fb 0x2a0624884de94ff 0x2a0e48f85a31235 0x2a1611785a70b19) (w 0x14342bd898b0ef5 0x25c64b887388ef7 0x2a1e05c84cd09b9 0x20aa544c31708d1)) (q (w 0xe5a545c8310d52 0x2ea546c1ff0406 0x2a3e26f84d900ea 0x1364548c4cd08fd) (w 0x2a561af83969527 0x1f254bca310399 0x1f6266853f0346 0x2a6642c84471155))) (q (q (w 0x2a64226844510b9 0x8dc54a8a509533 0x6cc0874a8d951a 0x75c1b481b381d6) (w 0xf3423381331482 0x27ee4fd88629483 0x27ec2a98551122d 0x21b42fd886a93f7)) (q (w 0x2a6e11b858c952b 0x1ec54ec23705c1 0x2c426f84dd092e 0x10342058852953f) (w 0x11744b987e49543 0x102c42447e58d4a 0x102c475497391ca 0x19cc4374aa3909e))))) (q (q (q (q (w 0x2a9e33988fe954b 0x2aa641c841b1181 0xc1c30c82a705b1 0x2ab633788fe9557) (w 0x2abe43885511261 0x732558c5930af5 0x624bcc44112f2 0x299c00c487790ee)) (q (w 0x2c414282dc94cf 0xb344d081cc9567 0x7fc11f4ab5889a 0x18042fe894a956f) (w 0x2aee32289209573 0x2394434816d1091 0x1fbe3c787ee957b 0x186a37cc6f90399))) (q (q (w 0x1b243de4abf894e 0x252c30188ba9583 0x17fc2fd88b89587 0x1f9c3d14ac39586) (w 0x1f9e24a84de8f47 0x2b1620a827507e9 0xf861f2821307c1 0xf96108821507c5)) (q (w 0x117a563c2f108bd 0x1a7c34a82f11446 0x9741904ac98d46 0x2b36249803e9597) (w 0x24a2567c9ef08b5 0x2b22568c8cb0446 0xd8c21c4ac98446 0x2b563e6865a95a7)))) (q (q (q (w 0x2b5e0a1813d0031 0xfca56cca4d0f9d 0xb3a56dc45b13b6 0x1f54359497192e2) (w 0x824005870115bb 0x217405487fc95bf 0x2b8e171861895c3 0x152572c275059d)) (q (w 0x1d4422e4ae78952 0x253c1d588fa95d3 0x2bb625685c495d7 0x2bbe165898f08b9) (w 0x1ace35a86b30015 0x137235ac03b09bd 0xa8c1464af1897a 0x2bd63ee872095e7))) (q (q (w 0xeac4174af78e8a 0x276c1fa4af98752 0x1a54206845b15f7 0x10e42324afd8d46) (w 0x844109831d15ff 0x23b413a88be9603 0x2c1611182ce9607 0x157a366c6cd0e99)) (q (w 0x26243ec455f840a 0x2c1e05a81da8e9b 0x1d5a584c5930cb5 0x217a3dec7bd0d92) (w 0x1cc0ec4b0b8756 0x1a7c5824b0d80ee 0x1efc3d44b058d46 0xa9415482dc961f))))))) (q (q (q (q (q (q (w 0x2c4e12a82dc9623 0x34258ac7dd0f49 0x1b341f84b178636 0xb2c57a87a49633) (w 0x1e96351869f0b96 0x185257ac2230709 0x1f543b64b1b8bb6 0x2d405c88768edb)) (q (w 0x2c7e2c8865a963b 0x202a590c4a901b1 0xbcc591c8bb05e2 0x25845914b25856a) (w 0x1a6c34a8b089647 0x2c9e2ee86849613 0x23fa594c61511f9 0x2cb647a8b2b8ce2))) (q (q (w 0x2402597c8f30a9e 0x122c23f4b318762 0x13c459ac5171667 0x23d425e84b50032) (w 0x220c0ee885f0aa2 0x2ce628c847e966f 0x2cf65978b3b899a 0x138259fc03d09bd)) (q (w 0x2d0601e8035167a 0x1e625a1c5dd0c1d 0x5140eb47998fa6 0x95c1cc4b45965e) (w 0x2e407a8b47956e 0x2d1426e814514ca 0x2d0459e85170922 0x76a5a2cb2f028a)))) (q (q (q (w 0x2d045a280f714ca 0x13825a4cb2f028a 0x285c11f4b4b8922 0x2e407c839904ae) (w 0x2d145a481dd14ca 0x2cf45978883028a 0x1c426e423f9682 0x2d2629f847e968b)) (q (w 0x23d45a6c4d90916 0x8fc5a7c85f0aa2 0x20fa11fcb2f167a 0x2e426e4b3d882a) (w 0x220c1218b4f16a3 0x2d3e5978a17047e 0x2d3c01a803d09b5 0x299605a8a64969f))) (q (q (w 0x154442f8ad7166d 0xa34200867911ea 0x220c16e85d700f6 0x84412a8b4f165e) (w 0x220c24882430482 0x135c01e823f165e 0x12d423f4b37969e 0x15842c34b53969e)) (q (w 0x96c279847f096e 0x2e456b823d0a2e 0x2d4c47a855110be 0x1d400c8b37047e) (w 0x2d3e5978883169e 0x2d3a5aac519165d 0x217a5a7cb2f0a32 0x2d4c47a4b578172))))) (q (q (q (q (w 0x90c5aa8b570aa2 0x8fe11f8883169e 0x8fe11f8b3709bd 0xb242bc85bf0c19) (w 0x8fe5a0823e8487 0x196c58485911651 0x2ca617088ac8b7f 0x185430c82610b69)) (q (w 0x176c2ee88fd166f 0x1d2436487a90b92 0x1a8c34f841507ea 0x14f629e84c09683) (w 0x153c07b851711e5 0x23fa5a7c8f5034e 0x2ce44794b538cce 0x12dc25d88f50a9e))) (q (q (w 0x9a413a8b2896ab 0xec41ce88c49653 0x2ca45a04b578742 0x153c47984910a36) (w 0x11f425a88f5169e 0x1e40b484ad047e 0x20fc46d8b5511f6 0x1e429e8b531206)) (q (w 0x124c28b453d96aa 0x6340c881a51653 0x13020c8c8830a76 0x1e40c88b41899a) (w 0x2ca4504419196aa 0x14ec0cf81a1034a 0x265426f41a180f2 0x1544479885f032e)))) (q (q (q (w 0x14f40d088f50a9e 0x217a0c8c8830322 0x12a456641a183ba 0x12f4278847f1412) (w 0x12d411f8b35096a 0x14ee291847e89e3 0x64427881dd0349 0x23d42a881a0834b)) (q (w 0x23fa0c8c191034a 0x23cc26b851709e6 0x154442f8a650a9e 0x2b8a0c8c8f50322) (w 0x2cac0c841a18bb6 0x69613a88da8323 0x171a278c19109b1 0x1ea430682c90ade))) (q (q (w 0x1b1436487b70e42 0x1d0c3a287490d9e 0x1a5420a85dd07ea 0x14f613a86a30d3e) (w 0x16fa362cb531205 0x23ea2dfc69b0d2a 0x9a413a85550bb2 0x1c7c3cb82cf0afa)) (q (w 0x2d5c2df87cd0d9e 0x134c40f890111b6 0x2ce428e851b14da 0x1a8c34f869b03ae) (w 0x124c240823f1106 0x285c47c8b51115a 0x217c278808b0322 0x2cb42a788f30aa2)))))) (q (q (q (q (q (w 0x16fe07a81d689e3 0x88c462871f873e 0x22b411f8a6509e2 0x23e42a8885f16a2) (w 0x2cb42a788f3142e 0x6460c884dd0322 0x90a11fcaa711b5 0x1b243db87230f36)) (q (w 0x1ce439d86cf0d8e 0xec42c983890e6a 0x1a8c34f869b0d2a 0x12e426d42438446) (w 0x220c56b85151672 0x154442f813d14ca 0x2cbc0c88b2b11ea 0x13c62b7860c8323))) (q (q (w 0x17741658a250d09 0x1a8c34f869504ea 0x1b2605484da8d8f 0x27aa367c0b909c1) (w 0x2ada39ac88f0a9e 0x2d1c1cf473984ae 0x1d0e40b80188e77 0x11a23a2c2e308d5)) (q (w 0x34a3cbc46b06c6 0x27406a831b00ae 0x2c56e875e8f37 0x11c020875f88f6) (w 0x55c0ad810101fa 0xd7c233410183d6 0xcac1968ade902f 0x1a3c1b5863c9107)))) (q (q (q (w 0x82e10580188d1f 0x11a4233825d07c5 0x289604e81d8932b 0x14aa536c33d073d) (w 0x3bc0ed4aa788fa 0x82256bc1d9159b 0xaa42334a15942a 0x2382597c46b15bb)) (q (w 0x24c25a3c8df0a9e 0x24a4496892b0486 0x210a121c8b3104a 0x24a25a7c91702ee) (w 0x22ca5a9c91b0a9e 0x20925aac8b10a9e 0x2c9a5abc8230a9e 0x153c4964b598d2a))) (q (q (w 0x2bc0ed4b5b923e 0x2d7e25d84d896bb 0x72235ec6bd0411 0x157a5b0c5530232) (w 0xf145284b638b0a 0xcd619a839896cb 0x1bc2528ca5116ca 0x28040e54b658fba)) (q (w 0x111c20681e907e6 0x1a944c3865896cf 0x2da653c87e8930f 0x11602283bf02b5) (w 0x5b45b08a0107e9 0xe1c51a81cc96d7 0x1aac20d845a946b 0x2dbe26985f896db))))) (q (q (q (q (w 0x17125b8c31d0c2d 0x15a5b9c5fb0bba 0x98c018c031094a 0x2dd62d1861a894b) (w 0x2dde0c084470391 0x2ddc3c1cb650f05 0x1d7a5b2c1810a66 0x11fa3afc4eb09d2)) (q (w 0x164430d4b798a4a 0x117c32d8b7b85c6 0xab45b74b7d877a 0x1e1a5bfc61b0c2a) (w 0x172c29787a90f7e 0x111c0b681c88a5f 0x1fcc0f088128f53 0x35401580569703))) (q (q (w 0x124428b4b8381b2 0x2c4e58982e0970b 0x2e1e26f8035151d 0x1dc25a2c0791689) (w 0x2c25986c10e9e 0x2e2605484de8d83 0x74a5c5c18d03b1 0x28bc0e641d3813a)) (q (w 0x28c40e44a2f8a16 0x1622518c44b024e 0x11aa5c6c2330b4e 0x95455b4b8f8636) (w 0x1a943f7877c9723 0x1fa435247ef8a1a 0x2e5621284669727 0x1f6e3ed87dd0fd1)))) (q (q (q (w 0x1a023b2c76508f5 0x112c45447e98fb2 0x2e664f78684972f 0x1a123bec78f0ef9) (w 0x1fba3edc6a50fb6 0x1fc23f7c1270896 0x1a941fb8b9b8d9a 0x2e7e3a68684973b)) (q (w 0x1cfa5d0c75b16d9 0xe1c3f8873f8eba 0x4741d88ba38d4a 0x2e9e20a8838974b) (w 0x2ea626e803709b1 0x11aa5d5c41507e5 0x9942354bad8742 0x13645d48496975f))) (q (q (w 0x26364c689829763 0xe5c1cc8039156d 0x2ed60c08b9c9767 0x2a64225833d1151) (w 0x2ee609381c8976f 0x25924cbc9970d49 0xf2c1cb49658b26 0x16ac11985889777)) (q (w 0x2efe24a858e977b 0x264e2c389930b1d 0x2ec25e0c03509bd 0x3a42984bc3895a) (w 0x2f1e0c083f6978b 0x1aa45e4c6671181 0x2f3625b8bb09797 0x96c2d94bcf88fe)))))))) (q (q (q (q (q (q (q (w 0x2f4e0c0853297a3 0x1c4a3b1c76308f5 0x1e22509c47b1426 0x2e6c35247898f1e) (w 0x2f5609383869737 0x18fc45d89671319 0x2edc42c498d916e 0x2f5e22188aa976f)) (q (w 0x2f664df833d1301 0x21625cdcb9b07e5 0x2da42984b97972e 0x168c30a4b698d4a) (w 0x2f760ef8b6097b7 0xd1a2aec2050ab9 0x7fc11e43478406 0x15861028560847b))) (q (q (w 0xa221a2c2030689 0x80414642898402 0xa2e100828a851b 0xd0a120c1ff0481) (w 0x80c1a043438406 0x276610189d88683 0x2c72591c44f1645 0x8045794b1d815e)) (q (w 0x9f60fc827c95e7 0x12ca4c1c6ad1305 0x15942d044b388de 0x18ce2b486328b43) (w 0xcba198c1fb0661 0x159c2f5432f83f6 0x13b623884ec8bd7 0x8aa13dc1f904f5)))) (q (q (q (w 0x7dc114422b83ee 0x122623684888453 0x15622abc1fd0aad 0xf3443d455983fa) (w 0x167e2b2859e90f7 0x274a5bbc55116ed 0x10ec4e549d38d5a 0x271621e89c49397)) (q (w 0x2ee243fc3cd10fd 0x7ec4e04bb98896 0x2a362308a8c9383 0x1b02528c01714a1) (w 0x2a644de46c188de 0x273e35889ce937b 0x1f24d5ca5f1355 0x112c51a407d8a8e))) (q (q (w 0x297e2238b6a946b 0x1fba3afc4710ebd 0x11f454947ef8c92 0x2e963248ba496d7) (w 0x2a5efc1e516ed 0x1adc00546bf8d7e 0x1ae635c800a8d6f 0x822005c6bb0015)) (q (w 0x1c0c10446bb8e02 0x1c0e38282088e03 0x822382c7070411 0x1c5412942098e12) (w 0xa8638e82a084a7 0x127a23dc76108f5 0x1fc4352449f8ed6 0x1a963f686a48e0f))))) (q (q (q (q (w 0x1b82374c7dd0dd1 0x1f4c24f46e18fa6 0xa863df82a0893f 0x1baa371c78f0dc5) (w 0x1d7437246eb8f1e 0x1bb63ae86ec8dcb 0x1d9a384c7d50f21 0x1f5438647158faa)) (q (w 0x1c5e3ea87168e1b 0x1ada38ec7d70e59 0x1f5c38046b78fae 0x11ee3eb847a8e03) (w 0x1ae2368c7cb0da1 0x1f2c38146b98f96 0x1cb63da876e8e07 0x2a3aec7b50f61))) (q (q (w 0x1ed4382400b8f6a 0x1b6e3c686da8e0b 0x1da237fc78d0dfd 0x1e343b947618f1a) (w 0x1afe3c686be8ecf 0x1c4a3b1c78d0ec5 0x1d3c38d47138e9e 0x1cce3a787328e37)) (q (w 0x620ffc1ff0031 0x81400c420f841e 0x8061008018840b 0x62101c2030031) (w 0x221c00c420d841a 0x1da642b80188e9f 0x623b5c8930031 0x226c00c476f913e)))) (q (q (q (w 0x1e3641b80188ee7 0x623c7c8a30031 0x4410b4019912e 0x5600a82168023) (w 0x155a00bc017042d 0x11cc2ac421788e6 0x85e2b182168aaf 0x271a2abc5630aad)) (q (w 0x17fc4e9455984b6 0x1ec635589ca8f23 0x2ee23dac6431389 0x111456247bf8aa6) (w 0x1f4e2a88b648f97 0x1f23eac5ff139d 0x3454f407d89aa 0x1f760ef8a5e8faf))) (q (q (w 0xfca3f6c5530fdd 0x16d430d47ef93fe 0x1fc62fc82ad0422 0xf3c4544837966e) (w 0x215e5ec8443115a 0x22a2443c1771755 0x2edc449c443028a 0x1f044cc8bde912f)) (q (w 0x227e3538bc89137 0x11ac12f802f156d 0xf340998a41073a 0x271658e81da9147) (w 0xcfc451852b112e 0x22ac45684431152 0x18ac3398bb717b2 0x2a6244bc66f0aba)))))) (q (q (q (q (q (w 0x3cc07b867303ae 0x21dc01a839e9147 0x110c0eb80711152 0x189c4558a9903b6) (w 0x228c27b85130ce6 0x441014897912e 0x98415489c7802a 0x11ac3328337067e)) (q (w 0x110c42b88a908ce 0x19cc5ec88ab115a 0x228c27b48578c56 0x157444b851b10ae) (w 0x151c41c48578cde 0x225e5c989ff110e 0x22e4459860116aa 0x225a451c63f0cde))) (q (q (w 0x19bc45c88978c02 0x3d458e49cb8c7e 0x2a4c28a81db03ae 0xca44e5855110b2) (w 0xca446088ab1146 0x157431586670ce6 0x215c33788b308fe 0x102c22d48a3916e)) (q (w 0x14c40bb88389397 0x267c3c489cf8a8e 0x18fc33788b90c02 0x137a4e9c4e7117e) (w 0x216458e8a5f8a22 0x274c5aa855109e6 0x22fc45186731156 0x215c459847f116e)))) (q (q (q (w 0x2d5432288969147 0x2304455851b1162 0x18ac33386730652 0x22cc23f855d116e) (w 0x228c42b866f1172 0x47439d88a8912f 0x3e44cf877d0a16 0x2064322800f01e6)) (q (w 0x149c4588b5509ee 0x228c44b84e70a36 0x19bc45c88b70c02 0x134c30c40f990ae) (w 0x119c1af8438912f 0x2dfc30c8663062e 0x22fc45684d30a8e 0x1aa435386ab1176))) (q (q (w 0x18ac33386731182 0x5dc4cc8bdc9147 0x75c41c878b10b2 0x19cc4558547139e) (w 0x13dc40c80f301ee 0x22fc28d85271162 0x1a5445184e7113e 0x11fc2ae885701f2)) (q (w 0x22b207cc66f1166 0x260a42bc9bf08ce 0x263420a8b5915b2 0x151c5bf88391176) (w 0x228e45c88c1116e 0x165e2cb85991429 0xdac2da88571145 0x18f44e688ab0426))))) (q (q (q (q (w 0x11fc45f86670ce6 0x215e07c862d0cde 0xcbc27687670e61 0xe5c0a08b9089db) (w 0x22b4454846b0732 0x22ac4df8a990886 0x151c5d386828ecf 0x1d9c4c287d91147)) (q (w 0x19844588b550c8a 0x19cc31088ab0a36 0x180442b86351182 0x19bc45c847f116e) (w 0xe7a3b3c0f90c5a 0x26143a848578e72 0x273e4cb860e931b 0x22fa4e9c7bd0c1d))) (q (q (w 0x19745bf489f913e 0x18d446086a91176 0x1cc244fc66f113e 0x2b161978a9f8d7e) (w 0x3e607c889f0ecd 0x3e23b3c4b51761 0x1fbc37840f98ce2 0x227e2fa8b368fdf)) (q (w 0x130256cc16903b1 0x137c26c8b6580ea 0x186c15685f8974f 0x10643614bab8c2a) (w 0x1a145018532976f 0x11a2501c41502ee 0x1bbc3424bb9885a 0x2aa44d987da8ddf)))) (q (q (q (w 0x19f42668547142e 0x2f2607984f69553 0x11725ecc0730515 0x263422f49d393a6) (w 0x2f860f68b6c97bb 0x27025f1c4ad142d 0x25f432d4be5849a 0xb8c2c8897d88be)) (q (w 0x21da5f3c6190c2a 0x2fa600a80170022 0x11a41ed83d5062e 0x8642c64beb88ce) (w 0x69a5f6c4810b22 0x5bc5b04bef801e 0xe7412c805497e3 0x4cc52083cd0152))) (q (q (w 0x2f8c55384dd1752 0x2a9a12cc4cd01f2 0x2dfa5f9c1450266 0x22ec4bd83a1163e) (w 0xcfc2ee87850732 0x20e40d38a030a66 0x22e4296854704b2 0x22fc33388c10cde)) (q (w 0x1c44df88ad0d3a 0x2fcc0eb816903b6 0x11fc45584431152 0x1f6a12cc6731532) (w 0x22ec56187858bba 0x2f240b347db9172 0x10e41af83690c56 0xc7c347846100aa))))))) (q (q (q (q (q (q (w 0x2fac2d3857f062e 0x2ea43ed8b7f0c32 0x2f8c4d98aa709b2 0x964337852d01f2) (w 0x20e420a84cd09a6 0x19cc455847f0a8e 0x94a58fc6671182 0x5541cf89c10432)) (q (w 0x4040d6811101c6 0x22a428e881903d6 0x2e4c32189b30c9e 0x9e419486310ff2) (w 0x1644171831f0b7a 0x18641fa83f31146 0x1bb436687d916fe 0x29e40ca88bb0dca))) (q (q (w 0x14cc2f285dd0f16 0x22bc45a8b1f1406 0x19bc45c84c310ea 0x5dc2698259117e) (w 0x22ac2a38839082a 0x11fc33388c10ce6 0x27fc2e083f482ab 0x20e420a8b931552)) (q (w 0x1d341fa42538a8e 0x16ec2e188758d0a 0x5dc5f189b304a6 0x94e2a38839082a) (w 0x16f43d8864f1725 0x18641fa88a305c6 0x22ec3ad86cd0fb2 0x17743c58a79032a)))) (q (q (q (w 0x22fc1298a030a66 0x20e420a817709a6 0x55445642538a8e 0x22e423f80f904a6) (w 0x22ac33388c10cde 0xe620aac2590ce6 0xe5a129c33f0276 0xd7c31586650b02)) (q (w 0x13dc2a384390c6e 0x119c23582a904a6 0x22b4454851b079e 0x22ac54c89bf0886) (w 0x72c2e086ee84b3 0x160620a81df0fba 0x2dfa377c3cf04a5 0x257c22e48a38b46))) (q (q (w 0x1fe40f586ef115a 0x160442c80a9163a 0x1d6c0bb84dd0116 0x10542ee86850fc6) (w 0x177432488a91406 0x105445188bb0fb6 0x151c40c88b11072 0x22e4293851b099a)) (q (w 0xca44c845819182 0x55412c85808ddf 0x14b433386731156 0x55623f80f90cde) (w 0xe5a12cc5dd139d 0x19c4459458184aa 0x13cc28b415582aa 0x124426f8b1d027a))))) (q (q (q (q (w 0x22cc5aa855110b2 0x55607c81550ce2 0x22ec35388a3117d 0x19bc50c8bcb1182) (w 0x72207cc15501f2 0x11a20aac99f0d96 0x1fe617187db880a 0x119a41cc75b08b5)) (q (w 0x263422d48b58742 0x224e4498a9892bf 0x22aa4c8c0f91179 0x125c26f48939126) (w 0x1d62608075001a 0x21da4d9c11902a9 0x7fa4e7c1410276 0xca44d24aa9806a))) (q (q (w 0x4640f28a2e934b 0x2c7e05181da945f 0x2eba5e5c1e516c1 0x5040ed4baf84c2) (w 0x2fce26386c097d7 0x28525fac11103b5 0xc922f4c5e90bce 0x2fde23584670552)) (q (w 0x11a25fcc40508cd 0x2ff618b8bfb8846 0x2d62305c9970c15 0x27e6351841b13f2) (w 0x119a5acc16f0a61 0xb8c2344bff879a 0xaa412f83249803 0x29041e6846708d6)))) (q (q (q (w 0x301601b85169807 0x11fa603c5910c29 0x199c45e454b8a96 0x302e2ee867e9813) (w 0x11a23d7c7af0bd5 0x19bc45e4c0d863e 0x304633888bc981f 0x22e2609c42917d1)) (q (w 0x1b0c3d048b9981e 0x163c2518588982b 0x30661af8344982f 0x117a60dc4a713b9) (w 0x3d41cc4c1d8ea2 0x30862538baa983f 0x308e206898d13e1 0x1be2612c5db0c39))) (q (q (w 0xbfc22c4c278232 0x18c431785e90776 0x22f2614c6850d06 0x16945d54c2b8ce6) (w 0xcf41cb4c2d88fa 0x30c636187c8985f 0x9f2619c31f08d5 0x119238cc7030e32)) (q (w 0x22c0ec4c35879e 0x161c01e823c986f 0xd741a34c398b12 0x8ec61dc39f073a) (w 0x16b423f4c3d8282 0x147e28f847e987f 0x11aa294c52908fd 0x17c430a4c4187be)))))) (q (q (q (q (q (w 0x3116206845a9887 0x1992623c40d13e1 0x9ea624c6390792 0xe7a13dc6bb0e2e) (w 0xdac31d47178676 0x313615183209897 0x722567cacf0d05 0x108c2324c4f822e)) (q (w 0x155c38486ba98a3 0x314e05481d88aaf 0x315626c84a11761 0x315e05280a110ed) (w 0x1db6529876d0965 0x294e2d785a3156d 0x2e1262cc07309b9 0x10ac5f44c5b827e))) (q (q (w 0x49c0e64c5d885e 0x31861a589c098bf 0x119a631c4ad09b9 0x1f1c3194c65879e) (w 0x16442c647c78ec6 0x267c3c4853298cf 0x31ae04584dc98d3 0x1372618cc310c65)) (q (w 0x12dc26e4c6d897e 0x31c6267861498df 0x1362639c5a3142e 0x11f45e64c75896e) (w 0x285c5b284de979b 0x1e40ec4b658922 0x2dda63cc4e118ef 0x122c5d34c7b824e)))) (q (q (q (w 0x1fc263fc47d18fb 0xc5c30c47f1899e 0x186415884689903 0x2eaa642c3171907) (w 0x1fc459b4c7198e2 0x1382643cbb10fe3 0x128c5d54c89895a 0x11f4338866f174e)) (q (w 0x3236240850c9917 0x1382647c0cf00a9 0x8ec5df4c91892a 0x3dc0778b84977f) (w 0x161c25389929927 0x325612a823c9327 0x325e2d583d10cc9 0xd6622d83590cad))) (q (q (w 0x22aa247c48f09bd 0x303c5d346579856 0x75a64cc5430942 0x32644c84c9b8276) (w 0x1e041fa4c998a8e 0x12843378ba68f03 0x11f464c854c993b 0x22f433888bd01f2)) (q (w 0x327e2508ba69933 0x2e9a650c329072d 0x306e23e84a11836 0x119a604cc091931) (w 0x148c50c4c9998ba 0x329608b8a349947 0x1852653c6cd07e9 0x3152654c47f09a6))))) (q (q (q (q (w 0x1992655c4d317b6 0xdac3324cad8c76 0x32c609981da995f 0x2a62659c0a903b5) (w 0x9842db4cb59856 0x18bc2f44cb7894e 0x5dc2984cb98c62 0x32f60c38a3c9977)) (q (w 0x236265fc3bd11ad 0x10543424cc18836 0x331613482dc9987 0x17a2663c49309bd) (w 0x2d0a664c59b0b3a 0x62465e4b438bf6 0x332e5cc8c46997b 0x1372666c0e71381))) (q (q (w 0x105c22d4ccf8162 0xd543414cd1876a 0x1aea669c41708b6 0x311a66ac2e505d6) (w 0x11fa66bc40d15f6 0xecc22d4cd98a8e 0xbac1044cdb880e 0x12dc4bb4cdd85ca)) (q (w 0x5c00a8a3c99bf 0x1514660883a99c3 0x1f4446a4cc18a8e 0xd41698c9499c7) (w 0x12842538ce2992b 0x19c45d34ce3919e 0x11f42c38ce30ac2 0x338e46784a1094e)))) (q (q (q (w 0x129c26c85cd0c29 0x23442fe88d30942 0x2e12671cce30c02 0x446704ce589e6) (w 0x566082815899c3 0x2362673c66f11a9 0xc4c16e4ce98cd2 0x33b633888d499d7)) (q (w 0x2c42704cef9196 0x2c4c12082e099e3 0x33ce67388d09627 0x33d616f8af305c1) (w 0x23144b58cc115d1 0xc440b781e10396 0x20ec04587fb05c6 0x151c26e89770c32))) (q (q (w 0x134c2668b5110b6 0x1a7c350869308fe 0x234c30188a919c6 0x232c67388d10bf6) (w 0xa3416c4ae999da 0x235433388d89983 0x2a5e08c8a9699c7 0xb7a676cc430a75)) (q (w 0x8bc2c44cf78626 0x33ee0c581d899f3 0x141a67ec0b909bd 0x28f253dc53514f6) (w 0x2ee267fc19b032e 0x151c5bc4d01862a 0x341621484669a07 0x34c06a825f0061))))))))) (q (q (q (q (q (q (q (q (w 0x10b42148ce09a0f 0xbcc2c9897c9a13 0x99c2558b8292fb 0x96c12044ab81b2) (w 0x343611782d89a17 0x343e211842119c1 0x2352688c4d3166d 0x5dc3e54d138ce6)) (q (w 0x30b4451852a9a2b 0x3bc5a28a3c9a2f 0xf541ed8ce09a33 0x5bc2a881ca9a37) (w 0x1f2c3a68b269a3b 0x29426d4d1f882a 0x8641664d218926 0xcc1014d238e52))) (q (q (w 0xc1c30c4d2581e2 0x2bee57d89f09a4f 0x80a516ca2d08bd 0x1dc67a4d2981e2) (w 0xa4c56f4d2b85c2 0x34be11b839c9a5b 0xb82698c6711241 0x331a699c20103fe)) (q (w 0x19bc4974d358172 0x124403d8b129a6f 0x28b269cc4df09ba 0x2bc63c4a2d8752) (w 0x163c12d823c98f3 0x2bdc1fa4d3b8b0e 0x102c0f789f09a7b 0x350605a8bea9a7f)))) (q (q (q (w 0xfc26a1c0b50fcd 0x4f40eb4af795ee 0x351e253858c9a8b 0x34ea6a4c4910b1d) (w 0xd1c1cc4d4b8922 0x30ec55b821304ae 0x345420a8b9e9a9b 0x87456f4b9f8d2a)) (q (w 0x34dc495421d844a 0x353e17a87fc844b 0x3546337855f0bb1 0xb226a9c7290591) (w 0x158c56f498f931e 0x12b42e54d5588e6 0x3566248858c9aaf 0x30ea6adc26915f9))) (q (q (w 0x163a6a6cd4d006a 0x11726aec035006e 0x27aa6afc2f1081a 0x5326b0c1410276) (w 0x32826b1c00d0026 0x1b3416483f10432 0x5046944ca18e52 0x163a6b2c39d072e)) (q (w 0x128c26f4d678ac2 0x168c2c44d699756 0x84412a8afe9ad7 0xe5c0a08ab70426) (w 0x103c1f84aff8732 0x28b26b6c4430656 0x1a6c3518695023a 0x4c44474a2d83e2))))) (q (q (q (q (w 0x22c0ed4d6f825a 0x1d444bf82cd1ae3 0x21140f7841b08ba 0x286c4998d6f1a06) (w 0x1a8c34a8a2d104a 0x35ce2a789fb0d3e 0x35d60548d6f03b5 0x76407786b5111d)) (q (w 0x20140548cb313f6 0x35ce2a789fb1ae6 0x35c26f82670061 0x2d6c0548d750c36) (w 0xb8c17882f3100a 0xc62a789fb1ae6 0x137c01d80ef0e69 0x99e4fd81db03b2))) (q (q (w 0x19945ed826117ed 0x1f2c4954d7388d6 0x75c5a3866f02d2 0x2a9c6b78a63125e) (w 0x11fc2a388451ae6 0x2a415a84a1092e 0x176c13380b5143e 0x1014341862d0d0a)) (q (w 0x27ec233868b1266 0x34dc5d3468b8d2a 0x27fc526868b16d6 0x99c04582cd0e42) (w 0x11ac171869f0d46 0xc62a7803111ea 0x2d1a345c5d30981 0x187c2c44d778ce6)))) (q (q (q (w 0x134c6b98c4b0cba 0x328c23380a90a76 0xec447a893104ce 0x152625c9fb0752) (w 0x3ac21c81670426 0x119c23581d70552 0x149449883ab11ea 0x35d4531800f0a4e)) (q (w 0x209450d8d6f1a06 0x2a42625c9fb1896 0x35e626e84df091a 0x1545ad825f0c31) (w 0x3ac49581671a3e 0x1a540eb866f02d2 0x298c5a38a191266 0x2a46b7892f13f6))) (q (q (w 0x2d4c6a187351af2 0x134c4fd80310446 0x153c23f8547108a 0x1054363822481d7) (w 0x2e840c8422585ea 0x19743068d730f82 0x15842ee85890b22 0x2d1c33b86731256)) (q (w 0x2f6c5ad82f5044a 0x3ac5ab852b03d6 0x24cc2a384d3108a 0x1a8c34a8a1908fe) (w 0xad410c8c4b0d3e 0x35e405488050116 0x88c5a98d430e6a 0x3ae2a789fb0062)))))) (q (q (q (q (q (w 0x3ac32ec48d1a8d 0xc41118b530432 0x2d1c339892e8063 0x4ec2df839881d7) (w 0x76a625c9fb1743 0x223c05a8d478072 0xc44658d651896 0x1cd2018c54f13f6)) (q (w 0x1cd2625c011002e 0x35ce4fd81410276 0x215a625c2b11895 0x75c07a8031056a) (w 0x76c05a854f143e 0x286242bc9fb1ae6 0x15842c38d79891a 0x24ac3e58a050cce))) (q (q (w 0x24c432d85911a6e 0x1d4469f88f5079e 0x1c8c4bf89ff12f6 0x1a8c34a82cd0e42) (w 0x22c1d0869b0d3e 0x2d1c054880502d2 0x8640c3884514d2 0x75c07a8857073e)) (q (w 0x76c05a854f143e 0x215e01889fb1ae6 0xf142348c4b0c31 0xbc417a88f516b6) (w 0xe7c12b885705c6 0x287c0eb80f50062 0x76c0548805016a 0x215e2a789fb1ae6)))) (q (q (q (w 0x24bc13a866f1255 0x211420581ef15de 0x287c5348187168e 0x76c0eb808b016a) (w 0x27ec34f86a30d2a 0x9d40754a6985e2 0x12543398d6681d7 0x3bc66b888f168e)) (q (w 0xb2c04581d902d2 0x25fc69b892b01d6 0x117c4998b530ea2 0x7c465182190446) (w 0x35bc5ab83e1145a 0x1a8c34a82f114d2 0xe842a789fb0d3e 0x64442b8a290062))) (q (q (w 0x135468384da81d7 0x35d41f0853b099a 0x27ec07588050152 0x3ae42b80310a9e) (w 0xf864fd80a904cd 0x35da516c54f1a6d 0x198c61c8561044a 0x89615a854f07ba)) (q (w 0x75c5a381691a3d 0x8945538d6f14c6 0x153423e8b6b092e 0x2d450f8695108a) (w 0x99c0458a2d1256 0x27ec07583e1100a 0x153c499803110ae 0x4442468242844b))))) (q (q (q (q (w 0x2de429d847f174e 0x8940c3854703ae 0x287c15a860705ea 0x20141338a2d016a) (w 0x28a44fd854f07c2 0x320400b422590ae 0x14ac23f83d509a6 0x2dfc33184a704ca)) (q (w 0x2d450f822516b6 0x3ac2a78267145a 0x2862018c03113f6 0xc42a280eb993e) (w 0x128c24b4031945a 0x90e5a281d8844b 0x27ec0188267815e 0xf86370815a8063))) (q (q (w 0x125a42bcd070d91 0x6240ec4a1f8942 0x358c54e84969453 0x76c0068c7900ee) (w 0xec4474a2d83b2 0x76407784df168a 0x27ec2a78a1d03b6 0x100417040318062)) (q (w 0x5cc07e81ac8803 0x5ce2d6861481fb 0x26064c08a6b1189 0x2876226844910b5) (w 0x29a609386490a15 0x2132535caf51811 0x2bd6474886d02da 0x1c1a5a9c6b112ad)))) (q (q (q (w 0x312e2068b199632 0x3206406830f11fd 0x34de00a80110edd 0x359e18483030021) (w 0x35be16c82a50519 0x111c43d8a451a35 0xb626bac3cd0896 0x7fc00a80110402)) (q (w 0x282a6bbc0150022 0x2fa26bdc0150022 0x338400b84491aee 0x35f61ea83db079a) (w 0x76a6bfc4431415 0x28f26c0c1310166 0x27f442d4d7f9afe 0x2f5e2248bd693fb))) (q (q (w 0x2f5c43d84451151 0x29544fe487b879a 0x108c152887b1aea 0x21ee6be8469079a) (w 0xb7416c80711551 0x35d62258d129553 0x111c4614d7d954a 0x5c6bd4d838896)) (q (w 0x346c18188a89b0b 0x346e1e68443088a 0xb4405682030805 0x361e5318d8103b2) (w 0x66c6c4c0b91a65 0x361e5318d871b02 0x359c00a80170ed1 0xc0c670844b1b0e))))))) (q (q (q (q (q (q (w 0x11841ed83d5079a 0x361e43d8d1b10fe 0xd1250eca1d172d 0x27125cbc4030ce6) (w 0x2e5c0cd88770262 0x2fa41518a63143a 0x112468949c5943a 0x346c43f8d87138a)) (q (w 0xf541e6887b08c2 0x360c4fe487b87b6 0x271600b8d7690ff 0x27f600880150ed1) (w 0x27f250ecaa510b9 0x28dc50e49fd802e 0x5c5044d1b90f6 0x8fa6bbc011002a))) (q (q (w 0x346c220887b146e 0x361e0598a089a37 0x83a6c5c3fd05b1 0x8fa6c6c0ad0166) (w 0x363e43d88c50886 0x21ec6c7833f11fd 0x363c68d8133073e 0x361e0568d869b23)) (q (w 0x111446d8a6d11fd 0x36440ed8d87115a 0x346c536cd8f0266 0x3dc6c34d8f90f6) (w 0x236a6c8c1d703b6 0x36041204d938ce6 0x21ec68d8d959302 0x18aa6cbcd8f04ae)))) (q (q (q (w 0x22b46c88d99939a 0x23fc33988db088a 0xe3468d81330c96 0x16e42ae8d8f1b2e) (w 0x2ada6c8c67d10f6 0x76c5838d978172 0x365e01a8d969b37 0x364448083d31b29)) (q (w 0x21ec68d8d8f04ae 0x65c0cd8a089b1f 0x8e422189aa9b23 0x236a4d5c981118a) (w 0x8ec4568d91088a 0x364446d4d95846e 0x260446282390886 0x26ac6c749819b2a))) (q (q (w 0x111411f49ab90f6 0x21ec4d58237115a 0x269c46d49ab9b1e 0xfe24a803e934f) (w 0x346c43d89ab14d9 0x26ac55688fa9357 0x156c2c449ab90f6 0x97412b82d894db)) (q (w 0x21ec4d586c49b1f 0x10fc61589be8d8b 0x344c461487b8d8a 0x1b1421e843b1357) (w 0x97412b82d68d8b 0x346c65886c485af 0x1b1643d8d1b0172 0x76a277c4ef034d))))) (q (q (q (q (w 0x2e146cb487b828a 0x3dc1cf825710f6 0x30ae0a28a6701ea 0x514615807103b5) (w 0x269e4df89a69857 0x75a4dfc4a70b69 0x35ea615c1451856 0x2c1c6154d13885a)) (q (w 0xd40ed4c2b828a 0x35ee15284689a37 0xb5c1708b4b0481 0x50c6bf807700f2) (w 0x22a40ed81d9027a 0x27b42218c2b088a 0xb5e6158443088a 0x23aa6bfc11b0201))) (q (q (w 0x186a6c8c8ef0cce 0x1e5410b4d958622 0x2a1c59c4d978d86 0xb5c61588c317ae) (w 0x2f5e28c8a1885af 0x3512615c1871a89 0x5145334d45832e 0x367e11a839e9b3b)) (q (w 0x36861eb83dd0021 0xb446d1c3fd08d1 0x50c0cd8d329b4b 0xb5c6a281db03b2) (w 0x19cc27c4da78172 0x50c0ed80370a2e 0x28f201bc6791a8a 0x21de6ce88770892)))) (q (q (q (w 0x235201bc03705ad 0x36a633988bd0892 0x21dc0cd81d7028a 0x369c16b8d45006e) (w 0x7646928402806f 0x100c0788b9685af 0x369e386879c90ef 0x4c4027810f02cd)) (q (w 0x43e2108466809f 0x36a4699819b03b1 0x36b605c8da89b57 0x5c21083390805) (w 0x36be16883030612 0x7621fec3fd1b1d 0x13540444db1832e 0x36b40ec4089837e))) (q (q (w 0x76c01c84009b5b 0x10066d480b31b5a 0x36b420081d11b55 0x36ae05c81da8803) (w 0x5a200c4011b52 0x36b6210846b04ae 0x23fa6d8cdb10801 0x36ce33988d5087a)) (q (w 0xb626dac47d0a99 0xb5c2118daf1b5a 0x36cc6d48db10026 0x3694200819703ae) (w 0xb5e6d48db11b66 0x21aa200c3dd08d5 0xb5c5524da58bba 0x8e416f42d79aea)))))) (q (q (q (q (q (w 0x19cc2b085889b5b 0xe416f4daf8cee 0x18fc4c24db18066 0xc3418389fc9b67) (w 0x302411b88689b6f 0x2f426dcc6030c02 0x36ee3328bd1894e 0x17fc3084dbd8c76)) (q (w 0x28405287689b7f 0xb7c039828c9b83 0x97412b82111b1e 0x370e2c9860c84af) (w 0x21ba6e2c60505e6 0x1ca43bf4dc78cce 0x372e2d188689b93 0xe7405880b71a51))) (q (q (w 0x11aa6e6c2df072e 0x374651b8dcf879e 0x182e35485dd0c15 0x9946e9c4a70b6d) (w 0x81c1974dd58cc6 0x1afc38887310456 0xfc41fa802501ce 0x25fc4c482c90596)) (q (w 0x9d430184590ea2 0xb2c02f83f4840f 0x1d446ebc97f1312 0x9d43018459040e) (w 0x9d43018dd6840f 0x376613a85c69baf 0x1f4625384a10fa1 0x11fa6edc5ab0b11)))) (q (q (q (w 0x10da6eec5f10b4a 0x2e9a21ac435042a 0x10de5d88497099a 0x31a26efc3cf072d) (w 0x2c42634c44502ee 0xac430c4de18172 0x37961e5846a9bc7 0x4ec38f4de78612)) (q (w 0x37a621d88fe8e3f 0x177450184ad16a1 0x19c433788f511f6 0x28dc21d86a30d2e) (w 0x10ec48188fd11fe 0x37ac183861a9bd7 0x6640ce81fe9bd7 0x37be223886e9bdb))) (q (q (w 0x37c6181842f08c9 0xd1a039c07305b1 0x37ce1ce839701e2 0x27f26fac66f10dd) (w 0x34e26fbc42d0852 0x1cc16f4d398162 0x37e623e8b7880e7 0x216c52e86471b95)) (q (w 0x37cc1fd83969b97 0x37f60cb8a669bf7 0x13726b4c47d1ad1 0x186a6ffc47d0982) (w 0x77c6274e018b5e 0x1dc638d8770989f 0x1c3423d80070455 0x92c2d0879d0f3e))))) (q (q (q (q (w 0xf7c5ca447b8aca 0x17f46d987cc8f3b 0x2a44655479f9306 0xc7418b8ce09307) (w 0xc5418d8ce0972b 0x26ee30189ba9957 0x28f26d9c5191691 0xc2701c12d0262)) (q (w 0x144c5e440318a02 0x35d66ba8d828a27 0x358262bc0ab18ad 0x2a46e04d61828a) (w 0x37060998e029b07 0x2f4a623c6ab188d 0x1aa45a14bd38aa2 0x271e00b89c69687))) (q (q (w 0x29a2593c6a9164d 0x4c458f4a698aa6 0x367e0a38d9e9c07 0x26c25acc55116b1) (w 0x77c5f849b18aa2 0x33463538cd097e3 0x317a66dc43b19b5 0x7f46aa4c5f8aa6)) (q (w 0x37163568dc49aab 0x1f1a61ec00f1879 0x11bc3b647c78ad2 0x335e21d8cd68edb) (w 0x347a69cc00d1a71 0x10fc6af4d1f8d52 0x13e109804e9abf 0x1e6a3cfc6ad0f3d)))) (q (q (q (w 0x11f43b3479b801a 0x27e635489f88ecf 0x2b3a517c553145d 0x159c2f44acf8d56) (w 0x29ee2a78a7a8bd3 0x334a664c5651991 0x159c65c4cd38d56 0x2bbe21f8aee9973)) (q (w 0x312a611c43b1845 0x7dc10e4c4b8876 0x165e2b28596843b 0x182a54bc553152d) (w 0x10fc4be460b8bf6 0x2f9e3578be692fb 0x2df2650c4451941 0x3c0a74b7d8d5e))) (q (q (w 0x111c4d8414b8296 0x26c62258c5e829f 0x335a62fc6031bb1 0x1aac6af4cd78d56) (w 0x13e007804e9abf 0x308a517c641145d 0x1aac6254c238d56 0x25f6358897c9897)) (q (w 0x26a6ecc40b0fc9 0x301204dc6b90daa 0x106c56746b98066 0x61c04446d591de) (w 0x22600984290212 0x4261eb8caf08cd 0x2fba602c48109bd 0x175c5794bef801a)))))))) (q (q (q (q (q (q (q (w 0xb7c579c2e100f6 0xfa422288a909ba 0x160c6854e058886 0x34640ec4e07807a) (w 0x381426f803d03b6 0x27b422183e910fe 0x110c22283e910fe 0xac44e28be88887)) (q (w 0xa9c1464d198c32 0x2712702c2d900e6 0x17e2704c3cb078a 0x10ec5564e0b88fa) (w 0x18ac07b81dc955b 0xf9c30b865f1c1b 0x4ec129833f0d8a 0x157410a82a711fe))) (q (q (w 0xb7411b822d051a 0xfa44d3843b05be 0x2ab42218a370026 0x28dc1f489a70172) (w 0xe6407a8a6e955b 0x282403d8b509c1f 0x361c16f82dd046a 0xfa451b89a7155a)) (q (w 0x76a556c4430876 0xf145f44e118722 0x11a42168e138796 0x3c55b4e1588d6) (w 0xd7c6fd8347868e 0xa0c31285609c2f 0x1e5c1e58d189c33 0x111468cc46b08d2)))) (q (q (q (w 0x18aa556caad0886 0xe7270dc62d09ce 0x382c2da4e1d8066 0x37466e884429c17) (w 0x373c4d38de10865 0x110c1f4863506d6 0xf4400b44339ba2 0x35946c382a50792)) (q (w 0x8dc16f82d900e6 0x388633888f49c3f 0xb7c0ed83911b75 0x38960c38c9a9c47) (w 0x199c21a8e231b0e 0x10ec1f489a71c3e 0x10cc6e88443155a 0x387e11b8dba8867))) (q (q (w 0x10ce2218dcf0865 0x282431b82811aed 0xb7411682351c3e 0x388e1298d8705be) (w 0x30d41f489a71c22 0x10ec5568dd10866 0x61c0eb4e118886 0x361c6f5883f1c4f)) (q (w 0xf246bb83911c22 0x388c32f863507a2 0x10cc61a83e9134e 0x10ec2218aad1ba2) (w 0x4ec19f839e8c6b 0x269a32fc2df1b0e 0x28226f5c3e90172 0xa0c140855d1c1a))))) (q (q (q (q (w 0xe4431a8deb05ba 0xf241e88d77071a 0x8dc11a8aad1c46 0xfa44d38dd10cbe) (w 0x10ec2218433186a 0x10ce6ff8496871b 0x1ec26e463599fa 0x373c1c68de88cbf)) (q (w 0x111445e438d8886 0x37a600a81fe9ba3 0x80a6f5ce1f0739 0xb7c16e823500ee) (w 0x33f2706c0f51b0e 0x1f344b4857b0902 0xe8447c85930cb6 0xe7c1cc82191302))) (q (q (w 0x2404350869d0d2e 0xe3455688fd1c1a 0x110c51b83e9134e 0x1dc55449818876) (w 0x50409d8a091553 0x269c51b84431302 0x1dea4c0c43b07d2 0x1dee35186a10d3a)) (q (w 0x164c3bd84810d9d 0x86411b807b11f2 0x361c50482df05ba 0x5040a2813b11e6) (w 0x269c51b84430222 0x10ec47e890107d2 0x28da4d3c38d155a 0x26064c089a703ae)))) (q (q (q (w 0x16da2eac5d50ac1 0x38222dbc589182e 0xe7c1e585b71c32 0x26041c68aad073a) (w 0x2a6a4d3c2d90886 0x143454dc5910902 0x1e9c4bd87790cb6 0x199c43985dd0b8e)) (q (w 0xa0c2aa856110d6 0x21c44fe88630b6e 0xe841e583c510da 0x8041cb813b027e) (w 0x269c08880331a52 0xb7c16c807304d2 0x1a8c350869d0d2e 0xe345568443088e))) (q (q (w 0x34941cb49a79302 0x15741418e09073a 0x349603982d905be 0x18f26c3c0b70401) (w 0xe7c079862b0cce 0x37341e28d87067e 0x1cc16c82df071a 0x110c4c089a71a4a)) (q (w 0xb7c05c8dee8c7b 0x36d4548463d8c7a 0x13646fb842f0a6e 0x26041e289fd08d2) (w 0x25a42bd8481045a 0x86434b865b0f9a 0x21c42c986a10d3a 0x21a4556886d071a)))))) (q (q (q (q (q (w 0x111c221863d046e 0x26045d6898108d6 0x25242c9895c871b 0x269e23589808d43) (w 0xe4411682371b35 0xe34221863d134e 0x18f63388930871b 0x36d24d3c13303ad)) (q (w 0x19f470a89911822 0x11141c689810886 0x57406481b09303 0x5763338dd08193) (w 0xe344c088c1071a 0x16408041b1888a 0x260660a85a0871b 0x37ca556c445181d))) (q (q (w 0x304612a8bad8cce 0x110c0d88c5d0856 0x10ec45683e908ce 0x8cc6094c15888a) (w 0x1284338858d1b6a 0x304e709846701f2 0x161c33d84a11691 0x30541f48c130ac2)) (q (w 0x110c21d88ad1c26 0x9546fd4c13888a 0x11146078c1298bb 0x349612a8df29827) (w 0x22f26c3c6750a99 0x303c68b4d9b866e 0x129c036879a981f 0x10e268bcc13144a)))) (q (q (q (w 0x6c423382a9182a 0x111421d88ad07d2 0x224c64c8c0e982b 0x119c1af83990266) (w 0x22b460a82130886 0xfa454c84450876 0x224c68b83249127 0xd7c1cc89cf0266)) (q (w 0x3054109821508ce 0x22b41f48a990362 0x224e22184450876 0x13644c985370d15) (w 0x2a9c4c884a118f2 0xf3c7098037062e 0x2a640d888930d8a 0x110c21d88ad07d2))) (q (q (w 0x984609468b888a 0x341423382a917d2 0x10ec456868b0362 0x2ab45d34893888a) (w 0x26442a1848d139f 0x1b141e78037154e 0x2a6434584431126 0x111421d88ad07d2)) (q (w 0x119c1af8afe8d17 0x366c57f48939932 0xc745f48d050d16 0x6c422183171c26) (w 0x10ec45683e91532 0x123a0aec15d088a 0x3414449448f816a 0x3044449c213078a))))) (q (q (q (q (w 0x2a6421d88ad0d16 0xfa422284430362 0x120e241875e955b 0x37cc07c8aad1b69) (w 0x22b4345889304aa 0x110c0d88a990876 0x2fa207cc44507d2 0x1a2c44980f915ba)) (q (w 0x6c454c843b115a 0x3e61f484450886 0x3594556c1890ded 0x119c1548be904aa) (w 0x22b4345889301f2 0x110c0d88a990876 0x273a07cc3e9088a 0xdc55389910942))) (q (q (w 0x110c07c86c5079e 0x10ec45683e91532 0x326c58e40f9888a 0xaa421c818d1716) (w 0x636233866b1126 0x150446089d51171 0x6341d083cf117e 0x110c0ae88bb01f2)) (q (w 0xfa454c81b105c6 0x1a2c45b843b115a 0x8d40ff40f9888a 0x504699415d9aca) (w 0x2e40ed818d8276 0x2d4221dc0f90886 0x3e405681d900f2 0x29c0ed443b8876)))) (q (q (q (w 0x2dc0588768888b 0xf1454684668d17 0xc2418189fd1127 0x22e605b86b4916f) (w 0xb4c0588d29072d 0xf1445c8a1f09be 0x22dc184830313fa 0x110c0d880f9146e)) (q (w 0xcdc43748b7888e 0xf1428088b70732 0x110c184830313fa 0x10ec07c81b1146e) (w 0x12e459c48b7888e 0x8d43b489cf89ba 0xf141ce8a5105a6 0x2946184830313fa))) (q (q (w 0x4fc345851509bd 0x28dc45b886314a2 0x6c422184470876 0x10ac23340f981f2) (w 0x25142c989588363 0x5400b8d328877 0x110e18183091ace 0x359c00a80170ed5)) (q (w 0xf14223c3090606 0x5c3c748b791f2 0xf3c51bc011002a 0x294612e8303078a) (w 0x383a56ec13b183d 0x2bfe05c815d031a 0x76258ec1451b55 0x32e43424be9833a))))))) (q (q (q (q (q (q (w 0xe62608c683181f 0x3e450e4c13806e 0x30566c58a72943b 0x382243fcd7d10fd) (w 0x11ac2348d751bc6 0x19c44654c1f8622 0x307e60f8a1c9933 0x22f268bc67111d5)) (q (w 0x2a64339886f089a 0x4e41cc4c1f983e 0x359e2a38b388273 0x8222f4c4e50bd1) (w 0x5c69b4d7d883e 0x34dc1818bfa9a6f 0x32d41e283cb0ce6 0x5400b820497f7))) (q (q (w 0x8dc2db4cb58022 0xcce19989c69b17 0x546cdc01703fd 0x31461818c509ba3) (w 0x32426f7c29304f5 0x63c2014c91816e 0x9fc16c4e09884a 0x383e339885c9c1b)) (q (w 0x3872708c6311429 0x149c0a44e13806a 0xbd43fb4e158a36 0x382e705861a9c33) (w 0xe5a70ec13f0731 0xc7430c4e23846e 0x38ae337886a9c53 0x16ac6564e2d90de)))) (q (q (q (w 0xf7433245ab87ba 0x38bc1eb8cb49c5f 0xf4465a4e2f8cca 0x34f41654e318792) (w 0x1b1c4148d5104d2 0xbd440e841502ee 0x20ac3a187f31a8a 0x2cdc04580af0152)) (q (w 0x1a7c3518ba909ba 0x20545a88819142e 0x134c2a388130aa2 0x2d5c28c8b391522) (w 0x88c52146c7904a 0xbd4306881b0f82 0x1fcc2c985dd1936 0x2a440c882b0e86))) (q (q (w 0x14e425e808b016a 0x315426f8cfd16fe 0x1a8c353867d104e 0x20a42a988150d3e) (w 0x285a25ec82316be 0x14dc26c45399676 0x206623f848d0a6f 0x14e45ab8a438a7e)) (q (w 0x129c25e882e96bf 0x11fc5af853b0942 0x2ce42a088310a7e 0x146c5ab44bd8a7e) (w 0x1b1e25e86c7097a 0x2d5c3638bd71061 0x5c3a144bd897a 0x62363c011002a))))) (q (q (q (q (w 0x2d5e00b80150022 0x80600b80110401 0x2d7e30286031281 0x53c719c16d1089) (w 0x11244614e358396 0x6047194e3781f2 0x49c08b88229c67 0x230c13a88d09c73)) (q (w 0x5dc0c088329c77 0x38fe0b7883c9c7b 0x207442e811911bd 0x206c08c88c89c83) (w 0x26840a74e439c72 0x1daa722c0f90596 0x391e00a80170022 0x3912344c6890c29))) (q (q (w 0x354c3834e45812a 0x3e435486a49aa7 0x392e09383889c93 0x2e6a726c16d189d) (w 0xcc0eb4b9b81f2 0x3946179845c9c9f 0x394e1d481e708b5 0x16862b8824b0b41)) (q (w 0x267c1fa82c30711 0x1bcc36589ff13ea 0x110450e42c38de2 0x395e2268a1c9cab) (w 0xcbc31987330f91 0x1924490473386a2 0x2c944b088fc8f93 0x234411189409cb3)))) (q (q (q (w 0x23ea72dc2cd1376 0x2e6272ec9510f62 0x317a5ccc7b10d56 0x340c4214e5f8bba) (w 0x2f72731c51d1cc3 0x11a25eec3ab0c86 0x1cc6b24e65861e 0x39a618a84689ccf)) (q (w 0x16da3c0c7810a65 0x2540e54e6b8432 0x9d47224e6d8302 0x35840eb4e458c06) (w 0x39c60998daa9cdf 0x2eda2abc6310aad 0x6244f54bb7882e 0x2bdc1644e739b02))) (q (q (w 0x39d63c9821695ef 0x39de34086311b2d 0xb2416580250455 0x39ee0538cfa9cf3) (w 0x1a020c7c18f13d5 0x298273ec60d0ca6 0x1c3473c4e7f830e 0x2943f34e818d76)) (q (w 0x3a163eb8cf49d07 0x762743c08b18c5 0x19c448b4e89814e 0x171e58785c69d17) (w 0xb7212cc5fb04b1 0x2dc67a4e8d8162 0x3a460c48a249d1f 0x1aca749c0ad02b9)))))) (q (q (q (q (q (w 0x12ec5d4417d82fa 0x3a5e2d186649d2b 0x199429186190b65 0x376e1178dda9d33) (w 0x186a3d7c7030f5d 0x3a7648f8e9b9506 0x171c7244e9f8ad6 0x1c1a2e3c5fb0bba)) (q (w 0x12ec4fd4ca7994e 0x30b454889769d43 0x3982751c1e91006 0x3a964118e6183c6) (w 0x26143a88e5308b6 0x3a9e20686ab01f2 0x14ca752c1e71d49 0x26240ca83f50b86))) (q (q (w 0x3a6a754c18101f2 0x116c4f88a4905c6 0x246c7518ea90ea2 0x3e42fd8601123e) (w 0x23cc20686ab0cfa 0x149c4114e9b923a 0x2dda755ce531d47 0x26241f983811d4a)) (q (w 0x26dc755875112d6 0x1aac46480f91d4e 0x552753c181081a 0x3aae07c8b9b06e6) (w 0xdec1ba87ef16ed 0xea44118e611d56 0x27ec0c08e9b1d4e 0x3e4338866f122e)))) (q (q (q (w 0x23cc20686ab1192 0x1fbe46f892110c6 0x2c4c730c03d19f9 0x210a74dc26905c2) (w 0x7c40f788231cfe 0x2cc056880313d6 0x1dc4f54ea7814e 0x3ab61718e9e9d57)) (q (w 0x2e456c8e9b07e9 0x3a8a74dc0f91312 0x3abe5248ea38752 0x23cc35588c908b6) (w 0xb746d88eaa9d63 0x3abc3d84eab81de 0x76c0ec8eab05c6 0x3a6c3a88eb11d4e))) (q (q (w 0x23cc20688c901f2 0x1a042c28e1a9d37 0x170c2de82e10a6a 0x2b641fa84df04d2) (w 0x1d4c4c48195149a 0x103435580f90ea2 0x386e05c869f122e 0x116c4f88ead1491)) (q (w 0x1aac07c85fb1c36 0x386e48e88f3081a 0xb8410c8bf50711 0x261456c8afd04d2) (w 0x1aac22d87511456 0x14ca756c40d01f2 0xfd4758c6850b82 0x3ab434d8ad91d67))))) (q (q (q (q (w 0x26240ca8a4d0172 0x3e422d87510ea6 0x245c20686ab1192 0x23cc4648e1b1d5e) (w 0x3a6c337891d0ce2 0x208c73988429c37 0x76407781f103de 0x2e62739cea703b6)) (q (w 0x10d25ccc5dd081a 0x36041b689eb0312 0xea431b882302be 0x222c5cc83a11492) (w 0xc4c182830b123e 0x3aac1718e731006 0x3a9c0ed81d901de 0x2324337891d1c36))) (q (q (w 0x1fbc46f88f30cfa 0x10b4445415f9242 0x11a41ea8442886b 0x53c721808b08ce) (w 0x22c6624b9996ee 0x331607c81cb07ea 0x11ac21683db1115 0x22c16f4e1b88d2)) (q (w 0x3ab61ea84669d37 0x386e70d8eaf8852 0x1a1275ac21905b1 0x1f6475bc6190bb6) (w 0x247c18886931d52 0x1f6a754c91d0bf6 0x24742fd891f0622 0x1b346624ea99d52)))) (q (q (q (w 0x29345934eb99332 0x1e1635487849d77 0x208c721889b0c19 0xf5c33285270b22) (w 0x17743c289b70c6e 0x247c401888b0d52 0xc44184830f0606 0x10d23c2c0f905c6)) (q (w 0x226e23487970802 0x191c48d8b271d3d 0x2f0a74fc8c9136e 0x247c5e98b751916) (w 0x1c1c35386a91246 0x3ae43c587e31d3e 0x247433e80f90f0a 0x19c448b8ea90302))) (q (q (w 0x26dc38347858cde 0x247c44586a907ae 0x119c18883090606 0x10145cc899908d2) (w 0x245c4fd8ea90f0a 0x237c07c86710cde 0x2e66431815f0f0b 0x386c2358b1115a5)) (q (w 0xc0c4454bc388d2 0x3a7e70d8eaf0612 0x95c21ac4290869 0x3ad2754c46908d6) (w 0xe845698385054a 0x248275ac46908d6 0x2ac4014b999732 0x386c5e1884303c2)))))))))) (q (q (q (q (w 0x3ae650081ce9787 0x210a75ec0f907ea 0x7940f088231d5e 0xc3c18188031116) (w 0x5b453a4ebf8612 0x19f407c88431d6a 0x29d6234840511be 0x2e6475f867d1785)) (q (w 0x3aa25e1c15f10c6 0x208c0ef88430cde 0x57c4318ebf1786 0x386c53a4b999732) (w 0x2e644904a7590c6 0x2f0e337891c9733 0x2e642928a9116a1 0x2b5c51681a69c37))) (q (q (w 0x28b66da80b903b2 0x33d2754cac11c91 0x6240a68eb58072 0x2246c681d903b6) (w 0x386c338866f145a 0x222c1878b990cfa 0x28b60af83090606 0x248270dc3d71a09)) (q (w 0x37844454a2d945a 0x1e5c490866f04ae 0x57c516846908d6 0x48c359415f9732) (w 0x7640568d28945b 0x27c25cccd8103ae 0x1d4416e8de185c6 0x27ac4c48d8d00ee)))) (q (q (q (w 0x5a407a83f30682 0xca407c8b991b02 0x23cc20686ab02be 0x2d3a5ccc7ef11be) (w 0x2cc0a64ec18ce2 0x5a40eb81d901e2 0x116c3a8898907e6 0x3e45cc88230752)) (q (w 0x1aac0af83291192 0x1fbc46f88f3081a 0x247c5938bc29733 0x3604694807719d6) (w 0xfcc4c487d903b6 0xca407c81d902d2 0x3b0e2a3853a99d7 0x7b41c38843136e))) (q (w 0x27d467588230752 0x5a408883f30e8e 0x39cc0ec81db1006 0x232407c8b991d4e) (w 0x23cc206815f0652 0x1fbe49087ef11be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(24,14630510679),(27,118209916428351),(31,8523143442064859005063),(34,84629271669755058527059985),(39,6789163014883785252999),(57,96768768655499),(58,70730646931632093316866248),(62,7564002833220699799691),(68,58337349292467098156687504),(77,163421989087055435124835434502),(100,47193273073623267439449144022861512721),(117,139103926173900),(124,516155),(126,85837090770293658317168659),(128,381132867843024945416319464148066944294922),(132,136904768495797),(135,106115422945461),(156,968375087236792473),(165,963870386419859607),(167,10551947470165694996494),(170,2596440616365613470539055221653526),(172,46528578005513516892676245743397388296),(174,6789226074074862731402),(175,64684394357931081261359190),(185,136905372827849),(190,963137300016918435382201303046),(198,6752296548333794738314),(199,64684431138816591129526358),(200,12885680192),(202,3383643),(208,16174129201),(209,981886983952629915),(210,7084387452663326171179),(216,139101174431925),(217,103915929690261),(233,716157013214765195),(255,91819019944070),(256,810742502403670154),(257,98416089710726),(258,124804368777350),(259,11693206327361517887185816409960374047060114399266),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,23757373539),(270,2089335797133173826439968242941962),(274,1049465171377447046),(276,10847144907794660253702),(277,10847144912192706764806),(286,819750800968704134),(287,12885426234),(288,1035927981128999046),(289,10671472779),(297,1094475876803010707),(299,1053944579802652841),(300,2596457949944716284063034502529072),(307,1302667),(317,2028384577127457100133599765872650),(318,10994736874783114616842),(324,837765199746654346),(325,1053937981860438154),(326,1053944578930204810),(336,128452353101016640017219596),(353,3200331180169027579156622137924456163884351510),(363,12550848575),(407,1378131176279400466),(408,1378133375302656018),(409,842273747646120104),(410,828762948898046099),(416,837769598330101906),(417,1089973376620331187),(418,1089971177462849682),(419,599232499111751435999570624679),(428,511837851565370892107901332318520995127328),(454,381139348316306989192751896283731342835729),(496,15532410729236439154696),(498,1116994424628682904),(510,851283146326794409),(512,136902151110825),(537,579425459663930105698895085702),(538,7896075762190894997590),(539,8634112174271495733382),(541,1117025763930808425),(545,869293696008708238),(546,96217938968721),(547,8486371567602402451558),(573,297137347494770285183347638311),(577,17115838912022541379696567684838801414),(580,1468229558448218118),(583,13490184327),(591,15532626928410053623816),(594,109413823348873),(597,1049435480402305164),(601,1486246156249423882),(606,10201325592),(630,25995004548547369836634130),(631,601703846640862854327546560650),(632,7464243680950084947617844184875047),(649,14631461015),(655,16711868620),(660,16711778457),(663,272379151024443578653558259754),(667,1794246),(668,1892567),(669,2040012),(670,20771479611374824904953459660200058906),(677,16980181149),(683,2535600817310957248905853299654690),(684,136355079839911),(686,15705358563),(687,16242229475),(688,16242262243),(704,828762948696940713),(715,2454431560583041301546289728946210),(719,13282155690358707970088),(720,13282196230454150496295),(725,76171514204268461733347497),(731,9150666051479267508390),(735,98416962224275),(739,309520677302469799986300674090),(746,16242204843),(756,20771479616320842147974504603294384145),(757,13429734148749316948012),(758,2515288693821595256373964144181282),(773,309520677302469803284835729470),(793,1675405039931916340),(794,4746653365566915317808303602483334),(798,136355750281306),(811,11677417518),(814,15503794342),(815,11476779147),(836,16980517096),(837,788216806007496734),(839,16645005501),(848,9298276032309361516649),(850,15643415500136571977790),(857,14351864145614343323654),(858,10134601863),(859,14499438098204019736582),(860,118211594018951),(861,14315123789751604543522),(862,247605539200151558541587791890),(863,14942159955973048975366),(864,32039338462675541940060166),(865,15089887040847405711394),(866,12416393279),(867,810742502202212376),(868,111063963263121),(869,3514655),(870,3547451),(871,111063963394207),(872,3252489),(873,2269453),(874,5111627768876082233105864599011357),(876,3252501),(877,3318037),(880,3449113),(881,3514649),(882,3547417),(884,3416349),(885,3514653),(886,3547421),(887,100615380738099),(891,10671571083),(892,2596440616365613470539055221620750),(895,3318049),(896,14499591230488700059682),(897,14647165183078376472610),(898,14794739135668052885538),(899,15938563405315924803646),(900,3187043),(901,96217939001483),(902,3186983),(905,3350823),(906,3187015),(907,842273746773524627),(908,2150183021712667094620374800023562),(909,3350827),(910,3219763),(911,100616455315603),(914,11179303434298860486718),(916,3547439),(917,3186995),(918,3285323),(921,4427745545029807398930),(922,8043744266731232739423),(924,1035929630799093894),(925,8486326530506415587462),(926,86744781268205005653196822),(927,3547447),(929,684627416971264024),(930,12953518129),(934,3121467),(935,80273610948675),(941,3547457),(942,3285357),(943,2028466291749516060052333485178886),(944,3318087),(945,14942313105852063088706),(946,15052993570294320398402),(947,126458535788749),(948,711649014735487006),(949,1035908187906162790),(950,32040223946946570214768650),(951,133050705985670),(952,2711851),(953,1080944184179867760),(954,3383639),(956,3449175),(957,31435871731111197426368534),(958,3514711),(960,232760233178445103569979129882),(961,2842911),(962,330790021411005055197968713075515338260511),(964,3514715),(966,702641815480746012),(967,1116972981198831736),(968,13577348635934796931113),(971,12953493680),(972,3449191),(973,60453412140099823989784715),(974,1121502422637977753),(975,4464634545523806421054),(977,3383659),(978,264948790594866604011866636302),(980,86441664356061815668711446),(983,2271899778577775211286597128749090),(984,11806479192865622130736),(986,11437526296992653131814),(989,21270183533376267413464179905292337200),(990,3023169),(991,10551929453568162258970),(995,36272091504896278249619508),(996,133055269232695),(997,94905289007684416478355482),(1000,133606435250377),(1001,3357640720225304567830),(1002,309519164374091654748703113254),(1003,963880283702419595),(1005,12953452605),(1006,26296350451642499535708185),(1010,2596440616365613484066348724518944),(1011,15503310983),(1012,15200693646216236204092),(1013,15495841547546895564862),(1014,4722861926662109847583),(1015,64684615736876563308716118),(1016,76171477306278366437531848),(1020,12952510513),(1035,106115221594291),(1036,15503941836),(1051,76171477306278366437540040),(1052,130870942632534542473691168),(1067,7453200761692026421388),(1082,316950432973696283623354089498),(1083,56826413423925238221193367),(1085,118209782210702),(1087,12215107647),(1089,16616688732438838669006218255830958086),(1091,94905288935628472513347613),(1093,963869287847886934),(1095,981864992377716826),(1097,8523265057399357448367),(1099,16174915760),(1101,9187442425142298517590),(1103,9335169526511208865992),(1105,1135044011470176487),(1107,1135006073687965820),(1114,12953550905),(1115,69520060747404500412448832),(1116,11745288327),(1199,2596440616365613484066348724584480),(1200,864786795631353905),(1201,13208400242012188368931),(1202,108203325476542386793103430),(1203,131956831797359),(1204,3383655),(1205,3383583),(1206,2629919),(1207,97019765291200619829477398),(1208,93998041037982652673867790),(1209,8486340029205837258813),(1210,86745150216600577596850208),(1211,13557424273),(1212,2596381181641910286021285139103758),(1213,3449209),(1214,299617156988168725244106104864),(1215,3383599),(1216,2434149150677748454006948261855266),(1217,1121528812729376968),(1218,15237587130514961842238),(1219,316949224417054772338388090936),(1220,3383611),(1221,3481959),(1222,11843386220952404344894),(1223,97020355587019775702024230),(1224,13423198254),(1225,1117024664487215302),(1226,9150454358654328406168),(1227,13614273652028521300030),(1228,3547423),(1229,747749032988717620942231429162),(1230,792320314938127972791786790944),(1231,15790989452726248390718),(1232,2482463),(1233,8855139778499468304443),(1234,101167351095319),(1235,100615985512601),(1236,96768768655519),(1237,12214288438),(1238,136354878636151),(1239,131956831281259),(1240,10551929453568162258958),(1241,21270041529267106473128252600175771673),(1242,136351656632407),(1243,136353804632183),(1244,136354878374007),(1245,91277847263391892245962766),(1246,6125748266591521449312779784929294),(1247,136355080093864),(1248,30225137972940911122120722),(1249,968374535870169230),(1250,810744701695393960),(1251,98968060395688),(1252,13758939275),(1253,792320313167227029267520159773),(1254,138555110105273),(1255,14429569163),(1256,14020088512500382261301),(1257,21269940117223319196903894327599956000),(1258,37783396483988588098682928),(1259,91579599102934788543299598),(1260,837771247731761298),(1261,2629947),(1262,139104396075240),(1263,1121528814205984944),(1264,1044962122311065775),(1265,2596381181642057859973874815516686),(1266,9298028306845622304814),(1267,716157013415608374),(1268,11745353882),(1269,963850593868234838),(1270,819742552952848430),(1271,3121473),(1272,96718788228420168709439520),(1273,132504104665257),(1274,3449143),(1275,127243796225295083005853718),(1276,309519165923780291474760138781),(1277,119861130018911),(1278,810742502202261534),(1279,3416379),(1280,2580767),(1281,316950432973840415854866948125),(1282,1135026967227105375),(1283,1134987379708313724),(1284,864771402066083904),(1285,837749804301860922),(1286,6862904954082770862138),(1287,9298010295745849467036),(1288,9298028310144627409052),(1289,10884029409635961733186),(1290,2028448957264014187371642338213922),(1291,15503909066),(1292,2072776),(1293,2072729),(1294,10603716638),(1295,126458200121478),(1296,3481903),(1297,97020355587019775701991438),(1298,87421510361227),(1299,93698576846899878155304982),(1300,87421711663243),(1301,3383607),(1302,963137299869344482792256454666),(1303,299607786669183913019509448718),(1304,292182262238159439699894329370),(1305,1135043459901522039),(1306,2393557082885273603167948818792462),(1307,1116991675178483832),(1308,963875885588340800),(1309,963870386419589150),(1310,819735405792378934),(1311,2596440616365613470547852388515854),(1312,869295344068010120),(1313,1892571),(1314,106115489980589),(1315,139101174358189),(1316,9150548936445525671993),(1317,1040432131183337622),(1318,3416445),(1319,100065826799670),(1320,7121276479000144109688),(1321,9187564044322335940742),(1322,96768768688287),(1323,1117010367815278650),(1324,1117010365936230430),(1325,12215066743),(1326,1116992773750186014),(1327,14430134414),(1328,87421510426771),(1329,102815008759955),(1330,864778549428609088),(1331,824241204979908742),(1332,1540278906819895327),(1333,767575416983984513052249088050),(1334,1094503917638443174),(1335,96217939001494),(1336,1116998272918937664),(1337,1085473625686343855),(1338,2386442465138160680054424284403016326539829298),(1339,21269879158566001321336497119554699278),(1340,3416411),(1341,35666669377911228316827674),(1342,1134993976173994014),(1343,136352327803005),(1344,15503909006),(1345,9187528005075795230806),(1346,1085494517078286505),(1347,13758750879),(1348,132504104698029),(1349,1135039057694302232),(1350,8523265060698026549423),(1351,891808394335355014),(1352,1663176),(1353,1638598),(1354,1080992564033478686),(1355,292180145990749774151243997198),(1356,102266259619903),(1357,1040432130981437511),(1358,1040432130981970062),(1359,11326598117525976858630),(1360,1134992872366907451),(1361,1089973374874558525),(1362,12550651934),(1363,136353804820632),(1364,792729752087707787),(1365,132502896615590),(1366,10671595659),(1367,1117012564959494239),(1368,886401642488316187993707167782),(1369,102816149790859),(1370,2231297803637913398598737577820174),(1371,1035923583082487942),(1372,131957099716711),(1373,133055269232743),(1374,8486340030308973068315),(1375,16174882992),(1376,3481969),(1377,131957100232815),(1378,163424407602926079720237907974),(1379,792320313167227027617648738321),(1380,2089323417430697127716597451071502),(1381,7084382987553988771984),(1382,87421577486478),(1383,37783211800350326992076832),(1384,8486484158686758821927),(1385,9298010295746184970396),(1386,15200693644017347133496),(1387,10671513742),(1388,10671472667),(1389,2596309380213084992759750101041178),(1390,828762947421692051),(1391,2028404384168011861222355525255174),(1392,837748149664858128),(1393,16175169585),(1394,747749033136291575730863915022),(1395,92368641532038),(1396,12214722614),(1397,9150639008432972570679),(1398,13356357000570459742306),(1399,2596420795723314992150918662979598),(1400,14698004619),(1401,7490215860775293337742),(1402,8855274911783164182555),(1403,2231218579102619369014793282600998),(1404,1116976274834137143),(1405,2596309380213084992755351517659162),(1406,309513724207903388917081309210),(1407,828762948495466634),(1408,76171218835662161023672476),(1409,9150422825756194070571),(1410,91277699838055891182370830),(1411,10671538311),(1412,13872496541113814605880),(1413,7084261359569871495198),(1414,11476918411),(1415,3481963),(1416,103915594293390),(1417,8486322025257252274310),(1418,3416427),(1419,7121204400513036157064),(1420,2596440616365613470554450263687210),(1421,16175136877),(1422,118209782341791),(1423,87421241925767),(1424,110512730939532),(1425,1080959577744744497),(1426,1080943079768596527),(1427,1711436585461702716),(1428,118211594076295),(1429,14698414144),(1430,12885639232),(1431,12953518253),(1432,9150449786876590481433),(1433,14430077127),(1434,118211594518678),(1435,1117025214578606280),(1436,1761484),(1437,1761483),(1438,7084252354570109820987),(1439,11208343687),(1440,128657491845258),(1441,13577366650333239574576),(1442,1269899),(1443,981902378993967162),(1444,1794248),(1445,127008023068814),(1446,14698602698),(1447,8043744272225300602907),(1448,13557424287),(1449,1135039056150757441),(1450,981902378188660782),(1451,1053941280395296874),(1452,1558295504352436253),(1453,1080983771698561119),(1454,10671538315),(1455,128658296397871),(1456,86441406115155582617075737),(1457,133056142303399),(1458,1053969321029198028),(1459,2535533952831065964220534805897230),(1460,316948317427443066549186314266),(1461,1679558),(1462,96718677547956825762299933),(1463,138554371817644),(1464,1085497268139204777),(1465,13356005721448725102666),(1466,136905372786864),(1467,10551947470165694996502),(1468,1671321),(1469,16174096433),(1470,7626978365440415998087841729216537),(1471,138554640253160),(1472,5756068777307792465944),(1473,7379490355387416322188),(1474,127008023134358),(1475,891808394939449488),(1476,13288857745),(1477,120407194837134),(1478,1085494518957400233),(1479,106115221495953),(1480,1035925232752582790),(1481,15348267594957219151934),(1482,8892199938323725557814),(1483,56826413423925238221193362),(1485,316948317427443049505212481562),(1486,2596440616365613470553899903827994),(1487,309517654766505787482681237533),(1488,101167351980179),(1489,2596440616365613470552250971996182),(1490,2596448044005849295427189585887257),(1491,128657491853510),(1492,1654919),(1493,1135039612953886924),(1494,9334890271995076182182),(1495,15637946537),(1496,126458200146120),(1497,8486331036855090659496),(1498,21270041529267106620702220034534359071),(1499,123617277192009961460531234),(1500,106114684657821),(1501,869295345343209638),(1502,1121523315976364201),(1503,127008761110663),(1504,13288923271),(1505,133605024940118),(1506,12765570287403184373779),(1507,94904034426425421198606367),(1508,119861130453143),(1509,86441406115155032525709329),(1510,129208053055693),(1511,129208053055688),(1512,131957033582759),(1513,1558295503815794719),(1514,767558490878627124790486777887),(1515,2072791),(1516,1053937981860438159),(1517,136905372827879),(1518,2596448044005849196347997783719968),(1519,86441553675596823252877329),(1520,96718677547956825762275353),(1521,15503908939),(1522,247605237042488138627654451218),(1523,596758430023554081954715861024),(1524,120407194714251),(1525,100615985414279),(1526,127000640020519),(1527,981886983818403975),(1528,86441553801714655652192281),(1529,32947139632030936394186758),(1530,10671472663),(1531,8855306451275415355536),(1532,12953518141),(1533,58337570711955972033077294),(1534,132504104689837),(1535,106115490046105),(1536,12953550897),(1537,72542670444344602361274512),(1538,1163335),(1539,16175169641),(1540,1425454),(1541,14020102025498824941675),(1542,132504104698001),(1543,517250467903359840429511241413206965813282),(1544,63140926257734355373421967988236812322),(1545,7932924208294122405951),(1546,72844901917268156863602854),(1547,127008761258150),(1548,1089975025887764626),(1549,139104395935945),(1550,124524082079557739037982752),(1551,132504104452159),(1552,1135039612953657545),(1553,309520677191730770604596789280),(1554,132506721845357),(1555,21270041529267106473128252600175763470),(1556,34714232180086052712446159812230002470453405777954),(1557,118208171581587),(1558,1135039612953878729),(1559,1094477526137757862),(1560,297140974198442139580014854178),(1561,132504104665233),(1562,1121502422705299632),(1563,10671570959),(1564,8560329705972183711912),(1565,8929061901822569136274),(1566,8929264565456209174663),(1567,136905372803276),(1568,136902151110809),(1569,132506923630797),(1570,792320315380849830561017430048),(1571,11806479192865622065184),(1572,1139547610493149365),(1573,309520677191730770604596805674),(1574,7084346957107501006992),(1575,708130114515642441191771029529),(1576,869297544769167533),(1577,10671571089),(1578,15436792010),(1579,80274080784430),(1580,13557391499),(1581,1040449725516931219),(1582,73146985784707876111392937),(1583,13355929156955920621615),(1584,30225248662412552634171410),(1585,1163339),(1586,136902151209143),(1587,127006881923177),(1588,2596440616365613601166536038801437),(1589,1654799),(1590,15771746443),(1591,15772262542),(1592,1135039612953886923),(1593,1121528813870309581),(1594,15772262598),(1595,111611101692043),(1596,13288857739),(1597,86441553801713007995387935),(1598,1053962174002200777),(1599,128657491943625),(1600,1089968428347293712),(1601,132504104599725),(1602,16174817453),(1603,76171477306278366437621960),(1604,13288718411),(1605,138554774528201),(1606,12618469227620675018774),(1607,7379494858986439647366),(1608,127007150432391),(1609,127008022683795),(1610,100067437764751),(1611,1121530463137489065),(1612,133602877325366),(1613,100615985512595),(1614,133605294178505),(1615,128657491853513),(1616,8782738975628045114824239985582122),(1617,2072825),(1618,2393557082885273603167948818817038),(1619,2596440616365613470554450263621658),(1620,16175136968),(1621,7121262966551994310710),(1622,9298280542513306992820),(1623,1121523863249158325),(1624,100615985504398),(1625,10671538321),(1626,124806650757288),(1627,136355549880497),(1628,2535600817311215543840439949131810),(1629,12765570287405265018909),(1630,6715331001493094449206),(1631,9150404751430072582169),(1632,70729023428980979902234762),(1633,14020102025498287628317),(1634,52178000039512380190535807093535137818),(1635,14429569159),(1636,2535600816102142132265419658395682),(1637,316950432973709794422236250144),(1638,30225137972940911122120731),(1639,13557424267),(1640,96718677800160054565314592),(1641,114859759342582637420519456),(1642,117269494144196338226946082),(1643,37781330205425513064038426),(1644,1638557),(1645,96718788228419618550841369),(1646,122105197422654854925770786),(1647,129206375014545),(1648,819754099772031030),(1649,12214829110),(1650,1094501717473673363),(1651,15772074038),(1652,129204831092790),(1654,136905372819688),(1655,12214550582),(1656,111063963394187),(1657,12214681654),(1658,8633913992245169733770),(1659,1085463728604979342),(1660,1044962122311000233),(1661,102815008792718),(1662,13288988831),(1663,6899902026121131114550),(1664,106114483200145),(1665,1286297),(1666,106115221594269),(1667,896299898462388364),(1668,7121294492848293650486),(1669,1049465169229701254),(1670,1040428282691272873),(1671,7121294495598012334134),(1672,1117025214175748296),(1673,477901983772133113061960728634),(1674,94905289007702009469853725),(1675,14698364986),(1676,1085473625350733870),(1677,91819892457607),(1678,86441553689108172293513230),(1679,37783101309035418944249882),(1680,118211057164423),(1681,130872381681234274245009422),(1682,73146875104243433854083241),(1683,132506990272685),(1684,98416425255046),(1685,8633913992245169840270),(1686,16616688737389691836617105506075492358),(1687,1040432681274695830),(1688,14698594390),(1689,788210208669253766),(1690,118209245339783),(1691,133052987965608),(1692,118209715232907),(1693,8523413684433464967302),(1694,11179006164834193850394),(1695,96718788228419618215272465),(1696,12282224775),(1697,15503450247),(1698,118210050646163),(1699,91819892392071),(1700,127008761372838),(1701,8523413693779313803398),(1702,599232499111764944048062873743),(1703,6862837375892594237487),(1704,1062978720112394410),(1705,2596440616365613470547852388548646),(1706,29922832695026112912244742),(1707,13356357000570392559658),(1708,127558852731046),(1709,423413275872637151597155319834),(1710,127008760782983),(1711,96718677547955175890878481),(1712,824246153117778006),(1713,963870386017198219),(1714,828762947891486858),(1715,1761437),(1716,1135039612953632910),(1717,1121528813870399654),(1718,11585118260682304167978),(1719,70729134154481968390389898),(1720,10671538191),(1721,8043744287073070301279),(1722,12214329375),(1723,864790096045736000),(1724,16980435143),(1725,106114684657835),(1726,1000293334364073782189368819741),(1727,3122240453370060352856836095339397995703648263),(1728,96217938993287),(1729,80274080784414),(1730,837768498281513018),(1731,138554237354140),(1732,788217355763269766),(1733,74962256293718160435437736),(1734,815247750492995727),(1735,101716571013289),(1736,12483264570),(1737,133603548201018),(1738,132506721984687),(1739,30831298194872739230449698),(1740,76171477315281166303436978),(1741,6641602578041531351174),(1742,7932924197847889428614),(1743,968374537145409671),(1744,1121502422503882887),(1745,106115422879915),(1746,8633787863964255625246),(1747,2957607),(1748,102816552435775),(1749,11745353878),(1750,1040428282691043463),(1751,127558852501670),(1752,96768768532615),(1753,1794263),(1754,138553096478876),(1755,8892141388779454971934),(1756,6752260518984335319070),(1757,9187577558973266985127),(1758,623997044361407791257462669479),(1759,111225898279992691584794671),(1760,716156463526002742),(1761,911162559004888583535338512432),(1762,111225640025577860217970735),(1763,16979836958),(1764,2810159),(1765,8892380082307343507486),(1766,828762948562706598),(1767,136902151168176),(1768,810742502202335366),(1769,136355549880488),(1770,16108036281),(1771,1022570813503065311953541259275),(1772,21270041529267105661471528201503375389),(1773,1121523315976298665),(1774,1085497818096672999),(1775,1121502422369714342),(1776,96720596293068917616107552),(1777,132503836164269),(1778,106115154444457),(1779,106115154436265),(1780,6641602578041531416710),(1781,75264635363083714307678358),(1782,986380138286637190),(1783,2028392006581302911773276692037642),(1784,1139516820946280621),(1785,8929061902373466046630),(1786,15771877406),(1787,7121294485151041167390),(1788,1646745),(1789,8929075413172348158118),(1790,56524034291472454583926918),(1791,1053962173062168714),(1792,136905372336297),(1793,87421443252359),(1794,8744810635517526139046),(1795,128106460790951),(1796,7121285483450149871763),(1797,5111781311226231937892171847663784),(1798,842269899086995622),(1799,133601266450462),(1800,170161290407195015609613930756355599433762),(1801,101167351849095),(1802,1121483178768482438),(1803,4908912633630383511871285630451880),(1804,5829819707764255350814),(1805,136902151151773),(1806,968375087236792467),(1807,75264635363083714307678375),(1808,133603548414016),(1809,1040432681274720431),(1810,100615985537171),(1811,87421711728787),(1812,132506990420137),(1813,133601266843678),(1814,10604068894),(1815,9187577554575019221164),(1816,1121521114201645228),(1817,981870484633411611),(1818,5801308935653081399160779732934670),(1819,102266795712559),(1820,963853886832238615),(1821,8633913996085943459883),(1822,711654509138894875),(1823,6862891406993494630427),(1824,7896044219949998620695),(1825,963870386016215063),(1826,264946673646399610962649014289),(1827,1035926881885814886),(1828,128150749096656005726191675),(1829,767558490878627124790486679583),(1830,708130114515660468784554287129),(1831,87421510344839),(1832,792320314938127972792055226400),(1833,792320313167227029817208856601),(1834,10603733055),(1835,10603716655),(1836,8855301942176215605295),(1837,50183103494235256947628264095243165710),(1838,792357796103220073476047437872),(1839,109412398870107956040917039),(1840,96218475913351),(1841,10268360732),(1842,106115489980561),(1843,6789226074625692450975),(1844,106115489964177),(1845,9150666051479267508263),(1846,5801001906877113450976767297970193),(1847,824246153319104598),(1848,100617059295385),(1850,27112816739),(1851,4237315833064323790512311869682493201234329634),(1852,50184320141681686332046676450519367720),(1853,842269348257308817),(1854,517290344804090521445893640713561082110000),(1855,87421711753363),(1856,27587070084458534076700648891946116545352124661794),(1857,15503335559),(1858,579420623296442750945207828622),(1859,614415),(1860,96217939001489),(1861,133605024809046),(1862,96768768688267),(1863,8633913992245169700999),(1864,87421711687819),(1865,6789226074074862731407),(1866,15772377223),(1867,1121530463808970936),(1868,75264635345094604632752296),(1869,96768768655375),(1870,9187442415792154263638),(1871,7896075754493575372886),(1872,1058463573800632415),(1873,9187442366310976528439),(1874,963817603619627039),(1876,111528019076954854573981755),(1877,64684025391511763684540502),(1878,106115490029721),(1879,106115020071065),(1880,63145347830456800377844448818769518618),(1881,4237612590691432268229787262966074185087410202),(1882,70729023424464184121835655),(1883,14020610960295069720636),(1884,95206376561778125976027150),(1885,1878069771674411068),(1886,232750863449850680044907839502),(1887,64684652589828459817345055),(1888,8966081475910778183707),(1889,2039965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc24181835d1115 0x27ea5ccc46908ce 0x1e143f74ceb8ce2 0x3a2a3c2c92110c6) (w 0x26dc1c34e738302 0x232474f889b1c86 0x31044db8a749d17 0x3a2c42181df1046)) (q (w 0x39cc1f9874713ea 0x11ac20283430742 0x1e1475f8b990f2e 0x237c46480f910c6) (w 0xd0e3f7815f0652 0xd7c1a080f10b7d 0xd0c3f7815f1732 0x25ac4c48cc482bf))) (q (q (w 0x57c33389248687 0x16fe15581be82bf 0xda40b3802f15cd 0xd4685402f86c6) (w 0x57e0af89208f0b 0x186a3f7c6671241 0x3aac0ec4a758b5a 0xdd41f94ae783b6)) (q (w 0x10bc4454b9988b6 0x3a2e33789209a17 0xfc274fc603123a 0x3a9e07c82c906fe) (w 0x27ea755c2751785 0x3a7c4584ebf9a62 0x25fc4c48ea69d3f 0xdd41bc8af69d4f)))) (q (q (q (w 0x3e475387510f62 0x263c3d84375881a 0x134c23f437981f2 0x3a9e30c8abf15ef) (w 0x247c1bc8ec585c6 0x9d449282230faa 0x85c62f47d5923a 0x1aec3c985e51d8f)) (q (w 0x35b419686b30d7e 0x26243d18dd707e2 0xde43a882210436 0x9d420680f90f62) (w 0x30b457b86189baf 0x375c17182f3123e 0x3a2c48e87d51236 0x222448c89051492))) (q (q (w 0x23cc74f88b11192 0x1f5646f815f124a 0x18721bccea306f1 0x12ae26984d50956) (w 0x247c401853b0a4e 0x292617182f305e2 0xde41118ea31bad 0x3a2c48e82751492)) (q (w 0x24144798e9f0faa 0x22c446488891232 0xde646f892502be 0x186a3eac6031785) (w 0x30041644bc3863e 0x86c202827501f2 0xb3c0e3838a9803 0xb3c1be81ce9baf))))) (q (q (q (q (w 0x5f60bc817c86fb 0x1aec0be8eb907ed 0x8841c1837f0436 0xe040e74ea381f2) (w 0x183275cc0f907d6 0x5f435d4ec98bba 0x375c20982210436 0x1ca45ce83f11ada)) (q (w 0x3e438386cd0e7e 0x27fc6758b9282fb 0x177430c891e99d7 0x33ac1fa4dd78bb6) (w 0x39cc0af8e9f01f2 0x1a9c4db88df10c6 0x220a675c9251246 0xdf404b80991802))) (q (q (w 0x1b2c394866f123a 0x24144cf8707173a 0x232407c88891232 0x39cc0af8e9f1162) (w 0x248c35389b710c6 0x237c4928ceb0826 0x150c4fd437d86f2 0x33ac20a884306fa)) (q (w 0x28b21bec92511be 0x3aac1be4a2d823e 0xdf646f815f1162 0xb3c17182231d39) (w 0xc7c7534c018596 0x300404a880319d7 0x28845c986a9123e 0x3b2e431874913fe)))) (q (q (q (w 0x210a766c5271c85 0xfd4767c4151d86 0x39cc46480f91d96 0x28841674ecb90c6) (w 0xfd475e87490706 0x3ae41fb438381f2 0x1c8439389ff0d96 0x104c2078ea3059e)) (q (w 0x14ea1c1c0f90706 0x22c26e8727899a 0x24644828ecb0706 0x218c73988c91112) (w 0x39ce29f853a8707 0x220a1c1c38313f6 0x9ac13982210436 0xdf475583829d47))) (q (q (w 0xde474f89251162 0xdf649088df02be 0x222c1c1c3d708cd 0x226c18e8317086a) (w 0x3ae6593891f1d3f 0xc54441808f1005 0xb2c44582210436 0xb8c1eb83dd0592)) (q (w 0x104c421889b08ce 0x2e741fa8405082a 0x27fc4448919120a 0x3e438387291726) (w 0x3b2e1a886829d7b 0xc7418b8e2f1871 0x176c48f8a8313be 0x1a0c3428b270c5a)))))) (q (q (q (q (q (w 0x9d458c4ed19236 0x11fa58cc0f90c06 0x27ac0968aa7193a 0x7640eb8033015e) (w 0xfd264ec67102d2 0x32745c989ff1d56 0x26dc49289230d4e 0x57c458837d0faa)) (q (w 0x289a755c8df01f2 0xb8c0ed846b0222 0x2c14513c2c90116 0x289c1674b058446) (w 0x3b4e3ec8684944f 0x21d607c827510e9 0x30b44dd8a9118d5 0x17746eb891f05c6))) (q (q (w 0xfd43a48a2110ea 0x249407c891d04ea 0x27d4582891b10eb 0xfd43a487471442) (w 0x3aac337891d04ea 0x237c46480f9193a 0x22c41be83790faa 0x248c35389b702be)) (q (w 0x2c1c4f54747924a 0x75c0ed8071030e 0x27d41c48111160b 0x18c2e547238e46) (w 0x1c241c382171106 0x86c0ed86bb0222 0xb2404582230442 0x2c54394873f1376)))) (q (q (q (w 0x9d407c8b930e0e 0x1c8e39182c8993b 0x2b5c0c48d4313d5 0x36c3594eab83b2) (w 0x2d43d289eb0962 0x85c755808b015e 0x1aec3388709122e 0x88c110821b1236)) (q (w 0x247413a8c9d0e46 0x11a442182e30cde 0x1054209840f116a 0x26dc3538747080a) (w 0x222448c89051246 0x237c49288c901f2 0x22c41be83790faa 0x3a7c760472382be))) (q (q (w 0x27fc72483f5123e 0x1d1e07c87211442 0x7644ff816907e9 0xb3c513808b0e6e) (w 0x2d3a39bc27501f2 0x29341fa86711d72 0x9d439b872113fe 0x3e4111866f123a)) (q (w 0x19c44147a58faa 0xba458c8b0f0b92 0x30043548e490bba 0x5a40ec808b0596) (w 0x3e44448919120a 0x1d1c39b821b0442 0x1f54337891d04ea 0x162430f8e2e944f))))) (q (q (q (q (w 0x247c74e8a83062e 0x8645138ebd0d52 0x9d43ea87470e6e 0x1e9448d866f123a) (w 0x21d47618b4e8e6f 0x19bc39b86950ce2 0x3b3c49287a51236 0xb40684737924a)) (q (w 0xbd40a682af1006 0x3a740ed8ad715a6 0x226c2348c4108d6 0xb2416782e30116) (w 0x247413a87d501f2 0x1c8c39b86470cde 0x237c1be83791192 0x3b42068c15f1162))) (q (q (w 0x3b423a3c9890fb2 0xdfc0688721149a 0x249407c874707e2 0x19bc48e82750d22) (w 0x232439187370c8e 0x22c446f837d06f2 0x24943918ecf02be 0x3463f7892111be)) (q (w 0x342a0afc75108b1 0x25c35f43798856 0x17bc30c437d8132 0x1c8e721886286ff) (w 0xb2a39bc317123d 0x293475947479342 0x1d443a98989032a 0x3a439947a581f2)))) (q (q (q (w 0x186c2fb8c3e8fab 0x144c31545f78c32 0x9d41f848758726 0xfc40738c609137) (w 0x2dda1f8c0f907ea 0x9a454e49a18222 0x36c46944a278116 0x8dc697839700e6)) (q (w 0x53c51383f49507 0x3302513c0f90302 0x129c2d94c0180e6 0x26241f84c3f9892) (w 0x27c410387510776 0x186a64ec27501f2 0x19443064cc18b4a 0x327410385e11a17))) (q (q (w 0x27c43f287571582 0x1786179860301f2 0x265e2c989971b7d 0x1ca407c8d711375) (w 0x33160c08cc49ae3 0x38be1af8363072d 0x218c1298e9315cd 0x3443388917198a)) (q (w 0x116c1d0892111be 0xb8c3a886cb13fe 0x308c4c2899f1726 0x26b4745891d0c02) (w 0x103435580f91236 0x2b9e47988df124a 0x116c17183a11505 0x103435580f9188e))))))) (q (q (q (q (q (q (w 0x3a1605c8e84998b 0x218a749c625073d 0x19c448b8a271d0a 0x26244b58237081a) (w 0x3444798cc50ea2 0x3a2c4908c2d11be 0x247a513c92515ce 0x3a2c48e8a27164e)) (q (w 0x2b9c6628753149a 0x23cc46f8925081a 0x39c44fd4a2781a2 0x321e6458c8695cf) (w 0x370a738ce8b1242 0x1d5c16e8ac105c6 0xef457e845b04d2 0x2b9c05c882315b2))) (q (q (w 0x103435580f913f6 0x1a7c06888f311be 0x39c448f85dd1a62 0x249448d8e8b123a) (w 0x2bf64588a271246 0x2b6454e83bd1ab5 0x27ec57380b91046 0x34c406888f311be)) (q (w 0x24944588a2715fa 0x155c2bc4a279246 0x1a041f88275056e 0x186430d85db0b22) (w 0xb943cc845b123e 0x1b3417182f305d6 0x308c3f587510fb2 0x26b430289850e0e)))) (q (q (q (w 0x3e444489191236 0x103435580d106de 0xade49188f311be 0x35841788a251005) (w 0x2b6404581d715de 0x19c448b818110c6 0x237c20686ab01a2 0x32722abc16911e6)) (q (w 0x24142ed85e515c6 0x3441b788891232 0x23cc46f840d0d56 0x1f6473b8c5e8af3) (w 0x262417582e5161e 0x3e41fa8cd70e92 0x155c13a840d0d56 0x178448f85798af2))) (q (q (w 0x19bc48e860304ea 0xdbc4448919120a 0x237c20686ab01a2 0xadc2b5892311e6) (w 0x308a15bc925144e 0x24822f0c5ff05e6 0x1ef46e242b7856e 0x247c17985dd188e)) (q (w 0x23cc46f891b190e 0x24745138923124a 0x24642bc45e58cde 0x9d434f88f31112) (w 0x155c66b457991be 0x15ac2bc891f05e6 0x19bc48e82750bca 0x248c47988df124a))))) (q (q (q (q (w 0x248415b869f144e 0x103435587a4856f 0x179646f81810af3 0x14ec29184cf1761) (w 0x1a04116862d1d32 0xd0c3ec8dd71b9a 0x116c66282e30742 0x3e40c085e5188e)) (q (w 0x237c492840d0d56 0x3a2c48e82b711e6 0x2b4737434381a2 0x1796068816915b2) (w 0x222c0ee863710e9 0x2b416e828100ee 0x94c733815d045a 0x331417183a10aba))) (q (q (w 0x17942bc8c4708b6 0x3e433d834310c6 0x237c492840d0d56 0x247406882b711e6) (w 0x19ea0aec9171d16 0x9d45248cd70aae 0x237c0ae88b10c06 0x247415b892511e6)) (q (w 0x3afa0aecd311d16 0x1cca129c15d0382 0x3f40d6868309fe 0x26243748a4d07e6) (w 0xd0e07c87510ea6 0xe8416e865f15fd 0xd0c623845b05c6 0x2e476188231086)))) (q (q (q (w 0x3e448b8ae70bca 0x249420686ab06de 0x57432588f311be 0x94c43180d1056e) (w 0x2d3c66b415d9a62 0x9d46988a491d86 0x3a2c48e815d1162 0x23cc46f8925056e)) (q (w 0x16c423f415d8fde 0xade1168df284a7 0x18321a1ce870b91 0x34f44dd45578ada) (w 0x584069457984ea 0x38940f7884282c3 0x1c405489eb1006 0x4cc4f381db160e))) (q (q (w 0x1796752886306de 0x314c0db8d0709bd 0x7b440188430152 0x218c2f2882303e2) (w 0x57447980d11d4a 0x84c017839482bb 0x39a4445402f86be 0x5741e283cb086a)) (q (w 0xc6c21a439581a2 0x5741ca846708d6 0x168c1888bb2872b 0xde473445e5879e) (w 0x5741e283cb1116 0xc6c1bc465f81a2 0x57432f846708d6 0x26bc55c89408cbf)))))) (q (q (q (q (q (w 0x1ef61d5883a8f4b 0xcc23f7c64112b1 0x11c42874875953e 0xb7c604488988da) (w 0x22c10c82bd1163 0x39c43a491985c6 0x2dc6d6487583f6 0x279e17e845e935f)) (q (w 0x212a513c66f1529 0x277a524c6030cde 0x24b254fc2b10552 0x289c4374ae38bf6) (w 0x192432288ce95cf 0x2be465f881a95fb 0x2be4598881e95ff 0x390c08e881495f3))) (q (q (w 0xbcc3f24b318a02 0x80600a8200990f 0x191c3028223147d 0x203c1d587fa947f) (w 0x327622e845b05e2 0x255a65fc1ff072d 0x24b2662c84d0836 0xe72698c84d02de)) (q (w 0x6040aa4d239a46 0xfd415d89f09a7b 0x1bc44b589ff0ea2 0x1c1c0888d228577) (w 0x8cc6f94d238df2 0xb041628cd69ab7 0x10340c082bb029e 0x1b2c15c814e8577)))) (q (q (q (w 0xaec4cf8c23194e 0x195215dc181081a 0xe72162c5690aca 0xb3422f82190742) (w 0x20ec32188509b5b 0x29741d5895e9b9b 0x232a4afc87110b6 0x27da6ebc917024e)) (q (w 0xfa15fc6f3057e 0x13409b80a50476 0x4de0c9818e807f 0x39120c7c1811185) (w 0x96c6f9419385e2 0x32fe1018cbe93ef 0x2e62722cb03129d 0x1bc44b589ff0ea2))) (q (q (w 0xf1c19b81389733 0x17fc1798bdc8273 0x33246df4e678d5e 0x25c64b8838a9b7f) (w 0xaee22086ab0575 0x59a643c6b1190d 0x1fbc4904e6f80a2 0x1ef63de88508fdf)) (q (w 0x2bf448d86471191 0x4400b878c9193 0x2aec4a24e71802a 0x29de21f8a769577) (w 0x39de438863f10d1 0x1dca0e9c18903a5 0x3a1600a8011002e 0x60e0c181850d7d))))) (q (q (q (q (w 0x2ed2743c6370cc9 0xca419e88db04ea 0x142c241850c976b 0x9d45e344838c8a) (w 0x3a2e1588616978f 0x202274cc2a30401 0x3a76473886b1cda 0x3a7e4768275129d)) (q (w 0x3aae49886431195 0x24c270cce1910d9 0x253c4ae88511a2a 0x5b43e54eb391da) (w 0x23a413a894a9d73 0x2364321895c9d7b 0x3b06099839c9d7f 0x3b3e10982150649))) (q (q (w 0x30226a7cd4f11d1 0x23b271bc2d71c6e 0x24aa768c8c30c86 0x108c7344e9d9d3a) (w 0x37c27e87329dab 0x6b44438b590d06 0x1ba44ff8a79149a 0x2540f08d1d0de2)) (q (w 0x190c4aa4ed7882a 0x444474ed991a6 0x20ba76dc017002a 0x55276ec6410232) (w 0x10bc7344edf82da 0x3b8604a81cc9cd3 0x3b8e18a831f1d09 0x222a770c1191dc1)))) (q (q (q (w 0x30bc6564ee58c82 0xf2c109825504c2 0x27ce1e589f29dcf 0x3ba648b86451251) (w 0x3bae49286451291 0x3bb64988641122d 0x19044218d151239 0x3bb45198a571d66)) (q (w 0x247c32089549ddf 0x3bce7178df29de3 0x20fa77ac66f11f5 0x4340df4ef79a3a) (w 0x118e18a8462821b 0x10b477cc4291a6d 0x3bf633a8ac29df7 0x3bfe4258bb916ad))) (q (q (w 0x16fa780c6771299 0x10b423145bf885a 0x23bc0c089329e07 0x285c26786189e0b) (w 0x37a2783c31f16ca 0x37a678184670852 0x23b274ece571d39 0x1ff2784c8e50c7e)) (q (w 0x72404a88050302 0x51c1024f0b839a 0x18fc4a24f0d827e 0x3c462488b869e1f) (w 0x264a789c5830c35 0x9d44a84f158922 0x84c6ad4f1791de 0x3c662108d369ab7)))))))) (q (q (q (q (q (q (q (w 0x37ea787cf0f12b1 0xc7423282130466 0x5b41fa4dfb8796 0x3c6e4768e4510a2) (w 0x366e00a80111b35 0x3c4256ac98515a9 0x2b52783cd491e0e 0x169c30d4f118b26)) (q (w 0x133c5d34f1d863a 0x5c0ff8dde9e3f 0x3c8e31086649e43 0x171c6a985551cd5) (w 0x10b469b4e6b84ea 0x20f40b788e09e4b 0x3ca62ff89529e4f 0xcd2795ceaf1a6d))) (q (q (w 0x36fc3074335825e 0x24c40b68ed69b7f 0x2574476880f10a2 0x36fe2ff8dbe9daf) (w 0x2eca796cdbd1be5 0xf455b4f2f86be 0x265e31f8996807b 0xd1e5d983471be5)) (q (w 0x202440585dd1b85 0x2022799c8111e63 0x271a79ac7fd1632 0xad45d98f37866e) (w 0x239458c89409e73 0x23b458c894e9e77 0x3cfe2ee894c9e7b 0x3d063d48b771089)))) (q (q (q (w 0x3d0e11982610b11 0x118a4ebc9d70595 0x344c23344638846 0x191448e4d139a0a) (w 0x12fc65f4f459282 0x3d2607c88ea9e8f 0x24727a5cca10e0d 0x18947a14f4d8c82)) (q (w 0x247a7a8cbbb1e9f 0xa227a9c9430c8a 0x2745f44b0d961a 0x32fc11d8d6497d3) (w 0x31de04e8c769acb 0x2a027aac141163d 0x18fc4a74f57815e 0x3d6e313839e9eb3))) (q (q (w 0x3a2e18b8e8b08d1 0x324e0388c9314cd 0x3d760078ab70e3d 0x326a7afc071034d) (w 0x3e456a4f618332 0x1e3c50587730b26 0x10b45444f638ed6 0x75c64981da9513)) (q (w 0x3c940864c93828a 0x1dbc0c481d900d6 0x35340ed406b9c4a 0x34da792c1451eba) (w 0x2bc0ee4f65862a 0xe7c1ff81dc9ecf 0x322a1ffc23b1aba 0x2e43454c8b8cce))))) (q (q (q (q (w 0x304e0a28c128d17 0x2cc272cc2b51cb1 0xc6c7714b3186de 0xfce07c83f29dc7) (w 0xfda1fac0f907e9 0x3e444343f781f2 0x26ee07c89ba910f 0x222627c44b189d)) (q (w 0x19247254089842a 0x3da632086589c97 0x39322d5c2130b55 0x10f47294e4d8896) (w 0x2676358899c9ca7 0x370a2f2c5af0bc9 0x3e42bc4dc38d5a 0x2b1e21f8ac68af3))) (q (q (w 0x25f25eac64917a9 0x395c5fd497d8c7e 0x26062b2898097f7 0x37ba13dc1f904f5) (w 0x3e471a4def83f2 0x1e0607c87809c6b 0x1eba736c44d1cd9 0xd8c01747af8ace)) (q (w 0xdd634c8374805f 0x28c2751c1fb1d45 0x112451f4a318aa6 0x399e2248e66947f) (w 0x385a5cec0f91739 0x3e472d4e1787f6 0x2f7621e8bdc9cb7 0x329a441c1fb1105)))) (q (q (q (w 0x11244b84ca781f2 0x32b61e78cac92e3 0x3762535c64714d5 0x2ae47994dd981f2) (w 0x257e50e895e9573 0x36fa241c54f0905 0x1124161454f8d4e 0x81e21f82068587)) (q (w 0x30a25dac6031769 0x17f44b24c298d62 0x36fe2258e4a92cb 0x370a4cec43f1339) (w 0x112c5ea4dc38bfa 0x226e07c889a97ab 0x28c2725c5511cd9 0x3e45e34a318c92))) (q (q (w 0x396e5af8e5a978f 0x9625eec6af17b9 0xc642fb42598d52 0x2ed62a88bb49cdb) (w 0x119a799c3c51a6d 0x66c5334f6b9e32 0x5146a281d707fe 0x3db618e8d3687ff)) (q (w 0x11ac5fb842118b9 0x3dc615a8f6f88ce 0xc927b9c19b0edd 0x389408684690556) (w 0xf141e5818b084a 0x13e435c4f75879a 0x10ac62e846a9eef 0x19044074c5d88ce)))))) (q (q (q (q (q (w 0x3b9451b4f799006 0x3dee151828a9dcb 0x6c26f2c31b1bc9 0xf2c4fb41b1878a) (w 0x2e824fbc9bf0426 0x76c7928d4d0796 0x384c5334d4d828a 0x75c0ed80711742)) (q (w 0xefc2f44f25828a 0x183430886310c5e 0x21b21dfc6550cb6 0x395c415880b1dc2) (w 0x20b404a8c268bd3 0x1fbc72b886f101a 0x163a613c9211e52 0x253426c8b870ba6))) (q (q (w 0x1c1c3028603128a 0x2a5c0e684811332 0x203441680950232 0x1fbc72b82b510de) (w 0x4643d44ee19242 0x386413a8f4a9efb 0x3dfe72b886b10ba 0x20227c0c32907e5)) (q (w 0x3e0e13a8ebd05ea 0x11fa6b2cba11ac9 0x3dc47ba8f859b6a 0x3dc655382b50cf2) (w 0x3dc27bacdb50a55 0x34927b8c2b51806 0x3dc42358bf71d9e 0x10ec56a4d25856a)))) (q (q (q (w 0x254c7c3c0f90877 0xe844ac8f8991d6 0xad43f789671a4a 0x356c5fb4d259ee2) (w 0x3e2e20a8c0e9ab7 0x213c2cd859d0fb2 0x1ac56a8985130e 0x256c4a980f90bfe)) (q (w 0x244444e895911d6 0x356c1d083cb078a 0x300c7b88d25187a 0x3daa035c7ef056a) (w 0x3b546f28f3308c6 0x33c2354d2580d6 0x4cc1e68a4103b6 0x3e360bb88529ee3))) (q (q (w 0xad455b8e2f068d 0x119c6928de51eaa 0x3a446b24f8f80d6 0x34147ba4f918872) (w 0x34947c78f911f27 0x11ac154806b1ee2 0x3d843b74d2588ce 0x3d546928f8f97d2)) (q (w 0x3d547c74d2580d6 0xf1469b8d011f0a 0x37947b88aa71a4a 0x3ccc7b5406b80d6) (w 0xac7b880549a4b 0x4cc6fc8a4103b6 0x2ff46924f6b93e6 0x34da7c7c9f31a4b))))) (q (q (q (q (w 0x119c23483c5062e 0x3e560358f9193e6 0x3e5e0a08e1303b5 0x11ac1548f931a6d) (w 0x3e540358f6b13e6 0x34dc5448f749f27 0x1ac7b589f3078a 0x19d45bf4f939f26)) (q (w 0x3e567b5852b094e 0xac430e84a70a55 0x1ac7ca8f929f33 0x382619d8e0880d7) (w 0x20344168bcb10dd 0x382408681691242 0x119c1e28aa70a9a 0xa8c3f7899f0d96))) (q (q (w 0xf2c15a83250556 0x1ac2338e5708d2 0xf141e584691eca 0x19dc561410d88ce) (w 0x20140f288248557 0x2fc44274bcb90ca 0x3826416892110de 0x2f2a7b2c1e50fe9)) (q (w 0x267c3658c271c12 0x39c2613ce570fde 0x3b6c363888b17e2 0x10846138de513fa) (w 0x4343658423084a 0x1fbc15a82ab133e 0x3472086c06b1cae 0x214c613c09503c2)))) (q (q (q (w 0x395c43988111266 0x24bc613884e9f27 0x309e72b886f101a 0x43415a83cd1edd) (w 0x3e546f28d369f2b 0x4345ff84210846 0x2ffe08c8bde821b 0x237c48b81e51c95)) (q (w 0x3e5641188631006 0x20344758bff125d 0x2ffe7ca882d10de 0xf2c1e28d37062a) (w 0x1b2c086846708d2 0x1ac72b87ef133e 0x3e6e1e58d369f2b 0x267c365810d17fd))) (q (q (w 0x2ffe0358e570fde 0x37944978efb1c11 0x267c3658f9517fe 0x3ca40358e570fde) (w 0x356c2928bce97ff 0x1cb42594d5b879a 0x3a42f3832f0e5e 0xd245ac8cc30a66)) (q (w 0x37946818d37109e 0x9d4139894d1ab6 0x24bc0c08ca71736 0x21bc475895b12a6) (w 0x119c23584050552 0xf34086836f056a 0x29e44c287d917fe 0x1fbc0358e571726))))))) (q (q (q (q (q (q (w 0x2e0440a410d9e52 0x21cc0ef88528e5b 0x21b40ef884c9703 0xf1418a8a3697ff) (w 0x356e6f2846708d2 0x3bee2118421146d 0x432794c4231e31 0x77c3d44f958cf2)) (q (w 0x3e7e2148a369f3b 0x4647ce8543109d 0x20b4490886f11d6 0x1fbc4cf86cb021a) (w 0x3e560358e571f2a 0x3e547cec53f16f1 0xad40868efd021a 0x20cc0f58ee0821b))) (q (q (w 0x1ac40a87f71bee 0x3d9277ec10d13e6 0x3b847b2c72d03be 0x27cc77e8ef900d6) (w 0x3e44086831f0552 0x3e647cd4ee1821a 0x3e44770879708d6 0x7843d44ee1821a)) (q (w 0x444475880d109e 0x1b2c6198439005e 0x11ac1548f19133e 0x119c3f7886f13e6) (w 0x395c0868ee1079a 0x11ac1548f2b00d6 0x27cc77083cd08ce 0x19dc5ab402f821a)))) (q (q (q (w 0x11ac15489f30842 0x38ba035c3cd08ce 0x11fc5b58c430ab2 0x1ac6fc8439129a) (w 0xf34233846b0552 0x43401786031dc2 0x119c23582a91e56 0x4344f98ee1079a)) (q (w 0x4400a8f20805f 0xaa42108ee7138e 0x84c1308cac80d7 0x4400b8de8821b) (w 0x14ea6f4c4391be6 0x2ecc332858316d6 0x37a41af836b1c5e 0x1ac15482b517ee))) (q (q (w 0xf3c235810d18ca 0x17943324de9805e 0x17961e7835f06d6 0x179465685a3068d) (w 0x11ac035810d1bd2 0xad401783cf18ca 0x17a40f2886c805f 0xba086c80b1056)) (q (w 0x119c2178d3718ba 0x3aa2f4c02f0362 0x2a9c33480eb8a82 0x17a601785e9079a) (w 0x10bc6f982551b35 0xf3c632846b084e 0xbe01781b10bd2 0x39e426284731425))))) (q (q (q (q (w 0x9d45a18e5f0b92 0x2d5a262c0f90bba 0x166c31784c50cde 0x2c3c2b2859d0b26) (w 0x2b544c38ac11442 0x3a146c280f91c92 0xbc1b788a7146e 0x14aa2f4c3c50742)) (q (w 0x19c4332caa7193e 0x138c50a4a138cde 0x18c4317859d0b36 0x239c7b483bf04b2) (w 0x237443e88e90ffa 0x207447688ef11c6 0x26143e687b711be 0x166c31784c4942b))) (q (q (w 0xb14350859d0b26 0x1f343db8ad5130e 0x28845c98b15130a 0x13c472f44c58d4a) (w 0x13144ae89470bba 0x26143db82751aa6 0x2502278cb93162a 0x13c6278894f1e22)) (q (w 0x365a62ec5dd1b85 0x397c3c889d10ac6 0x32342c64c9f8bba 0x1fac3bc8ad50b22) (w 0x21cc6b88111124a 0x1c1c64f8811012a 0x2c544c287d90f6e 0x28844dd856b1726)))) (q (q (q (w 0x354c0fb82190d4a 0x39ac4ae4c8d84ea 0x138c3b14c8d991a 0x16742cd82090a9e) (w 0x3da456a86310c5e 0x202444a890d126e 0x32344a78951123a 0x1f343db836f09e2)) (q (w 0x126c2444c8d930a 0x82428687610ae6 0x18c408880930496 0x35c44dd8d5315aa) (w 0x202c4a58ebd1ed2 0x247c44c8939021a 0x2854646895512ae 0x1f343bc8a210d96))) (q (q (w 0x1fac352899f0e0e 0xf34509410d930a 0x2b0a3b0c02f08ce 0x3aec3dc4a138cde) (w 0x23bc47385dd1b86 0x1f341df47b9880a 0x225448688290f6e 0x3e458c898512a2)) (q (w 0xb8c79d85930f72 0xca46f28f351e7a 0xbc33982551776 0x2eec7a78761080a) (w 0x252a3dcc02f04aa 0x239a50ac8e91632 0x3e744954c8d964e 0x3c5c6468b190302)))))) (q (q (q (q (q (w 0x288436582cb039e 0x1a944cf80950fb2 0x300c72b8f7f130a 0x44479a8a150f72) (w 0x9545dd839d0652 0x19cc17184051bca 0xad4017876108c2 0x1f6472b89848f73)) (q (w 0x19c47ba8b271ee2 0x23bc6c288e70852 0x1d8433982a9080a 0x318c2994bbb805e) (w 0xb34495808b02ee 0x38bc42582190ce2 0x328413a8b570852 0x1a943838a791442))) (q (q (w 0x10145dd80f91726 0x11843dc8bf705c6 0xbc3b082a9056a 0x3af407c8f4a8f73) (w 0xb8c20287b911d2 0xbc3b084610ce6 0x26b412a8f508f73 0x391413a8f4c9777)) (q (w 0x3bbc3a48a210592 0x10a471782190ce2 0x295c5dd87499dca 0xaa417187b90d3a) (w 0xad401787610ce6 0x2eee24c8c108f73 0x1ee6017866f0f71 0xf34601c6711ee9)))) (q (q (q (w 0x1e5c1e58d85085a 0x1d843dc846b0ce6 0x3e40864c11805e 0x13c607c84f0821b) (w 0x323658c81fb193d 0x2b542ce8bbb1705 0x1edc6468895121a 0x2e4c58a89850fb2)) (q (w 0x19c47594bbb81f2 0x13c42b58bba991b 0x22c0ec887289e3 0xfd44dd87dd02d2) (w 0x254478b883110a6 0x13c46464bbb924a 0xa3c1d0836f021a 0x17a42168bbb055e))) (q (q (w 0x27fc3528a210796 0x19cc60880f91726 0x1ee423583cd005e 0x2bd2086c761080a) (w 0xfd44dd8169186e 0x10b4086894b1d7a 0x27fc1e584050bd2 0x3e43528a211726)) (q (w 0x1ee423586731822 0x2702086c02f0ec2 0x397c4e880e70ac6 0x177458c827507ea) (w 0x2b546648cc289e3 0x3bfc7b486310c5e 0x13c448e8895121a 0x27fc4c287d90f9a))))) (q (q (q (q (w 0x13c607c8b93162a 0xf2c51b842d1919 0xd4466645e98ce6 0x3c5c7b48b1907ea) (w 0x13c449f892512a2 0xdbc17782e90bd2 0xf2c1d08797080a 0x2e4c4ff89850f9a)) (q (w 0x1d84235867301f2 0x93c4e044f1805e 0xa3c31880e715aa 0x28547428f6907ea) (w 0x255c48f89391d7a 0x27fc08684f112aa 0x3e44c28b930f9a 0x1e5c202836f1822))) (q (q (w 0x11ac33983cb0742 0x39e01787610f72 0x19c44218b4f1a3d 0x4365198a57123a) (w 0x3bb4127c1771a3d 0x19044a7867110a2 0x3bc45198a57021a 0x1e5c0738ee5085a)) (q (w 0x1ee423586730796 0x2e0a073c02f0ec2 0x19bc073410d9642 0xbc15a8a13005e) (w 0x7840b7815481cf 0x14ac7b58e5710ba 0x19c40888c2d11c2 0x10a41cc8bb3107a)))) (q (q (q (w 0xc7c6c287fd066e 0x295c3b0846b0552 0x39c4f986730cde 0x3612278c2b5005e) (w 0xf141e684611f32 0x27cc339876109e2 0x2fca278c02f01ce 0x32ec6348cc309d6)) (q (w 0x86449582cd0126 0x10a4717884b0ce2 0x9cc48e8b571012 0x32840fc8f1704ea) (w 0x1c1c3ec8a791442 0xbc4c28b930d4a 0xaa417180f9080a 0xaa418f874908d6))) (q (q (w 0x19bc3b0846b05c6 0xbc07389f30ce6 0x13c627880f9056a 0x2a9c6f185f90c31) (w 0xf34073802f0cde 0x13c63b084f108c2 0xaa42ac8e2f16ad 0x30b47538b7f1526)) (q (w 0x27cc278860316be 0xbc3b080e70cde 0x5400b8f6281cf 0x5dc49444f18022) (w 0x199c07345e99092 0x17f44a2402f805e 0x317422340e792a6 0x1d26704892e8bf3))))))))) (q (q (q (q (q (q (q (q (w 0x21cc418816d16c1 0x3e46e185dd1242 0x1d8479f89508ec3 0x1d8642789451b86) (w 0x20ac57a8b6110d9 0x1edc3658761123e 0x23ac07c8985133e 0x3e476f47618f4a)) (q (w 0x1b2c33a87488f73 0x25143a4c5fd133e 0x23ac3f780f912a6 0x17f40b689b29427) (w 0x284e33b8a129367 0x1d041e08f7d10dd 0x20341aa82fb0e02 0xb14427824d1242))) (q (q (w 0x26143e6843b0f3e 0x164c4b1899f0d96 0x1fbc07c87eb0f32 0x21b47be884c85f7) (w 0xbec48f83c19056 0x3e44cf86cb128a 0x113c794876111d6 0x23b217dc7a50fde)) (q (w 0x21c408c8efb0f72 0xbec4918851105e 0x284c17dc7ef0f4a 0x253430089448ec3) (w 0x254430089488f3f 0x258e70586188f73 0x11a423584231f35 0xc2478c4a138f2e)))) (q (q (q (w 0x36bc5d785b6942b 0x2c8633b82370ac2 0x2d3e18183091e65 0x32d25d7c3c508cd) (w 0xc0c1848d8b1126 0x2eee77c84669127 0x3a125f9c02f1179 0x22dc5ab89e513aa)) (q (w 0x19dc1d083c514a2 0xc24171844f08ce 0x2fcc1848f290606 0x2c8445e4bf3805e) (w 0x3dba590c02f17e6 0xc2469b4bf39bca 0x2c865908a129823 0x14ac61bc4a119f9))) (q (q (w 0x7940f58832991b 0x2ae464682fb0e5a 0x3e44c287b7128a 0xbee3f787a511d6) (w 0x2e456b8c6d1a65 0x2d3c23382fb1f2e 0xb8c184830f1126 0xdbc590802f1812)) (q (w 0x21240ef8868991b 0x1d843968bff0e92 0xc3c17d87ef191a 0x119c7a4836f0612) (w 0xbc6048893169e 0x254a17dcb2105c6 0xbec4ac47498bfa 0xc245a784671df2))))) (q (q (q (q (w 0xbee0178c090606 0x31543b0c5251521 0x32360588c6c969f 0xbc6048893169d) (w 0x10ec4a942fb85f6 0x3d243f787490877 0xe845908959128a 0xb623a4c2fb08d6)) (q (w 0x1d246c582370baa 0x302417d846b0796 0x1e5c4e242fb805e 0x27cc60483110bab) (w 0xbee01782fb190a 0x24b43a4cbdf10d9 0x164c55c88e91056 0xb4c602877a9573))) (q (q (w 0xcdc2c983970432 0x23a46c288e51c82 0x27f23bdc0f911be 0x222c3638e711366) (w 0x1952363ce851b0a 0x1edc3e686cb1572 0x18ac4c2899f0c5a 0x19bc07987a50aba)) (q (w 0x8d408881490ce2 0x1b1c19b83970732 0x3ce3bd89ad05c6 0x55432ac66f0f49) (w 0x209c55e88690232 0x26b43bd80f31236 0x1b1e2fe8f1081e7 0xf0648f83c111d1)))) (q (q (q (w 0x2c9a3b1c4e50ec5 0x237e2348a4d080a 0x275432d82e30f9e 0x2e84689491b8b26) (w 0x300c18483030ef6 0x1a7448d83a108d6 0x239c47488ef11da 0x302407c88e50cde)) (q (w 0x1dee01782fb0ce6 0xb641e582a51b09 0x8dc541879708d2 0x302407c877b1126) (w 0x1dee01782fb0ce6 0x22dc4d9cbb909e1 0x3634121820e9573 0x3cc21c8ba11f2e))) (q (q (w 0x119c184830f0606 0xbc3398c0908d6 0x3e2c42440f385f6 0x166c448890b11ca) (w 0x196c32c86c70b3a 0x1f643e680f30742 0xbec33989ad130a 0x177466142438ef6)) (q (w 0x1966476894f10a2 0x26143ec866f0486 0xbec339877b135a 0x3cc1d086c68487) (w 0x26b4121895d1292 0x17e45ab42438ef6 0xb8c18483030852 0x2ae22fcc46b08ce)))))) (q (q (q (q (q (w 0xf141d089ad089e 0x17e41d086c70796 0x26143db802f1812 0xc0c7cf4ab9935a) (w 0x2c8623584670612 0xf141e58a511365 0x26ce4d68b210742 0x11ac233842913c9)) (q (w 0x2ae43508ad50742 0x19bc12189b31573 0xbec01786731812 0x330a121c9ad0ef6) (w 0x18bc14785970bc6 0x3da4278865b0c62 0x3cc1d083c50796 0x26143ec87cd109a))) (q (q (w 0x243c44c877b135a 0x252c474894312ae 0x255417d86730cde 0x3a12079c243123e) (w 0x119c18483030852 0x10b4522459788d6 0xf141e584f10bc7 0x3cc2cbc5970742)) (q (w 0xbc3398c090486 0x2f22079c9ad05f6 0xcdc1cc862b0ce2 0x119c181843906d6) (w 0x3024337855d08d6 0x90e17d802f0ce6 0x7ac157810d100d 0x209c42484f108d2)))) (q (q (q (w 0x113c32c86c7116e 0x26b44c287d90cde 0xbc3398c090ef6 0xf141d080f305f6) (w 0x2522278c2430796 0x26b4278895d0d8e 0x13c612183a10ef6 0x202c15780a701a9)) (q (w 0xc0c5ff81eb08d2 0x13c4742882b109a 0x302412183c50796 0x2ae2079c0f3005e) (w 0x3cc4d989ad0ef6 0xbec3398c090cde 0x26b40798597005e 0xbec01786731812))) (q (q (w 0x11a40398d6e81e7 0x13c64498243846e 0xcd4315867109ed 0xf34233836b066e) (w 0x392456085f889ef 0x3a1451b84391b0a 0xc2418184f713ca 0x3cc1e6846b08ce)) (q (w 0x13c44d686550aba 0xbc3398c090cde 0x378c4b140f385f6 0x13c61888a731602) (w 0xf141e58c831389 0x3002278c31109e2 0x186c4b184f784b6 0x165c54484f08b2f))))) (q (q (q (q (w 0x180447244f18622 0x1804495459791ce 0x13c460446559252 0x3cc337802f0ce6) (w 0xc4412144f185f6 0xbc27886731812 0xbe17d80f30cde 0x21c4079c0951a45)) (q (w 0x202a121ce57101e 0x3b8c72b886d01e6 0x3cfc6e140f385c6 0x13c65ff882a85f7) (w 0x13c417d8b811061 0xbec5f988a68cb3 0xb8c4a2865901e6 0x1edc23384230842))) (q (q (w 0x3ce1558e57130a 0x21c46f281df0485 0x3cc4178efb10a2 0xaac7878f2508ce) (w 0x10ea079c2e3005e 0xe8478782ab006e 0x90c5fd843a8487 0xe8401782ab1e1e)) (q (w 0x66c05a820c8487 0x3d740a281db03ae 0x34746d989308cb3 0x21c44cf80950d96) (w 0x203c0f5865917f6 0x20bc4288a371ab6 0xf141e584610486 0xbc1558f0f01e6)))) (q (q (q (w 0x284c01788bd1ace 0xbd440340f38cee 0x19cc07942439286 0xaae1168d3681e7) (w 0x19660798b1d005d 0x10841fd82ab072d 0x285423542ab88ca 0x2fec0798c5108ce)) (q (w 0x317474243fb8cb2 0xc24171844716ae 0x26143db810f0cb3 0x3c3c1558c510f4a) (w 0x3cc4ad895918a2 0xc0c32c40f387f6 0x3cc1d0843a8557 0x256478787a507f6))) (q (q (w 0xbc28e86770ce6 0x37cc12a834681e7 0xd1c1098f2e868f 0xaaa1fdc46b08ce) (w 0x36144f28e851d52 0xc0c18482b50f4a 0x177457880188557 0x19ec4a9895b1b86)) (q (w 0x25146cf8e1d05a6 0x1edc233835f1c5e 0x1e941558f49130a 0x3cc1fd82e31e1e) (w 0xfee2358959005e 0x10ea01bc0371531 0x3cc7a48f0f0f4a 0xfee4ac83fb0742))))))) (q (q (q (q (q (q (w 0x11aa21dcf251531 0xbc079843b0556 0x5bc64485328cb3 0x120468288e1107a) (w 0x1edc0ca89690af6 0x164c17182d31b86 0x2d623bdc2190bba 0x18ac3ec84e7032a)) (q (w 0x10a41b5883d0d0a 0x28743bd8465080a 0x19c41cb8c1311c2 0x15743d28659066e) (w 0x23bc47385dd07f6 0xbc079843b01f2 0x17743a28dc28877 0x2ce42a384388cb3))) (q (q (w 0x3ce23a2c4670552 0x11ac15487450426 0x2f7c439474588ce 0x24cc4188111028a) (w 0x19c409c88110732 0x23bc155830f066e 0x1e94383899908d6 0x5145ef886a8ef7)) (q (w 0xe6449588290222 0xcdc33881391e62 0x1e9417182ab061e 0x1dec32c846b11ce) (w 0x26643db87451812 0xbc21d8707130a 0x10ee1fd80f30f4a 0x9d464f84131941)))) (q (q (q (w 0x5145ef88688cb3 0xe6449488270222 0xcdc3388139100e 0x19646048447061e) (w 0x11ac4cc889105c6 0x26145608b0f0fb2 0x250407c8e490e0e 0xbc21d894911ca)) (q (w 0x10ee1fd80f30f4a 0x19663268bf90d01 0x30243a2c2751941 0x101421484470ef7) (w 0x1f04661884908ce 0x18fc47286590c1a 0xe3232cc2e30bba 0x209c271876b0222))) (q (q (w 0x201c6cf83991c3a 0x111c18783370272 0x224420a87451812 0x1b9417189351216) (w 0x17e4202877a871b 0x19441c6884908ce 0x1f84560860d1686 0x239417186590fc6)) (q (w 0x11ac31f89410bba 0xbc21d863f1292 0xe361fd80f30f4a 0x20ac08881450e91) (w 0x4e44058399125a 0xaac18783370ce2 0x10ee4a1863f11d2 0x10ec6048bf90e89))))) (q (q (q (q (w 0x1c1c4cc894b05c6 0x250c31f88e901f2 0xbc1c6846b0f4a 0x25021c6c3fb01e6) (w 0xdc36388e5098a 0xbc1b782ab1812 0xf141d080f30f4a 0xfda155c38d05c6)) (q (w 0x19c44948183178a 0x1e4c35f890b1122 0x317c2e4821700c6 0x1e443db81950f46) (w 0x26ec16480251d02 0x242c44887290d9a 0x17744e88275126a 0x1f0464f43f78826))) (q (q (w 0x224420983f70f5a 0xfde31f869d164e 0x85c73c87130f29 0x1e8c5608c5f0f22) (w 0x1f8c3ec87e10e52 0x1774604827507ee 0x25244728941088e 0xb8c155869d0c7e)) (q (w 0xfec07987a506de 0x19fa155c38d078a 0x138c3b143f78c5e 0x11a420286848877) (w 0x196a262c5dd0556 0xe8426287df12f6 0x1b1a262c593071a 0x131447385f981f2)))) (q (q (q (w 0x13161c683a101e6 0x3cc26285f911dd 0x391a262c38d0742 0x330c4248469085a) (w 0x3e42ee89850fb2 0x13144a488e51282 0xf2c1e280f30f4a 0x3662262c2ab071a)) (q (w 0x221c65d832909ce 0x65433889290bf3 0x330c3f187d90d9a 0x11a4723842d1092) (w 0x252447289410bba 0x157415584c50c7e 0xf2c1e283fb01e6 0x3ac465342ab871a))) (q (q (w 0x1054338892d02ee 0x26143ec894b12ae 0x131607c8b9314f2 0x22c04a887b10d9) (w 0xb8c1818c091376 0x10b4680880b08d2 0x1c1c39484c5109a 0x23a4742863f01f2)) (q (w 0xf2c155894b1286 0x1e94017838d078a 0x2142155c3fb01e6 0xb8c3bd438d9986) (w 0x119c2358b21080a 0x131647680f90e0e 0x391472f856f1aa5 0xb8c181860d1812)))))) (q (q (q (q (q (w 0xf2c51b842d08d2 0x1f641c684c5078a 0x39244c28ac1161e 0x253c2ee88ed01f2) (w 0xfd2262c95d12aa 0x7ac07e456f84d2 0x203c4e08931105e 0xd24338813904e2)) (q (w 0xfd41f9830f0b2a 0x5b478d860d0872 0x11ac43882e30552 0x24f41b78f2508ce) (w 0x1bb4428841501f2 0x1f8456087e30d9a 0x25544a785dd071a 0x4e6017895d11da))) (q (q (w 0x1834604856d1cbd 0x15b62ee82e314a2 0x4e433885f91261 0x1f8c3ec86cd032a) (w 0x17744768851071a 0x4e64ae8955129e 0x1eb43e085571cbd 0x10141718c090e8a)) (q (w 0x23b4233846b1642 0xe364ae89550bba 0x22c04a887b10e1 0x2c543db856c8aaf) (w 0x155c4dd872112fe 0x11a41718a511812 0x28dc2168d01101e 0x4e41c683c50796)))) (q (q (q (w 0x251c476894f098a 0xfec155895d12aa 0x3cc01787a50aba 0x354416884dc8273) (w 0xb4c7a384dc8557 0xd7c70e8bb31b3e 0x3bcc15482550872 0x4e4017846708d6)) (q (w 0xe3609c866f01e6 0xe8478780f31f11 0x1b1a073c0e7071a 0x19bc073438d8c7e) (w 0x84c15b40e78272 0x10a46088346856f 0x39c233846b085a 0xdc1c6434781e6))) (q (q (w 0xe844728d850bc6 0x3cc0738f0f1f0e 0xf2c1e283a1005e 0x178c7234037868e) (w 0xf2c01b89670bfa 0x254c0738347078a 0x19bc4ac81390cde 0x19e449740378272)) (q (w 0x3ce0b683f281cf 0x93c4324139882a 0x93e42e886b1066 0xd1e41681df109d) (w 0x329a1c6cc3d1925 0x14e401743fb8fb6 0x93c4364037806e 0x3c27786b8849f))))) (q (q (q (q (w 0x16146cc44c580e2 0x13cc38f833f0a2e 0x76c03884c514ce 0x27f2262c14503ae) (w 0x2eea277cdf7175e 0x3e3c01b45579e66 0x16561e28d048adb 0x213c4758eb91299)) (q (w 0x1c1c3668c090bf3 0x19466a68c1f10de 0xf142338e171765 0x36d42da8e8b1a6e) (w 0x27cc78786510cea 0x19462b6802f006e 0x2544fb8bc31021 0x20c40b68b810396))) (q (q (w 0x21bc32888ef10a6 0x307c787899f0d96 0x30246a6851d006e 0x15322b6c02f0ada) (w 0x19d46da85b51886 0xdc4f9856d16be 0x27cc2ab456d9812 0x15b62b680371512)) (q (w 0x2ff477d8baf146d 0x22c54045b593e6 0x18bc31884ec8ca3 0x24bc07e8b590d06) (w 0x29342fc81390cea 0x1bc437489ff14f2 0x21bc20a816d0396 0x256c416884f11d6)))) (q (q (q (w 0x19dc2b083fe89db 0x37ec692438d871a 0x19447b284ec87ff 0x21bc28e850106de) (w 0x2b4a276cc1f07fe 0x11ac5c186190566 0xace606831f1982 0x37ec1ff851d09da)) (q (w 0xdc017856d071a 0xffc544855687ff 0xffe01b856d1bf6 0x19d429f8c2d08fd) (w 0x14741598ed689db 0xbc27685b506de 0x165451b4557806e 0xffc43885571512))) (q (q (w 0x37ec1c68c1f1812 0xe3601b802f0ada 0x105413a8e3d194d 0x21cc43588650c7e) (w 0x2d7c42e88691066 0x1ff404a8d1c87ff 0x392a2abc8e1107a 0x201c49487cb1402)) (q (w 0x25044728849157a 0x3d7a2b6c63f1292 0x75c0ed8f5d0ce2 0x1f2c3fa45b5828a) (w 0x155c71a8095038e 0x1b347c98e9d1e16 0x15b44cf87070d96 0x71e1ff8b5f1eca)))))))) (q (q (q (q (q (q (w 0x11ac30c82b115a5 0x71c158cc0d063e 0x19c460f8c090a3a 0x19cc33789f30b6a) (w 0x71e017838d006e 0x71c43882b11dad 0xdbc2da8c1f0ce2 0xe343398c09005e)) (q (w 0xfea0e3c03713e6 0x75c6b8816905c6 0x3e43838275028a 0x137c28a839e8563) (w 0x26ec6a9808b0432 0xca4202846905c6 0x9d40c08bc7194e 0x3e438386cd0e52))) (q (q (w 0x19c476d43fb805e 0x18fc15884ef07f6 0x361451b8b571c8e 0x27cc0e38a890b2a) (w 0x19bc3398c0916be 0x71e01b802f071a 0x105471e8be30f01 0x21cc435886504ea)) (q (w 0x14ca158c85d1066 0x5bc3788a7917c6 0xfee470883d0aae 0x270438780030455) (w 0x317a001c1fb0e02 0x91c00185630ace 0xfd41678299069a 0xe13a89bb178e)))) (q (q (q (w 0xcbc2f5875d0e5d 0x1a0c13584cb06b6 0x6bc0d680fd0d0a 0x20a420a813907ea) (w 0xa123c9511096 0x2112123c2470c06 0x91c499892b0f96 0x2c545268a211c66)) (q (w 0x1bc437a86e913fe 0xa123c3fb1c6a 0x1bd44ff8b151442 0x32d46ae42998de2) (w 0x61c0388a8914ce 0x75c0ed83c5098a 0xfee78e81451e4a 0x19441588f65048d))) (q (q (w 0x181c1b7851d0566 0x30243378f1d0ad6 0xa62123cc1f0ce2 0x3c1a14cc1810c06) (w 0x91c5448595196a 0x19cc78e867107f6 0xbc1c6866f038e 0xad468c402f806e)) (q (w 0xdc01781c78622 0xde2798c5a805f 0x19a4017854501d5 0x16045d940eb805e) (w 0x20cc0f587f6848f 0x2392158cf650e5a 0x11aa159c8e90bfa 0x38cc432438d8612))))) (q (q (q (q (w 0x8b403943fb9c7a 0x131619f8e1c87ff 0x1d0a277c3bd12f9 0x1c7a2abca09077a) (w 0x1cea2b1cba10e72 0x1daa2b6c33b027e 0x269a2c0c7730bfa 0x1c43b745b58316)) (q (w 0x19fe04180d48cb3 0x299a35cc98f08b9 0x25120ccc1991ac2 0x199c4ae46f58cde) (w 0x18ac33389cc8e03 0x10fc4c68ac68e1f 0x1cb6336895a8e27 0x1ce647c860111f5))) (q (q (w 0x623a2c07b18b1 0x279a3a4c76b0c02 0xbc44dd475d8776 0x1dee44f847e8ec7) (w 0x21ba1ffc30d07fd 0x1d8c3f947c1829e 0x133c59b47639052 0x1f6e5d384d908fa)) (q (w 0x27023efc5f31a4d 0x180443548938522 0x6740cc489f90d2 0x1c3c70e41998a02) (w 0x116c37783f2833b 0x2482377c7590e96 0x22de43787598aa6 0x344fd8d73160d)))) (q (q (q (w 0x25f625a853a92d3 0x3c3388d1b1875 0xfd24c6c6790282 0x9d469f898f93b6) (w 0x154e2a9886e9367 0x19c43ac898d10dd 0x2ce425a8ba88eb3 0x8d474747598eb2)) (q (w 0x21cc70c87ba931b 0x1a54436886b10b2 0x248234fc69b0d3e 0x1d644b447bb8ce6) (w 0xbd4719853c92d3 0x23844228933100a 0x1a7c2a8892d1256 0x24a42a888688a7b))) (q (q (w 0x51c7ad8b2893a3 0x154443949db92d2 0xd452f49e59266 0x25a40a38b2913b6) (w 0x1d640078b2909f2 0x24ca0a3c969028e 0x13e6496892b13aa 0xe6a3acc00f1eed)) (q (w 0x3524314858d1baa 0x1a8c36a883c8c53 0x1b545508ace8dab 0x27ec1338d728dab) (w 0x2e42b181a692d3 0x76c0eb8b05015e 0x51c4fd89690ce6 0x154444749698062)))))) (q (q (q (q (q (w 0x154443649d58ed2 0x154442c49db925a 0x145426c48599166 0x20942a888149167) (w 0x14544e48b3893cf 0x5140a3813f13aa 0x284209fc67112d2 0x21642a3853d0742)) (q (w 0x18ac28d89cc8a7b 0x216619f84f3098a 0x11fc39d84b9199d 0x154434f46278c4e) (w 0x6444b083bd09f2 0x28439d83370a7a 0x2abc4f384dd0162 0x2cd428d851d0972))) (q (q (w 0x157442c89d50c4e 0x276c33986670cde 0x4fc28c814713a2 0x299a27cc67112d2) (w 0x19bc2ae885916ba 0x4fc0a384f90cce 0x21aa09fc67112d2 0x1b5227cc92b0aa2)) (q (w 0x21ba29ec6a3077a 0x22da313c92f0aa2 0x19ac4ad469f827e 0x189c6d9869e8dab) (w 0x4cc1f3469f827e 0x7fc1018cbf073e 0x1a7a1f3c20f0416 0x2bc57848b79ec2)))) (q (q (q (w 0x1a7c0a388b70ede 0x6640eb413f827e 0x22de133869e8333 0x51c0ed80b90ac5) (w 0x22dc6b0814713d6 0x4fe34f813f0062 0x1cea2b1cc9b0d3d 0x299c2b180f51b56)) (q (w 0x1a7c09f8145028e 0x1a7c09f814516ba 0x2d247508c20827f 0x19ac4fd876718aa) (w 0x1dea2b1c13f13f6 0x20da34fc51b0a32 0x1f6c2458b3709a6 0x146c28c8d108ef7))) (q (q (w 0x158c09f88379672 0x14646888b388ac7 0x2eac1128536916f 0x51c3b3866b0cea) (w 0xc44904767827e 0x6623b3c76712d2 0x158c3b38145028e 0x15b442c867a8333)) (q (w 0x137439d80af0406 0x17c4267855d16a2 0x51c28d8b39166e 0x51428c869f0332) (w 0x4fe09f87670ac6 0x6664ce82f31445 0x158e09f8a4313f5 0x15b629f8819027d))))) (q (w 0x65c5aa8b9f168d 0x1c453380b90bba 0x4cc0ed8e63140a 0x24743328a1b134e) (w 0xc42b18917028e 0x69f8ada 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,270909244806653756441376290972276108620462227275857934),(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(23,9298276011972355948638),(24,14630510679),(27,1094501717473943699),(30,1035937327380496551),(31,1040432129505370247),(34,84629271669755058527059985),(39,6789163014883785252999),(53,76171513983568989845381297),(57,96768768655499),(58,70730646931632093316866248),(62,7564002833220699799691),(68,7121258451406152687760),(77,163421989087055435124835434502),(100,47193273073623267439449144022861512721),(104,117660227911766),(115,16241877082),(117,1116998822741934174),(121,11584825526706189361181),(124,516155),(126,85837090770293658317168659),(128,381132867843024945416319464148066944294922),(132,136904768495797),(134,792725903595675788),(135,106115422945461),(155,7896048723000072126550),(156,11585118260681968443421),(159,15436537951),(163,12282028127),(165,963870386419859607),(167,10551947470165694996494),(170,2596440616365613470539055221653526),(172,46528578005513516892676245743397388296),(174,117660630597718),(175,124524082079557739306483760),(176,689133765847531660),(185,136905372827849),(190,95792390601553408898453790999291722044790856873164831),(193,122407096840672632358789126),(198,6752296548333794738314),(199,6863008500583537827867),(200,12885680192),(201,264946673867810079443064709137),(202,3383643),(204,2292184651668613758796801482424334),(206,614091710067986915769934299283),(208,16174129201),(209,981886983952629915),(210,7084387452663326171179),(216,139101174423733),(217,103915929690261),(227,132504104657071),(233,716158662482206859),(255,91819019944070),(256,98967590625448),(257,98416089710726),(258,124804368777350),(259,1427393350507997788962507854914683611738660898),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,23757373539),(270,2089335797133173826439968242941962),(274,1049465171377447046),(276,10847144907794660253702),(277,10847144912192706764806),(286,819750800968704134),(287,12885426234),(288,1035927981128999046),(289,8855473062466562695215),(291,8486331036855090684078),(295,4868357726708106529163214493966366),(297,132506789183657),(299,1053944579802652841),(300,309520677302469797786337919024),(307,1302667),(317,247605539200129040543652315146),(318,10994736874783114616842),(324,837765199746654346),(325,1053937981860438154),(326,1053944578930204810),(332,47688224819178721033435256744558452750),(336,128452353101016640017219596),(341,8707921675160735064239),(344,711654513233231905),(345,1080990366889271354),(347,8929061902373466005673),(349,2535593382718844513869897874538527),(351,5821343743647279904220655886131222),(353,390665427266726998804267534014045283893270),(354,1693423836756623461),(363,12550848575),(381,911197017559765810368354246704),(407,1378131176279400466),(408,1378133375302656018),(409,842273747646120104),(410,828762948898070675),(416,837769598330101906),(417,13355938164705535016975),(418,1089971177462849682),(419,1089956881931444255),(428,511837851565370892107901332318520995127328),(442,309520977762821076142776508458),(444,9335016377732847435862),(446,122406174417886809864421391),(447,139104396075184),(449,136902151209141),(454,106115221545129),(458,963872585375948886),(479,281390219170923247352733849944828858478149282102976529),(480,47524769157510176551841460063268749344),(496,15532410729236439154696),(498,1116994424628682904),(499,74960485190077466081837190),(504,6368924221690545855929420603539496),(505,1414163272303001626),(506,1414163272302936090),(507,14020102025499160445013),(509,981871590654828571),(510,851283146326794409),(511,1085468127255666827),(512,136902151110825),(537,579425459663930105698895085702),(538,7896075762190894997590),(539,8634112174271495733382),(541,122407908650548009959440401),(545,869293696008708238),(546,96217938968721),(547,8486371567602402451558),(561,869297544769151121),(573,297137347494770285183347638311),(577,56826586155609843818239467277732888582),(580,1468229558448218118),(583,13490184327),(591,15532626928410053623816),(594,109413823348873),(597,1085480221950541969),(601,1486246156249423882),(606,10201325592),(610,1094492919300546707),(630,138554640228571),(631,36574175471409689794969625),(632,8855148809893817745441),(635,70730757467960454830981289),(636,1053962170176192607),(649,14631461015),(655,16711868620),(660,16711778457),(663,272379151024443578653558259754),(667,1794246),(668,1892567),(669,2040012),(670,41874454781686204860704915143457505305),(677,16980181149),(679,500916415749506919409726149589796422803490),(681,133051510939735),(683,58034047809302028981575737),(684,136355079839911),(686,15705358563),(687,16242229475),(688,16242262243),(689,117660026388575),(694,14698340447),(695,1414224295265525786),(700,32340979549718945017839630),(704,8855473063568490938479),(714,106115154485405),(715,1053968769125048378),(719,13282155690358707970088),(720,13282196230454150496295),(725,9298280542513239957673),(730,842273746303819929),(731,9150666051479267508390),(735,7121240444704224657556),(739,309520677302469799986300674090),(746,869291496851210408),(752,309520677302411235046854090784),(753,106114617548957),(754,75264524470952838343073969),(756,8486484144393913065499),(757,13429734148749316948012),(758,2515288693821595256373964144181282),(763,136905372336301),(764,777499493317219479498776764447),(773,309520677302469803284835729470),(787,133055537987679),(788,4929219814729612028616048897212566),(793,1675405039931916340),(794,4746653365566915317808303602483334),(798,136355750281306),(808,15503908879),(810,1053968771272532058),(811,11677417518),(812,1089956331773878406),(814,15503794342),(815,1139528365952344150),(818,1117021365079818392),(831,792719855811936395),(836,16980517096),(837,96217066496030),(839,16645005501),(847,9150639020532768317535),(848,9298276032309361516649),(850,15643415500136571977790),(857,14351864145614343323654),(858,10134601863),(859,14499438098204019736582),(860,21269879158566001321336497119823183904),(861,14315123789751604543522),(862,247605539200151558541587791890),(863,14942159955973048975366),(864,32039338462675541940060166),(865,15089887040847405711394),(866,12416393279),(867,316949224417041257691215282232),(868,111063963263121),(869,3514655),(870,3547451),(871,111063963394207),(872,3252489),(873,2269453),(874,16242139260),(876,3252501),(877,3318037),(880,3449113),(881,3514649),(882,3547417),(884,3416349),(885,3514653),(886,3547421),(887,71117409826871167266238996423758839834),(890,15772467302),(891,10671571083),(892,2596440616365613470539055221620750),(895,3318049),(896,136355750314104),(897,14647165183078376472610),(898,14794739135668052885538),(899,15938563405315924803646),(900,3187043),(901,96217939001483),(902,3186983),(903,9150679559528296947890),(905,2596440616365613484063049317089297),(906,3187015),(907,842273746773524627),(908,2150183021712667094620374800023562),(909,3350827),(910,3219763),(911,100616455315603),(913,7896026205551489368087),(914,11179303434298860486718),(915,2040011),(916,3547439),(917,3186995),(918,16241877116),(921,4427745545029807398930),(922,8043744266731232739423),(923,7896075755594160406614),(924,1053968769527701568),(925,8486326530506415587462),(926,86744781268205005653196822),(927,3547447),(929,684627416971264024),(930,1400971),(931,86744486120295427717021710),(932,8634112134683976319087),(934,3121467),(935,80273610948675),(940,1089990971020664967),(941,3547457),(942,792320315233275877970132860945),(943,2028466291749516060052333485178886),(944,1663129),(945,6125867102185684126416274194628622),(946,15052993570294320398402),(948,711649014735487006),(949,1035908187906162790),(950,32040223946946570214768650),(951,133050705985670),(952,2711851),(953,1080944184179867760),(954,3383639),(956,3449175),(957,76171477306278366437654743),(958,3514711),(960,28413114401664562478006298),(961,2842911),(962,1049465169229701263),(964,3514715),(966,702641815480746012),(967,1116972981198831736),(968,13577348635934796931113),(971,12953493680),(972,3449191),(973,60453412140099823989784715),(974,1121502422637977753),(975,133056612319343),(977,3383659),(978,131957100691567),(980,86441664356061815668711446),(983,277331515939561726010775109666),(984,11806479192865622130736),(986,11437526296992653131814),(988,1135035764393869423),(989,14362828886),(990,9150404801458388541468),(991,10551929453568162258970),(992,86447125038196434277761038),(995,36272091504896278249619508),(996,133055269232695),(997,94905289007684416478355482),(1000,133606435250377),(1001,3357640720225304567830),(1002,4427745545031753580595),(1003,963880283702419595),(1005,9150670556728431165638),(1006,26296350451642499535708185),(1007,132506923163821),(1010,2596440616365613484066348724518944),(1011,15503310983),(1012,15200693646216236204092),(1013,15495841547546895564862),(1014,4722861926662109847583),(1015,136355683942519),(1016,76171477306278366437531848),(1020,12952510513),(1035,106115221594291),(1051,16175120599),(1052,130870942632534542473691168),(1067,7453200761692026421388),(1082,19949416080169151672434694),(1083,56826413423925238221193367),(1085,118209782210702),(1087,12215107647),(1089,2028404386284037923462673126735878),(1091,11585118278274758623261),(1092,12618104422856248549398),(1093,963869287847886934),(1095,981864992377716826),(1097,247604330274331946661393530898),(1099,16174915760),(1101,11585037196439035723823),(1103,1053968767246000158),(1105,1135044011470176487),(1107,1135006073687965820),(1112,96768164479022),(1113,14430060695),(1114,12953550905),(1115,136355616964823),(1116,11745288327),(1124,126458199982199),(1135,15385453848967261331563),(1164,3288653839),(1165,3914822003938225955682078713241656),(1199,41209759659107998763150082589367468062),(1201,623996742093032377854448730280),(1202,13208413754460270772294),(1203,131956831797359),(1205,3383583),(1206,2629919),(1207,97019765291200619829477398),(1208,2393596696664114799487050347364366),(1209,8486340029205837258813),(1210,86745150216600577596850208),(1211,13557424273),(1212,2596381181641910286021285139103758),(1213,3449209),(1214,16711901387),(1215,3383599),(1216,297137347494716228791800496162),(1217,1121528812729376968),(1218,15237587130514961842238),(1219,316949224417054772338388090936),(1220,3383611),(1221,3481959),(1222,8633913996643820191879),(1223,1445688469694529562),(1224,13423198254),(1225,1117024664487215302),(1226,9150454358654328406168),(1227,21270102383928393957570216545164329007),(1228,3547423),(1229,747749032988717620942231429162),(1231,15790989452726248390718),(1232,10552217703737335218207),(1233,8855139778499468304443),(1234,101167351095319),(1235,100615985512601),(1236,96768768655519),(1237,12214288438),(1238,136354878636151),(1239,127005405601927),(1240,10551929453568162258958),(1241,21269818311336585866521929815190355985),(1242,136351656632407),(1243,136353804632183),(1244,136354878374007),(1245,11142315338119512449038),(1246,6125748266591521449312779784929294),(1247,136355080093864),(1248,30225137972940911122120722),(1249,968374535870169230),(1250,810744701695393960),(1251,98968060395688),(1253,792320313167227029267520159773),(1255,14429569163),(1256,1035947771666677855),(1257,21269940117223319196903894327599956000),(1259,18278791642064410224852839465377546254),(1260,837771247731761298),(1261,1080983767940464735),(1262,139104396075240),(1263,1121528814205984944),(1264,1044962122311065775),(1265,2596381181642057859973874815516686),(1266,1135026963469008991),(1268,11745353882),(1269,963850593868234838),(1270,819742552952848430),(1271,3121473),(1272,96718788228420168709439520),(1273,132504104657065),(1274,3449143),(1276,309519165923780291474760138781),(1277,119861130018911),(1279,3416379),(1280,2580767),(1281,316950432973840415854866948125),(1282,1135026967227105375),(1283,1134987379708313724),(1284,864771402066083904),(1285,837749804301860922),(1286,6862904954082770862138),(1287,9298010295745849467036),(1288,9298028310144627409052),(1291,15503909066),(1292,2072776),(1293,2072729),(1294,10603716638),(1295,126458200121478),(1296,3481903),(1298,87421510361227),(1299,1094506661450473502),(1300,87421711663243),(1301,3383607),(1302,117570471175457090184601610),(1303,299607786669183913019509448718),(1304,3210048751038095417370),(1305,1135043459901522039),(1306,2393557082885273603167948818792462),(1307,1116991675178483832),(1308,963875885588340800),(1309,963870386419589150),(1310,819735405792378934),(1311,38689426680315922522431502),(1312,869295344068010120),(1315,139101174358189),(1316,1094460478807466012),(1317,1040432131183337622),(1318,3416445),(1319,100065826799670),(1321,9187564044322335940742),(1322,96768768688287),(1323,1117010367815278650),(1324,1117010365936230430),(1325,12215066743),(1326,1116992773750186014),(1327,14430134414),(1328,87421510426771),(1329,102815008759955),(1330,864778549428609088),(1331,824241204979908742),(1332,1540278906819895327),(1333,93698170950976262201860146),(1334,1094503917638443174),(1335,96217939001494),(1336,1116998272918937664),(1338,136905372541104),(1339,2596420795723314992150918394544142),(1340,3416411),(1341,35666669377911228316827674),(1342,1134993976173994014),(1343,136352327803005),(1344,15503909006),(1345,1040432681274704047),(1346,1085494517078286505),(1347,13758750879),(1348,132504104575133),(1349,1135039057694302232),(1350,8523265060698026549423),(1351,891808394335355014),(1352,1663176),(1353,1638598),(1354,1080992564033478686),(1355,292180145990749774151243997198),(1356,102266259619903),(1357,1040432130981437511),(1358,1040432130981970062),(1359,1121528813870096557),(1360,1134992872366907451),(1361,1089973374874558525),(1362,12550651934),(1363,136353804820632),(1364,792729752087707787),(1365,132502896615590),(1366,10671595659),(1367,1117012564959494239),(1368,886401642488316187993707167782),(1369,102816149790859),(1370,2231297803637913398598737577820174),(1371,1035923583082487942),(1373,133056343752823),(1375,16174882992),(1376,3481969),(1377,131957100232815),(1378,163424407602926079720237907974),(1379,96718788228417968880746513),(1380,2089323417430697127716597451071502),(1381,7084382987553988771984),(1382,87421577486478),(1384,8486484158686758821927),(1385,9298010295746184970396),(1386,316949224417027747442088984632),(1387,10671513742),(1388,10671472667),(1389,2596309380213084992759750101041178),(1390,828762947421692051),(1391,2028404384168011861222355525255174),(1392,837748149664858128),(1393,1080983764786307162),(1394,747749033136291575730863915022),(1395,131951999442974),(1396,12214722614),(1397,9150639008432972570679),(1398,13356357000570459742306),(1399,2596420795723314992150918662979598),(1401,7490215860775293337742),(1402,8855274911783164182555),(1403,1941704),(1404,1116998270905163831),(1405,2596309380213084992755351517659162),(1406,126456051982423),(1407,1116992773347090489),(1409,9150422825756194070571),(1411,10671538311),(1412,13872496541113814605880),(1413,7084261359569871495198),(1414,837765199746654367),(1415,3481963),(1416,103915594293390),(1417,8486322025257252274310),(1418,3416427),(1419,7121204400513036157064),(1420,316948317316762585062955171887),(1421,16175136877),(1423,87421241925767),(1425,1080959577744744497),(1426,1080943079768596527),(1427,1711436585461702716),(1429,14698414144),(1430,12885639232),(1431,12953518253),(1432,711652309847171095),(1433,14430077127),(1435,1117025214578606280),(1436,1761484),(1437,1761483),(1438,7084252354570109820987),(1439,11208343687),(1440,128657491845258),(1441,13577366650333239574576),(1442,1269899),(1444,1794248),(1445,127008023068814),(1446,14698602698),(1448,13557424287),(1449,1135039056150757441),(1450,981902378188660782),(1451,1053941280395296874),(1452,1558295504352436253),(1453,1080983771698561119),(1454,10671538315),(1455,128658296397871),(1456,86441406115155582617075737),(1457,133056142303399),(1458,1053969321029198028),(1459,2535533952831065964220534805897230),(1460,316948317427443066549186314266),(1461,1679558),(1462,96718677547956825762299933),(1463,138554371817644),(1464,1085497268139204777),(1465,13356005721448725102666),(1466,136905372786864),(1467,10551947470165694996502),(1468,1671321),(1469,16174096433),(1470,7626978365440415998087841729216537),(1471,138554640253160),(1472,9297870667660967288857),(1474,127008023134358),(1475,891808394939449488),(1476,13288857745),(1477,120407194837134),(1478,1085494518957400233),(1479,106115221495953),(1480,1035925232752582790),(1481,15348267594957219151934),(1482,8892199938323725557814),(1483,56826413423925238221193362),(1484,47688650791862501036394100242713411610),(1485,316948317427443049505212481562),(1486,316948317427443048954852622362),(1488,101167351980179),(1489,2596440616365613470552250971996182),(1490,2596448044005849295427189585887257),(1491,128657491853510),(1492,1654919),(1493,1135039612953886924),(1494,9334890271995076182182),(1496,126458200146120),(1497,8486331036855090659496),(1498,2709801908888987264283851200254833046153715743),(1499,123617277192009961460531234),(1501,8929093427570119344285),(1502,1121523315976364201),(1503,127008761110663),(1504,13288923271),(1505,132506721984657),(1509,8043492068451037167649),(1510,129208053055693),(1511,129208053055688),(1512,131957033582759),(1513,1558295503815794719),(1514,11437373169657520209951),(1515,2072791),(1516,1053937981860438159),(1517,136905372827879),(1518,36574064750412851428327456),(1520,96718677547956825762275353),(1522,247605237042488138627654451218),(1523,596758430023554081954715861024),(1524,120407194738827),(1525,100615985414279),(1526,127000640020519),(1527,981886983818403975),(1528,86441553801714655652192281),(1530,10671472663),(1531,8855306451275415355536),(1532,12953518141),(1534,132504104689837),(1536,8633913992795529773222),(1539,16175169641),(1540,1425454),(1541,14020102025498824941675),(1542,132504104698001),(1543,517250467903359840429511241413206965813282),(1546,72844901917268156863602854),(1547,127008761258150),(1548,1089975025887764626),(1549,139104395935945),(1550,124524082079557739037982752),(1551,132504104452159),(1552,1135039612953657545),(1553,309520677191730770604596789280),(1554,132506721845357),(1555,86447125308449252069998639),(1556,4237577169922119083631046638158712068173692962),(1557,118208171581587),(1558,1135039612953878729),(1559,1094477526137757862),(1560,297140974198442139580014854178),(1561,132504104665233),(1562,1121502422705299632),(1563,13490315423),(1564,8560329705972183711912),(1567,76473745650164369345388712),(1568,136902151110809),(1569,132506923630797),(1570,792320315380849830561017430048),(1571,11806479192865622065184),(1572,1139547610493149365),(1573,309520677191730770604596805674),(1574,7084346957107501006992),(1575,86441664338046867269173273),(1577,10671571089),(1578,15436792010),(1579,80274080784430),(1584,30225248662412552634171410),(1585,1163339),(1586,136902151209143),(1587,127006881923177),(1588,2596440616365613601166536038801437),(1589,1654799),(1590,15771746443),(1591,15772262542),(1592,1135039612953886923),(1593,1121528813870309581),(1594,15772262598),(1595,111611101716619),(1596,13288857739),(1597,86441553801713007995387935),(1598,1053962174002200777),(1599,128657491943625),(1600,1089968428347293712),(1602,16174817453),(1603,2393604140928703926024127220408352),(1605,16309428425),(1606,15772016779),(1607,7379494858986439647366),(1608,127007150432391),(1610,100067437764751),(1611,1121530463137489065),(1612,133602877325366),(1613,100615985512595),(1614,53174150319632040882461218977415028768),(1615,4237642543515028428393549876454362307396730914),(1617,2072825),(1618,2393557082885273603167948818817038),(1619,316948317427443049505212416026),(1620,16175136968),(1621,7121262966551994310710),(1622,76171514204269011489185972),(1623,1121523863249158325),(1624,100615985504398),(1625,10671538321),(1626,124806650757288),(1627,136355549880497),(1628,2535600817311215543840439949131810),(1629,12765570287405265018909),(1630,6715331001493094449206),(1632,132506654941360),(1633,14020102025498287628317),(1634,9298239962829606625341),(1635,14429569159),(1636,2535600816102142132265419658395682),(1637,316950432973709794422236250144),(1640,96718677800160054565314592),(1641,114859759342582637420519456),(1642,117269494144196338226946082),(1643,37781330205425513064038426),(1644,1638557),(1645,96718788228419618550841369),(1646,122105197422654854925770786),(1647,129206375014545),(1648,819754099772031030),(1649,12214829110),(1650,1094501717473673363),(1651,15772074038),(1652,129204831092790),(1653,16174817425),(1654,136905372819688),(1655,12214550582),(1656,111063963394187),(1657,12214681654),(1658,8633913992245169733770),(1659,1085463728604979342),(1660,1044962122311000233),(1661,102815008792718),(1662,13288988831),(1663,6899902026121131114550),(1664,106114483200145),(1665,1286297),(1666,106115221594269),(1667,896299898462388364),(1668,7121294492848293650486),(1669,7464243683368268650762276337819696),(1670,1040428282691272873),(1671,7121294495598012334134),(1672,1117025214175748296),(1674,94905289007702009469853725),(1675,14698364986),(1678,86441553689108172293513230),(1679,37783101309035418944249882),(1680,118211057164423),(1684,98416425255046),(1685,8633913992245169840270),(1686,16616688737389691836617105506075492358),(1687,1040432681274695830),(1688,8855419025868774957083),(1689,788210208669253766),(1690,118209245339783),(1691,133052987965608),(1692,118209715232907),(1693,8523413684433464967302),(1694,21270041529267106620702220033326309398),(1696,12282224775),(1697,15503450247),(1698,118210050646163),(1699,91819892392071),(1700,127008761372838),(1701,8523413693779313803398),(1703,8855274904080005603375),(1705,2596440616365613470547852388548646),(1706,29922832695026112912244742),(1707,13356357000570392559658),(1708,127558852731046),(1711,96718677547955175890878481),(1712,824246153117778006),(1713,963870386017198219),(1714,1040432681274564746),(1715,1761437),(1716,1135039612953632910),(1717,1121528813870399654),(1718,11585118260682304167978),(1722,12214329375),(1723,864790096045736000),(1724,16980435143),(1725,106114684657835),(1726,1000293334364073782189368819741),(1727,3122240453370060352856836095339397995703648263),(1728,96217938993287),(1729,80274080784414),(1730,837768498281513018),(1731,138554237354140),(1732,788217355763269766),(1734,815247750492995727),(1735,101716571013289),(1736,12483264570),(1737,133603548201018),(1738,132506721984687),(1741,98967590600871),(1742,7932924197847889428614),(1744,1121502422503882887),(1745,106115422879915),(1746,8633787863964255625246),(1747,2957607),(1748,102816552435775),(1750,3568530323273273278275974938840425835614437390),(1751,127558852501670),(1752,96768768532615),(1753,1794263),(1754,138553096478876),(1755,8892141388779454971934),(1756,6752260518984335319070),(1757,9187577558973266985127),(1758,623997044361407791257462669479),(1759,11437373169657520111647),(1760,716156463526002742),(1761,13577348635934797389872),(1762,111225640025577860217970735),(1763,16979836958),(1764,2810159),(1765,8892380082307343507486),(1766,1116992773615968284),(1767,136902151168176),(1768,810742502202335366),(1769,136355549880488),(1770,16108036281),(1771,8043744286519219970071),(1772,2596440616365613484064698651639837),(1773,1121523315976298665),(1774,1085497818096672999),(1775,1121502422369714342),(1776,96720596293068917616107552),(1777,132503836164269),(1778,106115154387089),(1779,106115154436265),(1781,75264635363083714307678358),(1782,986380138286637190),(1783,247606446115881703097323814922),(1784,1139516820946280621),(1785,8929061902373466046630),(1786,15771877406),(1788,1646745),(1790,56524034291472454583926918),(1791,1053962173062168714),(1792,136905372336297),(1793,87421443252359),(1794,8744810635517526139046),(1795,128106460790951),(1798,842269899086995622),(1799,133601266450462),(1800,170161290407195015609613930756355599433762),(1801,101167351849095),(1802,1121483178768482438),(1805,136902151151773),(1807,75264635363083714307678375),(1808,133603548414016),(1809,1040432681274720431),(1810,100615985537171),(1811,87421711728787),(1812,132506990420137),(1813,133601266843678),(1814,10604068894),(1815,103916131229862),(1816,1121521114201645228),(1817,981870484633411611),(1818,708167594684214036332414230542),(1819,12215238719),(1820,963853886832238615),(1821,8633913996085943459883),(1822,711654509138894875),(1823,6862891406993494630427),(1824,7896044219949998620695),(1825,963870386016215063),(1826,9150639005139001606187),(1830,86441664356074460052430873),(1831,87421510344839),(1832,792320314938127972792055226400),(1833,96718788228420168440864793),(1834,10603733055),(1836,1080969473349263407),(1837,747786514375139103323181146126),(1838,792357796103220073476047437872),(1839,109412398870107956040917039),(1840,96218475913351),(1841,10268360732),(1842,106115489980561),(1843,36574175430877293685628960),(1844,139101174341777),(1846,136905372311697),(1847,6789163011584847675537),(1848,810742502202245148),(1849,2040027),(1850,27112816739),(1851,1117019162029252638),(1852,50184320141681686332046676450519367720),(1853,842269348257308817),(1854,517290344804090521445893640713561082110000),(1855,87421711753363),(1856,27587070084458534076700648891946116545352124661794),(1857,15503335559),(1858,1080962878159519856),(1859,1121529913448792245),(1860,96217939001489),(1861,132506721984685),(1862,96768768688267),(1864,87421711687819),(1865,1094499516303065238),(1866,15772377223),(1867,1121530463808970936),(1868,98967926169768),(1869,96768768655375),(1871,9150639005135377129515),(1873,247607957310063223079140941863),(1874,963817603619627039),(1875,1974448),(1877,1117012566570098778),(1878,106115490029721),(1879,106115020071065),(1880,63145347830456800377844448818769518618),(1881,6369300612288459218998474782474287),(1882,70729023424464184121835655),(1883,14020610960295069720636),(1886,8855491099955487432747),(1887,1135043457754038391),(1888,828762947891486873),(1889,2039965),(1890,1974321),(1891,109420847456375717147140143),(1892,911162559152462536124947824688),(1893,14020102025495066353715),(1894,1121513967173492759),(1895,1080963428250927248),(1896,1116994974384054330),(1897,1855553423610314812),(1898,106115422855313),(1900,1117024661198004336),(1902,9150269673130078494743),(1908,1035947775424913498),(1909,1135033564296872055),(1910,1117012568717582426),(1912,1117024663345487984),(1913,8929075414271926919334),(1914,133603548545088),(1915,5801244562770927887930891243347982),(1920,16241877098),(1921,869295894763380881),(1922,9298140900131283918875),(1924,1117019163908300858),(1926,1022435325195247754),(1927,136355684073591),(1929,1085494517145403559),(1930,1117024664487215319),(1931,9298212957725321977899),(1934,132506654875817),(1935,1067481769178652870),(1937,1121529913448792243),(1939,8043618171433854951451),(1940,1089977225380847784),(1942,5111783787408652625982233968566452),(1947,1094475326778867880),(1952,708167594684214036332414230550),(1953,1040455771018895529),(1954,1053968771004162154),(1961,1080990368768385136),(1962,100615985438855),(1963,127008022716555),(1964,1117021358435156071),(1969,2765619113909119138998168818526520858127351864),(1971,87421510402187),(1973,1085473625350594713),(1974,8929309605300572397740),(1977,8929066392227318743174),(1978,9298276025718331900056),(1980,1117010364996706320),(1981,1053939631262097546),(1984,1414228693312036890),(1985,594281947880267333963476230187),(1986,138553096503452),(1990,9297861642867312123931),(1998,1794201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dd23b3c0af18d9 0x1cd46b28e25079a 0x19dc334815d0ece 0x158c09f81470d3e) (w 0x57234fc56d0062 0x359464d8197079e 0x2a4426e80af0e6a 0xc40a3869f0a46)) (q (w 0x1a7e09f85630ada 0x76c0ae80711bf9 0x51c7b589a70266 0x13642e98586828f) (w 0x14ac33285a5091a 0x247c09f8563028e 0x51e2b680310d3e 0x158e5ed84d30a75))) (q (q (w 0xc434f891f028e 0x4fa0a3c13f0ada 0x2c3209fc1470a72 0x12d459c41478546) (w 0x4fc2a980d08547 0x216c2a888ca896b 0x12dc59c4553827e 0x23842a8885c8adb)) (q (w 0x161e59887228aa3 0x19c46d986790969 0x285c2668b64896b 0x27ec2e9c77b0b4b) (w 0x285c59b469f896a 0x31f2391c4cd09a6 0x189a39aca190a8a 0x1cd434f4627896a)))) (q (q (q (w 0x64234fc4b513f6 0x246c2a88b271542 0x2c243e78673149a 0x151c50b83b113a2) (w 0x147459c8a91097a 0x2abc2a9869b0d2a 0x276c27c89fb0c4e 0x12d450c89e50d3e)) (q (w 0x19bc25a89fb18fe 0x12d44fd851b0c4e 0x13e611187b4896b 0x1fca000c0011afd) (w 0x50c58f455183de 0x7b40f887f48aa7 0x18ac316853d0c4f 0x2a405781a701ea))) (q (q (w 0x1374288855d03ae 0x2a4c66c8a171166 0x147425e84b51522 0x13bc460453d8ce6) (w 0x285c5a881ed1292 0x214c28e8a91097a 0x14f42e98cd912ae 0x1a3c233453d896a)) (q (w 0x69c07a862b0e1e 0x14442ae81d7015e 0x2a4c50b88b309ba 0x12d43398cd91522) (w 0x14f629e81910a23 0x147425e8aff17c1 0x106c59387e30eb6 0x14444aa88510322))))) (q (q (q (q (w 0x25744a785d319b2 0x199c09f86a30a7a 0x234c27c89428a23 0x1b240548d0689f3) (w 0x35143b7453d896a 0x13745d480af0cf6 0x286428884b51522 0x15462a888128a23)) (q (w 0x174e40581f11055 0x251c45f81f11591 0x1dba347c82f101e 0x13bc4a94695827a) (w 0x1c8c3138945117a 0x2ce433784bd19b2 0x13740548b51142e 0x13be28e856d096a))) (q (q (w 0x2bfc277868f11ad 0x2d4450b851d027e 0x15b426e80a90116 0xf9450844ef896a) (w 0x134c2ec8b0d042a 0x13bc0c8867719b2 0x19a450b8b510abe 0x12d409f856d1672)) (q (w 0x2d24288851d0cde 0xc433980d089df 0xc4490813f09de 0x2c1a277cb4909de) (w 0x82c2db45118262 0x8146a1855f83fe 0x1464277456d9a86 0x34433b86648d1f)))) (q (q (q (w 0x13bc09f85250d1e 0x106c593468f8062 0x13e627c88ba8d37 0x1a3c27784a10a6d) (w 0x20ec3e588c289df 0x19dc068453791a2 0x30e2347c13f0062 0x6442d58bf70cc6)) (q (w 0x228c5ad82f513f2 0x24743398bb10ac2 0x328c502813f01a2 0x7ac25a8b5116aa) (w 0x14ec26a853d1006 0x149c25e85231522 0x146c0188ec31086 0x39cc277403189de))) (q (q (w 0x146c34740318062 0xc433a803109de 0x276440b83408063 0x6463dd80d0827f) (w 0xd060cb819b0ee5 0x12d656b814d03b5 0x11ac23483e515a5 0x13be0cd8a24897b)) (q (w 0x154229ec0b503b9 0x7b441e45518c4e 0x2be44624663903a 0x20ec68f88d28d1f) (w 0x255a34fc8d911a2 0x24ca351c6ad0d4e 0xec4414470f9f1a 0x1cd670286188e47)))))) (q (q (q (q (q (w 0x1dee35386a912a9 0x1f3e0f481e30fe9 0x205e01881810a61 0x2c9a40cc0f91889) (w 0x78c42247f98ff2 0x77c42f485990ca 0x204a459c83f103e 0x10543c048bb83ce)) (q (w 0x2d0a45fc03102ee 0x45c4b747f98ff2 0x1002460c0311ca6 0x1c941674917863a) (w 0x1c9601882230c8e 0x23e248dc6471195 0x33624b0c9010c7e 0x87c1c449698932))) (q (q (w 0x1aac47e496f875e 0x3694436499d8d52 0x250c32388d2934f 0x2736351895c9393) (w 0x250a45dc1e31175 0xf6c1c649d18c7e 0x246e48d8928871b 0x21424eaca7917a5)) (q (w 0x25ce4b9840b0c7e 0x7224eccf591281 0x330239ec0310e7a 0x27444aa49db8626) (w 0x25ce1f4897293a3 0x11624f2c3b50d75 0x1ab44a549e785e6 0xeac5f349f7929e)))) (q (q (q (w 0x268e4d188fc93f3 0x29fc4ae86af1205 0x20540f6883293f7 0x3942459c8b31176) (w 0x1dec4e649fd887e 0x27364f789fc8ef7 0x21604180850515 0x240a145c9cd164d)) (q (w 0x234a4cec99d16a6 0x1fda4e6c9430446 0x2da24f7c83303de 0x144c1cc4a058062) (w 0x1f3e3e789ee9427 0x2b6a4f7c64312b1 0x34bc1cf83a10652 0xc40e44a15846e))) (q (q (w 0x73601881cc8393 0x72a283c0310a0d 0xc40e741cb8062 0x14ce0188532839f) (w 0x1432298c0310a61 0xc4287450d8062 0x142e018850a8a1f 0x142229ac0310a69)) (q (w 0xc44f145098062 0x1be601886f893c7 0x25e2511c0311569 0xc451a49798062) (w 0x290e0188b66946b 0x2e8a3d4c0310f51 0xc45d24a458062 0x2616018898494a3))))) (q (q (q (q (w 0x1c1a4c3c031130d 0xc43f547078062 0x29ce0188b928fd7 0x1a924cfc031133d) (w 0xc45ce46a58062 0x556018815494ff 0x14ba501c0311405 0xc4611452f8062)) (q (w 0x2ad60188c4a955f 0x32ea55cc03118d1 0xc43054abd8062 0x2b260188dd88c17) (w 0x38d2567c031189d 0xc45cd4af18062 0xb0e01882c295f3 0x39323c0c0310f01))) (q (q (w 0xc45ee4b018062 0x171e01885c6960b 0x2c62584c0311d61 0xc412c4b198062) (w 0x178601885e084b3 0x5f23f2c0310fc9 0xc46a9417d8062 0x257e018895e963b)) (q (w 0x329a51fc031147d 0xc44444b1f8062 0xaee01882ba9113 0x3292590c0311ccd) (w 0xc46434b298062 0x275e01889d69663 0x3d8a363c0310d8d 0xc47a04b358062)))) (q (q (q (w 0xf0601883c0968f 0x3aa56ac03115a9 0xc401740eb8062 0x1c4e0188712805f) (w 0x34f24cbc031132d 0x133c03a40318062 0x14ea03ac6191762 0x260e291851b1306)) (q (w 0x14325a7c16f01cd 0x161c42d4b538efa 0x25f462a45879c86 0x284c3154b558a36) (w 0x2ec40068b409427 0x5dc3c04b5b886e 0x9745b7861c8f03 0xd4120461d8422))) (q (q (w 0xf741eb89c496cb 0xb643c282dc96cf 0x7245bb8e3e8f0b 0x3a1435488a696d3) (w 0x2e4e1ee83d71707 0x23aa5cdc6a90e59 0x5b40b78b9d81ce 0x2e8e01984de973f)) (q (w 0x1f263e4851b13dd 0x27be348841b0d05 0x2e6634e86911731 0xdee1c0837b15b5) (w 0x76c0eb80f70cb1 0xe06681884e81ef 0x1a5232cc66b125d 0x1a5651481db0286))))))) (q (q (q (q (q (q (w 0x2b6e0a7896d1031 0x158c5d2c51b1575 0xb8c5418c088ac7 0x278c4fe8baf8742) (w 0x4e24f1c41b16da 0x3ca434188eb0e66 0x23fc63285ab080a 0x2d6427484eb13c6)) (q (w 0x27fc53c8a4d0ea2 0x2fc404586f112d6 0xd1c26e892f0232 0x213c5488b49105a) (w 0x3b0c4ad85230a4e 0x235434e86911946 0x158c4a9864b0f92 0x1cb63968aa293c7))) (q (q (w 0x116a5dcc84f0836 0x2ebe22e89fd175e 0x146c49089e31575 0x109c03549e390de) (w 0x3f427487329577 0x19a44ad89ef157a 0xfcc1fa8275129a 0x26240ca86e9149a)) (q (w 0x22f44fe87510ea6 0x7b44758aa3153a 0x5a40cd8077125e 0x289404e8be9109e) (w 0x254c32586911d22 0x146c4908ba50ac6 0x20b40a0813b0ede 0x278c3e488d50266)))) (q (q (q (w 0x1cce3368aa281fb 0x35923cdcdb50f35 0x76a133c3cf04ce 0x99c47f80a901fa) (w 0x1f2446a89e3174a 0x4ec5a2876e81fb 0x278c0ed81d90282 0x29da5e2c7c911aa)) (q (w 0x20b410c86271772 0x1dbc1e9871f1c4a 0x2bc05a88bd1aca 0x1a445e2808b0172) (w 0x3f440683010d32 0x278c5d2826711fe 0x158c4a987c911aa 0x99e33a892e81fb))) (q (q (w 0x2a045c280b501ed 0x1f2446a81451e1e 0x1fba07bc0fd0fde 0x137a2b1c0fd0a3a) (w 0x2db439646278116 0x213c34e869108b6 0x34740b68b9c8e5b 0x1cb43a8896b0396)) (q (w 0x21bc0f3869d109e 0x3ac47f83bd01ee 0x25643e488d50d22 0x359c3f740f781fa) (w 0x158c41680f701fa 0x3f43f78f0f0ca2 0x23ac623895a81ef 0x256c20d884e81fb))))) (q (q (q (q (w 0x2543a381cc8ac7 0x3400981488e5b 0x1d1e12482c88293 0x19401382491a59) (w 0x72c16682cb01c2 0xd4c4cc8729039a 0x2f6c1568b748f93 0x9461288980855b)) (q (w 0x256a3a3c7471d01 0x1f2422e49818cd2 0x36b24f1c75b08be 0x34da53bc75b0e52) (w 0x2743b74b9d84ca 0x4b43b7409d8146 0x2c5c69b40a38262 0x4c62168429036a))) (q (q (w 0x6d61ed83d51a6d 0x14321edcb8f1a6d 0x39bc69b4b178902 0x75c0c3809c974b) (w 0x34141ed409d83b6 0x11840df4bc59a02 0x13a40ac40cd819a 0x16742cd850b0096)) (q (w 0x2b54371877d065a 0x17fc356899f148a 0x39944a98349117a 0x4c44ac8c0d132a) (w 0xb46d080f911aa 0x1dbc475801b0282 0x2b5c67d8921125e 0x2a40ec86951716)))) (q (q (q (w 0x2740888bc50742 0x1bf468086d10db2 0x3dc43781f31d22 0x2f40d4882d089e) (w 0x12a40db80d2805b 0x5fc43a404b99b2 0x1dbc0e7801b0302 0x267c52280fb0d96)) (q (w 0x17fc313834906ba 0xc3c18d88bd1a6e 0x34c06b80830372 0x12a4250892f09ea) (w 0xf940258cd90a86 0x3ac46a814b1aea 0x70407b89110d5a 0xb459c89210232))) (q (q (w 0x151c29d8959105a 0x12a4295404b8742 0x12c4a9831f01ae 0x12e2a3853b1672) (w 0x27606c81bd08d1 0x3343658169039d 0x34dc2ff8365133e 0x274187831b117a)) (q (w 0x46407b852b0952 0xb46ba882d1242 0x3ac1f2804b0116 0x2ce467589530d5a) (w 0xb62a3853b12b2 0x73c025c9990e0d 0x27418d8bba819b 0xb4781852b0952)))))) (q (q (q (q (q (w 0xb62a38b390a76 0x26144c387d9181d 0x3e445e85ff013b 0x34dc47582450612) (w 0x11ac202842d084a 0x22744888d0508ce 0x3e404e413181ee 0x10941f188eb048a)) (q (w 0x227448884050852 0x20b446a83b101ee 0x33f4767409d92b2 0x4c404e8469132a) (w 0x126407588d50762 0x256c30386a319b2 0x21bc76189590a92 0x20b4016880d03ca))) (q (q (w 0x17fc67e8c08813b 0x21bc66c84a1013a 0x20b4016880d03ca 0x4c618e8ea6813b) (w 0x2242478c790edd 0x336425081311a6e 0x21bc04e89531512 0x20b4016880d03ca)) (q (w 0x3e416b88ea805b 0x2564651895a813b 0x15b20a5c6ad0d52 0x1b1c4a28a811ac6) (w 0x3ac46a809d0762 0x181c41680f712b2 0x133426a885682b3 0x2b5c0ed81590a76)))) (q (q (q (w 0xd1c437814b0152 0xb442781eb101a 0xabc0864159905a 0x30343cb81311a6e) (w 0x20340ac8953063e 0x20b4016884f03d6 0x2bc0518166805b 0xda428884dd00aa)) (q (w 0x34dc0f0886f08ce 0xc5c18e880d036a 0x2a444278ea7063e 0x4360168df919b2) (w 0x1a0c27d8cc915a9 0x244449786850a62 0x1e244ad83a1113a 0x1ab44c287d9133e))) (q (q (w 0x4344a983df12b2 0xcac01686c501ee 0xf3446a80f715f2 0xb41ef89590d5a) (w 0x30220acc10d12a6 0x2a440ac85ff16a2 0x4344a985251692 0x3ca421788eb005a)) (q (w 0x75c0b48211080a 0x16742cd8e1082b3 0x256c56a898709f6 0x2864261892f140a) (w 0x17fc2928b791692 0x5642348303117a 0x244449d81d702d2 0xe8414780f7113a))))) (q (q (q (q (w 0xf7c4ac86ad0d8a 0x58c0868953005a 0x10e20accb2f005a 0x28943858ecf1a06) (w 0xebc37f8208836f 0x3a8c05e838903ea 0x24ec45e832504d6 0xcac07b889d1222)) (q (w 0x7d62408b6a8373 0x1a143ec87750a1a 0xe241d78719052e 0xad4170821916f2) (w 0xfd41f9832b0372 0x227449d873f0d9a 0x7040a9844f01ee 0x4cc04e88d50222))) (q (q (w 0x254c35680591242 0x4d4051895b021a 0x138209ac5b9005a 0x30242ec82e116c6) (w 0x1c1c34285ff0bb6 0x284410981350fc6 0x1c403c818900ee 0x19dc47581b702d2)) (q (w 0x274202846b01ee 0x4cc0ac81b508ce 0x256c08689530d5a 0x3b4a09ac02d0146) (w 0x17ec2ee81b7930a 0x3dc4ad8135129a 0x5640da8467080a 0x1ab40168133013a)))) (q (q (q (w 0x256450d810d12a6 0x4d60168527005a 0xda40b3802b191d 0x6cc0b3402b9a6e) (w 0x1494015821304be 0x119c09a81db03ae 0xb40ac81b508d6 0x7840dd884e826b)) (q (w 0xc6c12f880d02ce 0x11ac09a886f005a 0x1f43b7415988ce 0x68c58f80fb04d2) (w 0x22f429f85ff09ea 0x2034640802b009a 0x1aa428e8b790a4a 0x256c0b3816d03c2))) (q (q (w 0xd7c1b488eb109e 0x34dc79484290856 0x119c20282a902b2 0xb422780f708d6) (w 0x4d4437810d12a6 0x20340f0884e8057 0x2de40da83150a8e 0x364406407d805a)) (q (w 0xabc216884f03c2 0x21bc0b2807d08d2 0xb401581b5026a 0xac0b1802c8057) (w 0x22c6378b7880fb 0x1b2c36681cf0bf2 0x267c383895b02da 0x11342ff842b11d6)))))))) (q (q (q (q (q (q (q (w 0xc6c45e8d371e52 0x7844068c810296 0xb422780f7109e 0x4d4437810d12a6) (w 0x119c154802b0222 0xb4681807d08d6 0x23fc0f783808057 0x582016c80d0056)) (q (w 0x7640ed80a300da 0xe02016c02d0152 0x23fc016886f03c6 0x301c32d402d8056) (w 0x2aa203ec75512f6 0x26140af410d8026 0x33642508b88826b 0x7c440681e710de))) (q (q (w 0xb441681ed109e 0x2cc20acc02b11fe 0x9d453f415f887e 0x58e077876e82c3) (w 0x57a0d9c527005d 0x3e411f41b98bfe 0x8fe0f2881e8377 0x14d2157c2370b1d)) (q (w 0x168c67643258f06 0xf8e109863a879b 0xf964ce898313f5 0x10be47f86af12b1) (w 0x23fa230c1271445 0x2e9a270c9530d62 0x2f6c5e644f59af2 0x13820b9c17308fe)))) (q (q (q (w 0x29ba270c3e50cce 0x260c21744fb82d2 0xfd21f2c3e50cce 0x1a3a217c29d052e) (w 0xf94270456d95fe 0x604192814e87cb 0x17e64c28c1c89c3 0x230a31dc0950395)) (q (w 0x1a3e72d88e5147e 0x6ea34aca0107e9 0x2da447046a39caa 0x7c438946c5968e) (w 0x1b660f388c08da3 0x9f237fc1190a15 0x2d82259c4b30ee2 0x1df4287471983ce))) (q (q (w 0x1dc628281c88a1f 0x1c1a3c1c16f159d 0x3ab441148399072 0x215e0f781eb11e6) (w 0xf3c49186a7005d 0x197c18f892508d6 0x222a017c15d01a2 0xc7c76a87970262)) (q (w 0x3a944314131805e 0x380c27789ea9183 0x78c277c86314c6 0x267609888f3005e) (w 0x152429586771841 0xbc6818ec30a8e 0x7b44ce8822805f 0x4c4479802f1086))))) (q (q (q (q (w 0x77c0d98822805f 0x2494354884301a2 0x2fa43cd4131923e 0x2e844f58a2500da) (w 0x3ac0d98f55079e 0x2494354813110c6 0x247c06883950cbe 0x208a017c7bb005e)) (q (w 0x5740f681e309de 0x2302036c02f11e6 0x4c601788f318a6 0x574098818b1181) (w 0x1b4421802f11e6 0x1b60d48e62805f 0x210c0f0851110c5 0x4c6017880300da))) (q (q (w 0xe560c58e4f19f5 0x3ac44586ad0e6d 0x31941e584ef9246 0x3442ca846908ce) (w 0x23cc0f28863072a 0x208c0f5884303e2 0x197e01788030262 0x197c21a83cb1c25)) (q (w 0xe540688d6103b6 0x794479884310c6 0x4c441181f103d6 0x4c60178803001a) (w 0x210c7128aad13d5 0x200c520882303d6 0x11ac12f8131005e 0x1b441143958796)))) (q (q (q (w 0x218c0f081e51086 0x1b60178803072a 0x3dac293877b0365 0x7840f588631046) (w 0x1b421a83791086 0x13ba036c02f1006 0x119c63283cb078a 0x75a036c06d08d2)) (q (w 0x210c431818b10ee 0x208c74c81eb03ca 0xbc40183df07ae 0x119c12e806d01a2) (w 0x66c5cb418b88d2 0x3440988a6313d6 0x16fc0768b968367 0x78442181370806))) (q (q (w 0x222c74c81b310c6 0x4c40178803132a 0x119c12e806d01a2 0x5320c5c18b08d2) (w 0x4dc43181d70112 0x215c411884303ca 0x200c233818b07aa 0x1b40688131005e)) (q (w 0x62e0cd86f6826f 0x218c4118a6313d6 0x109442181e103d6 0x200c03680d1026e) (w 0x27aa036c131005e 0x218c5318cfb015e 0x7bc0f488231086 0x1b40ae88f303e2)))))) (q (q (q (q (q (w 0xbe01788030262 0x1b60ae80eb01a1 0x3a1a068c363195d 0x2c3c352413187ae) (w 0x1aa44c287e8826f 0x24641c441b38bba 0xb745b282d886f3 0x10d607186bc872b)) (q (w 0x116c1c28389069a 0xbfc17c875b0e7e 0x1af2277c5f90e0e 0x17ec4c245bf869a) (w 0x1cde64a84de8cbf 0x180c4c2479b8b16 0x1a142dd85328f77 0x200e302899a8fd3))) (q (q (w 0x230a411ca7d10e1 0x353a421c0f905ae 0x215e16682cf1f06 0x184011827115bd) (w 0x1b2c0aa81cb07ea 0x3e453989ff133e 0x1d443e68b7c90ef 0x97612e8e989117)) (q (w 0x267a460c46908ce 0x10340db492396a6 0xbdc17e89e4836f 0x141a4cdc45d08b6) (w 0x1284548499d8ebe 0x27ae26e84df13cb 0xf924fdc66f12a5 0x107c35d4a05965e)))) (q (q (q (w 0x78c4e54a23883a 0x254a520c1c11caa 0xdac70f4a7d8ce6 0xf943518a729553) (w 0x216642c88f495bf 0x172a57fc0ab13d5 0x78c47d4137826e 0xeac46d4b2f9096)) (q (w 0x28c446a4b3191da 0x106c3f24b4790de 0x293c57488c51076 0x21c2527ca5b07ca) (w 0xf943f6885f160a 0x293e3518527149e 0x82e106820b0645 0x20cc4228bd31079))) (q (q (w 0xc8e2068578841b 0x1762527c159149d 0xc6462182890afe 0x864076839a8513) (w 0x1ca409782cd02ce 0x254c2ff8707149e 0xb8c03682890416 0x1fbc3518c0907ca)) (q (w 0x1204293851d0cde 0x1d845e68c750cee 0x2de4269851d1a06 0x33c05080a50116) (w 0x20ca067caff0152 0x7dc42088470f92 0x21ca105c729059a 0x82c20d89331a3a))))) (q (q (q (q (w 0x1c1c4cc87e50bf2 0x1a8c1f288ff0417 0x2534301802d805a 0x30bc42d43198fde) (w 0xb344de83ab0432 0x1c1c3ad872908b2 0x20cc52c886b0836 0x30241f2885f10e2)) (q (w 0x126c3af439b8d46 0x2b543f68a690442 0x20f461787bd1076 0x8644cf877d03c6) (w 0x1fac4bd82c503ee 0x73c09388c4858b 0x20fc46d816f185e 0x78c16288508937))) (q (q (w 0x26ec10c82770936 0x1ca44cc82cd0596 0x2142162c3e50e0e 0x2cba24dc90103c6) (w 0xb1624d8641058a 0xba1cdc39b10e5 0xb163518859058a 0x1c1c10589991ded)) (q (w 0x2bba3afc6a307ca 0x2144339841b1c8a 0x149c1f286411202 0x82c3af88f48f93) (w 0x1b2105c6a307ca 0x82c3398a330f92 0xf941cd82c500db 0xe6e60485270a3a)))) (q (q (q (w 0x78c15d867311cd 0x24ac47d895110d6 0xe6c34c8a490c06 0xb8c50d80cf0632) (w 0x149c28e8d031f3a 0x30240458b790986 0x2f9a067caff0152 0x23ec4a7884b03c6)) (q (w 0x302430186991586 0x254c33b82888737 0xa2626c80a10cde 0x3154144839b10d5) (w 0x1a8c60485ff0c06 0x1f2410542898152 0x254448e884b03c6 0x82e604851d11f6))) (q (q (w 0x149c28e83e500d9 0x19cc75e406d9812 0x9c13b899d0b36 0xb2c286861503ee) (w 0x1df42b48591059a 0x267c4c38ad50e52 0xbc24d86410e0e 0x1364240806d10b2)) (q (w 0x3024293851d07ca 0x147418c820b0d46 0xb2013cc090a4e 0x1474013866f0fde) (w 0x302426984c30a4e 0x296420d8134804f 0x9c42f88731066 0x1a8c06783a10512))))))) (q (q (q (q (q (q (w 0xb8c50d808b0152 0x340c7ce876115fe 0x134c293851d07ca 0x9e3b084dd16f2) (w 0x3ea016c51d18a9 0x81465a8625020e 0x36bc61c81a30cf6 0x21ba036c3150636)) (q (w 0x16e43378cf30fda 0x1434273811100da 0x6444cf877d0a0e 0x1b626c84811c6e) (w 0x34c4337802b1461 0x17fc5618ae910da 0xb426c848100da 0x29405480a1192a))) (q (q (w 0x296c0c88c0909ba 0x149c3bd8cb701d6 0x340c013831f0a3a 0x286c57f87611f3a) (w 0x21bc0ac89b0804f 0x604474402b91aa 0x22c51f402d925a 0x33e17982c880db)) (q (w 0x3ee3f983b1101d 0xf3c632806b08d5 0x41e500813880d7 0x248209ac5f102e5) (w 0x101c10441399502 0x4e6093813882e7 0x1a9c4a9898312b1 0x112c50e41a38d52)))) (q (q (q (w 0x3dc32f894c8417 0x3db213bc8eb01f2 0x2e40154289862e 0xe6e04a89d68633) (w 0x271a09cc1391289 0xcf43b74507860e 0x269c306433d8676 0x137a32fc86d10e6)) (q (w 0xcf41c7803b1c26 0xe3e21f81ba867b 0x267a0c5c18b0679 0x2d4c3afc3e5071e) (w 0x23fc0af88bc8f93 0x11720afc15912a6 0x38523f7c8fd198a 0x62c19e800d0676))) (q (q (w 0x1ae336806a8317 0x2d62025c04b029d 0x6544b5816f0ee2 0xcec33789a68677) (w 0x1d443a98a4d0d0a 0x168c58d433d81ee 0x21a420d833d0d0a 0xcec526887110be)) (q (w 0x1a8c1f287510ea6 0x21b219ec6410c8a 0x140451d8baf16ea 0x21e23b8c45d05c6) (w 0x1f143828899175e 0x15a431686331d2e 0x334c342829f09fe 0x1f640d781ad13de))))) (q (q (q (q (w 0x1dc40b7833b0dce 0x9341d086410c92 0x1dc65b6841b08ba 0xb9442cc4ff1861) (w 0x30240d689ef19a6 0xcec54186e70fb2 0x235c49e88a102de 0x1904324877110e2)) (q (w 0x117412682e30742 0x21623b8cb6d0836 0x27bc6698685053e 0x1b9c3ec81af035a) (w 0x21a449a816f0676 0x117412687711122 0x1904322841b16da 0x464024815a8ee3))) (q (q (w 0x3a5c1d083d3103e 0x19bc47d85dd11fa 0x18cc3e387c50e0a 0x132c27f835b0c5a) (w 0x6b43428683053e 0x220448083e5035e 0x1260b788f711e2 0x1f6402484151b25)) (q (w 0x23e419d86df0dce 0xcf43b888c510be 0x3dc32486a307ca 0x2402024c6410c8a) (w 0x12441f86411d86 0x94624e8250853f 0x23b219dc67301ed 0x12441e86411d86)))) (q (q (q (w 0x18dc74b433b8676 0x18dc509433d8792 0x11aa1adc3c9066e 0x16cc09844cb861e) (w 0x11ac6f38311088e 0x232407b8523079e 0x111e28089ad0c8a 0x11ac2028f81048d)) (q (w 0x1bc44ff844708ce 0xf3c293882716c2 0x191434e81811192 0x205a223c501135a) (w 0x93414889c109d6 0x1d4440c8c4719b6 0x2d84378896b14f2 0x604324869d0d22))) (q (q (w 0x13fe29388268523 0x14044d683f50522 0x23e42068181126a 0x1d02148c645088e) (w 0xd2c1e1832f0e3a 0x20646238121049a 0x1b2c3a88b7716c2 0x1a44148874b1312)) (q (w 0x60432086490d3a 0xa46322844711f2 0x1e245bb8505102d 0xa441f9874b0d96) (w 0x111c47c840d0302 0xa4632288690c8a 0x3360e0820b0199 0x82e33c80f91a2d)))))) (q (q (q (q (q (w 0xdac289862b11d5 0xdbc07c813f08ce 0x53421e81bb07aa 0xb8458985851696) (w 0x34cc08680770886 0x27a40ed80ef0076 0x2e421e81bb06de 0x143209fc20b0d9e)) (q (w 0x4fc50e414d823a 0xb5a09fc36f05ae 0xe4505420b86de 0x3e44f481db00f2) (w 0xb5e05c8af30172 0xf0e05c8acd13d1 0xb5e05c8ad705ad 0xb7c07c8e611415))) (q (q (w 0x2e416b82dd00f6 0x2e409f820b15ae 0x36a4455413f943a 0x4fc224836f01f2) (w 0x82e07c8656827f 0x1c463283f91415 0xf3c56e80f91c26 0x3ac1e7839903b6)) (q (w 0x160c36442d78d2e 0x17940688ab71d9e 0x1e450882131c5e 0x2aec5058ca30312) (w 0xb5c0a08c6508d6 0x3ac1e780f915ba 0x1bdc50542d78d2e 0x3e40a0813b00d6)))) (q (q (q (w 0x75c16b869701d6 0x210a16bc38f05ae 0x287416b813f827e 0x32340c6420b8416) (w 0x2d140c642d78172 0x287405c81d903b6 0x289209fc20b027e 0xe44087418d968a)) (q (w 0x8dc4c8410f8d46 0x3ac6568dbd0b52 0x1a5c087866d0ce6 0x7043518c1f089a) (w 0x3aa087c391027e 0x70435186971bbe 0x62c075420b827e 0x4fc0e086a30d2e))) (q (q (w 0xe44087820a8723 0x3c445c8e14821f 0x3ac0878a990416 0x4fc0e086a30d2e) (w 0xdae1b58c648417 0x3ac60f83cf1c3e 0xe4654c86970d46 0x11aa1fcc515143d)) (q (w 0x8b41c88d850606 0x3e407583cf0416 0x1a5c351810f1532 0x70443f813f0382) (w 0x35d409f410f827e 0x82c34b80ea8417 0x1ac09f81c10d46 0x4fc0e086a30416))))) (q (q (q (q (w 0x36146f88f2c8723 0xe641b0822d0c42 0xf3c6f58d2f073a 0x82c1c88a9901d6) (w 0x7043518c1f021e 0x43e07c8697027e 0x4fe4e2822d1801 0x191477482911291)) (q (w 0x8b66e780ea8417 0x8dc70f836b1e59 0x3192148c0eb079e 0xf3c14883619de6) (w 0xf3c1b0429181d6 0x18e4221436181d6 0xa441b08e1f05a6 0x110a148c0eb079e))) (q (q (w 0x377c70f82d30c6e 0xc2418182911e6e 0x8b607583cf045a 0x11aa148c0f71245) (w 0xd8601c83cf1722 0xd841e7823317ed 0x129c2c18a9286c3 0x84c55b80d181a2)) (q (w 0xdae0758c650072 0x379423582a91ba1 0xd84632836b0723 0xd8607583cf0072) (w 0x11ac77982a91e6d 0x377c1e78de518ca 0x41c3d4436b81d6 0x3bcc1308f22820f)))) (q (q (q (w 0xdac632846b17ee 0x3ac1e783611bbe 0xaa615489c686c3 0x31941af846b04aa) (w 0x3ac1e78399073a 0x9545fb436186c2 0xd7c154436b88d6 0xf3c632846b1bca)) (q (w 0x8b611683608553 0x11ac1c880d1048d 0xe6401c84cb18ca 0x36ea068cddf079e) (w 0x1ab451b42478d0e 0x37940d88e691d0a 0xaa4068435f8ef6 0x1192068c22d06be))) (q (q (w 0xf2c12a8233048e 0x8ce1e58213175a 0x84c1198ec31421 0x199c15b42338796) (w 0xdac5d642478796 0xf2c119877b048e 0x8ce068822d0426 0x1dec33386ad12b1)) (q (w 0x8b43bd866712a6 0xaa61e78a04848f 0x31945fb8aa91c5d 0x8b41e782a91d0a) (w 0xaa6123823301a2 0xf3c11980d117ed 0x6c46f942b7848e 0x6c633383cf046e))))))))) (q (q (q (q (q (q (q (q (w 0x30fc0088dd11be5 0xadc6f886670362 0x4612383cf0466 0x229a0d8c47d0981) (w 0x377a15bc3cf140a 0x256c19b813117a2 0x2a346324131856e 0x2fdc1e781311506)) (q (w 0xf3c15486a90022 0x8b40688233048e 0x119a068c9830023 0x229a098c3c51c5e) (w 0x4c4116ca370d4e 0x440688ea7062e 0x11ac18b89c681a3 0x3ac1e78ddf0262))) (q (q (w 0x3742068c01101a2 0xe645d98039153e 0x4c46f189c68263 0x366a098c3cf186a) (w 0x11aa098c131062e 0xf3c0988c650bca 0x134c2c186148263 0x16546da854d1526)) (q (w 0xd45c88dd109da 0x2e9a119c31713d6 0x133c2e68ab709da 0x156426f84d9006a) (w 0x4c4119861b0c32 0x2f0201ac01101a2 0x256a01ecab7007a 0x27cc01a40d18346)))) (q (q (q (w 0x5b41cd40358022 0x150460d8a188263 0xd600880350347 0x8ce0aa89a515f1) (w 0x4600881c70069 0x4401ac66d01a1 0x62e0c5839c838f 0x3aa035c06b0021)) (q (w 0x44339806b038e 0x1ae30287128023 0xe5a075c2530c35 0xbcc75e418b8316) (w 0xf6118803c838f 0x20fc42f81e10ffd 0xf1c19a42318f9e 0x94e3558818848f))) (q (q (w 0xf92154c6b113f9 0x112440142b79726 0xd7e32086fe866b 0x2ac21b0c4410e31) (w 0x1a9c1fb43918bfa 0xf1621e86d88737 0x272a1e5c64312dd 0x10fc06743cf81f2)) (q (w 0xfde357875c819f 0xf0221ec63f0d8d 0x3e401843c189e2 0x110e30287248063) (w 0x3442223c44b0e79 0x1aa4145444b88fa 0x1196132861c8517 0x2b6a226c44d0e59))))) (q (q (q (q (w 0x3e40db44ed8d56 0x66621f8198836f 0x265a282c0b90c69 0x10fc35c45158d5a) (w 0x16563588bae8b0b 0x197a2d4c43f1939 0xf943f745cd952a 0x18763148b848bcb)) (q (w 0x2ed214cc0f90531 0x1400046218376 0x162c08b348003 0x28522c0c0f90ddd) (w 0x11044f1462981f2 0x10fe21f8a768c6b 0xa1dfc6ad077d 0x2a426e400381f2))) (q (q (w 0x113c1f2845c8c6f 0x7344b587510caf 0xec1fc44418882 0xade15b877a87f3) (w 0x33a1c8c63f0721 0x1ab421e40cf8bfe 0x110e2248442887b 0x6ca0dbc6ab036d)) (q (w 0x17fc0cc41b38bf6 0x11262ff85148333 0x187228ac3111811 0xf94310461d8922) (w 0x600380008c43 0x72a001c1810005 0x197e04a82f112ea 0x3a6a343cb0b10b5)))) (q (q (q (w 0x3abc460469d85c6 0xa9e15386188d5f 0x1ac649886a71265 0x11a235cc1191049) (w 0x23ba363c3031622 0x2142364c8ed0d4e 0x1ac40bb870f0d4e 0x1b3e10c818a8d63)) (q (w 0x1b6642986a91099 0x1bbe434864510c5 0x1bde322820b11c9 0x1bfe40e83bd11d9) (w 0x1c1632183b1130d 0x1c6667c82611a19 0x1c765788f270395 0x230a343c68710e1))) (q (q (w 0xeac4aa47259662 0x2c7a396c8d311fa 0xeac129473d9c7a 0x1fda3aec9310e83) (w 0x1dc642f886d0602 0x2a8441e841b11dd 0x141e18685068f8b 0x35f23e3c40d1995)) (q (w 0x2a4431b47ef86a6 0x180c0b048039b6a 0x23f42fe88f882c3 0x5740088190902f) (w 0x20661868e0082bb 0x216640a83bd10e1 0x11623b0c76112ed 0x1d6c4c28ac11a16)))))) (q (q (q (q (q (w 0x1f863f187d90fc2 0x1d36342874d07e9 0x1f8e5aa851b16b5 0x2f6c1568dc716dd) (w 0x18aa3f1c5230fc6 0x67419f84c50cc2 0xcfc27980370aba 0x7c428e8814833b)) (q (w 0x180c13a82f115de 0x1a2c6c18c090fee 0x131622783e50116 0x39dc71580371502) (w 0x2174008885f0a36 0x133459946618ce6 0x208a43fc4dd09be 0x1f1426248239306))) (q (q (w 0x19cc0ce885f10ba 0x2972262c86b0022 0x28646fa84c50a36 0x131643f851919b2) (w 0x287441988b316d9 0x1d84459487f90be 0x12460487cf1143 0x21944398833049e)) (q (w 0x148c5a48a1919b2 0x19bc008885f0ce6 0x13144318a3b14b2 0x1a6c5268ade849f) (w 0x21cc4368a27049e 0x217c66c88331432 0x1a6e2d18ca8898b 0x21bc0088e2b098a)))) (q (q (q (w 0x388c19b8db690c7 0x198452c48ab9506 0x27fc68a8e0e8cc3 0x3024301866115be) (w 0x106c43283a11156 0x1314439883310be 0x3364431886f1c56 0x22e60088b491432)) (q (w 0x1d4434281a108b1 0xf9456f8985149a 0x22ac1e38db6923b 0x180c60486730e6a) (w 0x2874330891d1b72 0x21cc419885f0836 0x21bc71584c50cde 0x4450c8cd910c6))) (q (q (w 0x1e0442e48ab9172 0x16f62dd85bd0ce6 0x1a142de86611309 0x21fc3a88753149a) (w 0x21bc71588b91156 0xf9442f841b10c6 0x2d244328a1d0022 0x33644198a1910e6)) (q (w 0x19866e58ca88b7b 0x13344bb87cf17cd 0x24743018c0909a6 0x113c419841b098a) (w 0x287466c8a1910e6 0x228c438868708fe 0x13143308a190cde 0x13162de8e2b089e))))) (q (q (q (q (w 0x225c39a8e07174d 0x1e063018c090622 0x1cf43ec8a791611 0x1cf671e898514e6) (w 0x105439e878116fd 0x208c330867310ba 0x21cc5a48865143a 0x16f466c88331432)) (q (w 0x131442f866f1c56 0x16f66618e0e898b 0x269c35489850fb2 0x13144368a27049e) (w 0x28644398a1d0cde 0x22ca262ccd91066 0x131443746618a4e 0x1e066fa87e2898b))) (q (q (w 0x1e042628af7166d 0x37d44d385bc898b 0x26143ec8cd91066 0x21cc43686a9144e) (w 0x13141278a1d1432 0x27ec3d2424f90de 0x16f42fe86f48b7b 0x17ec47345bd8f4a)) (q (w 0x38f441e46f591d2 0x38cc470878182de 0x20240f0884a8fc7 0x218e13a8b1e9047) (w 0x21320c7c18f1195 0x1a1a43fc86d03c6 0x1b5a44bc7bd03c6 0x11c08284890e2a)))) (q (q (q (w 0x55c0ad84fd069e 0x28bc37980e90dc2 0x841f04047839a 0x2ca40e680470de6) (w 0x861d88649022e 0xef441d8011107d 0xd3c5f240478762 0x116c22e829501be)) (q (w 0x1bb43ad81af035a 0x5dc2058b1e869f 0x11e023881287c3 0x1226205898f1481) (w 0x2c743a883710f61 0x9d41ba89851632 0x46c6aa4371881a 0xb8459f8b128237))) (q (q (w 0x9d419a43758172 0x1b860458b2889fb 0x1bb60eb81871411 0x1c5657c8ea3163d) (w 0x23f440581e910d9 0x1ffc681823e9027 0x7a468187f2847f 0x163a11fc23f03ce)) (q (w 0x2e8c24a823b1d26 0x4432288f9092a 0x4450488f311fe 0x125600888fe8477) (w 0x14f442f86211c41 0x33d4604816102d2 0x19cc46d83e50b72 0x3bd41cf83290022))))))) (q (q (q (q (q (q (w 0x4405284df0076 0x163c11a803c8b1f 0x8ec24a80a50fce 0x14d201ec0111412) (w 0x39645a142358302 0x1804413423b91fa 0x25431a458f9052 0x2444437880d0c43)) (q (w 0x188617886208fcf 0x256a455c3bd0879 0xbee4a2895905f6 0xe741cf82650665) (w 0x2c8c4b385f88667 0x20bc0f38870873f 0x13401380d69173 0x18863108706809b))) (q (q (w 0x2dda48ec11912f1 0x1f8a491c25312da 0xf9430281551d86 0x1ad601986b4926b) (w 0x20c44398f0516c1 0x1c9e3938ba8927b 0x5724b7c2bb1251 0x25bc43446f78dee)) (q (w 0x36006898c92df 0x25d6008851d1165 0x135406c81650731 0x9c097833f16f2) (w 0x56400888b30462 0xf40f1878c931b 0x136052804c807b 0x9c06a806f09b9)))) (q (q (q (w 0x2634026803d0142 0x25d400882311166 0x263626a8b78807b 0x8f41628a6d1091) (w 0x594045843d1ba6 0x130c17985ff00a2 0x36406a849b112e 0x26342938b791812)) (q (w 0x43c2808f9d0ec2 0x22ec3e78027009a 0x20cc303844f007a 0x17fc2fc403d82b2) (w 0x9942db405185e6 0x18bc4c3423d8b12 0x1d4422c8bb70eca 0x1edc306859b130a))) (q (q (w 0x5043c642c5930a 0xdf473a45898276 0x18be13a89bb066a 0x1c241be8443042d) (w 0xba417786bb0412 0xbbe13a8e5f0c5e 0xdcc46688c710ed 0xbf41a581f901c6)) (q (w 0x20e458f8af902aa 0x18be20680f9155e 0x2bf23b2c0e318c1 0x1a0409585db13be) (w 0x1b741aa8cdb11ae 0x1acc35b86bb1336 0x21e4466840d01f2 0xbdc17e82e3118e))))) (q (q (q (q (w 0x90470089b88257 0x4840ae8cc71502 0xb6c3a887d90256 0xfcc04580911312) (w 0x9a413c87651486 0x103432f8c0907d2 0xbf417188cd01f2 0x340c41d42db85ee)) (q (w 0x44c06e881b0356 0x23404880bf0256 0x1b2c3a887d90396 0xfd43a589890dd6) (w 0x37620680f905b6 0x244071834b1589 0x25ac4c481cb07e6 0x27c466b875104f2))) (q (q (w 0x21e420680f901ba 0xc3467040dd918e 0x1a042ed8617060e 0xcbc2d1834906a2) (w 0x2c4a095c9b515fa 0x4ac0ae8cc71502 0x4ac59388d28257 0x9a407186bf0e62)) (q (w 0xfcc045808d0122 0x262452681cb07ea 0xfa43a8875312d6 0x1aac32f8c090c5e) (w 0x231c43c80f9081a 0xc0406e88d28257 0x3e40958c4708b6 0x376355862f081a)))) (q (q (q (w 0x9a47008b750729 0x170429a8c988257 0x4ac46b864f0d02 0x1cac07b832f01d2) (w 0xbf418086bb11a6 0x116c138834b05c6 0x1d441fa83f3188e 0x25ac4ff8a79149a)) (q (w 0x21e406e81c90de2 0x103432f8c09119a 0x376355862f01f2 0x3745cc837b0391) (w 0x103435580f90c5e 0x50c09e878e81bb 0x3a403c8b4a81d3 0x26e432181d903b6))) (q (q (w 0x1e61b786490322 0x2bc0748ce50f1d 0x21c44dc8079016a 0xdbc32481910c86) (w 0xc0447d407981ee 0x146c0c840e99012 0x35aa0d5c6490257 0x352213ccd9b196a)) (q (w 0x2a4216dc4910e6e 0x124426c85a50fa2 0xdbc32481910ce2 0x6ac4dc435581ee) (w 0xd561b7835506f7 0x2e121bdc36f06f5 0x2bc3118205027a 0x5a2e0ca81016a)))))) (q (q (q (q (q (w 0x3612311c429085a 0x50c0ed462f8bc6 0x288c07f80c88c9f 0x40408a86b30d76) (w 0x86422340018002 0xa9c3c240c985b2 0x17ec2ee81b681ff 0x456476894f0203)) (q (w 0x25640ce80b10f1d 0x2c0c17182dd016e 0x1d441fa845d04d2 0x253c378896b13fe) (w 0xfa4008890107ca 0x273a0dbc0110d46 0x674663878f0116 0x21c40db81cb0116))) (q (q (w 0x6de4ac80110d46 0x1c02153c1810c79 0x21c415381b7081a 0x3dca0dbc0111202) (w 0x50e0ed81d90286 0x1dba153c2650c35 0x75c0cf819b0eb2 0x1dba31ecd450286)) (q (w 0x50c31e8033015e 0x38a44a941439a8a 0x1f643428b270bb6 0x253405c88bd0f76) (w 0x100c2028f290cee 0x256c06880af1a52 0x3dc0eb866d0066 0x368a31ec011013a)))) (q (q (q (w 0x1dbc0cb863d1ef6 0x19dc05c80af016a 0x19dc2d286648c7b 0x1762355c4211d5a) (w 0x2a44654857f1bba 0x197633d865d1526 0x197433b88a30d55 0x22c64a8a3f128a)) (q (w 0x235417180d113d6 0x237c539465d8512 0x256c0688011013a 0x1e6a33dc0f70bf6) (w 0x3b0c66c82fb091a 0x19ec171860d0b22 0x2b042ee85b90ac2 0x344008809d0d4a))) (q (q (w 0x3dc4ad89530bf6 0xa60148228813b 0x2b605980ad0edd 0x3c4059c19703ad) (w 0x119a0cbc011068a 0x65e0cb842106ba 0x3dc37c8a3f0271 0x45c2264139821e)) (q (w 0x23545cd81388453 0xbd42ff80950022 0x6d4594882c8273 0xa245fe846b0742) (w 0x235407b813912a6 0x2ec0ac80950022 0x21bc19488bd101a 0xce4009800f032e))))) (q (q (q (q (w 0x4e676a81b48177 0x4e609c84631749 0x35a144c46307b5 0x20b407b83470dc2) (w 0xbec212899485f7 0x34dc18d83dd04c6 0x3b5400888d50742 0x3b405d81390512)) (q (w 0x21bc19480f10672 0x306423340bb832e 0x4405d834506ba 0x1a9c301899e8177) (w 0x19b433b895b129a 0x22f408780f70d96 0x2e3c79440ed92b2 0x3c676a81b508ce))) (q (q (w 0x3c440681590c75 0x3b645e810f01da 0x4e621286af0805 0x5a409c8b4f109d) (w 0x28a076c0bb01da 0x4e60eb81d9015e 0x108c79481b5009d 0x28c31e81da809f)) (q (w 0x3b443781390336 0x1aa403681d881db 0x1dbc4a989450336 0x13c4ad89170b56) (w 0x298c17184271e52 0x235445e8c4108ce 0x3b41ef879d0022 0x88c2308920809f)))) (q (q (q (w 0x16ac4a289670a42 0xb8c2138f29122e 0x4446a8c4108ce 0x1e7442781e107be) (w 0x2034027886f012a 0x13e45e80ed01e2 0x43c07b81170df1 0x17fc416801111aa)) (q (w 0xb2c136800a80db 0x1af419882e90e5e 0x56c1c480df003e 0x1cfc1a8859d02ae) (w 0x1c1456a87290dca 0x50c490870714a2 0x3dc49d8911113a 0x21bc2ff83e9021e))) (q (q (w 0x25641d888bd00da 0x13c416801111aa 0x14fc2a288028017 0x37e761853b003f) (w 0x16342d58dd517ed 0x120416682190cda 0x28fc1488729128a 0x235408780f70e0e)) (q (w 0x203417a85ff0022 0x248406f8953117a 0x1b4437800b0286 0x2e45e804f12a6) (w 0x2c08e81431241 0x4446a806d10de 0x22f44a9804f105a 0x1b61c188c08017)))))))) (q (q (q (q (q (q (w 0x5644a98b9b0015 0xcc420e8eca8017 0x1fbc319868281db 0x291452883a5075a) (w 0x1afc3e1873101da 0x13a427580630d66 0x1e2452685310a66 0x244444e899f14e6)) (q (w 0x34408780f71276 0x24bc00d866d12b6 0x1dbc088884f1242 0x50c0b4819f0336) (w 0x76456b81db19f6 0x20b41f4801111aa 0x22f44a985ff009e 0x6fa00dc00b0116))) (q (q (w 0x2304233808506ca 0x5540b484030cee 0x26643c1884f084a 0x2ec08780f70e0e) (w 0x235408b89530bfe 0x56404a880d0022 0x22f4005801b10de 0x19e4497804f105a)) (q (w 0x35a005c9530296 0x2e24054846b094a 0x197433b8bd88037 0x22f40d18ea713d6) (w 0x19e40058bfd0022 0x13e18e80ea8017 0x3dc4a686030e0d 0x68c0684085821e)))) (q (q (q (w 0x2ec0a589528177 0x10bc3c98ec68177 0x29fc19688830d7e 0x23c43781d902d2) (w 0x88410d808b012a 0x227458e84fd0596 0x4446a893b1222 0x214366872904ea)) (q (w 0x180c3528b0f0b72 0xb3a047c0f7021e 0x61444182210126 0x11a42028b1910c6) (w 0x23c17182ed05ce 0x43c07b893b1222 0x9d4301801111aa 0x3b62dc80850e52))) (q (q (w 0x340404e84651a6d 0x218c0bb884f0862 0x11a43cb846b080a 0x203430185b901ee) (w 0x764437409d81da 0x1992078c1690302 0x119c75683d71a92 0x22c0788863080a)) (q (w 0xb2c69b8219128a 0xc6c18a8b1d09fa 0x3b4406809d05c6 0x9d4497801111aa) (w 0x214394856111d6 0x3dc08786030b72 0x10542b7865c813b 0x254c0d1895b1d4e))))) (q (q (q (q (w 0x1bc402589ff0bfe 0x3dc4278c2703c2 0x24bc0c08011021e 0x3b6406886f012a) (w 0x248409cc021168d 0x359c4ac8159105a 0x254c4a283cd1a06 0x235408785ff0c0a)) (q (w 0x50e0d4886f012a 0x3b40a181590095 0x3dc4378181012a 0x20344978011021e) (w 0x624583876e81db 0x50e08881d7030e 0x1c5452284051169 0x1ca416582cd1d46))) (q (q (w 0x1c541c441978e0e 0x11a423584050742 0x1c1c39f819705c6 0x24ec4888143032f) (w 0x43c076801111aa 0x1ad43b7414381ee 0x22c56b81db1452 0x2744a680ed0286)) (q (w 0xe94104414391d6 0x88410d8a450306 0xb2c166826b07de 0x188a0c1c7070e52) (w 0x11a42358953054e 0x20b40c182e305ea 0x227455680a30ede 0x43c07b893b1222)))) (q (q (q (w 0x444045801111aa 0x3c40b481d70066 0x3b4406892f0286 0x23ac05d809d129a) (w 0x3a9a019c8bd0016 0x68c0a1cb0d0cba 0xcc2ff89531512 0x2744a680ed0022)) (q (w 0x22f400588eb0176 0x68c64281428067 0x3b400885ff12a6 0x23ac05d809d129a) (w 0x19720a1c8bd0016 0x1b020c1c0110346 0x131c1c482cd0046 0x2c7c38a832d00d2))) (q (q (w 0x221c55c8cc30742 0x22744ad8a11082a 0x4446a893b1222 0x23ac4278177013a) (w 0x1b3439f8729125e 0x43c5398a4d0e0e 0x60c767866901ee 0x22f404e894d05c6)) (q (w 0x2ec0a1800b0066 0x68c64284388307 0x22c16682f512a6 0x1c541c4811103b6) (w 0x1e5c23584050742 0x235449d891108d2 0x23ac42781770022 0x1c1c39f8729125e)))))) (q (q (q (q (q (w 0x60a0cfc10f01ee 0x3b4406819f028e 0x23ac05d809d129a 0x50c01988bd0016) (w 0x27629389588067 0x33ac4a940ed905a 0x2a4437804b0bfe 0xcc0ac89eb0116)) (q (w 0x23ac45e810f01ee 0xce05d892f0016 0xca05dc0b50c9d 0x52c04741438cea) (w 0x3b14047414785ea 0x19ac4a688eb01a2 0xcc45e800b0286 0x23c0a38952811f))) (q (q (w 0x23ac45e8143129a 0x1f2c36a408f8016 0x29cc0b4884f13fe 0x2a40a581d91716) (w 0x2534301810f01ee 0x35b4177414792a6 0x27fc0bc866b12b6 0x29cc0aa8a21161e)) (q (w 0x21bc08b814b0d4a 0x244444e8953028e 0x235408780f71276 0x9d430181590022) (w 0x318c2e4414b929a 0x1be4587834282f3 0x150406841838d4a 0x30cc2148b9c833f)))) (q (q (q (w 0x34040a58c0d1786 0x2354580884f0cea 0xc7c00d414b8022 0x23ac45e8143028e) (w 0x20340a980330016 0x19d4042401b811e 0x6c437814b1332 0x22f4047880d033e)) (q (w 0x2e019800b11d6 0xcc0058f9d1059 0x23ac36782c88017 0x22f408784090526) (w 0xb943f2800b11fe 0x1a9451088ff117a 0x3dc00583e5021e 0xbac1dc85f88037))) (q (q (w 0x27741f183208067 0x2dd42d182ad1d2e 0x23fc1d083bd12b2 0x2514301894d0016) (w 0x3a5a047c8bd0c0a 0x2774565832107c6 0x50e5ba85a3055a 0x3dc0a1806b1289)) (q (w 0x22f400588ff07ca 0x12ec5a64143901a 0x213c4b4859e828f 0x1a145db841b0f42) (w 0xf9445e893b113a 0x2934389800b11fe 0x17bc4ad85db0ea6 0x196c122810f17ce))))) (q (q (q (w 0xf94563875512f6 0x2c47f882d03e2 0xc8407b8959117a 0x2f9c2c885f30c36) (w 0x25ec0a189590cb6 0x43c07b8ac70eaa 0x20340f883e5117a 0x50e00588ff105a)) (q (w 0x23ac3a88d5f12b5 0x23c33b89850cd2 0x22f408780f70286 0x20b440681f107ca) (w 0x3f2047c00b11fe 0x261433486770ea2 0x23fc1f2810f01ee 0xbc404789530bfe))) (w 0x20b440681f1117a 0x254a047c00b11fe 0x27945c440fd80a2 0x1438c6e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,116844885044015501417558353684195412004568120665306304167050092554),(1,4036862325767483658215050264766353812169678862),(2,41210936217145906969877612866856468536),(5,16241926318),(6,1053944579668435079),(8,1581239),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(13,616567286365432135486651342880),(15,112710613434513),(16,1349333934173601101720012180902163007276195854),(19,11879522449),(20,10847144921538958262311),(21,10552627581337849225230),(22,8855419042361449373723),(23,14362001441),(24,316948317427429538154762461206),(25,2596440616364543559391027076005913),(26,16241877121),(27,1094501717473943699),(30,47758325767883440792018972),(31,1040432129505370247),(34,84629271669755058527059985),(35,702645112874147868),(36,475416732267682800230327386141),(37,2596440616365502790089456438468622),(38,10268844167),(39,132504842936489),(40,316948317537992910657586323488),(53,316948317169058025884256305169),(54,136902151209131),(57,96768768655499),(58,72846414743955679271780528),(60,136347428249630),(62,97025189417637408198803512),(66,1945688095635537967),(68,7121258451406152687760),(71,1090000314118111376),(77,163421989087055435124835434502),(78,16241598584),(81,1089958531266961546),(86,1089967327762595983),(89,102815008735379),(93,14429708423),(100,29246565749884066981198922950740492310),(102,316948317427267393174611607566),(103,11142342363015744405542),(104,16913416321),(110,30242472477686442374165415390542512145),(111,16711409809),(115,16241877082),(116,8633940996796946661425),(117,132504842797225),(118,16241328152),(120,1089949181256622107),(121,11584825526706189361181),(123,1982583),(124,516155),(125,9150269686871960772624),(126,4908937373992541177164779833647136),(127,72846377850447738093035693),(128,4612217505313005772859),(131,37781108803955435071840278),(132,136904768495797),(134,96768768565387),(135,63),(138,614088988508747883508677877825),(141,2008094739883495912427413026521098),(149,16711598166),(152,18278142597529453135686991503941672977),(154,1121528814138736845),(155,316948317427501617192095957034),(156,1483591886560431460325249550253034314338641147264004923406),(159,70729023460508926341406892),(161,1302673),(163,15772377303),(164,963857191877664907),(166,12618104419006816903193),(167,10551947470165694996494),(170,316948317427298918922094592022),(172,1982497),(174,14362820694),(175,73148867388627239540998204),(176,38689980141187128122269722),(177,1089956332109381766),(185,1000285777286429109445917474850),(188,13356082280993190141994),(190,11693407055853687609605208276125465695437935886367),(193,21270041529271338451366672248294596630),(197,1121499123901980838),(198,10671497355),(199,8043618185727237677083),(200,14362787926),(201,264946673867810079443064709137),(202,3383643),(203,17630790908628278510742391119454735616891041267726),(204,34154552733070276633559054),(206,1094503366741385363),(208,16174129201),(209,2072817),(210,7084387452663326171179),(213,136901412446263),(216,1053962173196869770),(217,37783285817038243526852668),(218,1089977225112289433),(219,5030639291294800331605622401753120),(220,4353940543891501867040),(221,12885426239),(227,72544183090809514660061227),(228,10551816850933027127318),(229,10551816850933027127310),(230,10551816850933027094542),(231,10551816850382935736334),(233,716158662482206859),(250,1679431),(255,91819019944070),(256,98967590625448),(257,98416089710726),(258,124804368777350),(259,1427393350507997788962507854914683611738660898),(260,14905419600110310195234),(261,5111736738432645308856166536142880),(262,104580127014837963555684380),(263,99515601338502),(267,23757373539),(270,2089335797133173826439968242941962),(274,1049465171377447046),(276,2231201244314849156951693955637265),(277,10847144912192706764806),(278,9298276004824792498305),(280,864778000343892001),(281,250478230740654905424069255582267346247706),(282,12765556771658043711519),(285,7464521003396424265348751452274735),(286,9150666051479267647654),(287,864777449781862431),(288,1035927981128999046),(289,8855473062466562695215),(291,100617461899411),(295,13423067166),(296,297137347494756763937762803746),(297,11806479192865622130720),(299,1053944579802652841),(300,37783285803524144297918512),(302,101716906614955),(307,16242270298),(315,15238100604649257042033),(316,9187564043223227007144),(317,247605539200129040543652315146),(318,10994736874783114616842),(325,37783101309038718351695904),(326,1053944578930204810),(328,73144734948611727179628566),(332,5821316506247402456388216608251918),(335,475416732267682800230327648288),(336,128452353101016640017219596),(337,14698602699),(340,11806425149670160719904),(341,8707921675160735064239),(342,136905372786861),(343,1040455772025577647),(344,711654513233231905),(345,1080990366889271354),(347,1135039059909247105),(349,309520676490623888115099762719),(351,5821343743647279904220655886131222),(353,47688650789385109689850340366119813142),(354,6428518515360123317238286445486453161018133798805715296780322),(363,1058446529491361943),(365,1040455773166420145),(375,2219279538096384769483252632565241283831209154189065445394),(396,86447125146329010460614670),(401,309517350985362228406894411790),(402,1292583126337929242),(407,1378131176279400466),(409,8597025012095827361942),(410,11142297321521979711530),(413,475416732267682800230327599136),(414,9187573055923462529205),(416,8855279415932480438384),(423,4828285576670411888094162774861960864594108442),(426,974903),(428,511837851565370892107901332318520995127328),(429,9187573047676252905653),(431,12618117929806504124441),(432,10551929459065653248025),(437,8855306451275415347344),(440,21270183506138260232078243377550065711),(442,1035927981598785695),(444,767558489956262898957086277647),(445,15436013623),(446,122406174417886809864421391),(447,139104396075184),(448,16241598492),(454,106114617516185),(455,12885418031),(456,13208413754460270542886),(458,8486322025807343861928),(461,1711436585998581845),(463,39881505258602975795028125355354816544),(479,34349391984554038639954255654332657459605073502225),(480,708174245916458614943049252976),(481,11745353875),(482,38688024574643932124889113),(485,93696215596104448922165270),(486,136905372819687),(487,96718788228419618752167965),(496,316948317427429541455109373981),(498,1572993),(499,74960485190077466081837190),(504,6368924221690545855929420603539496),(505,1414163272303001626),(506,1414163272302936090),(507,96718529974004235079254033),(508,15436669079),(509,981871590654828571),(510,851283146326794409),(511,1085468127255666827),(512,136902151110825),(535,1414190210337841178),(537,579425459663930105698895085702),(538,247605539200151558541587791895),(539,8634112174271495733382),(541,122407908650548009959440401),(542,544997684231520312),(543,71948177324236741347024346671300739086),(544,19647258394216945615552526),(545,4722830383870988599310),(546,96217938968721),(547,292170776262137352172796592150),(548,36574175471417937138941999),(549,136355616964813),(573,297137347494770285183347638311),(577,56826586155609843818239467277732888582),(580,316932297278594113466949410842),(583,13490184327),(586,16241844288),(589,9150449837458353037343),(591,15532626928410053623816),(597,1085480221950541969),(601,32039338462682140754927626),(602,7896026206101245640838),(606,623996740321928747607938793624),(610,132504574214174),(613,106115221545105),(624,27506087995559712257204238),(630,309512515282083774287235506190),(631,11693328996439845414002968658570520718397183115296),(632,8855148809893817745441),(634,1139539364089118924),(635,70730757467960454830981289),(636,6288141257870824840332470433357874),(637,96217938968603),(638,91277847448039477437923375),(639,136904633532440),(642,579425459663930092505896403078),(643,1085466478256726191),(644,1540278906820018198),(645,1540295949585891350),(646,1540295949585793046),(647,15827837887833084313622),(648,10671562887),(649,14631461015),(650,132504104607790),(655,16711868620),(660,16711778457),(663,33249408084036872913371178),(665,190221619118106),(666,1558295504352788506),(667,6369256027706776000641441565368346),(668,1892567),(669,2040012),(670,87421510402183),(677,16980181149),(679,500916415749506919409726149589796422803490),(680,702645114417717281),(681,118208171483271),(683,58034047809302028981575737),(684,136355079839911),(686,15705358563),(687,74962256293718157952106630),(688,16242262243),(689,1135040157473841213),(694,1116998272919207993),(700,32340979549718945017839630),(704,8681324441756734285428465414176794),(706,2596420795723314992150918663028768),(707,963870386419859479),(708,6752224489090489335836),(711,1053968766843346968),(714,792351447360743394244156686368),(715,1053968769125048378),(720,13282196230454150496295),(722,128658364383447),(724,6490985146439458115534816635379744),(730,842273746303819929),(731,9150666051479267508390),(734,16108011631),(735,247606446115877198397983440914),(736,1094501718279512223),(739,37783285803524145505853482),(742,7464550728467797512414501032820766),(745,8855121781696299016225),(746,869291496851210408),(752,37783285803501053144326176),(753,106114617548957),(754,6490995067490967796546843202420768),(756,8486484144393913065499),(757,13429734148749316948012),(758,2515288693821595256373964144181282),(763,136905372336301),(764,316948317427312446215329021984),(773,37783285803524145908678718),(782,73451099019193826653028502),(784,1427408324262059910443731619580831762051489809),(787,1622031),(788,38385170492571267276562905856058064922),(791,58337533795945429102469178),(794,4828285578332656777066466674635170098574516238),(795,13557293201),(798,1089977225246400655),(808,15503908879),(810,1053968771272532058),(811,11806208975238779502624),(812,16980525146),(815,2596309380213084938703359157944337),(816,1121501870935998497),(817,6862891440529069260833),(818,1117021365079818392),(831,792719855811936395),(835,9150449851754554531870),(836,16980517096),(837,96217066496030),(839,6125867125761287662362824324538382),(842,1292566082363932698),(845,136905372786888),(846,96218407903247),(847,5111761502067953694259276987883546),(848,9298276032309361516649),(849,12886196287),(850,1909596618669015102),(856,76171477202652687275352091),(857,14351864145614343323654),(858,1237127),(860,8043465012764586795031),(861,14315123789751604543522),(862,247605539200151558541587791890),(863,14942159955973048975366),(864,32039338462675541940060166),(865,15089887040847405711394),(866,708167595791297905581151739926),(867,106114617548942),(868,1135043458022514746),(869,3514655),(870,3547451),(872,316948317427312442916189970449),(873,2269453),(876,1135039057962737692),(877,3318037),(881,3514649),(882,3547417),(884,3416349),(885,3514653),(886,58034306113265254154682432),(887,1035945572643561502),(890,1080992565912526906),(891,623991301078203788449511563296),(892,316948317427298918922094559246),(895,9150422813657874776121),(897,14647165183078376472610),(898,38690090862212005377794073),(899,1945625415687979070),(900,3187043),(901,96217939001483),(902,3186983),(903,9298140883638609731611),(905,316948317427312442916190027793),(906,174244180207770985161403851521226193559578),(907,842273746773524627),(908,1040455770481967273),(909,3350827),(910,708167595791297905581151739918),(911,100616455315603),(913,8633760840166997958711),(914,9150449853955188408377),(915,2039943),(916,3547439),(917,3186995),(918,9150666030035837517881),(921,1139543757101211709),(922,8892384588107202551974),(924,1053968769527701568),(925,8486326530506415587462),(926,215084378436408864712979979731494746161211),(927,3547447),(928,96718677800160054364004384),(929,684627416971264024),(930,1400971),(931,27587070084458534076708077136792317092154812219426),(932,8634112134683976319087),(934,38690238400108310043115546),(935,80273610948675),(941,3547457),(942,6490985157319089344654892337651744),(943,1927646201550585903),(944,11745304721),(945,6125867102185684126416274194628622),(947,15771885707),(948,711649014735487006),(949,1035908187906162790),(950,32040223946946570214768650),(951,133050705985670),(952,8855301933380122583070),(953,1080944184179867760),(954,3383639),(956,3449175),(957,138555110064257),(958,3514711),(960,6862900449929091866651),(961,10551947467966604615705),(962,8597218666330316988586),(964,3514715),(967,1116972981198831736),(968,13577348635934796931113),(971,12953493680),(972,3449191),(975,133056612319343),(977,3383659),(978,131957100691567),(980,10551803340134145040406),(983,277331515939561726010775109666),(984,11806479192865622130736),(986,11437526296992653131814),(988,1135035764393869423),(989,15237587130514760253487),(990,9150404801458388541468),(991,10551929453568162258970),(992,86447125038196434277761038),(994,1135009371148263485),(995,38690238400111058822234144),(996,58032793268547388304646166),(997,94905289007684416478355482),(1001,3357640720225304567830),(1002,4427745545031753580595),(1003,963880283702419595),(1005,9150670556728431165638),(1006,26296350451642499535708185),(1007,132506923163821),(1008,63307079747301531581094337007936045104),(1009,8043618172539943247899),(1010,316948317427312446215597457440),(1011,4828440755068233279256029089777929847998529568),(1012,7708172342585058657895135278759962),(1013,1891582220159533118),(1014,4722861926662109847583),(1016,76171477306278366437531848),(1020,114861530536291476970496080),(1025,1135026963536380049),(1033,8855301933380123099169),(1035,1080990367291924544),(1036,136905372328105),(1041,8633778867209890963487),(1051,16175120599),(1052,316948317427312446215597522976),(1057,12214329398),(1067,50183225198597609352348236050682134542),(1068,9150296712868308394014),(1073,316948317427501596300368273434),(1082,19949416080169151672434694),(1083,784726025055273061952172939143496877368489757139030720530),(1085,118209782210702),(1087,8855148809891133005857),(1089,2028404386284037923462673126735878),(1091,11585118278274758623261),(1092,1540295949585768470),(1093,1020135434616428654256684531737),(1095,981864992377716826),(1097,247604330274331946661393530898),(1101,11585037196439035723823),(1103,1053968767246000158),(1104,7084337941111146422305),(1105,1135044011470176487),(1107,1135006073687965820),(1109,4464621029224815771673),(1112,96768164479022),(1113,864778000343957537),(1115,136355616964823),(1116,9150296712871999447073),(1119,4612095886679368613917),(1124,126458199982199),(1163,136905372475561),(1164,3288653839),(1165,1035947773277429850),(1166,2596363850481360290697436551389198),(1169,309512515282083774287235506198),(1178,2776739535346262457710316674159951775355101206),(1182,47525012556328940686151559836126920736),(1199,5030488239637206880251400811708446),(1200,1117019164310954048),(1201,623996742093032377854448730280),(1202,13208413754460270772294),(1203,131956831797359),(1205,3383583),(1206,2629919),(1207,38219726835336763110071001809206763552),(1208,2393596696664114799487050347364366),(1209,74961887021007882399752251),(1210,968374535803076641),(1211,13557424273),(1212,316932297167877614730114940942),(1213,3449209),(1214,16711901387),(1215,3383599),(1216,16242270332),(1217,2040049),(1218,1860057022767939646),(1219,38690090871222506388701240),(1220,3383611),(1221,3481959),(1222,1253517),(1225,1117024664487215302),(1226,9150454358654328406168),(1228,3547423),(1229,528171405177575932912538265659765367767057),(1230,465525886089247937276279581740601578700806),(1231,1927611017178497086),(1232,10552217703737335218207),(1233,8855301932278463569979),(1235,8855491084563197567006),(1236,96768768655519),(1237,12214288438),(1238,136354878636151),(1239,127005405601927),(1240,10551929453568162258958),(1241,21269818311336585866521929815190355985),(1243,136353804632183),(1244,136354878374007),(1245,11142315338119512449038),(1247,136355080093864),(1248,30225137972940911122120722),(1249,968374535870169230),(1250,810744701695393960),(1252,1080990366620901488),(1254,8855473083357954695207),(1256,1117024664419229808),(1257,21269940117223319196903894327599956000),(1258,1878051077359099935),(1260,1117021365884346474),(1261,1085494517279613073),(1262,139104396075240),(1264,1044962122311065775),(1267,792320314938127972792055300143),(1268,11745353882),(1269,142),(1270,819742552952848430),(1272,96718788228420168709439520),(1274,3449143),(1275,1117024664687747178),(1276,596758430023554081954715852832),(1279,3416379),(1280,2580767),(1281,38690238400125353480118301),(1282,12349448321),(1283,1134987379708313724),(1284,864771402066083904),(1285,837749804301860922),(1286,6862904954082770862138),(1287,9298010295745849467036),(1291,15503909066),(1292,2072776),(1293,2072729),(1295,126458200121478),(1296,3481903),(1300,87421711663243),(1301,3383607),(1302,117570471175457090184601610),(1304,3210048751038095417370),(1305,1135043459901522039),(1306,292170776262191395368325005326),(1308,963875885588340800),(1310,819735405792378934),(1312,96718788228419618752159773),(1314,316948317427298932117844934678),(1315,139101174358189),(1317,1040432131183337622),(1318,3416445),(1320,316949224121776236378945110041),(1321,9187564044322335940742),(1322,96768768688287),(1323,1117010367815278650),(1324,1117010365936230430),(1325,12215066743),(1327,14430134414),(1328,87421510426771),(1330,864778549428609088),(1331,824241204979908742),(1332,1540278906819895327),(1333,93698170950976262201860146),(1335,96217939001494),(1336,1116998272918937664),(1337,1873567821650051134),(1338,136905372541104),(1340,3416411),(1341,35666669377911228316827674),(1342,16107659376),(1343,38689980154697927004340250),(1344,15503909006),(1345,1040432681274704047),(1346,1085494517078286505),(1347,13758750879),(1349,1135039057694302232),(1351,891808394335355014),(1352,1663176),(1353,1638598),(1354,1080992564033478686),(1355,292180145990749774151243997198),(1357,1040432130981437511),(1358,1040432130981970062),(1361,1089973374874558525),(1362,12550651934),(1363,136353804820632),(1365,132502896615590),(1366,10671595659),(1367,37783285789990254262222880),(1369,102816149790859),(1370,37783285789990254262239274),(1374,1558295504352665629),(1375,16174882992),(1376,3481969),(1377,131957100232815),(1379,96718788228417968880746513),(1380,316948317427312444565524578333),(1383,10551785325185745502233),(1384,8486484158686758821927),(1385,9298010295746184970396),(1386,38690090871219207451164728),(1387,10671513742),(1388,10671472667),(1391,1873603008706560110),(1392,837748149664858128),(1393,1080983764786307162),(1394,747749033136291575730863915022),(1395,131951999442974),(1396,12214722614),(1397,9150639008432972570679),(1398,13356357000570459742306),(1399,2596420795723314992150918662979598),(1402,8855274911783164182555),(1404,38689980154698477364199450),(1405,2596309380213084992755351517659162),(1407,1433745),(1408,10551803352778528759833),(1410,4464607497534541529120),(1411,10671538311),(1412,7708172342585058639871938595741722),(1415,3481963),(1418,3416427),(1419,1540340481887232022),(1421,16175136877),(1422,316948317427298927719261487142),(1423,38689980154698477364133914),(1424,4464621008333423632416),(1426,1080943079768596527),(1427,1711436585461702716),(1429,14698414144),(1430,12885639232),(1435,1117025214578606280),(1436,1761484),(1437,1761483),(1438,7084252354570109820987),(1440,128657491845258),(1442,1269899),(1443,73146727413144469924741146),(1444,1794248),(1445,127008023068814),(1448,13557424287),(1450,16711991515),(1451,1053941280395296874),(1452,1558295504352436253),(1454,10671538315),(1455,128658296397871),(1456,86441406115155582617075737),(1459,9187347845152077373612),(1461,1679558),(1462,96718677547956825762299933),(1463,138554371817644),(1464,1085497268139204777),(1465,13356005721448725102666),(1466,136905372786864),(1467,10551947470165694996502),(1468,1671321),(1469,16174096433),(1471,138554640253160),(1472,9297870667660967288857),(1473,9298239976027773534337),(1474,127008023134358),(1475,891808394939449488),(1476,13288857745),(1478,1085494518957400233),(1479,106115221495953),(1482,8892199938323725557814),(1487,133042987573275),(1488,101167351980179),(1491,128657491853510),(1492,1654919),(1493,1135039612953886924),(1496,126458200146120),(1500,133051376476221),(1502,1121523315976364201),(1503,127008761110663),(1509,8043492068451037167649),(1510,129208053055693),(1511,129208053055688),(1514,11437373169657520209951),(1515,2072791),(1525,100615985414279),(1526,127000640020519),(1527,981886983818403975),(1528,86441553801714655652192281),(1530,10671472663),(1531,8855306451275415355536),(1532,12953518141),(1539,16175169641),(1540,1425454),(1541,14020102025498824941675),(1546,72844901917268156863602854),(1547,127008761258150),(1554,132506721845357),(1556,4237577169922119083631046638158712068173692962),(1557,118208171581587),(1558,1135039612953878729),(1563,13490315423),(1568,136902151110809),(1571,11806479192865622065184),(1572,1139547610493149365),(1574,7084346957107501006992),(1577,10671571089),(1578,15436792010),(1579,80274080784430),(1587,127006881923177),(1589,1654799),(1590,15771746443),(1592,1135039612953886923),(1593,1121528813870309581),(1594,15772262598),(1595,111611101716619),(1597,86441553801713007995387935),(1600,1089968428347293712),(1602,16174817453),(1605,16309428425),(1608,127007150432391),(1611,1121530463137489065),(1615,4237642543515028428393549876454362307396730914),(1617,2072825),(1620,16175136968),(1621,7121262966551994310710),(1624,100615985504398),(1625,10671538321),(1627,136355549880497),(1628,2535600817311215543840439949131810),(1630,6715331001493094449206),(1633,14020102025498287628317),(1634,9298239962829606625341),(1636,2535600816102142132265419658395682),(1640,96718677800160054565314592),(1641,114859759342582637420519456),(1642,117269494144196338226946082),(1643,37781330205425513064038426),(1644,1638557),(1645,96718788228419618550841369),(1646,122105197422654854925770786),(1647,129206375014545),(1649,12214829110),(1651,15772074038),(1652,129204831092790),(1653,16174817425),(1655,12214550582),(1656,111063963394187),(1657,12214681654),(1658,8633913992245169733770),(1659,1085463728604979342),(1661,102815008792718),(1662,13288988831),(1663,6899902026121131114550),(1665,1286297),(1666,106115221594269),(1667,896299898462388364),(1668,7121294492848293650486),(1671,7121294495598012334134),(1674,94905289007702009469853725),(1678,86441553689108172293513230),(1680,118211057164423),(1684,98416425255046),(1685,8633913992245169840270),(1687,1040432681274695830),(1688,8855419025868774957083),(1689,788210208669253766),(1690,118209245339783),(1691,133052987965608),(1692,118209715232907),(1693,8523413684433464967302),(1696,12282224775),(1697,15503450247),(1699,91819892392071),(1700,127008761372838),(1701,8523413693779313803398),(1703,8855274904080005603375),(1707,13356357000570392559658),(1708,127558852731046),(1711,96718677547955175890878481),(1713,963870386017198219),(1715,1761437),(1716,1135039612953632910),(1717,1121528813870399654),(1718,11585118260682304167978),(1723,864790096045736000),(1725,106114684657835),(1728,96217938993287),(1729,80274080784414),(1730,837768498281513018),(1731,138554237354140),(1732,788217355763269766),(1734,815247750492995727),(1735,101716571013289),(1736,12483264570),(1737,133603548201018),(1738,132506721984687),(1742,7932924197847889428614),(1747,2957607),(1751,127558852501670),(1752,96768768532615),(1754,138553096478876),(1759,11437373169657520111647),(1760,716156463526002742),(1761,13577348635934797389872),(1762,111225640025577860217970735),(1763,16979836958),(1764,2810159),(1766,1116992773615968284),(1769,136355549880488),(1771,8043744286519219970071),(1773,1121523315976298665),(1776,96720596293068917616107552),(1782,986380138286637190),(1783,247606446115881703097323814922),(1786,15771877406),(1788,1646745),(1791,1053962173062168714),(1795,128106460790951),(1798,842269899086995622),(1805,136902151151773),(1808,133603548414016),(1809,1040432681274720431),(1810,100615985537171),(1811,87421711728787),(1814,10604068894),(1815,103916131229862),(1816,1121521114201645228),(1820,963853886832238615),(1821,8633913996085943459883),(1824,7896044219949998620695),(1826,9150639005139001606187),(1833,96718788228420168440864793),(1836,1080969473349263407),(1838,792357796103220073476047437872),(1839,109412398870107956040917039),(1842,106115489980561),(1846,136905372311697),(1848,810742502202245148),(1849,2040027),(1851,1117019162029252638),(1852,50184320141681686332046676450519367720),(1853,842269348257308817),(1854,517290344804090521445893640713561082110000),(1855,87421711753363),(1857,15503335559),(1860,96217939001489),(1861,132506721984685),(1862,96768768688267),(1864,87421711687819),(1866,15772377223),(1871,9150639005135377129515),(1873,247607957310063223079140941863),(1875,1974448),(1877,1117012566570098778),(1878,106115490029721),(1879,106115020071065),(1881,6369300612288459218998474782474287),(1882,70729023424464184121835655),(1883,14020610960295069720636),(1886,8855491099955487432747),(1887,1135043457754038391),(1888,828762947891486873),(1889,2039965),(1890,1974321),(1892,911162559152462536124947824688),(1894,1121513967173492759),(1895,1080963428250927248),(1896,1116994974384054330),(1898,106115422855313),(1900,1117024661198004336),(1902,9150269673130078494743),(1909,1135033564296872055),(1910,1117012568717582426),(1912,1117024663345487984),(1914,133603548545088),(1920,16241877098),(1922,9298140900131283918875),(1924,1117019163908300858),(1926,1022435325195247754),(1929,1085494517145403559),(1930,1117024664487215319),(1931,9298212957725321977899),(1934,132506654875817),(1935,1067481769178652870),(1940,1089977225380847784),(1953,1040455771018895529),(1954,1053968771004162154),(1961,1080990368768385136),(1962,100615985438855),(1963,127008022716555),(1971,87421510402187),(1980,1117010364996706320),(1986,138553096503452),(1998,1794201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x359c0a386770e39 0x22c4bc81191242 0x117c3a8896b13d6 0xf9447f8159021e) (w 0x2c416814310de 0x3dc07e8ec5011e 0x5641f288bd021e 0x23aa07ec00b11fe)) (q (w 0x19a433b895b0576 0x22f407b8675125e 0x51e00588ff02b2 0x2e847aa818d0edd) (w 0xea446a814710de 0x20b404780fd0742 0x2032047c00b11fe 0x23fc0ac8ac70286))) (q (q (w 0xf9404780850eb6 0x200a07ec8bd0016 0x213a0a3cca31d86 0x256c3b7841b155a) (w 0x1f943938ca31742 0x25640a3880d05e2 0xe841d483bd11aa 0x56408780f701fa)) (q (w 0x253430188ff105a 0x22f400583e5011e 0xef47398958828f 0x20b400588ff01fa) (w 0x44449a40fd828e 0x25145aa839d0316 0x1c9c30d8b7514a6 0xef446a82e312b2)))) (q (q (q (w 0x394c0af87e50742 0x1d6c08780f708b6 0xf9404280fd10de 0x2c47f882d02b2) (w 0x22f4047894d0c06 0x5ac761884e828f 0x1aec359811302aa 0x18d400d80970132)) (q (w 0xecc22888d512b2 0xcc1d083a9077a 0x3f443780f7021e 0x21444e89111276) (w 0x23fc416815907ca 0x23c4a686030016 0x60a00dc147117a 0xce30186f90572))) (q (q (w 0x4644908d671771 0xb8c30c85db0066 0x6c02885f912a6 0x180c07e886f028e) (w 0x20b40ac808f129a 0xf9445e810f01ee 0xe0200dc00b11fe 0x20e450d895b0836)) (q (w 0x43c07b801b11fe 0xce0ac800b07ca 0x3e7430c84d30a99 0xbcc4a98d031436) (w 0x2c47f88bd05c6 0x286c00d40858036 0x9c33f876e811f 0x22c1be80db009a))))) (q (q (q (q (w 0x16d443787e70c6a 0x106c4758209109e 0x23c4ad8c470832 0xeac46a80850fca) (w 0x22744ac83bb076a 0x23fc45e893b1222 0x26143a887070036 0x2c1f2810f01ee)) (q (w 0x6c29381590066 0x1360138ea68067 0x9842bf8c4d0bb1 0x2a445498ca90be2) (w 0x1346fc8b791d4e 0x253430289450016 0x22f42ff89530c06 0x14d2005c0330036))) (q (q (w 0x1e240bd815501ca 0x20c260401b933e 0x741f588748067 0x56c1c3805f06ae) (w 0x1cfc01587bf02ae 0x3dc48889990dca 0x23540938159021e 0x13242f6401d90de)) (q (w 0x5541f58386810b 0x23e383873f022e 0x542072c1890e15 0x2c3cf8a9d05b6) (w 0x117447f40fd8ac2 0x100c2028f29028f 0xb8c12a80391a52 0x5a404582dd05c2)))) (q (q (q (w 0x26140aa86f90ea2 0x444005810f01ee 0x169c186861a8297 0x34407e815482a3) (w 0x19dc07b810d0cda 0x1c400582850026 0x43c0b4819b10de 0x2a038c11102b2)) (q (w 0x1c2c00541539566 0xe4c1c588d482bf 0x44408780f70652 0x1f9447f416b8432) (w 0x5ac20184051e52 0x1be404582e104aa 0x54c171815f10de 0x43c07b87070e7e))) (q (q (w 0x54e00582850222 0x3a3405881d901f9 0x2c14280130cee 0xd40a940fd80e2) (w 0xd60ac807101fa 0x20e2038c63d03b1 0x235403888ff0752 0x21bc051813b105a)) (q (w 0x3bc08780f70296 0x31c2038c66d01a2 0x2d4417080a38b06 0x137207ec0b919fa) (w 0x28e17084df0146 0x1bc41718a4d1d6d 0x28c04581cd0882 0x3ca447f80fd10de)))))) (q (q (q (q (q (w 0x1e7c2fd871912a6 0x10144ad80d100e2 0x2c08784030cda 0x25342b0811102b2) (w 0x1dbc0778d290cee 0x2dbc30c4071806a 0x2d0426e40a385a2 0x17ec4a980a301fb)) (q (w 0x9fc01a8677129a 0x19e4336800b00e2 0x19e401a80fc80e3 0x2e443740358cee) (w 0x3f604586f90147 0x19b40688071006a 0x564005810f01ee 0x3f201ac6b50222))) (q (q (w 0x1c6005810f01ee 0x39a07ec3b10711 0xfa4488887502fe 0x17ec0a8895281cf) (w 0xa1c13f894d1a6e 0xc1c69b414b8016 0x25342fd895302a2 0x1c6c3d941518016)) (q (w 0x137a0a9c27d0bd6 0xc440a3415f9e26 0x1fc259414785c6 0xfd4299829500ba) (w 0x1ba44ff8a79035e 0x1fe1ec836c80bb 0x22c05c81cb10dd 0x27ac0b5c00b021e)))) (q (q (q (w 0x62e1fa874b0d96 0x248421e813910dd 0x27ac59c808b0172 0x20b41eb89590a8e) (w 0xe840da89531a6e 0xc0c18883091902 0x10542348467109e 0x4446a818b080a)) (q (w 0x4e6005810f089e 0x4e447f840d0315 0x2c08781468273 0x5ac0af82de828f) (w 0x51c00586690f3e 0x1d2c4c486cb0ea2 0x57e09c895b07ea 0x1e7c2fa8583174d))) (q (q (w 0x186430d87350cd6 0x2a8a0c5c00b06fe 0x62c18888ff0a92 0x256c1f4800b02be) (w 0x1a341b6415f8272 0x25641de882d0216 0xe8419488d51892 0x18e4085807e833f)) (q (w 0xeac1d48959105a 0x1fc309819e80ff 0x23fc18683071a6e 0x67e194800b0622) (w 0x42c1b68639137d 0x152a0dac00b1c46 0x20b41de89590b5a 0x1fc46a83a1036a))))) (q (q (q (q (w 0x2a8c2fc819f0c2a 0xc1c18688ff1a6e 0x2c1f482e30622 0xca407b810f080a) (w 0x12b40b584dc80ff 0x25342e4899f0d96 0x1fc30c85db0bde 0x4e44ad8a7f163e)) (q (w 0x3dc08786a5161e 0x84427b407f82be 0x67e3cb8d3682bf 0x57c523800b0622) (w 0xf9418886690d12 0x4e44ad83e900fe 0xf4c1cc407f8016 0x57e2a487328273))) (q (q (w 0x2c143814b0f3d 0x6d61ae8a4a8297 0x125c26e807b1bfd 0x19dc12988ea84c7) (w 0x9f61d5826d82b2 0x137a13fc2370e2d 0xa1e16f82859c0e 0xa26005808b0631)) (q (w 0x2602149c2870c35 0x31d459c426d84da 0x12445b542958922 0xae629c8920854f) (w 0x6040888629168d 0x22c43783010882 0x13745a8880d0902 0x103466f84b718ea)))) (q (q (q (w 0x24bc475800b02b2 0x256435682b90cea 0x2d1a16dc66912b6 0x2d44240886f0302) (w 0x56400584b718ea 0x23fc0088675125e 0xb6e15c88eb05b6 0x12040458a9710dd)) (q (w 0x12dc63a84dd16a2 0x3dc16d8527105a 0xae40058159021e 0xba62968f8485b7) (w 0x1bc443784ad13a9 0x12840b580b909b2 0x2c1748cd913d6 0x254c16d88eb02b2))) (q (q (w 0x3c40c080a282d7 0x99c475800b02d6 0x21ba051c6770cd2 0xe246df811103ba) (w 0x43c07b821905a6 0xa2415c40f18016 0x1a4263815282d7 0x6543e38533052e)) (q (w 0xad403f8c470ea2 0x2c18888ff0c0e 0x5aa03fc15905c6 0x7640eb80ad0276) (w 0x1fc0b4818110de 0x23fc623875112d6 0x16e40ac82e30622 0x3444ad867711d6))))))) (q (q (q (q (q (q (w 0x24bc00580a30cd2 0x3a9c051407f8cea 0xa24143407f80fe 0x17ec4b589530c36) (w 0xea472988390ea2 0x2c0ac810f01ee 0xf9403f894d0572 0xe02051c8d5089e)) (q (w 0x54e0ac896b0f52 0x1d4412983ab0139 0x49c051882d02a6 0x103415c815911aa) (w 0x2aac2fd8952813b 0x1cc1d0828d1072 0x27411b8a8305b2 0x56408780f7081a))) (q (q (w 0xf9403f894d0016 0x165204ec3e9089e 0x28e0ac810f02be 0x28c46a8c7b0cb1) (w 0x9dc38387511332 0x56408780f70bf6 0xf9403f894d0572 0x2744ad83e9089e)) (q (w 0x3dc0c580308147 0xfa422783e502b2 0x28c4a9809d12b6 0x29120a9c2b9024e) (w 0xf940aa883907d6 0x54c32c416b889e 0x1cd204ec09d12b6 0x254c04e88d5046e)))) (q (q (q (w 0x1fc00583e90146 0x1d441ac86bc813b 0x25ac17e82f712f6 0x28d44bc880d0de6) (w 0xeac04580ab0512 0x9fc46a8287024e 0x2acc2c8876f01b6 0x24ec44e861b135e)) (q (w 0xf940ac810f01ee 0x2744758035089e 0x2c15c8b7512b2 0xeac1bc8b048147) (w 0x56446a802b024e 0x1cfc4cc81c10572 0x3dc22783e50e0e 0x38341994153821e))) (q (q (w 0x20b20c5c23713c2 0x86427783a90a4e 0x54c045895905be 0x26640c588d50056) (w 0x28c4a985fb0e0e 0x70404e88eb006a 0x43c07b893b113a 0x158415c800b02b2)) (q (w 0x113c1f2807f129a 0x2c0868162813b 0x21bc16a81db03b2 0x28e0058239013a) (w 0x2952076c3a901d9 0x274437800b0146 0x274437800b1352 0xa3401a80b2813b))))) (q (q (q (q (w 0xb6403980ad054a 0x23fc234807f05be 0x2952051c00b013a 0x28c1178d37054a) (w 0x23fc00584690f2e 0x178c0cf40a3813a 0xe842238b9f109e 0x3dc10c822f08d6)) (q (w 0x21bc093800b02b2 0x4446a82b90146 0x23fa056c09d11fe 0x23fc6bd809d033e) (w 0x2c05682d9013a 0x120454289528167 0x52c37c850d0d5a 0x8446ed828d12b2))) (q (q (w 0x56408780f70426 0x21bc093807f0ac2 0x1de403982d911aa 0xb7c045802b0de6) (w 0x23fc008800b015a 0x2cc05182b9013a 0xc2479484668057 0x2761d0802b0016)) (q (w 0x213c068816d02a9 0x43c07b84290856 0x49c23380a382b2 0x17ec00888d50572) (w 0x1fc4a6831112a6 0xac18483031a6e 0x2b647583a10016 0x2ce00580b913d5)))) (q (q (q (w 0x2cc437809d0159 0x1be404880e6813b 0x19b40688155148a 0x23540ac810f01ee) (w 0x162a048c3490022 0x120439f816901e2 0x1ab4148870702aa 0x119c1eb89591ba6)) (q (w 0x49c04888eb0146 0xae40ac810f01ee 0x23542278c810ac2 0xc241818d370022) (w 0x2c18889530bf6 0x27403f894d0056 0x244059886e8123 0x2766b5852a8123))) (q (q (w 0x26144ad87b71d91 0x254c2db85fb1946 0x140408780f7013a 0xf94171894d0572) (w 0x305c0158f430122 0x15844f08591046e 0x34ba04ec00b00fe 0x2abc1d088eb006a)) (q (w 0x2c08780f70bf2 0xf9401582e302b2 0x286c4ad809111fe 0x1f5c3b74035813a) (w 0x27401a8151048e 0x2c11b8c17177e 0x1fc2b082b90a02 0x27e44ac40358056)))))) (q (q (q (q (q (w 0x68c616869b16de 0x17ec0a88953042a 0x25340ac810f01ee 0x24447f802b00fe) (w 0x3b203fc03511aa 0x235403f85f902a6 0x23fc059886f006a 0xac171809107ca)) (q (w 0xae0ac810f01ee 0xd650c8cd90ac5 0x45c490851d1059 0x2e4038828910de) (w 0x26641b781590016 0x1c608780f70e0e 0x1fe2fc8b0501d9 0xf940ac810f01ee))) (q (q (w 0x1c426e4091889e 0x1c650c8a9101a2 0x359c73d801d1241 0x2db4129884f11d6) (w 0xea441c815f12b6 0x5640058525105a 0x1d44383807106de 0x7608780f7130a)) (q (w 0x74406830100fd 0x7608780f702b2 0x20b41d487331071 0x43c07b81591bf2) (w 0x258a03fc54900e2 0x2c14171809d81fe 0x2eac2d685b112b2 0x2c00e895300fe)))) (q (q (q (w 0x11f41b7802b02b2 0x3ac04e401d80e2 0x11f41888bab14ea 0x2761d8843c80ff) (w 0xac4a280a3821e 0xdbc03f895312b2 0x2de4416800b0056 0x1c423e801d11fe)) (q (w 0x76038847d0a76 0x24bc3c18c3710dd 0x2c2a48541109e 0x7423e8b79105a) (w 0x43c07b87071332 0xc4455f401d80e2 0x328c4ac86ad12a6 0x7406883e50016))) (q (q (w 0x24447f401d80e2 0x2c55f82e30622 0x2de404e882c80e3 0x1c44a9853b12b2) (w 0xac4a2810f08fa 0x1fe087843c80e3 0x2602048c02b128a 0x23fc4c2875104fa)) (q (w 0x7408780f707ca 0x2dc42e78d8e813b 0x1e5c2358d3704ca 0x2c188801d0fbe) (w 0x2460488953013a 0xec4416851d179d 0x244038801d0056 0x9b447f80ed0123))))) (q (q (q (q (w 0xf9447f89850ea2 0x27600e810f01ee 0xc0c2d981091a6d 0xac00583110612) (w 0x274048895900e2 0xe541418b6680e3 0x1004005802b08d6 0x256400e836f00e2)) (q (w 0x89200ec09d0122 0x17c42e884d91672 0x186c30c80b70f0a 0xdbc00583110526) (w 0x742fe89530f3e 0x1e7a038c02b128a 0xaaa048c02b0b9e 0x2c04886190bae))) (q (q (w 0x25142fe89530f3e 0xa1417040918056 0x22c05c87c0813b 0x24bc3a8896b013a) (w 0x186430a8675028e 0x1a4c1b781590016 0x742fe89530f3e 0x1e1204ec02b128a)) (q (w 0xb8c3e340ad8c26 0x2c1b780ad0c36 0xac4a285fd12a6 0x24404e85db0d26) (w 0x1c447f895b081a 0x19dc0ac88eb003a 0x19a4015801d0f3e 0x76015801d0f3e)))) (q (q (q (w 0x2de44ac88ab1059 0xac4a2810f0a76 0x7446a801111fe 0x15140d1895300e3) (w 0xf841a783f28123 0x24ec4758aa302ee 0x1c1c36688ff02b2 0x7446a801107ca)) (q (w 0x276427810f01ee 0x2b60158bcd0f3d 0x2e41de891d10dd 0x27ac41689210116) (w 0x5642258b791672 0x4447f83e50056 0x3a9c171801d11aa 0x1f92005c9590016))) (q (q (w 0x148c28d8035015a 0x3a9c171800b0a76 0xf940ac810f01ee 0x7446a801111fe) (w 0x2c9c780809c8017 0x14fc3ec8035125e 0x1c44c2847d0a8e 0x3dc00589530bfa)) (q (w 0xf940158945021e 0x7446a801111fe 0x20e2005c09112b6 0x113c1f2864d0ca6) (w 0xae337800a803b 0x199c481829f1c41 0x23ec1f285fb0df2 0x794015819d11e6)))))))) (q (q (q (q (q (q (q (w 0x292c088812f103e 0x2dc0588a09067e 0x22b405c885f092a 0x9e201ac0110376) (w 0x1c619e83d1055a 0x196c048ca9b0a19 0x23f403889010c82 0x1bcc4bd8779006a)) (q (w 0xe8440f81e5039a 0x388c4798111025e 0x282419f819d1496 0x2e405b80b110be) (w 0x4445681bb07ca 0x141a01ac4950056 0x1c67118a83066e 0xd600880350ffd))) (q (q (w 0x22b401a87451539 0x19cc67a409d8022 0x8dc01a809d015b 0x4424a802b115a) (w 0x1d1404580ac806b 0x22c54e8237092a 0x4401588ad006a 0x2a7403d8b4a806b)) (q (w 0x8f45258f0d013e 0xcdc71183c9046e 0xc141858d77092a 0xd400888ad0626) (w 0x2b543be8090813b 0x2744798641133e 0x4441d083c91202 0x17ec19b8a4b1c46)))) (q (q (q (w 0xc1418588fd1aee 0x22b40dd83e50626 0x1254008802b11f6 0x2ac16f4091806a) (w 0x22b401a8091046e 0x19043e440358022 0x2760bb883e8123 0x205a04fce591375)) (q (w 0x2b630385ff006a 0x8641ce846b0ad9 0x20bc24083f90722 0x13641d088270a36) (w 0x177421e860d05c6 0x2cec41b882b0b26 0x261435287b71316 0x43c33388310d4e))) (q (q (w 0x209c31f88290c02 0xa9c005851b105e 0x2a059c02b1672 0x19c400540d18ce6) (w 0x3ae333800a81cf 0x1e2c30c875b1bc1 0x280c0bb85330bb6 0x176c59b40ed881a)) (q (w 0x3de1948e2281e3 0x2aba07fc5fb1591 0x22ca086c30103d2 0x74306412f9ace) (w 0x1f843ab86811582 0x358c0e9401d88ba 0x137c0438d06828f 0x180c13a817c8297))))) (q (q (q (q (w 0xcac19682ee82a3 0x1a940a88729161e 0x26520a8c6030e0e 0x54e00884691d9e) (w 0x566415811d11a5 0x3c5a0afc54109e9 0x30241f4816381d6 0x1aa44c18ebc82fb)) (q (w 0x5f660483e902fa 0x58a0c5c9831295 0xad40c58e450d4e 0x1a9c4c1894e8317) (w 0x252c0c5866d12a2 0x239c15a817c8317 0x27dc35489510cda 0x202a0bec18b0c0e))) (q (q (w 0x234a0c5c8110d52 0xf9400888d90d52 0x24e4354893e833f 0x21cc354886c8377) (w 0x3af4354816283a7 0x3ac364416381a2 0x58c0be82751306 0x1aa4418416381a2)) (q (w 0x74c0ef84f102fb 0x45c05942158db2 0x4c60f08130844b 0x2c0211ec46907c9) (w 0x253a123c16d0d2a 0x2dfa133c9510d4e 0xf94753831d137e 0x2fe42bc426d9306)))) (q (q (q (w 0x2a9c358808b07aa 0x2d2466c89eb0b4a 0x1b241368c2d08fe 0x260c116826701a2) (w 0x3a9c171831d062e 0x252a133c0eb07ca 0x2e0a136c9510d52 0x108c21082b7171e)) (q (w 0x4740be427787ca 0x67c1f2801102b2 0x1f2c5008ace82b3 0x255c57a88e91056) (w 0x91c477417d8382 0x1b640be86a91062 0x2e0c202842d0846 0x1e5c2008c4108d2))) (q (q (w 0x67c3bd816307ca 0x5f613380eb04da 0x15e4123c08b13d5 0xc5415b8467080a) (w 0x1a4c0b681310316 0x9b40b183e50d2e 0x5f4171826701d6 0x9dc15b84668263)) (q (w 0x20c213bc3e5062a 0x62c0f082290a4e 0x1a4c09888ef04ee 0x3ac0cf877b02c6) (w 0x9f60be82e304ce 0x8a413fc5271055 0x23a413b818b03c2 0x1a4c13e86a90262)))))) (q (q (q (q (q (w 0x3ac0cf877b02c6 0x4c60be82e304ce 0x1b640becec30ef5 0x4c607582670262) (w 0x8a615b8d051705 0x5f613380eb02f9 0x12c437186eb0001 0x24b468a88bf0e96)) (q (w 0x148c29d8b490986 0x243c4ab882b03d6 0xbb417a8d4f1132 0x9b40dd819f02c6) (w 0xe840be86d9017a 0xa3c1f2877b07be 0x613380eb056e 0x22c2868dc90595))) (q (q (w 0x56426c89eb0902 0x146c2918a910322 0x4434b86930d22 0x3ac3bd816307ca) (w 0x108c000815984ce 0xadc1f2877b07be 0x562000c26701d6 0x3ac133877b07be)) (q (w 0xf94000846905c6 0x2a446d78bb08003 0x9841b5877b0a36 0x5f4233843908d6) (w 0x45fb8213140a 0xf9405e82b504ce 0x99c3bd852301d6 0x37c0e9400181d6)))) (q (q (q (w 0x40c5877b0262 0x762000c0eb04ce 0x23ba06fcad7034e 0x2098c8e90d52) (w 0x89471c40018056 0x363c2e7861682b3 0xc44235826504ae 0xf940008c090ef6)) (q (w 0x36543bd416381d6 0x3ac1f280011812 0x99412d8c1482fb 0xf94188816302fa) (w 0x460480eb0ef6 0x1e5c642822c82c7 0x3ac3bd83e50622 0x58e0b180011812))) (q (q (w 0x156c005417d8a4e 0x6ee05c8c08834f 0xe417042138002 0x146c10981db096a) (w 0x3024008831103a6 0x58c07583e50002 0x29540e9403982fa 0xe407580011812)) (q (w 0x58a01cc1631306 0x5b4064417d9306 0x108c36c82150262 0xe8415b81590bc6) (w 0x1a4423584691882 0x58c1f280011812 0x5f40cf80390382 0x4240b140c981d6))))) (q (q (q (q (w 0x5f407583031706 0x30241f280c90612 0xb4c26f419f8002 0x381c06480011812) (w 0x67e0cf83e50022 0x5f407583030451 0x30241f280c90612 0x7d454b42138002)) (q (w 0x146c29d8a8b0322 0x67c170808b0a4e 0x7840b180110d22 0xc3c0c582130db2) (w 0x460483e50192 0xe4075817d0d2e 0x11ac15282b68073 0x3ac1f2817d047a))) (q (q (w 0x358c06f40c98072 0x4c43ee81d303b6 0x101421484210db2 0x440c8803904d2) (w 0x58c2938a8b07ca 0x804338806d01d6 0xc44184830305a2 0x58c1f280011812)) (q (w 0x58c28d80c90072 0x15140af40018016 0x268c43f87e48073 0x1b600088e911fa) (w 0x126a064c7610461 0x25d40ae86410a4e 0x296c459885f07d2 0x32460441319166)))) (q (q (q (w 0x3bd2064c8b30bfe 0x1a8c7ce88f50e7a 0x22cc50d8903082a 0x23f20afc001107e) (w 0x8c40af80c9009a 0x32600581311166 0x149412741319b26 0xf443f415f9166)) (q (w 0xbc0af813103c6 0x22ca01ec8b30a3a 0xf6118803d009a 0x2fc08186d30101) (w 0x334c274829b00b6 0x1f940d781ad0d0a 0x1b9c3a8841b16b2 0x29cc53c89850fb2))) (q (q (w 0x267c3658bf11a3a 0x40b781550242 0x29e452687e880b7 0x1ec442e40818002) (w 0x236a05fc85f10e6 0x44f340c98192 0x1fdc0f387f28207 0x7c40f488148263)) (q (w 0x7dc4b841318262 0xfca0afc1f903f6 0x2a0b1c181081a 0x1894005417d8c56) (w 0x67e30f800a8317 0x11620d6c00108bd 0x432d41af8002 0x806279800a83a7))))))) (q (q (q (q (q (q (w 0x1a12109c0010c1d 0x430642158002 0x8a60008680844b 0x2a116c0010d05) (w 0x422d423d867e 0x986000861084b7 0x1be2132c00113e1 0x44bc42678002)) (q (w 0x9de0008a4484db 0x1fb213ec00114a1 0x44c242838002 0xa1e0008986850b) (w 0x1faa144c0010e0d 0x4539428f8002 0xa5e000899e8523 0x29fa14dc0010d49))) (q (q (w 0x40aa429f8002 0xa960008a0282ab 0x2a153c00119b5 0x457742ab9916) (w 0x81e0008206856f 0x2be215cc0011591 0x416142d18002 0xb4e0008e528587)) (q (w 0x1f9216ac0011611 0x458e42d98002 0xba6000895e85b7 0x2c7a176c001158d) (w 0x400242ef8002 0xbde0008ad4800b 0x1c4a17dc0011985 0x42c042fd8002)))) (q (q (q (w 0xc5600085848607 0x2a018c0010061 0x41e243178c3a 0xc6e00086288633) (w 0x18d2190c0010885 0x42fc43318002 0xcde000843e8667 0x1b4219cc0010d1d)) (q (w 0x403e433f8002 0xd0e0008a4080fb 0xf3a1a2c00110ed 0x42d443478002) (w 0xd5e000899a869f 0x1eea09bc001026d 0x406643598002 0xcf619e800a819b))) (q (q (w 0x1732119c0010465 0x432f43658002 0xd6e1ad800a86d7 0xf8201bc0370015) (w 0x441c436d8002 0xdfe00089d286f3 0x1cf21c0c0010f8d 0x40b043838002)) (q (w 0xe560008c0a82c3 0x1c121e2c0010e99 0x402543c98002 0x6760ce800a8097) (w 0x26ca1e7c0010c41 0x443143d18002 0xf66000871487a7 0x1421edc5c10015))))) (q (q (q (q (w 0x403540518002 0xe7e000839e80d7 0xb120dbc1b70015 0x40cb42c58002) (w 0xdc60008370832f 0x60a1eec0010911 0x404741838002 0x6e000801a811f)) (q (w 0x2a1efc00115f5 0x4076407180e2 0x3fe00080fe81db 0x721f0c0011cf9) (w 0x40a8401d8002 0x2e01e800a8003 0x33a01ec9a311d1 0x2384496892b04ea))) (q (q (w 0xf8e05c8a8082a3 0x28f21f2c3a906f1 0xb541fa44039b3a 0x5216ac177082a) (w 0x2cb2182c30b060a 0x3022185c83f05aa 0x15741ad441b8c06 0x293410a441d867a)) (q (w 0x4445258dd68843 0x109e571892a8847 0x10ae46885fb11a5 0x8dc47a81511811) (w 0x8920a8c2190022 0x27aa109c21304a2 0x3a4451e41d183a2 0x200a128c5531856)))) (q (q (q (w 0x3ac2a6442d9f3a 0x76200fc0e7003e 0x14da0e8c1db03a2 0x144467f84318056) (w 0x37040eb816913da 0x296c14486cd015e 0x3ac46c884315d2 0x7c3fd81eb1036)) (q (w 0x236200fc1d11076 0x2e3c68741d18862 0x119c26588a903a2 0x296c14486cd02de) (w 0x1fec7ce88cb15d2 0x216c0ef881b03c2 0x210c075883b003e 0x59465580d882df))) (q (q (w 0x2de426a816f07aa 0x77c0f0881b0ff6 0x7e41d801f10b6 0x3ac0f1842d10b5) (w 0x7b440d81ef0ff6 0x7e41d801f118a 0x7a029c05319b1 0x1ec44d541659a06)) (q (w 0x234a0b7c0eb11b2 0x11546148215184a 0x23142b6816f05c6 0x210c4638879119a) (w 0x235c0b280eb11b2 0x3640de899483a3 0x1d443ec81d11956 0x148c25489b7050a)))))) (q (q (q (q (q (w 0x33646b38499094e 0x2ba40b2801f1086 0x32e43ec821481b3 0x26dc4698285050e) (w 0x151c6b38499009e 0x210c463887919b2 0x2ba400f80eb11b2 0x38ea027c8d7048a)) (q (w 0x35644db41bd8056 0xe84200804e83a3 0x11a423584051a12 0x206c3fd81f1118a) (w 0x233a027c01f02ca 0x210c224825903a2 0x74646b80eb11b2 0x3144dd84210e41))) (q (q (w 0x3ac46c85dd03a2 0xc2446188a919e6 0x1014684842504aa 0xb8c00f8995196e) (w 0x23140278b9511a6 0x206c06c87fb03e2 0x13e00f8ec302ca 0x234206cc42908d1)) (q (w 0x39e4015870304de 0xa24386859d0e52 0x1bec37e843d05ee 0x22a446989b715d2) (w 0xc3c18f825103e6 0x210c43c88cd017a 0xb8c0e083490352 0xe8470d88d7089e)))) (q (q (q (w 0x2f600f804f1a0a 0x33ec0ed802b1d69 0x7c0728d8d147a 0xaac0a941d1809e) (w 0x2f40448cd903a2 0x59400f84291c36 0x1d440b74089809e 0x26dc574856d050a)) (q (w 0x2244628d671d86 0x59400f884305c6 0x234c2cd8c288113 0x1f640b784551d4e) (w 0x15b417b82850ea2 0x3b0c4db8ae911ae 0x21e446688c51ace 0x59400f8843118e))) (q (q (w 0x36404480eb11b2 0x226027801f0112 0x216c0f387971189 0x13c0b2881b0112) (w 0x230c71d85c6817b 0x139c0be80d10aaa 0x1df4015835f11a2 0x359c0c889b7052e)) (q (w 0x235c1b3835d1086 0x3ac46c846707ae 0x2f418f88d30bfe 0x7943fd8e651152) (w 0x216c0f388c50852 0x13c0b2881b0112 0x161c018401f803e 0x18da027c01f10b6))))) (q (q (q (q (w 0x26dc02781470982 0x150c465802b15d2 0x340c6b38ec30a8e 0x13c4d540899356) (w 0x15b4206825a809f 0xb4205ec01f118a 0x1cac359832f030a 0x18c402081050dae)) (q (w 0x21e4143815b02ae 0xa1436f801f118e 0xefc30483e08083 0x2e5445488d30a9e) (w 0x341468482e30612 0xe841db846708d6 0x6a446388790082 0xa143ec87cd0f6e))) (q (q (w 0x1b6c08281568083 0x104c23382090742 0x13ac0208405081e 0x2334022850b09d2) (w 0x1b7c0d4801f10f2 0x10614b877d050a 0x4440eb8b071979 0x206c46b80bd0082)) (q (w 0x43c14287510322 0x13c06888c319c6 0x359c67780890ff6 0x1046b389b68083) (w 0xac215404195d2 0x1066818040808b 0x146c464404f9d86 0x85c09b40899372)))) (q (q (q (w 0x3661408e8c817b 0x24c204ec09d11e9 0x1b02082c85102ee 0x3144dd40938126) (w 0x203c0f78850828f 0x1d5c560822482af 0x56e2ff82a905e6 0x6ba0b2c3ab04b5)) (q (w 0x240a0b7c2890eb6 0xa420c2c7c5167a 0x7462fd8b27149a 0x1daa0ebc1810649) (w 0x7ce3028b5f097e 0x24ca0ebc1d716ed 0x144a122c40d01d6 0x143c14b425181ce))) (q (q (w 0x6143e288da84ab 0x217c3438050830b 0x2c426f430990da 0x2460488900864b) (w 0xbf21a4c3a1072d 0x15740be42fd96be 0x42c0df417d8056 0x3f608e80fc8217)) (q (w 0x6fe202816907a5 0x1e5c23582571389 0xd0c4b687a886bb 0x1721afc1e3024e) (w 0xd9e16a83fb082a 0x302420d8275026d 0x237407c847308de 0xd762f1835c876f))))))))) (q (q (q (q (q (q (q (q (w 0xd541db83111d4d 0x34446e43bf81a2 0x2414639851e87ab 0xf5e32186491226) (w 0x3441db80b917e9 0x37b448343fb87ae 0x5a469585350472 0xeda11cc47108de)) (q (w 0x29e411c83d713d2 0x2e41fd88890eee 0xf5c06883b70b72 0xd841f58bd48473) (w 0x21021b0c3a905a6 0xd84410835f1a06 0x149c48943eb91e2 0xd8441083eb0756))) (q (q (w 0x1dfc3ad89990e7e 0x8e443081271112 0x34446e83bf11e2 0xa8c26c423987ae) (w 0x79c08b81d7120e 0x11c4237851d1042 0x34446e83bf11e2 0x75e11c89050922)) (q (w 0x12440eb8cfd10c1 0x3441db8239120a 0xc4c75341d787ae 0xa8e20681648473) (w 0x75c1b0c02b1219 0x11c4237823483af 0xefe3008296846b 0x8d429a84fb10c1)))) (q (q (q (w 0x15da1ebc47108de 0x11b41478799180e 0xa6c58785c50bb6 0x1804239810f0c8e) (w 0x75c485802b121a 0x3b0c33041d788de 0xfee075891487d7 0xf5a200c3b706c1)) (q (w 0xa5c12a87890222 0x956087847108da 0xd821eac0f907a9 0x2dcc1fd43d78bf6) (w 0x17ec14d8b0f081f 0x11cc237802b121a 0x75e1ea81d7121e 0x244c324851b1209))) (q (q (w 0x103a0ebc1d70c86 0xf56486847308de 0x14ba186c30d05bd 0x241c238847308de) (w 0x9d4015890d01ce 0xac48688af0836 0x2102207c0d111ba 0x65452682d519b2)) (q (w 0x6bc3a887531312 0x1c439a83a105c6 0x2374206840f046e 0x4447880d1185a) (w 0x245408781d7118e 0xac48680e7120e 0x1df44ce41af81d6 0x242423b846d077e))))) (q (q (q (q (w 0x11d40048007110a 0x241c1b0810f0c8a 0x6bc485890501ce 0xefa207c51b077f) (w 0x6be0d7840f116e 0x21842ff89e9115d 0x1df40b48181052e 0x11bc236899d14f6)) (q (w 0x1c442890908ee 0x243c23a84710012 0x34446e80f9035e 0x1e32080e7120e) (w 0x260d783d7121d 0x34446e82550801 0x138212ac0e7120e 0x22c1dfc86107d6))) (q (q (w 0x11bc3a78cf50e3e 0x39c483801108e2 0x231c39380d111ba 0xa0400a43d783ae) (w 0xd6c1eb80b1153a 0x231c11b80e7177a 0x444284435b83ae 0x38c43d38d2f0ef2)) (q (w 0x2a7413482810b96 0x11cc237846d0162 0x954322890b08e2 0x20021ebc1d7118e) (w 0x100643084e103d2 0x33d438f808b0156 0x24341ad83d70e9e 0x11c423782370056)))) (q (q (q (w 0x39c483801111e2 0x231c39380d111ba 0x954322890b03ae 0xfea1adc9050012) (w 0xb2423d82250bba 0x1eb43d187290f6e 0x11cc23782750b96 0x3e423c847508ee)) (q (w 0x23c417980d111ba 0x243c0eb88c70022 0xd6c4578361035e 0x244c00482550c8a) (w 0xefa003c905000e 0x11c4237808b015e 0x241c0eb88c70022 0x2606888dd01ce))) (q (q (w 0x8d40b489c310c1 0x243d587890a6a 0x67413a874f0b96 0x11bc2ff802b121a) (w 0x6bc487847108e6 0x39c48380d111ba 0x75c4638727000e 0x231c43d80068013)) (q (w 0xf5448740f983ae 0x1e1c587802b035e 0x237407c8861046a 0x956073890701a2) (w 0x952164c02b0339 0xb243a782558162 0x231c3938009115e 0x242a004c00703ae)))))) (q (q (q (q (q (w 0xedc31f835b9502 0x24489800701a2 0xd84636890c86c3 0x284200425584aa) (w 0x11bc12a808b015e 0x231c00888f108e2 0x2374073890703ae 0x1474410425581a2)) (q (w 0x11c423784e103ce 0x75c463801111e2 0x34446e80e7120e 0xdc39d4361800e) (w 0x2e405a874f047a 0x22c1b08861028a 0x95400381d7118e 0xd6a07cc0f903af))) (q (q (w 0x8d43c3898b12ca 0x244c0eb80f910c2 0x11cc23680070012 0x6bc48780e7120e) (w 0x3ca003c0d111ba 0x1a740e640098816 0x3ce3ad8999035a 0xc3207cc08b04d9)) (q (w 0x25b412d41af845e 0x7a419941d78392 0x25b40d6422f8602 0x29f447442358396) (w 0x72634a81c884ab 0x207c3ff81e510bd 0x6040e4430d8262 0x1244141819086b7)))) (q (q (q (w 0x359c5c043618902 0xd1e0f68346876f 0x281a176c1f105d9 0xefe7128f551d22) (w 0x234c4aa82a311d1 0xde2151c95711fa 0xa143a882a90e5a 0x32cc1cf42a9871e)) (q (w 0x273439683890222 0x259c227828f13ea 0x72a1c7c8d3056a 0x28b41be82cf00ca) (w 0x335466e838f0612 0x13e41c480e3069a 0x2c144fa8a210d96 0xa3c14d82970552))) (q (q (w 0x24e415a8967139a 0x1cb44aa88d31132 0x1dca1c7c007089e 0x2a0405080a50402) (w 0x26c40888191170a 0xa5c36588d304ce 0x28b41a686ba814b 0xaf404b8389070a)) (q (w 0xb9459282eb014a 0xa3c1548b0513ea 0x255446988991272 0x1c1c7844f0e5a) (w 0x36fc5408190814b 0xb040d687511456 0x642154c08b058e 0x45c093882b0a3a))))) (q (q (q (q (w 0xafc13642bd91a6 0x29415482bd039a 0xe3c227872d11a6 0xaa60758956814b) (w 0xd0c12682a70689 0x4447e803d00da 0xa2408b875b11a6 0x23a449c889902aa)) (q (w 0x43c003884d10da 0x23f401e837880db 0xf418c42a7821e 0x9341f842bd91fa) (w 0x1d6c366826504b6 0x1e940364265821e 0xafe08783e480db 0xf0c160c02b1585))) (q (q (w 0x61c00882a7058f 0xe641d0800f0682 0xac75e42a781ea 0x7bc054880a871f) (w 0x213428e8ef1054e 0x4e40ed801111fa 0x4b4530818701ea 0x5a41c782ee8273)) (q (w 0xb0432488e9082a 0x147448f42a79812 0x286c4ab82a7071f 0x213400783410786) (w 0x4e44698a61030e 0x4e61d482ec801f 0x15f413582730235 0xeb41d283210716)))) (q (q (q (w 0x3024535808b139a 0xca407a8a6f03ba 0x250c007882b01b6 0x1cfc46985170902) (w 0x272414d898b0512 0xb1c1008b850592 0x146c4aa40f5821e 0x3d40be862d0792)) (q (w 0xb24469800f1056 0x43c1638201170a 0x46e16a894a81eb 0x1e244c48a4d0056) (w 0xd1c18187510ea6 0x3894426817703da 0x2e844ab83a1081a 0x20ac00888fd01d6))) (q (q (w 0x61e073892d001e 0x255a153c3a9068d 0x46e075802b0236 0x1e2414486cd0fb2) (w 0x1924142884d052e 0x24b416380f5123e 0x43c0c388d301ce 0xb8c4d440f59c4e)) (q (w 0x174c09c81ad1812 0xe2410c8c531016 0x4e6087882b0752 0x220c25887090179) (w 0xac173894b0d76 0x88c110821b0596 0xe1c1c4832b1d46 0x1ca446989391132))))))) (q (q (q (q (q (q (w 0x1c08782890e7e 0xec47618954817b 0x764604808b017a 0x20ac629880b0786) (w 0x1924073892d058e 0x4ec469813d123e 0x3c07a811101de 0x22c0cb8c08817b)) (q (w 0x21340bb80df0786 0x4c09c88fd017a 0x4441f4800f1272 0x1cfc142875101de) (w 0x4ec46986490512 0x24b407a813d123e 0x43c00382c701ce 0x88c07e400f84aa))) (q (q (w 0x16344a14013821e 0x8642c884810ae6 0xec407e81d3029a 0x359c761891f12aa) (w 0xa5c3e6873f0efa 0x2f608782850512 0x192476c851b123d 0x340c41540ef86de)) (q (w 0x2f607780bd01eb 0x9c029c05301ad 0x3f42ba802081af 0x359c4aa891f029a) (w 0x43c0f281a91d86 0x73437989f50ef2 0x340c415815903ca 0x27ac04580ab1016)))) (q (q (q (w 0x21b407780bd0582 0x75a010c10f001e 0x247c20683bd0232 0x3b0c6b3895712aa) (w 0x4447e81e70a92 0x234c068802d11d2 0x39c007886d0042 0x86681882b021e)) (q (w 0x23a4016840d0631 0x3be20682a8817b 0x252c68e80810de1 0x16c4f5802b0116) (w 0x130c2a28957198a 0x24b42938b791de2 0x43c2808d31109a 0x4e609381d680b7))) (q (q (w 0xe3c47e800b00b5 0x39c007886d0042 0x293408d88e880b7 0x1bc406889ff14f2) (w 0x4f60fa8a308237 0x136a0c3c7610581 0x334141808b0902 0x4f40f0880b030e)) (q (w 0x49c5bc85251522 0x16c00888d30c92 0x84698884d071e 0x16e073800f10da) (w 0x44469811b0f05 0x55208dc82b125a 0x146c7a9413d821e 0x252a0c3c9d102ab))))) (q (q (q (q (w 0x36c068802b00da 0x16c27881871056 0x84073886d1a62 0x34415e406d801e) (w 0x220c3cd3111a6 0x27fc1dc83b31382 0x1f7437881d704e2 0xf448f83c10232)) (q (w 0xdbc068803711d2 0x1b4015894b030e 0x20ac278811b11fa 0x213449c80db00b6) (w 0x3c43680211a62 0x4e2010c10f01ce 0x43c47e88d30e5a 0x16e08782cc807b))) (q (q (w 0xb3a036c10f0595 0x43c0d6411b821e 0x61e08786568273 0x73a0cbc10f0395) (w 0x43c1c341a9821e 0x72e0878388835b 0xe120e6c10f04b5 0x43c13341cf821e)) (q (w 0x9560878b6083eb 0x9f212dc10f04ed 0x43c1424267821e 0x9de087828684e3) (w 0xa3a13ec10f0511 0x43c1484285821e 0xa260878296850f 0x1afa147c10f0535)))) (q (q (q (w 0x1c3594291800e 0xa6e0038cc8852f 0x87215ec10f19a1 0x43c305421d800e) (w 0x81e0038206858f 0xb6212cc10f04b1 0x1c1be42cb821e 0xb3e0038a2c859b)) (q (w 0xb6a16cc0071105 0x1c43a42db821e 0xbb608782f685cf 0xf2a17bc0070875) (w 0x1c1984303821e 0xd0608786c48663 0x16521bec10f0e8d 0x43c1994385821e))) (q (q (w 0xe1e08788568667 0xfda1a2c0070689 0x43c1ab4389821e 0x6ce08781b286af) (w 0xd6209bc10f026d 0x1c04d4359821e 0x8ce08782328137 0x17921b5c10f06d5)) (q (w 0x43c1bc438b821e 0xdfe087837e86f3 0xf221c1c10f0705 0x43c025438f821e) (w 0xe66087871c8097 0xf3a1cfc10f1279 0xf621d2c10f000e 0x43c02843ad800e)))))) (q (q (q (q (q (w 0x1c08782c480a3 0xdc60878370858b 0x23a0c1c10f0305 0x43c00d408f821e) (w 0x1c08780008037 0x1e08783de8003 0x720b5c10f02d5 0x43c081401d821e)) (q (w 0xee6087888a8207 0x592184c10f0611 0x43c0e84165821e 0xf060878ae483a3) (w 0x3f20b7c10f02dd 0x43c07940fd821e 0x75e08781d681e7 0x8d2117c10f045d))) (q (q (w 0x43c0e44235821e 0xd6e087835a8393 0x292151c10f0545 0x7bc42640a5821e) (w 0xf260588772821f 0x2b21e5c3e902b9 0x7043f140ad8022 0xf560e08780879f)) (q (w 0x3f20a6c6410299 0x4425a40fd8c82 0x4e31f801287af 0xf2a1ecc01107cd) (w 0x4425e420b8416 0xee632083b88797 0x65c0c383ed00d9 0x9f4365875b0e52)))) (q (q (q (w 0xa2c47343df8ebe 0xf9646d88e911de 0xbba1f3c23f0461 0x84412043e982da) (w 0x90645082308423 0xfb654a81270855 0x253a1f8c5fb1095 0x234447d88e70e82)) (q (w 0x105417743f792a2 0x20ec46188d90836 0xfee60488d11c76 0x2492200ccf51811) (w 0x18fc4ae86450a36 0x6240c2440f9292 0x146c4ae419b8336 0x23bc025863f0416))) (q (q (w 0x20c40f380d11266 0x444818873009a 0x1ee2210c2471292 0x108621084258056) (w 0x10a611b80ab19ed 0x27ac0458299032d 0xac4a884291812 0x20c40f384210ad6)) (q (w 0x44481836f009a 0x344782893311de 0x2cec24b442190e6 0x3415584dd09be) (w 0x7a40cb808b0853 0x4448188731e0a 0x103c14486cb01a2 0x2e4214442d8f72))))) (q (q (q (q (w 0x10a601580d1085a 0x15ec2408b890841 0x1cd430d82190b22 0x204414783131316) (w 0x25240688429081e 0x2042207c02b0f72 0x21cc21083e70326 0x34447780111206)) (q (w 0x302401589511266 0x1c3c1e84421881e 0xbc44778853030a 0x18fc19f43d19206) (w 0x3b0c418895d077a 0xcfe48183d11a06 0xcfc40883bf1005 0x1ee42078c090842))) (q (q (w 0x444a4802b12a2 0xcec477433f81a2 0xf463b880be877f 0x21641768b7b0f61) (w 0x103e138875110e2 0x21b443f81e701e9 0xdcc09e40f591fa 0x10bc10a437385a2)) (q (w 0x9417344218826 0x6960d288fa8853 0x3622216c2970d75 0x3604376442f9a8e) (w 0xa341088cf48863 0x6d60da8d2e8423 0xa3647a818111b5 0x39c6b380a901bd)))) (q (q (q (w 0x20f221cc18d01a2 0x90a21dc7fd03d6 0x26fa21ec3870446 0x32a4548831d142e) (w 0xc7675385190a36 0x10fe40581eb1099 0x203c07d807f100d 0x2ce4266851b142e)) (q (w 0x2144051884880ff 0x2ce4266851b142e 0xc7421f807f03d6 0x10e40598011003e) (w 0xf2c7678a0e80ff 0x9cc16c40fb82a6 0x1b341f982ef04d6 0x359c03f426b84fa))) (q (q (w 0x20240f5884a80ff 0xc3c28d83ca87e7 0xff4738430f9ace 0xc3c5528ed503be) (w 0x39941b1807f0166 0xc3e5eb8d670996 0xc3c158cd670561 0xb34104430f80fe)) (q (w 0x93e28c824e8797 0xedc00080d11079 0x211c41a801f1432 0x446e6830f1812) (w 0x1fc12781df1096 0x146c6b3802b0166 0x12ac59c424f8a32 0x359c12784f1063e)))))))) (q (q (q (q (q (q (w 0x147403f82b100fe 0x1ffc0f5883e80ff 0x147409741eb8aa2 0x93e05d812f80fe) (w 0x97616f825d05c1 0x34c06a825f00ad 0x14740f580b280af 0x15a03fcd6700fe)) (q (w 0x93c28c8b3909a2 0x1fc28e80a90c6e 0x254475f83d280ff 0x78c42e40d391de) (w 0x1fc09741eb907a 0x45608a895c80ff 0x4be71681e91011 0x2402127c0ab1811))) (q (q (w 0xc4c604425f9172 0xc3e52f85168563 0xc4e10c8c6705d9 0x1960328067026d) (w 0xafa033c3071811 0x10241be4307881a 0xede10c81ca86fb 0x1c421fec8191811)) (q (w 0x18044a744398522 0x18044684443928e 0x201408688e0888f 0x23ba086c8651266) (w 0x112649988d918f6 0x11360fc81f70235 0x34ba1f8c3f11099 0x17ec4a8425d84ba)))) (q (q (q (w 0x102c1bc444f92ae 0xba620682e888b3 0x230c468810111a5 0xba4439445b918a) (w 0x1176172826485d3 0x1034557827504fa 0x46c0e3805a88bf 0x71e000892a8237)) (q (w 0x97611b81b504b9 0x9721a3c3bd068d 0x4f40cb81110116 0x572230c2890d96) (w 0x44418d44639ace 0x119668188248637 0xd061e7831b0681 0x248c0b183a101ed))) (q (q (w 0xc6c5bb86f113fe 0x5ca07bc181081a 0xa441ab83890812 0x3dc6044173852e) (w 0x254418dc2bb0523 0xb34398435791f6 0xe261a6832f865e 0x2e9a233c1ff1a91)) (q (w 0x13476e446d96d6 0x11c601585a488df 0x292c039823d0405 0x3cc09c811105c6) (w 0x33d2039c2370eb6 0x1cd43eb82e301f2 0x36141e38e4101e7 0xe8412b8c2d1556))))) (q (q (q (q (w 0x3e60e0823700e2 0x134239c3b91039 0x106c1ac83a50ffa 0x57452b80f91812) (w 0x236c47688e708e2 0x3ac01588e310fa 0xabc192820481f3 0x4440da42af801a)) (q (w 0x30b455580f3114e 0xd41d0825701ee 0x3de15a823700e2 0x6d64a7864106ad) (w 0xc6a14cc299029d 0xf4a192c8111ef2 0x28cc0b0801b0712 0xd6a1abc181114a))) (q (q (w 0xd5c206831b08de 0x64c19284dd095a 0xdbc14c808b04ea 0x46440f41938ad6) (w 0x1ffc3208031009a 0xa640c980951202 0x3dc60481b50836 0x15ac07c847102ba)) (q (w 0x3de075802b06de 0x3e61e7818503ad 0x20741dc87750299 0x11b424080f91a06) (w 0x230c39281270056 0x57407588db11da 0x340c418419381ee 0xeac09383b901f2)))) (q (q (q (w 0x257422488d912d6 0x16ec2e183c481f3 0x13c41d80ed0706 0x2baa0dac40d11a2) (w 0x1bc449180310102 0x10340da8c7b024e 0x3e60c081c101f2 0xb5441f8d030a55)) (q (w 0x1bc44ff8a79149a 0x231448188fb18f6 0x5740758c2d01f2 0xac0c980f7136e) (w 0xdc15740f788e2 0x1ae407940378922 0xdc0ae8c2d1a06 0x7343a8896b0682))) (q (q (w 0x103411b80710742 0x3ce01588e11266 0x3bb413e845d155d 0x302420d827508e2) (w 0x1034015892b01e6 0x249c1b780eb1266 0x3ce07b88f511c2 0xac07ccb1708d9)) (q (w 0x1dd4238815d1bae 0x3ac49987410ea2 0x24c40798eab1196 0x3ce07b88e111ea) (w 0x199207bcd031039 0x1fc1f3802b009a 0xe12079c1c101e6 0x35c0c24193848a)))))) (q (q (q (q (w 0x268412e41b59436 0x8d43a8808b12d6 0x64a0ebc1810272 0x64e496827d0eb6) (w 0x35c01f80a10ee5 0xfe40980211056 0x572050c6510095 0xc404581271502)) (q (w 0x97460442458096 0xc96075895c855f 0x22c1a0c2991811 0x3bc44a58a81006e) (w 0xac1b7856b11d2 0x864088831686af 0x1bfc0cc82f304da 0xdc28e808b1812))) (q (q (w 0x6660158a571502 0x3912136c40d0649 0xfd4045811104ba 0x25ac4c4814f16ee) (w 0x60413683850ea2 0xbcc1de823484db 0x14740458c090166 0x19040ae8a81006e)) (q (w 0xd5c0cc818104da 0x355a0ccc0f30056 0x22c1988a170f5a 0x302417982751502) (w 0x15540d3892b006e 0x24b477684911326 0x664446892711c2 0xaa20ccc0f30d32)))) (q (q (q (w 0x113a154c8e90636 0x60a1abc46101d6 0x34bc6f785dd0222 0xe841da83bb11de) (w 0x1184039817f01d6 0x239c47182b5001a 0x60e13e875b070a 0x1bfc04581b50ff9)) (q (w 0x1441798331012a 0x1d6c1c281831812 0x21f447686f504fa 0x664154802b11c6) (w 0x22541e5409581e6 0x8920c1c9c102c2 0x4840c185650ace 0x22c3db8a8102ba))) (q (w 0xc41da83bb0812 0x6e417983df04e2 0xd5c60482c100a2 0x2540c0831b04da) (w 0xdbc079802b0552 0x958332 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20771581038279332745017201909806940191),(1,4036862325767483658215050264766353812169678862),(2,5030631862444568721908888289329208),(3,19647258443765338347929626),(4,11584848044704326213661),(5,105563720744993),(6,1053944579668435079),(7,131952066846832),(8,1581239),(9,93696215596118192817561625),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(13,35667370372196026923868179),(14,2535600816102179039253920196460576),(15,12214255649),(16,16107331696),(19,11879522449),(20,10847144921538958262311),(21,235),(22,8855419042361449373723),(23,14362001441),(24,35667370372187780586659862),(25,70730204146717879035895949),(26,127005874454574),(27,8634116676219976474799),(28,16980459751),(30,41210936123061253803760776063729524762),(31,4868350291209742308922582089605144),(32,136351656943670),(34,131953610055734),(35,702645112874147868),(36,475416732267682800230327386141),(37,35667370372187780586659854),(38,16174489745),(39,12215099446),(40,4353940543891233431584),(41,792719856348831886),(43,7379382256351304581254),(45,11142328842871013425166),(46,69288159441029950166332294769729028113),(50,4353927056184913911819),(51,132503030833198),(53,35667112000675510080503825),(54,11142328842871013457934),(56,1085494516138827951),(57,8782855341994136350569334242017311),(58,72846414743955679271780528),(60,136347428249630),(62,11843895192582221643832),(63,1761313),(64,126035128880801907468632090),(66,2515288693821595278891962281033762),(68,15436529783),(71,2393596698477835610841863950688281),(72,614076291983565666421236424726),(73,2150123607542141707589703103012874),(74,41210753645750728026666256924045213727),(77,13903901385238838151036934),(78,8043645193032022056987),(79,747788326361744865268194467854),(80,571993282266577020707739533343),(81,544997684231462937),(82,5030631847934949976176788349648927),(86,100612898152512),(89,14429650968),(93,14429708423),(94,4868318102953192130084776423186457),(95,792357794553666578273781809182),(100,7084387480707046834209),(102,35667370210042800435806222),(103,11142342363015744405542),(104,187),(105,41875712484218715762078459887800934426),(107,86321931624590),(108,96768768712843),(110,30242472477686442374165415390542512145),(111,8043618173089699971210),(114,96217939026059),(115,219),(116,8633940996796946661425),(117,253),(118,596724881225056973188738842653),(119,1080925487582650427),(120,1117025214175707245),(121,74962293187201910412099615),(122,1080969474289303585),(123,102265117949976),(124,12618626908584824987670),(125,5111781310922376953306458331742352),(126,11437526309087280939033),(127,292188005373649856338816401437),(128,4612217505313005772859),(129,11806425149670160793647),(130,9150566931048664883227),(131,37781108803955435071840278),(132,136904768495797),(133,6936791009569344266380),(134,41875103893079898557852363128656576577),(135,8855139778499468075025),(138,623996741834561727563368898625),(141,6125881982250684582246944434601998),(149,16711598166),(151,8633787874409145966625),(152,711652313672458273),(154,1121528814138736845),(155,4353927056184914296874),(156,1441187618644951072),(158,4353927014948731568150),(159,70729023460508926341406892),(161,1302673),(163,747748125482682656079890096145),(164,963857191877664907),(165,923324245475467406),(166,12618117929805699014681),(167,10551947470165694996494),(168,6125881982252345275668867631603802),(169,74962256122560483270262928),(170,1121528264046600304),(171,9150287701274698194977),(172,83566574952471),(173,34156139369243294849949728),(174,14362820694),(175,35667370210051597132808206),(176,4353913518994531672090),(177,94905288935630121780789279),(178,11806461178467179749408),(181,2393596699686761430456493125394454),(183,4353927033092619829296),(185,435581536260639390488881671462789463490566),(188,13356082280993190141994),(190,134155855347890),(194,1135012671697158205),(195,1441187618913386528),(197,1859763),(198,10671497355),(199,8043618185727237677083),(200,14362787926),(201,39881525649963089561582359601069121568),(202,3383643),(203,1288047087694594062),(204,41210753645750728026666272317208002591),(205,9298023791699646570557),(206,128657290354835),(207,2007267),(208,16174129201),(209,2072817),(210,8633941019883402027051),(211,15772475619),(212,1288046537603203086),(213,136901412446263),(214,11437512781245968695318),(215,1085494515534733454),(216,1053962173196869770),(217,4612217506962676211772),(219,614088989578920269453074063392),(220,4353940543891501867040),(221,10671480878),(222,837769589873303595),(223,57127463998939314816245807),(227,2609483935223619004177035856455533632640270367),(228,18136064199188913963876374),(229,11437512781245968597014),(230,1441187618913452064),(231,11437512781245968695334),(232,563014832191529020),(233,1693419988264484920),(235,38385170492553433296406812990801969183),(245,6862900449927347257377),(249,8486416584904092278831),(250,4353927014948731535374),(255,91819019944070),(256,14430134419),(257,98416089710726),(258,124804368777350),(259,17780493410353163441833349192282923042),(260,14905419600110310195234),(261,623991301078203773053731037216),(262,104580127014837963555684380),(263,99515601338502),(264,4746653355894328169277149863297158),(265,500915584819742856622223042931777964703778),(266,208915598770236),(267,23757373539),(270,255045873156951779398740230154),(276,1711436585663037500),(277,10847144912192706764806),(278,208915598835772),(279,35667481138223915909505041),(280,864778000343892001),(281,3732416488793656039763099454267418),(282,19647110820264355939172366),(284,16174669969),(285,7464521003396424265348751452274735),(286,12282388627),(287,864777449781862431),(288,864787346327044129),(289,8855473062466562695215),(290,4685697167805520401581859651452959),(291,15),(295,9731956782),(296,1728663),(297,11806479192865622130720),(298,10551929440923711389721),(299,1053944579802652841),(300,4612217505313005895728),(301,4353927028144481910806),(302,1040432130981806222),(303,9150449838560012861473),(304,13577312605488242360368),(305,579425459663930105700841275526),(306,8782530966036288813392776648802336),(307,4464607509629169451033),(309,19608344250490054730411587272662269958),(312,27716927598),(315,545000433883398200),(316,9187564043223227007144),(317,247605539200129040543652315146),(318,28991996014),(319,136905304703000),(321,495443792464633887),(322,28186689646),(323,27918254190),(324,28723560558),(325,37783101309038718351695904),(326,8043645209524696244251),(327,28455125102),(328,4685689742280203780257419433869343),(329,1085467577567010958),(330,15772475607),(331,1751918947952836614),(332,2170470394863982308192167309598734),(333,309521583996843522005055995938),(335,4353927029793413742618),(336,128452353101016640017219596),(337,6490995069910590485377454237941792),(338,4612172457219889520669),(339,11806208973589176360985),(341,1974473),(342,136905372786861),(343,1040432129304018990),(344,132503030603822),(345,1080990366889271354),(347,272366455901177885670498369550),(348,35667370255094191348776989),(349,309520676490623888115099762719),(350,11806479223652350337056),(351,35667370255094741574352921),(352,16107552879),(353,5821343728233365023669691516928022),(354,11419330897364244914622249034088114302728538488866),(355,4612217505313006092368),(356,14429905043),(357,4353927033092619763744),(358,14942074387581001416719),(359,14351814606019314769930),(360,4353927030343773601818),(361,11806208974138932191257),(362,940939013525403961419945697309),(363,1058446529491361943),(364,247605841542286926641138581510),(365,4353927023745898463270),(371,2140056527770289782790),(372,5111781293391660954475674055475230),(374,545000433480695864),(375,4353927030343773536282),(379,14942371661443848871953),(381,1711436585125765149),(382,579425455973910175991048962065),(385,11437526317883373985814),(386,810745251450986635),(387,309520677191600162916599595033),(388,5030631850959625915649516026200094),(389,7708172398802581336353148892610619),(390,864778000075456545),(391,118210788769934),(393,69822771538398457302024231),(394,272366455901177885670498418720),(395,8855477605104289628310),(396,2398346975798534291481),(398,16174997697),(400,463901001343385614),(401,309517350985362228406894411790),(402,16644014200),(407,133713242160255643263015469071),(408,71946696584522627977409102991677710350),(409,4353927033092351328288),(410,11142297321521979711530),(411,8782736489774328554754950251675662),(412,747786514375157185341655736334),(413,475416732267682800230327599136),(414,1121528813870047413),(415,9298244507118278729852),(416,3529404221034763698482176206299150),(417,11806208973589243486237),(418,10779801261958797815224602777770660464226436595730),(419,11806461178467112427545),(420,100617260679225),(423,792356585258722879859044245536),(426,974903),(430,8633945523490546639005),(431,26296534919090934823247901),(432,8523292078442600128543),(434,911200040096166688525549699102),(435,312071160099040055815785258366232608255925964108963857),(437,19647258389713345988214801),(438,35667370372191080933572637),(440,309518259229280469215993004079),(441,2393596698175604160441806284382234),(442,1035927981598785695),(444,4353927033092619829280),(445,15436013623),(446,225993278131884311654934208343272492151325775781773346),(447,279807698323392388059114111008),(448,4612172442925231636512),(450,96722588789153246367678496),(451,6125881982250684735394070776823822),(453,792357796324581029851909455904),(454,106114617516185),(455,544999333968666649),(456,13208413754460270542886),(458,1711436585663078507),(460,86446239720617418101612558),(461,1711436585998581845),(463,5801393134317497642352485331558432),(466,2393596710265083672469441400266769),(470,2393596710264899259083445711986714),(475,11437733491712637460502),(476,124528251295933721028591641),(479,5111642645316186852046206705025056),(480,91277958146518317667762190),(481,11745353875),(482,4612172440176452517914),(484,8855225365589321105520),(485,2028369720335754596056372753874959),(486,136905372819687),(487,981886983817388059),(488,6490995067490967931680126293966878),(489,35667370444245926192472090),(490,837755298705039387),(491,7896075745697146716294),(492,9150409306712719835270),(493,127008828481695),(494,19647221536763092773609498),(496,63145794036039231774494875204129857584),(497,127008022847647),(498,5111761502068322764249290024280096),(499,864777999537676319),(500,35667370232576192809263133),(501,136902083854369),(502,72544183072846247602348055),(504,1080992563899260956),(505,8633778867209890963481),(506,1414163272302936090),(507,6490995069910369124448569723273248),(508,15436669079),(509,5111746632280372515438552003559450),(510,136905372278830),(511,1085468127255666827),(512,8633913987295756763182),(513,7932816104309470052406),(519,41210956321281868320133216593932410910),(525,11677851755),(526,9187564044875044675765),(528,14020939695025690091546),(529,571994192503022884788084400151),(530,138553901154415),(531,1080992568060010586),(532,17531343075500812111306762),(533,1080992565644091446),(534,247603725516224686323537100806),(535,6457112614357087404170),(536,475421871456965930291498664000),(537,579425459663930105698895085702),(538,247605539200151558541587791895),(539,8634112174271495733382),(540,1328580582980009990),(541,6862891436130552782873),(542,411100980827020567232869563919178651787278),(543,8855139796094808236057),(544,19647258394216945615552526),(545,1117021365884354671),(546,96217938968721),(547,1053942375812751414),(549,136355616964813),(550,1360147563759820814),(551,1135039063197188207),(556,35667370255094191885647901),(557,594281948101817481657406373942),(558,71946493673769277959313629056103432224),(559,20771581030851692509331944057669541920),(561,12483534934),(562,119857304256536),(563,8523413693776897589382),(566,15705260230),(569,8356949500024082735220821265432608),(577,56826586155609843818239467277732888582),(583,13490184327),(591,15532626928410053623816),(610,132504574214174),(624,27506087995559712257204238),(630,309512515282083774287235506190),(638,91277847448039477437923375),(639,136904633532440),(642,579425459663930092505896403078),(645,1540295949585891350),(646,1540295949585793046),(648,10671562887),(650,132504104607790),(660,16711778457),(665,190221619118106),(668,1892567),(669,2040012),(670,87421510402183),(680,702645114417717281),(683,58034047809302028981575737),(684,136355079839911),(687,74962256293718157952106630),(694,1116998272919207993),(707,963870386419859479),(708,6752224489090489335836),(711,1053968766843346968),(715,1053968769125048378),(720,13282196230454150496295),(722,128658364383447),(734,16108011631),(735,247606446115877198397983440914),(739,37783285803524145505853482),(745,8855121781696299016225),(746,869291496851210408),(752,37783285803501053144326176),(756,8486484144393913065499),(763,136905372336301),(787,1622031),(791,58337533795945429102469178),(795,13557293201),(808,15503908879),(810,1053968771272532058),(817,6862891440529069260833),(818,1117021365079818392),(835,9150449851754554531870),(837,96217066496030),(842,1292566082363932698),(845,136905372786888),(847,5111761502067953694259276987883546),(848,9298276032309361516649),(858,1237127),(861,14315123789751604543522),(862,247605539200151558541587791890),(864,32039338462675541940060166),(865,15089887040847405711394),(867,106114617548942),(869,3514655),(870,3547451),(887,1035945572643561502),(890,1080992565912526906),(891,623991301078203788449511563296),(895,9150422813657874776121),(900,3187043),(902,3186983),(903,9298140883638609731611),(911,100616455315603),(913,8633760840166997958711),(914,9150449853955188408377),(915,2039943),(916,3547439),(918,9150666030035837517881),(922,8892384588107202551974),(924,1053968769527701568),(925,8486326530506415587462),(927,3547447),(928,96718677800160054364004384),(929,684627416971264024),(932,8634112134683976319087),(941,3547457),(942,6490985157319089344654892337651744),(945,6125867102185684126416274194628622),(947,15771885707),(948,711649014735487006),(949,1035908187906162790),(950,32040223946946570214768650),(952,8855301933380122583070),(953,1080944184179867760),(954,3383639),(958,3514711),(964,3514715),(967,1116972981198831736),(968,13577348635934796931113),(972,3449191),(977,3383659),(978,131957100691567),(980,10551803340134145040406),(983,277331515939561726010775109666),(984,11806479192865622130736),(986,11437526296992653131814),(988,1135035764393869423),(990,9150404801458388541468),(991,10551929453568162258970),(1001,3357640720225304567830),(1002,4427745545031753580595),(1005,9150670556728431165638),(1016,76171477306278366437531848),(1020,114861530536291476970496080),(1025,1135026963536380049),(1035,1080990367291924544),(1041,8633778867209890963487),(1091,11585118278274758623261),(1095,981864992377716826),(1097,247604330274331946661393530898),(1101,11585037196439035723823),(1103,1053968767246000158),(1105,1135044011470176487),(1112,96768164479022),(1113,864778000343957537),(1119,4612095886679368613917),(1124,126458199982199),(1163,136905372475561),(1164,3288653839),(1165,1035947773277429850),(1169,309512515282083774287235506198),(1200,1117019164310954048),(1203,131956831797359),(1205,3383583),(1207,38219726835336763110071001809206763552),(1209,74961887021007882399752251),(1211,13557424273),(1213,3449209),(1214,16711901387),(1215,3383599),(1220,3383611),(1222,1253517),(1228,3547423),(1235,8855491084563197567006),(1238,136354878636151),(1243,136353804632183),(1244,136354878374007),(1245,11142315338119512449038),(1249,968374535870169230),(1256,1117024664419229808),(1260,1117021365884346474),(1261,1085494517279613073),(1262,139104396075240),(1268,11745353882),(1269,142),(1274,3449143),(1279,3416379),(1283,1134987379708313724),(1284,864771402066083904),(1285,837749804301860922),(1286,6862904954082770862138),(1293,2072729),(1295,126458200121478),(1300,87421711663243),(1301,3383607),(1305,1135043459901522039),(1308,963875885588340800),(1310,819735405792378934),(1317,1040432131183337622),(1318,3416445),(1322,96768768688287),(1323,1117010367815278650),(1324,1117010365936230430),(1325,12215066743),(1330,864778549428609088),(1331,824241204979908742),(1332,1540278906819895327),(1335,96217939001494),(1336,1116998272918937664),(1340,3416411),(1344,15503909006),(1347,13758750879),(1351,891808394335355014),(1352,1663176),(1353,1638598),(1354,1080992564033478686),(1358,1040432130981970062),(1363,136353804820632),(1366,10671595659),(1367,37783285789990254262222880),(1370,37783285789990254262239274),(1374,1558295504352665629),(1377,131957100232815),(1384,8486484158686758821927),(1385,9298010295746184970396),(1388,10671472667),(1391,1873603008706560110),(1392,837748149664858128),(1395,131951999442974),(1397,9150639008432972570679),(1398,13356357000570459742306),(1407,1433745),(1408,10551803352778528759833),(1410,4464607497534541529120),(1418,3416427),(1421,16175136877),(1424,4464621008333423632416),(1426,1080943079768596527),(1427,1711436585461702716),(1429,14698414144),(1435,1117025214578606280),(1442,1269899),(1450,16711991515),(1451,1053941280395296874),(1454,10671538315),(1455,128658296397871),(1466,136905372786864),(1467,10551947470165694996502),(1468,1671321),(1471,138554640253160),(1474,127008023134358),(1475,891808394939449488),(1476,13288857745),(1478,1085494518957400233),(1492,1654919),(1496,126458200146120),(1509,8043492068451037167649),(1510,129208053055693),(1514,11437373169657520209951),(1525,100615985414279),(1526,127000640020519),(1527,981886983818403975),(1540,1425454),(1557,118208171581587),(1558,1135039612953878729),(1571,11806479192865622065184),(1577,10671571089),(1578,15436792010),(1579,80274080784430),(1589,1654799),(1592,1135039612953886923),(1595,111611101716619),(1597,86441553801713007995387935),(1602,16174817453),(1608,127007150432391),(1611,1121530463137489065),(1615,4237642543515028428393549876454362307396730914),(1620,16175136968),(1624,100615985504398),(1642,117269494144196338226946082),(1643,37781330205425513064038426),(1644,1638557),(1649,12214829110),(1651,15772074038),(1652,129204831092790),(1653,16174817425),(1656,111063963394187),(1657,12214681654),(1658,8633913992245169733770),(1662,13288988831),(1665,1286297),(1674,94905289007702009469853725),(1680,118211057164423),(1685,8633913992245169840270),(1689,788210208669253766),(1690,118209245339783),(1692,118209715232907),(1693,8523413684433464967302),(1696,12282224775),(1697,15503450247),(1701,8523413693779313803398),(1711,96718677547955175890878481),(1715,1761437),(1716,1135039612953632910),(1717,1121528813870399654),(1718,11585118260682304167978),(1728,96217938993287),(1729,80274080784414),(1730,837768498281513018),(1731,138554237354140),(1732,788217355763269766),(1736,12483264570),(1747,2957607),(1752,96768768532615),(1754,138553096478876),(1759,11437373169657520111647),(1761,13577348635934797389872),(1762,111225640025577860217970735),(1763,16979836958),(1771,8043744286519219970071),(1786,15771877406),(1809,1040432681274720431),(1810,100615985537171),(1815,103916131229862),(1816,1121521114201645228),(1821,8633913996085943459883),(1824,7896044219949998620695),(1836,1080969473349263407),(1838,792357796103220073476047437872),(1839,109412398870107956040917039),(1846,136905372311697),(1849,2040027),(1851,1117019162029252638),(1855,87421711753363),(1857,15503335559),(1860,96217939001489),(1861,132506721984685),(1866,15772377223),(1871,9150639005135377129515),(1875,1974448),(1877,1117012566570098778),(1878,106115490029721),(1879,106115020071065),(1881,6369300612288459218998474782474287),(1886,8855491099955487432747),(1887,1135043457754038391),(1888,828762947891486873),(1889,2039965),(1890,1974321),(1894,1121513967173492759),(1896,1116994974384054330),(1909,1135033564296872055),(1910,1117012568717582426),(1922,9298140900131283918875),(1924,1117019163908300858),(1930,1117024664487215319),(1931,9298212957725321977899),(1934,132506654875817),(1935,1067481769178652870),(1953,1040455771018895529),(1954,1053968771004162154),(1961,1080990368768385136),(1963,127008022716555),(1971,87421510402187),(1980,1117010364996706320),(1998,1794201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238401584270325 0x2560798199012a 0x3afa0c1c0ab1501 0x15b4276819381d6) (w 0x3b445408a5b0116 0x66604a8eab136e 0x6c0ae85bf17a9 0x25dc05584ad1502)) (q (w 0x1cfc17c82ff0ffa 0x2c141bc822f1812 0x23a437a8b2104fa 0x21f447688c30e4a) (w 0x66404a80f311c6 0x17ec122401b8056 0x89646b894f036b 0x2861d5842b0141))) (q (q (w 0xf2136c0b70791 0x9b4540815d01de 0x3cc01080a51812 0x6c0c08199012a) (w 0x17ec0c180e88043 0x14402582351812 0x60454080a10116 0x102c0908344807b)) (q (w 0x2344215883b0062 0xeec4668879009e 0x2860c083ab076a 0x13c21584591075) (w 0xfc42a48950814b 0x49c1af85fb1246 0x57405080a5048a 0x6c0108225007a)))) (q (q (q (w 0x66404a80f30056 0x375c0c188048037 0x2c840b5822f1812 0x232c1d5802b084e) (w 0x6c4708931125a 0x6e07980950332 0x69c47d86510531 0xd41b7856b1e2a)) (q (w 0x23ec72f89028043 0x1e4c10b802b1436 0x464090881f059a 0x2b7c0258031162a) (w 0x2b4010815d0c82 0x22042b581c1006a 0x23f448088db11ea 0x23ea010c0f30036))) (q (q (w 0x2314538802b036a 0x23d446d88fd0042 0x3d200dc0f30036 0x38bc08540218382) (w 0xc1403b80830292 0xb7c67a8a9d04ba 0xc8a01ec0ab046e 0x22c6048a3305e6)) (q (w 0x35c01e81811436 0x295c776825f129e 0x1fc01786411ef2 0x2c01f802b03d2) (w 0x704079801b03ce 0x2c681830c812b 0x340c41440a18382 0x15c03784c0814b))))) (q (q (q (q (w 0x35c0a584dd091a 0x2944dd808b09be 0x3a0c179827d0e52 0x28401e8c090582) (w 0xac01f809501ee 0x704005807f01e6 0x35a01fc01b03ce 0xcc02b406f8156)) (q (w 0x137c06b814b091a 0x8fc4bb80ab1d06 0x6c01581c10016 0x3340bd86bc8067) (w 0xd34477808b0832 0x40c07580d70436 0x1ff440e825b1b7e 0x2384471887d0e4a))) (q (q (w 0x9f439f875b024e 0x24fc1e589ba80af 0xcb4195821b0812 0x40c3d88e5d03f6) (w 0x4541d5825b1b7e 0x3024179805701d6 0x1d6c394873f0066 0x7a40e0800b04fa)) (q (w 0x7c09389b703ce 0xac010807f005e 0xce079801b007e 0xb04097806f1051) (w 0xac01080330bf6 0x6c00580f303ce 0x13ac19740218382 0xf4c0e2834d0a16)))) (q (q (q (w 0xdbc01a800302c2 0x1ca403f802f0ad6 0xa243be827d0d9a 0x70456f8b151102) (w 0xe03f802f0c82 0x31406182591205 0xce18687ff1436 0x35c240814d103d)) (q (w 0x334045803309be 0x1df4001801f024e 0xac47d85fb0512 0x236c48088fd0c82) (w 0x2c01088f5051a 0x3cc00d807f005e 0x2c1446c40038382 0xe84199401b955e))) (q (q (w 0x2a7403d8cf48043 0xfe21c822a8067 0x15e4a785fb12a9 0x5b420583730685) (w 0xa037c2710ea2 0x9d4132400381ce 0x33c44c409585ca 0x103422e40a183ee)) (q (w 0x24e44ab8ebd155e 0xd12052c27d11d2 0x233443c834b01c6 0x5b403780090f52) (w 0xde416587bd049a 0x1b3414486cb030a 0xeac08a400984fa 0x111c46740ad8e5a)))))) (q (q (q (q (q (w 0x2464010839c8187 0xc3c24083910432 0x8604582850f32 0x3164248d03104d) (w 0x370c130829d0109 0x164c1da83bb08a2 0x11e2a48046810b 0x23d2074c51d02b9)) (q (w 0x87c3da40ef8096 0x6e4042805081e7 0x39c0758f04810b 0x42e2518b3681eb) (w 0x2772046c08d02e5 0x8ca085c5ef0216 0x1640d841198742 0x189c04d84dd092e))) (q (q (w 0x4be04582b5001a 0x44449980210095 0x255c4a4863f027a 0x3d46c88325067e) (w 0x3520a5c0eb0006 0x2344088027131a 0x52c0ae839f0242 0x22c452893f0382)) (q (w 0x3644499804b0046 0xa2436582710ea2 0x3ac4a4863f027a 0x52e07a83250006) (w 0x23441880531021 0x47c08b82e310a6 0x52c46c801b00de 0x4f404580230ea2)))) (q (q (q (w 0x24cc31f804b04e2 0x3ac4a4893f114a 0x364407a8003064a 0x34604401b81ce) (w 0x23608c837880a7 0xb9a07acd0308e5 0x36fc5ea817f044e 0x238446187250f7e)) (q (w 0xf3a08cc00311ca 0x1fc426e411f9ace 0x52c01088e88297 0x65c088808b0a32) (w 0xa24365811f027a 0xc4768f0911ca 0x86015801b0cfa 0xde41de851d1049))) (q (q (w 0x60449889290c7e 0x7040db411f881a 0x22c058834082d7 0x122c249814b0ed6) (w 0x34ca0b9c9290fb6 0x344bb82dd00f6 0xbcc4038c0918ae 0x177400e82e30602)) (q (w 0x18fc0ce817313a2 0xdbc33e89d902d6 0x103408f808d081a 0xac00d80030042) (w 0x862568976801b 0xc0413d87fd0b92 0x370c60482f905fe 0x3d401685dd1b8a))))) (q (q (q (q (w 0x238c3db83cf02fe 0x1d4447682bd11c2 0x35a40a540f584e2 0x3024180812e823f) (w 0x23a42ee8dc51b86 0x484092808b023e 0x239c07a813d032e 0x57443e88ed11ca)) (q (w 0xa2436582710f6e 0x119207ac67d135a 0xf3c0c08931077a 0x234138875104a6) (w 0x2b7c58a80f5081a 0xc0e0800d135a 0x6b2006c02b0036 0x1aea046c3030b7e))) (q (q (w 0x48c16782e701e6 0x2360bf817b011a 0x4f408b851d1039 0xaf40b28419011a) (w 0x239447088c30e4a 0x27d4471887d11da 0x26e41388751050a 0x236006801b0006)) (q (w 0x3ce0c781810eb9 0x38c03080230135 0xbbc0cb83d303f6 0x3cc06e813d05a2) (w 0xa24365808d081a 0x26e4138875107ee 0xac00d867d0006 0xaf408c4023801a)))) (q (q (q (w 0x1efc027406191da 0x574030800901e6 0x1b2c4fa83f70046 0x9c414482850ea2) (w 0xc015800d1372 0x26073801b0cfa 0x362b485670451 0x24001802b0b2d)) (q (w 0x2407584248037 0x18144b740238006 0x224c62340618d32 0x1d440b183f5001a) (w 0xed406d89ff149a 0x1bc44b583bb0756 0x2dc0a784ed0e92 0x47c0c0808b0162))) (q (q (w 0x19f401584430caa 0x8c0308c09081a 0x70400180090036 0x39c00480030b7a) (w 0x6e075811e8013 0x5740ce8d2114cd 0x20c12a88c50982 0x35440f8159010e)) (q (w 0xb8c06387ff01ae 0x1774163883f1b86 0x164c075890305aa 0x1e24366801b11fa) (w 0x22c3db87d90d96 0x9c4144827d0222 0x1ce447d80310096 0x236c47a828d0056))))))) (q (q (q (q (q (q (w 0x2447c89611202 0x312004c0e70006 0x20aa011c1e703c6 0x6a2030c30d0472) (w 0x120428184df0116 0x79c0c080f68107 0x21e00481c10016 0x1e2429984ad18a9)) (q (w 0x23603f89ad0512 0x11940018009010e 0x240e0800b03ce 0x30246818060810f) (w 0x21c01185fd0c0a 0x79c00181c10016 0x232011c0e70012 0x8c00488f5051a))) (q (q (w 0x2406485430006 0x3022030c0230382 0x18141f380878472 0x8c47c8061102e) (w 0xe0e080030012 0x26394844d0661 0x8e1d382ff0271 0x2292030c695032d)) (q (w 0x7e40fe88950b8e 0x26e1028466811b 0x20ec46c82d511a1 0x232c0208a1b0056) (w 0x1f643c486cd01ce 0x230c138828904fa 0x444db85870022 0x33c404d40b78382)))) (q (q (q (w 0xa642568c091922 0x22c273820109c2 0x2a045c288cb11a2 0x2dc24880e70056) (w 0x44461856b0222 0x2de073818e8137 0x64a062c9b7027a 0xa5441d88d105aa)) (q (w 0x27fc53c8a4d0082 0x232c0188b770de2 0x230c04d80c501ce 0x4476640418022) (w 0x26e020851b0082 0x2344062c2d519c5 0x2934761802b1076 0x2ddc37889ff14f2))) (q (q (w 0x4446180e71196 0x137a020c09b0082 0xd84189409b86c2 0x340c41280fd0762) (w 0xa1409e89f5079e 0x26dc07380311262 0x1040ae81270022 0x3f41a884288063)) (q (w 0x340c40e8267071e 0x4f44fa805f07aa 0x23b4470828503ea 0x5744db81270062) (w 0xc607380410022 0x17e08b851d0165 0x10402f865103e9 0xc602083550062))))) (q (q (q (q (w 0x192409e8ec3079d 0xc4020815d024e 0xc6018851b01ce 0x1bd2020c723129d) (w 0x340c332405f8056 0x131c1d787ae818f 0x1f4c210832b0586 0x2544083841505f6)) (q (w 0x29344ff8181112a 0x49c63d884b0de2 0x253c473815d018e 0x1a64075831d1256) (w 0x33cc1608c090bfe 0x4407380310836 0xac06340c98056 0x8440440d581ce))) (q (q (w 0xfc41b382d50fa6 0x27fc21382b50382 0x1bc4010ca4d14f2 0x113c63d80d501af) (w 0x574093802b084e 0x39c02280c901d6 0x2c0206ac0310022 0xfc40ac80b301ae)) (q (w 0x69c2278d670a3a 0x32407580d51e2a 0xc400880e7008a 0x1362022c03100be) (w 0x1cd430c85831e3e 0x114188802b0c36 0xc2022c0e70192 0x3b0c010405f8582)))) (q (q (q (w 0x7041f68c7b0de2 0x10ac37a80e7084e 0x3ac015844f0022 0x86018804500be) (w 0x114010851b02b9 0x3c741568b568043 0x168c084841b0056 0x17c1888b7480bf)) (q (w 0x8602280210062 0x78440e8d031079 0x18ba018c7fd03ca 0x207441e838d1d5e) (w 0xc2022c1e503c2 0x249c0e3405f99d6 0x6040168f0502be 0xbc09386490386))) (q (q (w 0x22c04d402d80fe 0x49c324802d019a 0x302403f802f003e 0x8407380eb1586) (w 0x91c066402d8022 0x49c3248d03079e 0x4403f802f003e 0x29a204dc02101ce)) (q (w 0x2f2c0c082830106 0xa24365877d0136 0xbc00f86490382 0x2bfc073801100fe) (w 0x202a041c021005a 0xfc441181e10bf6 0x340c76186648137 0x1fc57f80830136)))))) (q (q (q (q (q (w 0xac01680e70042 0xd8420d8822805b 0x30b418f8a9319b2 0x4400f81a31d4e) (w 0x2b4a041c02d0042 0xd742358469190a 0xb404180eb0622 0x1554576402d8056)) (q (w 0x23bc69d84d90bba 0xc4741803906c2 0xa1c58a802d11ce 0x7c03f802f0c92) (w 0x1ff2018c0110042 0x1bd4018804515fe 0xac01688e90042 0x86010802d00be))) (q (q (w 0x65a016c0ab0525 0x1b2c071834d065e 0xa240b083d3027a 0x49c07481588063) (w 0x11600888c30073 0x2dfa02fc3b103a5 0x19ac2958083894e 0x26e7ce831d1ce6)) (q (w 0x23a440e80a311d9 0x359c33240ab91ca 0x39c059cec31a06 0xe409e40c98056) (w 0x232c062883a8073 0x1f64022803911a2 0x9c409e87890d9a 0x44015828904fa)))) (q (q (q (w 0x4404480e7079e 0x32401580210f4a 0x2de40ef8824808b 0x12b42668533041a) (w 0x704141848109b6 0x39c1e780cd0116 0x1e24017801f024e 0x8403f88c90512)) (q (w 0x1e9406480450022 0x3152022c02b0042 0xc7423689eb09ae 0x1140158021018b) (w 0x10bc695402181ce 0x1164f480b90786 0x326045843d0671 0x27a41ba80770089))) (q (q (w 0x76c1fc84de80ef 0x33660483870116 0x4405d83db1a95 0x7640df84688177) (w 0xf0416d808b05c6 0x35613a827d0e52 0x104c060c0c10541 0x175206bcc9f1376)) (q (w 0x2e418886c7035e 0x20ec0bb869e8173 0x124467e80ba81d3 0x3a2c08482788177) (w 0x1dca079c9170b46 0xb5442640f5801e 0x207402f88ec81ef 0x1fd416a880480bf))))) (q (q (q (q (w 0x53441441079022 0xec41764109929e 0x253c4a588290b26 0x205208bc22301aa) (w 0xb544198d030146 0x21cc438886b10ca 0x8442e886d10d2 0x9f436682890f12)) (q (w 0xdec3d282710fb2 0x2d1406f40a381ce 0x340c40180c903b2 0xdec3d2827d0e52) (w 0x32600880771812 0x45a06fc80301f5 0x3044dd40fb8f4a 0x177413a8c9f04b2))) (q (q (w 0x25241218807080a 0x250c44889471282 0x130431b80fb02a6 0x359c55680ab154e) (w 0x1dc60480c901be 0x1ca414780e70146 0x9c43ec87b704fa 0x443d28287162a)) (q (w 0x3ac01580a386f6 0x3b0c17d88328157 0x8442e8873134e 0xac3d282710fb2) (w 0x1ca406640c186f6 0x1dc1bd87a504fa 0xb5442440c98022 0x2b4447289411292)))) (q (q (q (w 0x200c60480c90446 0x1e240088ec300ee 0x1f6413e86cd0512 0xdec01587a504e2) (w 0x24aa060c0e70182 0x3264a8884b110e 0x3360ec8bef07ad 0x2ae07580c10155)) (q (w 0xac062c09b0189 0x14ea055c0ab01bf 0x8142af40fb826a 0x4661708c08822f) (w 0x259a090c2371811 0x29c6044123856a 0x2c60588c08814f 0x2a3a092c2811811))) (q (q (w 0xad45614127856a 0x4d615a8b86825f 0x302209cc2b50e75 0x34cc604413d9a72) (w 0x53e15a8d4a8297 0x30220a9cd811811 0x25dc604415984ae 0x58e3458c0882bf)) (q (w 0x30220b5ca6f1811 0x111460441739b62 0x5fe2828c0882f7 0x30220c1c3ff1811) (w 0x2954604418f93b6 0x65e4f48c088327 0x30220ccca4b1811 0x388c604413f827e)))))))) (q (q (q (q (q (q (q (w 0x6a616b8c08834f 0x30220d6c3751811 0x3a2460440e581ca 0x1c60388c08835f) (w 0x30220d8c4231811 0xf8c60440d981b2 0x6de6c48c08836b 0xb020dfcd2b1811)) (q (w 0xad41fd41c3856a 0x71e1208c08838b 0x30220efc4311811 0x2a1c60441e18422) (w 0x79669a8c0883c7 0x302205cc0b91811 0x1cc604402d805a 0xce0198c0880e7))) (q (q (w 0x3022022c0451811 0xdc604407780ee 0xf601e8c08806f 0xba0ebc1d71811) (w 0x104c593402f80fe 0x32c0a341e7993e 0x1e2436682d48197 0xa2413e88330fb2)) (q (w 0x21cc1aa80b304e2 0x2174435886501d6 0x51e01580e70042 0x2de4104879103c5) (w 0x74417b8631083e 0x20f41cd87f9072a 0x1774471887d1a06 0x7ee5f680fc83d3)))) (q (q (q (w 0x192440e805f029a 0x4b40b3405f91da 0x3ab41b18369041e 0x1546c28167815e) (w 0x23a478e8c8513d6 0x340c28881e91b6a 0x1ff447788ed00be 0x17e32488e70286)) (q (w 0x149c40e811d01f1 0x1f643be873f00be 0xa2413e87b70f9a 0x2ec0c8864904e2) (w 0x51c01580e70022 0xe1a08ec0eb0156 0xeb42f382730126 0x17417d82ef0a66))) (q (q (w 0x32420a8177065a 0x9c43ec82871096 0x1b3439482890f12 0x24dc4a8892b04fa) (w 0x24e4a58809112a 0x3f40f4c4810625 0x340c41480410212 0x50c4a780930083)) (q (w 0x1cfc144877d01d6 0x2ec0c8864904fa 0x440a380e7023a 0x1120fec0ab0056) (w 0xb62100c197168a 0x88410d82058822 0x80406a83d302c2 0x24cc42985330962))))) (q (q (q (q (w 0x1e24075893f0e1e 0x2ec0c886490512 0x440a380e7023a 0x82668180ab0056) (w 0x24b20f1c1e316f1 0x7dc0f380f781ee 0x8240f180d51d66 0x1edc075856b1a06)) (q (w 0xa243c482710fb2 0xa1c58a827d0d9a 0x47405d81910c92 0xac008814701ce) (w 0x3320f1c1fd0156 0x79e0dd80451452 0xac05d81e30cc9 0x78e0a380e70156))) (q (q (w 0xbb4286837700b5 0xb8c2c884810116 0x2dfc23689eb1d66 0x2cc05c8ea703ef) (w 0xa243be80eb03c6 0x192413e86cd0e52 0x51c07380bb0322 0x2ce055802b0022)) (q (w 0x2bc4dd82f501e9 0x334083808b016a 0x3b0c293809303ce 0x1ca436680b301e6) (w 0xa2413e87d90f12 0x2ec0c8864904e2 0xac0738011023a 0x3ac05581470286)))) (q (q (q (w 0x2ae21d881c8127 0x28e06280c10145 0x1f343db80e700bd 0xa243be82710fb2) (w 0xbc324827d0e7e 0x24c01580eb0146 0x121424f405f828e 0x1db4360804309ca)) (q (w 0x13a42f3829b00d2 0x2af417d853307ea 0x10540bb832d0656 0x2544495884b0192) (w 0x252c0208895126e 0x1f641428809129e 0xa243c4877d04e2 0x192413e86cd0e7e))) (q (q (w 0x34c25882048083 0x1c3c429853302c2 0xa243c4893f1266 0x10c3fc80f68087) (w 0x35406582210436 0x1edc68181070402 0xa243c482710fb2 0x192413e86cd0e52)) (q (w 0x50c02f80e70082 0x4407580a3028e 0x1994049802f0056 0x24c015807f01ce) (w 0x3a9c06381f68083 0x1fc020809b0172 0x1b3439482890efa 0x51c017864904fa)))))) (q (q (q (q (q (w 0x24c01580eb0146 0x10e1f988288083 0x26ec17a843f1055 0x2ac0458043020e) (w 0x3cc29380cd03ce 0x50c0208ec31ce6 0x1fc0a380eb0146 0xa243c482710fb2)) (q (w 0xac13e86cd0e52 0x106049802f0c92 0x10e020802115cd 0x10c01581c30401) (w 0x145475340438082 0x104010886b0c06 0x17e0108df50086 0x1544f5816716ad))) (q (q (w 0x350c3328c850c06 0x31467580b9063a 0x3ac0738c2d1e3a 0x10402f802b018a) (w 0x3cc06f40418086 0x2c9a020c0430082 0x234c07588d9082a 0x2344027883b1186)) (q (w 0x30c4dc82710fb2 0x31402080110056 0x3a446540438056 0x3ac739807700ab) (w 0x10442d804f1186 0xac02180110042 0x742021c02b018a 0x234402180bb136e)))) (q (q (q (w 0x8442d802b11a6 0x230c07588d9082a 0x104008804f1076 0xc744db81c480bf) (w 0x232c0bb80eb0172 0x8442d802b01ce 0x13c41d804300be 0x17e00880411186)) (q (w 0x39cc28d805503cd 0x230c0758527009e 0xac02f804301e6 0x44020802110b6) (w 0x861d582ec8023 0x10613482e30325 0x10e054810b09bd 0xc8202ac40d06f1))) (q (q (w 0x5a41f781d50116 0x1064172816e80bf 0x1ed40e580e30d7a 0x9dc39f85990c62) (w 0x88c302827d05da 0xdec43e88e311ca 0x17c13540698756 0x72c088812900bf)) (q (w 0x9f439f82230f6a 0x18141d5816f05d6 0x4a4175805e8127 0x72c0b781cf0222) (w 0x17e302827d0e7e 0x26e2068ec502dd 0x54c0ef812d1411 0x6bc0b98a0c8147))))) (q (q (q (q (w 0x82055c7fd02f6 0x6ec4f540218d42 0x2e62258d868167 0x2aba05dc1530ee5) (w 0x178443940c19d8a 0x3b0c0f540c590da 0x24b2063c01111b6 0x198a065c5e10576)) (q (w 0xac401640cd8a4e 0x34e03f80fa805b 0x20c41d4808f05a5 0x23e138875110e6) (w 0x205206ac185057d 0x39405140df9a06 0x38e61581168147 0x38a074c3010665))) (q (q (w 0x14aa071c1e501ca 0x3ce03f8131031e 0x3940a98e7f140d 0xea4293881c81eb) (w 0x3ee00888db01ef 0x236c066cec30199 0x3b0c0e3410b8022 0x20a4153884a823b)) (q (w 0x23f42fd88fa825b 0x217406380028287 0x47400140c78022 0x2820a3c011152a) (w 0x106410940a183f2 0x2ac0c241538bba 0x2c140b282e30602 0x1d4400188ed10ba)))) (q (q (q (w 0x2ae00888db04e2 0x7440b3cec30309 0x4437a80ab02e7 0x239c47480eb11de) (w 0x4ac76840ab8056 0x2ae1b780ab0c92 0xe8c20c87b70425 0xbcc02881b904e2)) (q (w 0x59c0dc418f9642 0x2c84476837b0387 0x63a0e2c01111b6 0x23b40e2856b0356) (w 0x3ac4778b210bba 0x1bd443e836f0156 0x4446d802b11ce 0xdbc03b40ab91d2))) (q (q (w 0x1140cd81d0831f 0x23bc4738011032e 0x4441db81be8337 0x5ec0d780a7038b) (w 0xac324819a814f 0xbc47480c701d6 0x334476417b8156 0x9c42ee87b71b8a)) (q (w 0x1bd447280eb11de 0xbc324802b11ce 0x236c474817b0156 0x314c3fe419b8022) (w 0xb140c28a0d09c6 0x1c943c8816f1a86 0x9643db80cd11da 0x3ac47782710bba))))))) (q (q (q (q (q (q (w 0x5ec17980c70336 0x23a4055802f0c92 0x238c37a88e711b6 0xac1b7801110fa) (w 0x3c07280ba8157 0x4541298020801f 0x9c43a882a3015a 0x2ac015836f0f4a)) (q (w 0x86008800300f2 0x2ee41580e70179 0x63a05ec2210395 0x44001885f0056) (w 0x23ec051830a819b 0x7a40a640a390be 0x28c40f856d01fa 0x334051c1b50322))) (q (q (w 0x1cfc366877d0f12 0x9c413e82890fb2 0xc538890110be 0xac0a180ab06de) (w 0x33600880eb1206 0x3b0c47a82d5107d 0x240c47d80ab1656 0x9c43ec80cd01d6)) (q (w 0xa243c4827d0d9a 0x50e008802b0286 0x3340a1851b1471 0x1520a1c36f0022) (w 0xa202ac873152a 0x1aec07e814d0e1a 0x38c01188310322 0x229449f80f512ba)))) (q (q (q (w 0x101c20481850546 0x1d4439f877d081a 0x9c413e828906f2 0x2b402a80210ad6) (w 0x44001807906de 0xac055814301d6 0x8e07280448043 0xac0ed81c5032d)) (q (w 0x7ec0e940298376 0xdbc0c888290212 0x396073842681c7 0x1d043a88a2b0051) (w 0x154010844f00ae 0x440018079015a 0x3ac0a180ab06de 0x40442640218056))) (q (q (w 0x340c02ac8531096 0x3ac0a180ab00de 0x40443540578056 0x20aa07ac87310da) (w 0x3f618388290202 0x3d402b8109811e 0xac055814301d6 0xea449180e480af)) (q (w 0x2ec22785fb1052 0x6441f68527089e 0x3d402b836f0a36 0x2ac0a180eb0042) (w 0x3b0c06a40578056 0x4429380fd1062 0x3ac0a180bb8156 0x18da06ac0210056))))) (q (q (q (q (w 0x1742998809095a 0x4b43a88753032a 0x1d4c153405d82ee 0x1742fd80811056) (w 0x109c1f881770a4e 0x113c0738023081a 0x50c055805701aa 0x6ac010802b01d6)) (q (w 0xc22010c02106de 0xdbc008800300f2 0x448140578042 0x23dc47e88fb10be) (w 0x340c08440019102 0x4062806f00aa 0x4bc055801101d6 0x15a02ac02b0042))) (q (q (w 0x15432481910a36 0x370c06b405586de 0x9d472c87ff0476 0x12b402bc6370bba) (w 0x17648185dd0b92 0x1edc14780551202 0x2c5413e87290fb2 0x9d4151808d050e)) (q (w 0x4bc138875107ee 0xdbc01580eb0022 0x452040c0210156 0x1d4415180811642) (w 0xdbc00880eb04e2 0x2060158021025e 0x1f6476181850429 0x3ac48185dd04e2)))) (q (q (q (w 0x20400888fd11f6 0x2360158021025e 0x3564a585e112a1 0x20206bc0110385) (w 0xac010812f0176 0x1e2010c08d01d6 0x70401086490256 0x212a010c36f00aa)) (q (w 0x2c9a02ac80903de 0x21b44358873081a 0x2934055800310be 0xbc324801115be) (w 0x47403cc02b0042 0x3ac0108011028e 0x1cfc05380818056 0x84017864904fa))) (q (q (w 0x1924014408d8056 0x2b40408021005e 0x1cfc066801106de 0x84017864904fa) (w 0x20c2014c02b01d6 0x57a053c81103e2 0x11402a80bb98ee 0xac01485fb0046)) (q (w 0xa606680810042 0x174c405800f021d 0x3c05d8044801f 0x8401580cd0052) (w 0x40441840298102 0x2341d48527025a 0x1d440a180291d86 0x1924055802b04e2)))))) (q (q (q (q (q (w 0x2ee0758021005e 0x2ec2938ec30aa1 0x2ee01081430052 0x3c04683a904fd) (w 0xa404080210176 0x17ec00740298286 0x39c011880300aa 0x3ac04081430052)) (q (w 0x2402007c0210056 0x1edc147888100ae 0x9f439482710fb2 0x23f42ee85c9095a) (w 0x19241438b1504ea 0x240c0c281d08053 0x40148ec30022 0x23f447d80eb1206))) (q (q (w 0xbc32480ab0022 0xac007812f0042 0x96c070829e8003 0x4dc03182d9052e) (w 0x1b0c35d8795042e 0x26ec06780250436 0x102449f8f1709fa 0x40c3d88e5d080e)) (q (w 0x1d44055801105e6 0x9f439480a104e2 0x84017864901d6 0x4007802b025e) (w 0xb6409480bc8053 0x3354384821700ca 0x24c1e982e505d6 0x10341b88d6d156a)))) (q (q (q (w 0x255c4a58ebd12aa 0x1e405680291272 0x1cfc055836f0022 0x9f439480a10d9a) (w 0x84017864901d6 0x4007802b025e 0x20c41b8812c80af 0x9c43a88ec30a4e)) (q (w 0xa41d4802f0c92 0x8407580ab05e6 0x4007802b025e 0x3e74496402980ae) (w 0x21340f68d151056 0xa44ab894b1d86 0x3ac13e86cd00ae 0x1924007812f0002))) (q (q (w 0xac0558021005e 0xdb407389308003 0xb9419a400f90a2 0x19c2fb402184de) (w 0x1d440b381cc8053 0x236c075837b04e2 0xc07b80110006 0x61202bc01111b6)) (q (w 0xac07581650046 0x732031c01111b6 0x23b4761818501f6 0x1d4402b885d00c6) (w 0x236c075837b04e2 0xbac21a40578022 0xccc0e781cb082e 0x1cfc1388751039a))))) (q (q (q (q (w 0x149c392406384fa 0x8403183a9103a 0x239447780570446 0x21f447188e711b6) (w 0x9f4394836f0022 0x8601580eb06f6 0xdbc008800305d1 0x14845d8405781d6)) (q (w 0x14a423e8619099e 0x2d54146803880c7 0x217c008800306f6 0x340c42940398022) (w 0x11944224065811e 0x94c1b9818101ce 0x1bc032840d060e 0x3ac1bd82710ea2))) (q (q (w 0x2052032c0210072 0x19443983070a4e 0x3ac1bd803900ae 0x8c41f40398042) (w 0x23ec07388f505aa 0x9c43ec827d0d9a 0x3ac14487891206 0x196008802b06f6)) (q (w 0x24c2037c0b30071 0x340c7ce885105aa 0xdbc00883f7105e 0xf4a03cc0eb0056) (w 0x2060738185013a 0x22c08f808d9d86 0x23ec47c82750642 0x3ac1bd80010022)))) (q (q (q (w 0x23e03780210056 0x2ae190808b023d 0x1e2056c2751292 0xfdc0568741060e) (w 0x1d44000836f0022 0x9f436682710fb2 0xac07582890f12 0x23c037802106f6)) (q (w 0x24cc1b6885280f3 0x3ac78b80e71d86 0x1bc010837b0056 0x20a2056c079011e) (w 0x200c08340bb8a4e 0x357c07380bb1d86 0x23c03c80ad060e 0x1d44010806f0072))) (q (q (w 0x9f436682710fb2 0xac07582890f12 0x88c02f402186f6 0x115c02f4039805e) (w 0x252427e822308aa 0xa037c02f127e 0x194005885f1d86 0x196010801111b6)) (q (w 0xc343809b10e5 0xdec075836f0022 0x8406380650002 0x84008800b1d86) (w 0x4c06f40658166 0x1cfc001887110d2 0x194017837b04fa 0x3b0c00880210016))))))))) (q (q (q (q (q (q (q (q (w 0x4e01080110016 0x23ec47c82750155 0x3ac000801111b6 0x23b203cc0650056) (w 0x19407588ef00d2 0x1034049406980f2 0x23e49b8951129e 0x103422b800d00bd)) (q (w 0x88c047806f09fa 0x3b141b8405f805e 0x17c4a08949011f 0x9f439482710fb2) (w 0x3ac000807900d2 0x194010837b0056 0x23447d405f8026 0xac075801111b6))) (q (q (w 0x3b0c293812c80d3 0x17a422b803880f3 0x1bc1e98371001a 0x39cc0c2810b00f2) (w 0x1f643a880111d86 0x3ac13e872904e2 0x17c03480130056 0x361bd802100ca)) (q (w 0xc44f81bb023d 0x2d7c00880eb0002 0x13fa009c02b001a 0x60418c80bb0c02) (w 0x1ee42068b550caa 0x3439c859701d6 0x8600980110056 0xec131813d03c1)))) (q (q (q (w 0x10341fa816902d6 0x1ce42cb80eb0f72 0x6b426f82690022 0x2d7c07381bb06de) (w 0x163a01cc00d0056 0x311c1d482e300c6 0xe44c4875104a6 0x1ee40008021113e)) (q (w 0x3439c859701d6 0x8600980110056 0x4c01080b307d5 0xac008800d16be) (w 0x217c0518900801b 0xc00688db1206 0x9f4366873f0fb2 0x9c414487890efa))) (q (q (w 0xac075801106aa 0x15c42e401386de 0x4c05980110006 0x236c66c80808043) (w 0x3ac0068c2d0022 0xfdc01cc0010056 0x441aa82710ea2 0x841b7802b01d6)) (q (w 0x23b47628b048043 0x61201dc0210002 0x25740b2805799b2 0x84616803b0182) (w 0x9c43a8800d0022 0xac075800106aa 0x3cc68182308043 0x44006803b810e))))) (q (q (q (q (w 0x2cc00980210002 0x4401c88fa8027 0x86009802b06aa 0x30b4762805702dd) (w 0x841d580eb0056 0x4006801106aa 0x2574047894e8073 0x4c010803911da)) (q (w 0x228c000802b01d6 0x400680eb0056 0xc059885c8027 0x53406f40218022) (w 0x124416a81911066 0x1dd40ca8a4d0902 0x1d4c432846d1312 0x21cc12980e70ea2))) (q (q (w 0x1a1c438885f10d6 0xc00680eb06de 0x2cc010802b0022 0xe607385a48043) (w 0x38c5bc84d300f9 0x28ac3ba897b0072 0x253c57587510eaa 0xdbc010860307ee)) (q (w 0x3400980110d32 0x86000802b01d6 0x20a201cc03b10bd 0xe201dc80903e2) (w 0xc00680010166 0x15201cc0210022 0x3a9c66c852b004e 0x1fc01c860311f6)))) (q (q (q (w 0xac0088c2d0042 0x4c000800d01d6 0x4075800d1146 0x43449640018056) (w 0x36045824f0096 0x76a009c0d9027d 0x6fc0cb40218352 0x4400680ee804f)) (q (w 0x1bfc074400d8116 0x236c47482b30ffa 0x6ec01040398022 0x1fec256815e8043) (w 0x374073891b054a 0x3ac46c845b0bba 0x2344027883b02da 0x4446288c311a6))) (q (q (w 0x15e000802b0f4a 0x15c02fc07710b5 0x217202bc02b0002 0xc73b885f01ea) (w 0x18e075802b0022 0x10cc26f40658a36 0x1a425c853a80d3 0x39c029806509ba)) (q (w 0x19602b80630056 0x80c0ff834909d9 0x58c5058a071412 0x14c008819d111e) (w 0x2c404580e701d6 0xe646818e4080df 0x9f44cc885d03ea 0x3407a885e80ef)))))) (q (q (q (q (q (w 0x22c03786f700ee 0x1e9400880e700ca 0x3602b80eb0056 0xb240a28b5d036d) (w 0x23ec0d9890280cb 0x9f43ad82cb0716 0x1dc29d89ac80ef 0xe4c171817d0c5a)) (q (w 0x5ac0c9811904a2 0x5fc5a2807b0972 0x39c0c2806509ba 0x3ac00681bb0046) (w 0x1e94008805700a6 0x15241b2400d8056 0x21b42c982310ee2 0x8c12789ea8047))) (q (q (w 0x39dc43482710f6e 0x80408e800310e2 0x4401587a5001a 0x232c4be815e801b) (w 0x116c06e80490ff6 0x146c0ae80eb11b2 0x20ec42d800302da 0x230c00888c5009e)) (q (w 0x401588d10856 0xf1402083808047 0x236446585dd02ee 0x234401180eb01ce) (w 0x13c41d840b0056 0x4446288c311a6 0x93c45840238002 0x103400e82e30ee2)))) (q (q (q (w 0x2a540758873134e 0xc438885d10da 0x8c01a81210022 0x84a00ec02b001a) (w 0x1edc20c841708a2 0x9c42ee81d100e6 0x2384477833b04fa 0x1bd447388e910ba)) (q (w 0xd42b5801110fa 0x100429381488083 0x69a02bc121055e 0xc0411e81d70742) (w 0x255c4998811140e 0x6c42204065806a 0x223c402823d0602 0x194148840d125a))) (q (q (w 0x17741c04065806a 0x21ac436877110e6 0x22c12780b100ca 0x39c075804100ae) (w 0x74325851b02ba 0x14c00680350022 0x69a00ec0230056 0xc9c7a181590316)) (q (w 0x22c4019812502be 0x740dd81190802 0x4401181210056 0x1dc41f0401d801a) (w 0xf41e889a7081a 0x1d6c3db87d910e6 0x9c443680eb0016 0xc4388a5904fa))))) (q (q (q (q (w 0x44063811d028e 0x7400f803500fe 0x2e015800d0002 0x2c011c1bb004d) (w 0x7400f81210056 0x372005c001001a 0x1fec07588d9016e 0x44462800b005a)) (q (w 0x406188d11186 0xac000805f0056 0xc07588a2801b 0x4005801110b6) (w 0x3b2006c00d0056 0x13c26e883b095a 0x39c07588cb11b2 0x2314461800d0376))) (q (q (w 0x3600580010022 0xaac073819d00e9 0xb2c08f82e302c6 0x21cc206802b113e) (w 0xc73b885f10ba 0x3400580eb0022 0x540338012803b 0x52a009c00b0306)) (q (w 0x5a00ac069033a 0x39c20e802907fa 0x1bc10540178056 0x282c44787490096) (w 0x54045801702c6 0xac073841d0026 0x2c075801d0e4e 0xac08f4015801a)))) (q (q (q (w 0x760dd800b01d6 0x39c0db841d0025 0x7439380170056 0x56006800b002a) (w 0x8f40cc811101f1 0x52200bc02b0ed2 0x2c400982af078e 0x94c3a88775002e)) (q (w 0xd442e8a5910e6 0x57402980710742 0xac07580e7006e 0x3400580110006) (w 0x4840158023002a 0x38c200bc00d002a 0x1c400b8d6b055a 0x2c00680150242))) (q (q (w 0x2f345bc8130801b 0x1fc010885f010e 0x4c429284c4802b 0x54100885f010e) (w 0x4006801f0016 0x131200ac0110006 0xac00bc0eb185a 0x2c00a80110006)) (q (w 0x5401581210046 0x56000800d003e 0x107400980450239 0x7c00a802b01ce) (w 0x4008800b001a 0x362f080848017 0x14446c8a1b0ad9 0x7c46989b90bc2))))))) (q (q (q (q (q (q (w 0x4400088c51186 0x344a040138016 0x1edc49b88e71296 0x9f439480a104e2) (w 0x11c418400d8246 0x1442f080ff077a 0x69200ac00d05e6 0xca40b0401d8022)) (q (w 0x270c010c13902d2 0x840ee4023828a 0x177c25785c88043 0x16407388f50906) (w 0x4ec0488a09090e 0x8c0ae80210222 0x23dc44088db00c6 0x7447c88fb11fa))) (q (q (w 0x2c54144877d0056 0x48c0088961050e 0x27a011c0130016 0x8a013c08b0152) (w 0x9f4394802717d6 0x4446d88fb12c2 0x18c015800b0246 0x276400640238026)) (q (w 0x4cc37f400d929e 0x23a4028802983b6 0x5407580a4805b 0x8409981230002) (w 0xac011800d005a 0x5600980630016 0x544aa81010649 0xac0068063005a)))) (q (q (q (w 0x56011800b0026 0x396401c8133066d 0x5404580a9004e 0x48c008827d0e52) (w 0x4c011800d00c6 0x1a00ac00b0056 0x3d9c0b4818912e6 0x9d416481450806)) (q (w 0x274478489ad05e6 0x340318001002a 0x2c01580130046 0x3600980631a82) (w 0x562a48a1b1165 0x21a4179859306ca 0x1edc436887110be 0x48c03f89ad04e2))) (q (q (w 0xec0c680188043 0xb60ed8cb10276 0x2bc02a8e250031 0x198a00cc02d0152) (w 0x28a4002402d941a 0x15440c68588800b 0xf4c229840b000a 0x76409d8169005a)) (q (w 0x26b409181db1962 0x84011801900fe 0x34008800b0006 0x20f2002c02b0026) (w 0x1ff450581ef1c4a 0x1405480af004e 0x26b413e87290032 0x34010812300fe))))) (q (q (q (q (w 0x2c001802b0026 0x846a080230022 0x2c0158013001a 0x118a002c0110006) (w 0x21c468188150772 0x9c4008800310be 0xbc402687f6801b 0x102c1a38187102a)) (q (w 0x21c4005800d1066 0x9c43a8885f10ba 0x1722006c0110006 0x4e5d484ad01e2) (w 0x39dc43486050019 0x1400880030016 0x16c139821c8043 0x101c20480db00da))) (q (q (w 0x1fec1a78a3d05e2 0x27ac04580a9015e 0x9c413e87510e52 0x230c00888c50042) (w 0x233c30289b9119a 0x33a2011c00b0002 0x2362016c7fb1abe 0x1d4401680430182)) (q (w 0x233c30289b904e2 0x38ec00988d0805b 0x8c58a848f005a 0x26e44678605050e) (w 0x400888c51186 0x4e01080050016 0x29941e082190e3d 0xac47d801b0116)))) (q (q (q (w 0x23e4302827d0e52 0x2c00888db12c2 0x8e0108013000a 0x38940ae83b90e85) (w 0x12016cd031ace 0x286c0c2401b8036 0x1ac17886ff0596 0x6c0578ae1005a)) (q (w 0x4400188e511da 0x9c40118021000a 0x4c005802b16be 0xd1c17e87f48067) (w 0x2d7c1388751077a 0x203c178806c806b 0x147450f40379d3e 0xd43b18f9d0fb6))) (q (q (w 0x2a40578037005a 0x1ca401989eb0116 0x84002827104fa 0xac5af80230026) (w 0x2bc08f40238016 0x26b407582c90806 0x14000802b0046 0x2fba011c0210026)) (q (w 0x14f42478cd91d2a 0x8401180130282 0x8c05a801a8027 0x21ca009c0130042) (w 0x68c5e68b79081e 0x217442f88690c0a 0x1400880030016 0x6e009807f135a)))))) (q (q (q (q (q (w 0x8671281a30171 0x400f80051416 0x8e009801b0ece 0x35043b380211411) (w 0x5bc2ab878e8043 0x29c712840d03e6 0x2a45bc82e30172 0x3a9c0d18c55179a)) (q (w 0x3504011802113d6 0x2c008801b0ece 0x7c03f89ad000a 0x2a4200dc0010026) (w 0x6c0d18c550106 0x16002801300fe 0x4e00880031be9 0x144394840706f9))) (q (q (w 0x6e179827d0372 0x4d409386b5062d 0x12440ce8a811b06 0x15ac436801b14b2) (w 0x180c42d886710aa 0x2962010c86b04ea 0x180c010800d0a72 0x14005801310d6)) (q (w 0xc42f885d0002 0x194c0d9400d8022 0x21cc1b280bf081a 0x21c443682f3002a) (w 0x1edc3a8885f10ba 0x4c435860304e2 0x3403f8a590016 0x4c00b80110006)))) (q (q (q (w 0xe00280110006 0x3d5c54080b514cd 0x339a006c145033a 0x3b1415c40138002) (w 0x23440dc860311a6 0x13c41d840b0026 0x400888c51186 0x22c01440138016)) (q (w 0x236c474811b00a2 0x4bc13e87290022 0xe8476086fe802b 0x23a400a80510432) (w 0x17200ac01111b6 0x220447e88fb003a 0x5e005812f0022 0x178413a893f0035))) (q (q (w 0x5c05280a101aa 0x1f643948b15002a 0x9f4143828f0f6e 0x2c000812f04e2) (w 0x14075802b0ad6 0xb2a00ac0030026 0x236c301801b9d8a 0xf4a010c01111ce)) (q (w 0x8e47d809d0c06 0x1c7c1c085831635 0x2bc40483d905e2 0x12b426e84d90c6e) (w 0x24ac425895101da 0x84011801b0c06 0x30b46a18cd9030a 0xac075801501ce))))) (q (q (q (q (w 0x1400580110026 0x336400740138006 0x22c01b400f891a 0x1ca400784df1712) (w 0x3a7c4a7860304fa 0x4c47689010056 0xc002800b0022 0x53c015800c801f)) (q (w 0x57454080b507b6 0xc002800b0c82 0x1e8c0bc4013801e 0x311c15b87510116) (w 0x34519840d0bba 0x1a644aa82f301d6 0x68466b4015929e 0x33642068105078a))) (q (q (w 0x3407382ab1466 0xac74f801501d6 0x4c47688d71202 0x2c0008011001e) (w 0x45a006c003000a 0x3e6a08e25155a 0xbcc08185dd07c1 0x239c46d88e911de)) (q (w 0xf4a009c12f0022 0x5c00c802715b2 0x2c5407581850026 0x1d443db87d90e52) (w 0x9c413e8287051e 0x446a0802f0c82 0x3c015800b025e 0xc0068001003e)))) (q (q (q (w 0x32c44174013800a 0x21440ab81ed0152 0x4400780131202 0x4006801f0006) (w 0x156438f400f800a 0x2bc5498ca907b2 0x3c0d189eb185a 0x3400f8d410056)) (q (w 0xe00080050006 0x102c0b681bd000d 0x234c179804f1076 0x216c00f88c3118a) (w 0x16008800b0002 0x25c08983b30859 0xf7417282eb0132 0x38ec00380610392))) (q (q (w 0x1fec026881b0056 0x20ec205816d06d6 0x7c42d8005009e 0x23144618879119a) (w 0x1600580010022 0x2a006cec3107d 0x3e474800301ae 0x220447d828d0061)) (q (w 0x2c000801111b6 0x3c1401880d48027 0x36441a98152802b 0x23a41c282f300a2) (w 0x1d442b5864b11ce 0x1ca405082710f6e 0x2c001812f04fa 0xc761884a802f)))))))) (q (q (q (q (w 0xfa441f40198056 0x236c00e8ec3030a 0xc005812f0022 0x8628d86f68037) (w 0xc01580eb0036 0x146c001402381ce 0x3c2f08014804f 0x1bdc13e87290142)) (q (w 0x2c0978001004e 0x8c073802b01d6 0x3c0aa80a4801f 0x2c09780010046) (w 0x3e001802b01d6 0x236c00b83bf11c1 0x1401580eb0022 0x39c001851b02ba))) (q (q (w 0x124006400f801e 0x44481801b11ea 0x146c0ae802b01d6 0x1a006c0e70006) (w 0x447828f1702ce 0x6200ac0030016 0xac008892b0092 0x32c001851b02ba)) (q (w 0x39c007800b001a 0x3ac00a840d0516 0xbcc00780e70056 0x2132007c00b001a) (w 0x24b44ab80491d86 0x39c006800f014a 0x44075851b02ba 0xac09780030002)))) (q (q (w 0x369c2d0400d8016 0x127401285710456 0xdfc15b83150496 0x21cc4d3840d02b6) (w 0xbcc13a80eb018a 0x217442f886d10d6 0x192c0008011001a 0x2c015812f0006)) (w 0x36001801107d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523767),(1,2031802),(2,12483739806),(3,19647258443765338347929626),(4,8782555735415359860523572008312846),(5,1523758),(6,16107651230),(8,1581242),(9,579421831705447246596229300255),(14,1053944571681431595),(15,12214255649),(16,623997043918586830105630138400),(21,235),(31,252556089988697558548417167366),(39,12215099446),(63,1761313),(68,15436529783),(74,71946635737293817465173743110738796576),(78,8043645193032022056987),(80,1360219033223684131),(82,343044507442723915263818003904718398939168),(100,777502515631912631258514415666),(104,187),(105,136905372819489),(115,219),(117,253),(145,131956831281199),(151,131957099716655),(168,6125881982252345275668867631603802),(174,14362820694),(185,623997042516490131777839308907),(194,1135012671697158205),(202,3383643),(207,2007267),(209,2072817),(225,5111783772295087127996110226186272),(259,17780493410353163441833349192282923042),(261,623991301078203773053731037216),(278,208915598835772),(316,9187564043223227007144),(318,28991996014),(341,1974473),(342,136905372786861),(347,272366455901177885670498369550),(349,309520676490623888115099762719),(356,14429905043),(357,4353927033092619763744),(362,940939013525403961419945697309),(394,272366455901177885670498418720),(414,1121528813870047413),(415,9298244507118278729852),(448,4612172442925231636512),(450,96722588789153246367678496),(466,2393596710265083672469441400266769),(482,4612172440176452517914),(486,136905372819687),(498,5111761502068322764249290024280096),(501,136902083854369),(513,7932816104309470052406),(526,9187564044875044675765),(539,8634112174271495733382),(559,20771581030851692509331944057669541920),(680,702645114417717281),(795,13557293201),(845,136905372786888),(887,1035945572643561502),(903,9298140883638609731611),(915,2039943),(1002,4427745545031753580595),(1025,1135026963536380049),(1101,11585037196439035723823),(1105,1135044011470176487),(1119,4612095886679368613917),(1215,3383599),(1220,3383611),(1318,3416445),(1367,37783285789990254262222880),(1374,1558295504352665629),(1426,1080943079768596527),(1427,1711436585461702716),(1450,16711991515),(1454,10671538315),(1455,128658296397871),(1466,136905372786864),(1478,1085494518957400233),(1589,1654799),(1592,1135039612953886923),(1611,1121530463137489065),(1643,37781330205425513064038426),(1696,12282224775),(1730,837768498281513018),(1763,16979836958),(1821,8633913996085943459883),(1846,136905372311697),(1849,2040027),(1886,8855491099955487432747),(1889,2039965),(1890,1974321),(1909,1135033564296872055),(1931,9298212957725321977899),(1954,1053968771004162154),(1961,1080990368768385136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404124 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xb8c26e808b0011 0x180c13e861b18e2 0x4447188e711b6 0x31ac15b40098016) (w 0x168c5ba82e318e2 0x1ff47368d84801f 0x2d7c00483a50b5e 0x238c43e8005083a)) (q (w 0xac5aa801111b6 0x3400580eb0006 0x3ac0018b550042 0x24ac49380948013) (w 0x9f415d840d155e 0x4e00580010026 0x24009851b0415 0xac5af8b55067e))) (q (q (w 0xc005800501d6 0x67c64b4009801a 0xab419e8279171a 0x3400180050012) (w 0x21cc22f886a800b 0x1bbc30280eb0056 0x2174005800110d2 0x146c008885f10ce)) (q (w 0x3a004c003000a 0x21cc3018275081a 0x241e68dc710d6 0x44002885d10be) (w 0xfac006800b0006 0xf92002c0030022 0x2d742014009830a 0x3639381450592)))) (q (q (q (w 0x23f447d81731205 0x292007c0030022 0x4008800f0386 0x3e00180eb0016) (w 0x23e42ee82f30701 0x3d4c3228eeb11ca 0x146c0ae800f1e8a 0x44091802b01d6)) (q (w 0xb2a009c0030016 0x18142058ec50112 0x231446188cf1076 0x3b0c00580010022) (w 0x10da00ac0130006 0xac07382ab001a 0x400980150e4e 0x3a006c003000a))) (q (q (w 0x3e005802b025e 0x5d41248025007d 0xadc18a820702e2 0x102c71d88d1000e) (w 0x13c41d802b05e6 0x2314461887911a6 0x15ac00580010022 0x3e0078699001a)) (q (w 0x17740c2809d0789 0x240c47d801d1d86 0x2c00888db11fa 0x3b0c00440138006) (w 0xac075800b0022 0x2c9c42540098006 0x1c3c003401590a6 0x39c009800b1e2e))))) (q (q (q (w 0x3ac0c280090056 0x13a43ea40078022 0x24ac0648abd045a 0xca40a88396802f) (w 0x81c44d82d50742 0x28400a8007002e 0x25fc4c48195149a 0xbcc1c287510ea6)) (q (w 0x15ac325800b0002 0x39c009851b02ba 0x3b0c0c280090056 0xc006800f01d6) (w 0x18dc59240078022 0x5dc45f8cd7095a 0x255c496884d1d7a 0x4c0058ec3000e))) (q (q (w 0x14075802b01ce 0x148c34d80090006 0x1542003c003001a 0x2676188030a4e) (w 0xac07580e70025 0x2c07380088017 0x1c001800501d6 0x148c45184368013)) (q (w 0x2406981a31ce6 0x1c03f801f1a82 0x3440008003000a 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h57 h80 h97 h103 h104 h112 h114 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3904,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),(R u125 Z1493 125),(R u63 Z2817 63)⟩,⟨⟨(R Z270 u2 2),Z3987,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1052,Z1746,(R Z3199 u61 61)⟩,⟨⟨Z472,Z4077,Z472,Z472⟩,Z1202,Z2170,Z3488⟩,⟨Z634,Z1357,Z2624,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,Z1527,(R u125 Z2945 125)⟩,⟨⟨(R u103 Z330 103),Z4013,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1100,(R u108 (R u98 Z1827 98) 108),(R u63 Z3245 63)⟩,⟨⟨Z525,(R Z4121 u57 57),Z525,Z525⟩,Z1229,(R u108 Z2259 108),Z3538⟩,⟨Z663,Z1394,Z2671,Z3800⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,Z967,(R u63 Z1563 63),(R u63 Z3024 63)⟩,⟨⟨Z357,Z4033,Z357,Z357⟩,Z1139,(R Z1903 u97 97),Z3327⟩,⟨⟨Z555,Z4153,Z555,Z555⟩,Z1282,(R u112 (R u110 Z2358 110) 112),Z3582⟩,⟨Z724,Z1415,Z2710,Z3832⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3967,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),Z1643,(R u108 Z3113 108)⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3434⟩,⟨(R u108 Z600 108),(R u82 Z1323 82),(R (R Z2539 u97 97) u114 114),Z3633⟩,⟨Z779,Z1443,Z2757,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3913,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 (R Z900 u2 2) 18),Z1502,Z2871⟩,⟨⟨(R Z296 u66 66),Z3995,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R Z1769 u39 39),(R u125 (R u110 Z3211 110) 125)⟩,⟨⟨Z491,Z4087,Z491,Z491⟩,Z1213,(R Z2192 u44 44),Z3495⟩,⟨Z646,Z1366,(R (R Z2642 u119 119) u123 123),Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z940,Z1538,Z2958⟩,⟨⟨(R u103 Z335 103),Z4017,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1113 82),(R u108 (R u98 Z1840 98) 108),(R u63 Z3266 63)⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1235,(R u108 Z2269 108),Z3543⟩,⟨Z671,Z1400,Z2681,Z3806⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,(R u18 Z972 18),(R u63 Z1571 63),(R u63 Z3037 63)⟩,⟨⟨Z365,Z4039,Z365,Z365⟩,Z1151,(R u34 Z1917 34),Z3335⟩,⟨⟨Z560,Z4157,Z560,Z560⟩,Z1288,(R u112 (R u110 Z2371 110) 112),Z3594⟩,⟨Z747,Z1424,(R Z2724 u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3975,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1186,Z2065,Z3452⟩,⟨Z618,(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),Z3649⟩,⟨Z785,Z1447,Z2768,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),Z1508,Z2884⟩,⟨⟨Z305,Z4005,Z305,Z305⟩,(R u18 Z1077 18),(R u103 Z1789 103),(R u63 Z3233 63)⟩,⟨⟨Z512,(R Z4097 u57 57),Z512,Z512⟩,Z1217,(R u108 Z2198 108),Z3505⟩,⟨Z651,Z1375,Z2647,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,Z1542,Z2978⟩,⟨⟨(R u103 Z342 103),Z4023,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u82 Z1120 82),Z1872,(R u63 Z3273 63)⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R Z1260 u57 57),(R (R Z2299 u46 46) u61 61),Z3560⟩,⟨(R Z697 u46 46),Z1404,Z2692,Z3814⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R u18 Z985 18),Z1617,Z3080⟩,⟨⟨(R Z400 u80 80),Z4045,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1158,(R u98 Z1938 98),Z3353⟩,⟨⟨Z564,Z4161,Z564,Z564⟩,(R u18 Z1297 18),(R u63 Z2398 63),Z3614⟩,⟨Z761,Z1429,Z2736,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3979,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1032,(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,Z2103,Z3462⟩,⟨Z624,Z1343,Z2603,Z3670⟩,⟨Z794,(R Z1469 u61 61),Z2782,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3922,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,Z1515,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z317,Z4009,Z317,Z317⟩,(R u18 Z1087 18),Z1799,(R u63 Z3241 63)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,Z1224,(R u112 (R u108 Z2254 108) 112),Z3521⟩,⟨Z657,(R (R Z1390 u95 95) u123 123),Z2656,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,Z1551,Z3004⟩,⟨⟨(R u103 Z346 103),Z4029,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1132,(R u103 Z1882 103),Z3321⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,Z1267,(R u110 Z2311 110),Z3575⟩,⟨(R u110 Z715 110),Z1411,Z2700,Z3827⟩⟩,⟨⟨⟨Z194,Z3963,Z194,Z194⟩,(R u82 Z999 82),Z1628,(R Z3094 u44 44)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4049,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3415⟩,⟨⟨(R Z589 u44 44),(R Z4165 u57 57),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u18 Z1306 18),(R Z2513 u57 57),Z3618⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1436,(R Z2749 u119 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1043,(R u34 Z1716 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4073,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,(R (R Z2115 u97 97) u106 106),Z3467⟩,⟨Z630,Z1350,Z2616,Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),Z1479,(R Z2804 u114 114),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1494 u95 95),(R u63 Z2821 63)⟩,⟨⟨Z275,Z3988,Z275,Z275⟩,Z1053,Z1754,(R (R Z3200 u46 46) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4078,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1210,Z2185,Z3489⟩,⟨Z637,Z1361,Z2630,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,Z935,Z1528,(R u125 Z2955 125)⟩,⟨⟨Z331,Z4014,Z331,Z331⟩,(R u82 Z1103 82),(R u98 Z1828 98),(R u63 Z3246 63)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1230,(R u112 (R u108 Z2266 108) 112),Z3539⟩,⟨Z667,Z1395,Z2678,Z3801⟩⟩,⟨⟨⟨Z148,Z3950,Z148,Z148⟩,Z969,(R u63 Z1566 63),(R u63 Z3025 63)⟩,⟨⟨Z361,Z4034,Z361,Z361⟩,Z1142,Z1905,Z3328⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,Z1283,(R u112 (R u110 Z2359 110) 112),Z3589⟩,⟨Z726,Z1418,Z2716,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3970,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R (R Z1653 u80 80) u95 95),(R u108 Z3117 108)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,Z2027,Z3437⟩,⟨(R u108 Z601 108),(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨Z780,Z1444,Z2761,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3914,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),Z1503,Z2880⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,Z1072,(R u103 Z1777 103),(R u125 (R u110 Z3213 110) 125)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,Z1214,(R Z2193 u44 44),Z3496⟩,⟨Z647,Z1367,(R Z2643 u119 119),Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z941,Z1539,(R Z2962 u123 123)⟩,⟨⟨(R u103 Z336 103),Z4018,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u82 Z1114 82),(R u98 Z1841 98),(R u63 Z3268 63)⟩,⟨⟨Z536,Z4128,Z536,Z536⟩,Z1236,(R u108 (R Z2273 u106 106) 108),Z3553⟩,⟨Z692,Z1401,Z2682,Z3808⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3956,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z974 18),(R u63 Z1572 63),Z3071⟩,⟨⟨Z373,Z4040,Z373,Z373⟩,Z1153,(R u34 Z1924 34),Z3337⟩,⟨⟨Z561,Z4158,Z561,Z561⟩,(R u18 Z1290 18),(R u110 Z2375 110),Z3595⟩,⟨Z748,Z1425,(R Z2726 u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3976,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1025,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u65 Z437 65),(R Z4062 u57 57),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1187,Z2077,Z3456⟩,⟨Z619,(R u82 Z1332 82),Z2594,Z3654⟩,⟨Z788,Z1453,Z2776,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),Z1509,Z2898⟩,⟨⟨Z306,Z4006,Z306,Z306⟩,(R u18 Z1081 18),(R u103 Z1790 103),(R u63 Z3234 63)⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,Z1218,(R u108 Z2200 108),Z3506⟩,⟨Z652,Z1381,Z2652,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,Z1548,(R Z2989 u57 57)⟩,⟨⟨Z343,Z4024,Z343,Z343⟩,(R u82 Z1121 82),(R Z1875 u39 39),Z3317⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,Z1262,(R (R Z2300 u46 46) u61 61),Z3561⟩,⟨Z703,Z1406,(R Z2696 u114 114),Z3817⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,Z995,Z1618,Z3086⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4046,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1161,(R u110 (R u98 Z1948 98) 110),Z3375⟩,⟨⟨Z565,(R Z4162 u57 57),Z565,Z565⟩,(R u18 Z1299 18),(R u63 Z2401 63),Z3615⟩,⟨(R (R Z771 u80 80) u95 95),Z1430,(R u125 Z2743 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1037,(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4068,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,Z2106,Z3463⟩,⟨Z625,Z1344,Z2604,Z3704⟩,⟨(R Z801 u48 48),(R Z1470 u61 61),Z2783,Z3895⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z922,Z1516,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z323 u39 39),Z4010,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u18 Z1089 18),(R u34 Z1802 34),(R u63 Z3242 63)⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,Z1225,(R u112 (R u108 Z2255 108) 112),Z3525⟩,⟨Z658,(R Z1391 u123 123),Z2664,Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,Z963,(R u63 Z1557 63),(R (R Z3016 u106 106) u114 114)⟩,⟨⟨Z347,Z4030,Z347,Z347⟩,Z1133,(R u103 Z1892 103),Z3323⟩,⟨⟨Z550,(R Z4147 u57 57),Z550,Z550⟩,Z1273,Z2320,Z3577⟩,⟨(R u110 Z716 110),Z1412,Z2703,Z3828⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3964,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1000 82),Z1629,(R Z3096 u44 44)⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,(R Z1178 u119 119),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3418⟩,⟨⟨(R Z590 u44 44),(R Z4166 u57 57),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u18 Z1308 18),Z2525,Z3619⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1437,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1044,(R u34 (R Z1729 u2 2) 34),(R u125 Z3175 125)⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,Z1198,(R u34 Z2125 34),Z3469⟩,⟨Z631,Z1351,Z2619,Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u125 Z1480 125),(R u63 Z2808 63),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 (R u65 Z866 65) 82),Z1500,(R u63 Z2824 63)⟩,⟨⟨Z287,Z3989,Z287,Z287⟩,Z1063,Z1755,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R Z484 u2 2),Z4081,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1211,Z2186,Z3491⟩,⟨Z638,Z1363,Z2636,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,Z936,Z1529,(R u125 Z2956 125)⟩,⟨⟨(R u103 Z333 103),Z4015,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1107 82),(R u98 Z1829 98),(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z530,Z4123,Z530,Z530⟩,Z1231,(R u112 (R u108 Z2267 108) 112),Z3540⟩,⟨Z668,Z1397,Z2679,Z3803⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,Z970,(R u63 Z1568 63),(R u63 Z3035 63)⟩,⟨⟨Z362,Z4035,Z362,Z362⟩,Z1145,(R u34 Z1906 34),Z3331⟩,⟨⟨Z557,(R Z4155 u57 57),Z557,Z557⟩,Z1285,(R u112 (R u110 Z2369 110) 112),Z3591⟩,⟨Z729,Z1421,(R Z2721 u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3971,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R (R Z1654 u95 95) u128 128),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4059,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1184,Z2030,Z3439⟩,⟨(R u108 Z611 108),(R u82 Z1328 82),(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨Z782,Z1445,Z2762,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3915 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),Z1504,Z2881⟩,⟨⟨Z302,Z3997,Z302,Z302⟩,Z1074,(R u103 Z1778 103),(R u110 Z3220 110)⟩,⟨⟨(R (R Z509 u66 66) u106 106),Z4093,(R (R Z509 u66 66) u106 106),(R (R Z509 u66 66) u106 106)⟩,Z1215,(R Z2195 u44 44),Z3498⟩,⟨Z648,Z1369,(R (R Z2645 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3937 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,Z948,Z1540,Z2965⟩,⟨⟨Z340,Z4019,Z340,Z340⟩,(R u82 Z1115 82),Z1852,(R u63 Z3269 63)⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,Z1247,Z2276,Z3555⟩,⟨(R Z694 u46 46),Z1402,Z2690,Z3809⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u18 Z981 18),(R u63 Z1573 63),Z3073⟩,⟨⟨Z382,Z4042,Z382,Z382⟩,Z1154,(R u110 (R u98 Z1936 98) 110),Z3339⟩,⟨⟨Z562,(R Z4159 u57 57),Z562,Z562⟩,(R u18 Z1293 18),(R u110 (R Z2380 u106 106) 110),Z3596⟩,⟨Z749,Z1426,(R u125 Z2734 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3977,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1026,(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R Z2088 u57 57),Z3458⟩,⟨Z621,Z1337,Z2596,Z3661⟩,⟨Z789,Z1455,Z2778,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3919,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),Z1510,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,(R u18 Z1082 18),(R u103 Z1791 103),(R u63 Z3235 63)⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,Z1222,(R u108 Z2205 108),Z3508⟩,⟨Z653,(R Z1388 u95 95),Z2654,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z960,Z1549,Z2992⟩,⟨⟨(R u103 Z344 103),Z4026,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1129,(R u103 Z1880 103),Z3318⟩,⟨⟨Z545,Z4141,Z545,Z545⟩,Z1264,(R Z2302 u61 61),Z3572⟩,⟨Z705,Z1407,(R Z2697 u114 114),Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3961,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),Z1620,(R Z3092 u44 44)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4047 u57 57),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1167,(R u110 (R u98 Z1949 98) 110),Z3385⟩,⟨⟨Z567,Z4163,Z567,Z567⟩,(R u18 Z1303 18),Z2488,Z3616⟩,⟨(R (R Z772 u80 80) u111 111),Z1432,(R u125 Z2744 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3981,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1038,(R u34 Z1714 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4069,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,(R (R Z2111 u97 97) u106 106),Z3464⟩,⟨Z626,Z1345,Z2613,Z3716⟩,⟨(R Z802 u48 48),(R Z1471 u61 61),Z2793,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3924,(R u1 Z89 1),(R u1 Z89 1)⟩,Z924,Z1519,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z328,(R Z4011 u57 57),Z328,Z328⟩,(R u18 Z1094 18),(R u34 Z1811 34),(R u63 Z3243 63)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1226,(R u112 (R u108 Z2256 108) 112),Z3531⟩,⟨Z659,(R (R Z1392 u95 95) u123 123),Z2665,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z964,(R u63 Z1560 63),(R (R Z3017 u106 106) u114 114)⟩,⟨⟨Z353,(R Z4031 u57 57),Z353,Z353⟩,Z1135,(R u103 Z1893 103),Z3324⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1274,(R u125 Z2322 125),Z3578⟩,⟨(R u110 Z717 110),Z1413,Z2704,Z3829⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3965,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1007 82),Z1630,(R u108 Z3111 108)⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3424⟩,⟨⟨(R Z591 u44 44),Z4167,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u82 Z1316 82),(R (R Z2537 u97 97) u114 114),Z3620⟩,⟨(R (R Z776 u95 95) u111 111),Z1438,Z2755,Z3875⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,Z1046,(R u98 Z1735 98),Z3177⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,Z1199,(R u34 Z2126 34),Z3471⟩,⟨Z632,Z1355,Z2620,Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u125 Z1482 125),(R u63 Z2811 63),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3912,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z891 18),Z1501,Z2859⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,Z1064,Z1766,(R u125 Z3210 125)⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,Z1212,(R Z2191 u44 44),Z3493⟩,⟨Z645,Z1364,(R (R Z2641 u119 119) u123 123),Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,Z937,Z1530,(R u125 Z2957 125)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,(R u82 Z1109 82),(R u108 (R u98 Z1839 98) 108),(R u63 Z3265 63)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1234,(R u112 (R u108 Z2268 108) 112),Z3542⟩,⟨Z669,Z1399,Z2680,Z3805⟩⟩,⟨⟨⟨Z159,Z3953,Z159,Z159⟩,(R u18 Z971 18),(R u63 Z1569 63),(R u63 Z3036 63)⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,Z1148,(R u34 Z1911 34),Z3333⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,Z1286,(R u112 (R u110 Z2370 110) 112),Z3593⟩,⟨Z735,Z1423,(R Z2722 u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4060,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1185,Z2064,Z3451⟩,⟨(R Z612 u80 80),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3642⟩,⟨Z783,Z1446,Z2767,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),Z1507,Z2883⟩,⟨⟨Z303,Z3998,Z303,Z303⟩,Z1076,(R u103 Z1779 103),(R u110 Z3222 110)⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4095,(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,Z1216,Z2196,Z3500⟩,⟨Z650,Z1370,(R (R Z2646 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,Z1541,Z2977⟩,⟨⟨(R u103 Z341 103),Z4020,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u82 Z1119 82),Z1860,(R u63 Z3271 63)⟩,⟨⟨Z541,(R Z4130 u57 57),Z541,Z541⟩,(R Z1259 u57 57),(R (R Z2297 u46 46) u61 61),Z3559⟩,⟨(R Z695 u46 46),Z1403,Z2691,Z3813⟩⟩,⟨⟨⟨Z175,(R Z3958 u57 57),Z175,Z175⟩,(R u18 Z983 18),Z1606,Z3075⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,Z1155,(R u98 Z1937 98),Z3341⟩,⟨⟨Z563,Z4160,Z563,Z563⟩,(R u18 Z1296 18),(R u63 Z2394 63),Z3613⟩,⟨Z750,Z1427,(R u125 Z2735 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3978 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1027,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1189,Z2102,Z3460⟩,⟨Z622,Z1341,Z2598,Z3666⟩,⟨Z791,Z1464,Z2781,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1513,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z314,Z4008,Z314,Z314⟩,(R u18 Z1083 18),(R Z1796 u97 97),(R u63 Z3236 63)⟩,⟨⟨Z518,Z4114,Z518,Z518⟩,Z1223,(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z656,(R (R Z1389 u95 95) u123 123),Z2655,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,Z961,Z1550,Z2995⟩,⟨⟨(R u103 Z345 103),Z4028,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1130,(R u103 Z1881 103),Z3319⟩,⟨⟨Z546,Z4143,Z546,Z546⟩,Z1265,(R u125 (R u110 Z2310 110) 125),Z3574⟩,⟨(R u110 Z706 110),Z1410,(R Z2699 u114 114),Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3962,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),Z1623,Z3093⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4048,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R Z1176 u95 95),(R u103 Z1997 103),Z3412⟩,⟨⟨(R Z588 u44 44),Z4164,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u18 Z1305 18),(R Z2512 u57 57),Z3617⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1433,(R u125 Z2746 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1039,(R u34 Z1715 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4071,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R (R Z2112 u97 97) u106 106),Z3465⟩,⟨Z628,Z1349,Z2615,Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1473 u61 61),Z2795,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,Z1520,(R u125 Z2943 125)⟩,⟨⟨Z329,(R Z4012 u57 57),Z329,Z329⟩,(R u18 Z1095 18),(R Z1824 u44 44),(R u63 Z3244 63)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,Z1228,(R u108 Z2257 108),Z3536⟩,⟨Z660,(R (R Z1393 u95 95) u123 123),Z2670,Z3794⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,Z966,(R u63 Z1562 63),(R u63 Z3023 63)⟩,⟨⟨Z356,Z4032,Z356,Z356⟩,Z1136,(R u103 Z1894 103),Z3325⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,Z1277,(R u112 (R u110 Z2357 110) 112),Z3579⟩,⟨(R Z718 u80 80),Z1414,Z2707,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3966,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),Z1631,Z3112⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3432⟩,⟨(R u108 Z595 108),(R u82 Z1319 82),(R (R Z2538 u97 97) u114 114),Z3632⟩,⟨Z778,Z1439,Z2756,Z3876⟩⟩,⟨⟨⟨Z262,Z3986,Z262,Z262⟩,Z1051,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z471,(R Z4076 u57 57),Z471,Z471⟩,Z1200,(R u34 Z2137 34),Z3473⟩,⟨Z633,Z1356,Z2623,Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),(R u125 Z1492 125),(R u63 Z2815 63),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
