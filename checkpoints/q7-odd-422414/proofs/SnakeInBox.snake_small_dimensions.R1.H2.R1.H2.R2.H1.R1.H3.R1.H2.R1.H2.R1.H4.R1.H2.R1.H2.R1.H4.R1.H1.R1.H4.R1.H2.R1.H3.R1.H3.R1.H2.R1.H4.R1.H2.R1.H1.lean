import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360113478899417102) (lf 53332287332377) (lf 3162439)) (node (lf 5570224147) (lf 100617327796375) (lf 15101206689) (lf 86871082516496)) (node (lf 121508719730843) (lf 5973286983) (lf 1657386792527724592) (lf 123159127523406)) (node (lf 100617059377319) (lf 62127843434513) (lf 3547567) (lf 100617059377319))) (node (node (lf 1269903) (lf 7583703081) (lf 1558295504352788506) (lf 3359067)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 127558852821190) (lf 119856968712216)) (node (lf 88521357615255) (lf 1663051) (lf 134706483585203) (lf 138553095848026)) (node (lf 11342766217) (lf 123709085524113) (lf 3490077) (lf 11342766217))) (node (node (lf 25840603766799) (lf 133603213615283) (lf 68725987057741) (lf 3342697)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 59930564976683) (lf 102265185058846)) (node (lf 2214830105) (lf 1679437) (lf 843863) (lf 2064508)) (node (lf 11745468587) (lf 1744981) (lf 3309863) (lf 11745468587))) (node (node (lf 82209907429036952849072140) (lf 12685090997) (lf 139103053652125) (lf 3342709)) (node (lf 10671595675) (lf 1441184869865881632) (lf 68726792478797) (lf 119858981978166)) (node (lf 123705863938193) (lf 1504246261309030414) (lf 139104127525053) (lf 123705863938193)) (node (lf 4094009357) (lf 5973401671) (lf 3473723) (lf 4094009357)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 119311441764505) (lf 3359055)) (node (lf 29139004497941) (lf 100617260679318) (lf 133606435250403) (lf 113259361976336)) (node (lf 121508719730837) (lf 7047159881) (lf 16175145137) (lf 1687630)) (node (lf 100067236446375) (lf 123709085573325) (lf 3162383) (lf 100067236446375))) (node (node (lf 1663131) (lf 97318524493969) (lf 990912328639266970) (lf 3539291)) (node (lf 84023517546404981246148614) (lf 846779546229620890) (lf 1908841) (lf 86871887822876)) (node (lf 87971601793166) (lf 1486246156383649867) (lf 134156727763122) (lf 1835104)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 3440927) (lf 15637815465))) (node (node (lf 43433863667727) (lf 133053390684339) (lf 123709890977997) (lf 3506539)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 1630362445917274154) (lf 123155906297886)) (node (lf 6509830173) (lf 7315628109) (lf 2072701) (lf 6509830173)) (node (lf 15772000427) (lf 5973385237) (lf 3309867) (lf 15772000427))) (node (node (lf 114910844559497) (lf 16443220149) (lf 9298167940976811278492) (lf 3342711)) (node (lf 14698127515) (lf 1745101) (lf 13429788191944845393964) (lf 133053121708086)) (node (lf 1008894837821472912) (lf 114363102478534) (lf 1974497) (lf 1008894837821472912)) (node (lf 12684992683) (lf 12617969311018801217558) (lf 3375425) (lf 12684992683)))) (node (node (node (lf 110511187435657) (lf 96218677297294) (lf 123709622493337) (lf 3539279)) (node (lf 117110136348821) (lf 3825541145) (lf 1892455) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 1990771) (lf 131955757547606)) (node (lf 3288670247) (lf 132505178595529) (lf 3293461) (lf 3288670247))) (node (node (lf 1207006484530167821) (lf 132503030800529) (lf 1810525) (lf 3408225)) (node (lf 118209782210711) (lf 102816283967642) (lf 1621353597059530792) (lf 119857237147676)) (node (lf 18144022470673) (lf 129207314784459) (lf 68727329415221) (lf 133056342933606)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 3178789) (lf 8560118009301034123400))) (node (node (lf 13892722831) (lf 7852171315) (lf 121510733455517) (lf 3285391)) (node (lf 50029859676187) (lf 1135011022429913260) (lf 129758144512202) (lf 1294366)) (node (lf 88521357631641) (lf 14832771277) (lf 1711436585126035516) (lf 88521357631641)) (node (lf 15772115115) (lf 16443416787) (lf 3506479) (lf 15772115115))) (node (node (lf 7674638247921714299016) (lf 3825655859) (lf 53332555800657) (lf 3375485)) (node (lf 120409073901723) (lf 118211393167559) (lf 139104127639757) (lf 119859250413626)) (node (lf 160532187676712) (lf 113813011087502) (lf 3195139) (lf 160532187676712)) (node (lf 15906250925) (lf 118761685926086) (lf 3522881) (lf 15906250925)))) (node (node (node (lf 1171597) (lf 3288719377) (lf 51133398212635) (lf 3424599)) (node (lf 17044108140563) (lf 101716906541208) (lf 6912794663) (lf 85772107743256)) (node (lf 1302559) (lf 14027399305) (lf 7718199347) (lf 126458467762266)) (node (lf 7046897705) (lf 132505178595473) (lf 3244315) (lf 7046897705))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 53332555816989) (lf 3539297)) (node (lf 1253401) (lf 4094124061) (lf 128108541313192) (lf 1277980)) (node (lf 53328528793625) (lf 14698537163) (lf 138554908508340) (lf 1917034)) (node (lf 58827831894059) (lf 119861130461395) (lf 3309861) (lf 58827831894059))) (node (node (lf 11745353871) (lf 7852236853) (lf 123709890928797) (lf 3506545)) (node (lf 50031738740763) (lf 175925887434800) (lf 1941613) (lf 131953073193006)) (node (lf 123705863954585) (lf 8707854109071898132620) (lf 16980484317) (lf 123705863954585)) (node (lf 7315234859) (lf 16443482325) (lf 3326259) (lf 7315234859))) (node (node (lf 1543675923) (lf 3691405335) (lf 1585320401054597152) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 117661570236615) (lf 1135039063399170220) (lf 131953878499386)) (node (lf 12081004712) (lf 53331750412361) (lf 3326211) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3227973) (lf 8707709976289488486540))))) (node (node (node (node (lf 17314234374) (lf 1360113478899384334) (lf 53332287234073) (lf 3211591)) (node (lf 3422773267) (lf 101167352135846) (lf 1013430876934635680) (lf 95667175669776)) (node (lf 121506840682637) (lf 7047028807) (lf 1657386792259289136) (lf 126457662455886)) (node (lf 127005338443943) (lf 62128917192781) (lf 3383707) (lf 127005338443943))) (node (node (lf 1400975) (lf 7583703057) (lf 121510733439179) (lf 3391835)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 127558852821158) (lf 123155503644696)) (node (lf 720663361889681550) (lf 50033081294923) (lf 133605898215603) (lf 126458870415456)) (node (lf 15637749927) (lf 132505178546321) (lf 3522845) (lf 15637749927))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 68725987057693) (lf 3359083)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 58830516477995) (lf 113260301500446)) (node (lf 53328528777241) (lf 6241755211) (lf 843831) (lf 53328528777241)) (node (lf 129204361732267) (lf 5973385299) (lf 3326247) (lf 129204361732267))) (node (node (lf 82209907429036952849072136) (lf 12416622741) (lf 9298167940976811344076) (lf 3252619)) (node (lf 102815008792731) (lf 178126521466952) (lf 68726792478765) (lf 123157516910646)) (node (lf 123705863905425) (lf 1504245711217672206) (lf 1139544861982818492) (lf 123705863905425)) (node (lf 7315365933) (lf 5973401623) (lf 3506491) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 123709622509769) (lf 3408207)) (node (lf 10182981059645284720658) (lf 1515577) (lf 15705358563) (lf 119856431841296)) (node (lf 121508719730829) (lf 5973286921) (lf 132506789224625) (lf 138552290541646)) (node (lf 126455515512999) (lf 132505178595533) (lf 3457297) (lf 126455515512999))) (node (node (lf 1663147) (lf 132503030849705) (lf 120960977617050) (lf 3244381)) (node (lf 100615985504407) (lf 103366643826858) (lf 62129454243913) (lf 100066027552796)) (node (lf 87971601760398) (lf 120410416455883) (lf 133605831098546) (lf 138553498501216)) (node (lf 12416524425) (lf 8855446076609772716176) (lf 3473695) (lf 12416524425))) (node (node (lf 9961593105863934074886) (lf 1482805) (lf 139103322218715) (lf 3539307)) (node (lf 1269787) (lf 139100906021037) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 2214797329) (lf 14027432139) (lf 1711436585663037532) (lf 2214797329)) (node (lf 12550791339) (lf 7852433429) (lf 3359023) (lf 12550791339))) (node (node (lf 114910844690577) (lf 16443154581) (lf 9298154428528259072156) (lf 3449251)) (node (lf 120409073885339) (lf 14228750536) (lf 139104396091627) (lf 1490998)) (node (lf 1008894837687255184) (lf 936862535504150670) (lf 16913400032) (lf 1008894837687255184)) (node (lf 11611234445) (lf 119311441748119) (lf 3408193) (lf 11611234445)))) (node (node (node (lf 110512261243017) (lf 1450033) (lf 123709622395033) (lf 3162451)) (node (lf 116560313385109) (lf 11511025036863824265240) (lf 7047274567) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 13490512009) (lf 7852679251) (lf 133055269191766)) (node (lf 3825541159) (lf 114912858284177) (lf 3211543) (lf 3825541159))) (node (node (lf 10537279629) (lf 1080961229026328744) (lf 53332555817045) (lf 3473761)) (node (lf 100066162573463) (lf 1548349) (lf 132506789404873) (lf 123155772080156)) (node (lf 2214846493) (lf 14698520779) (lf 1675403390463148084) (lf 1884262)) (node (lf 1400875) (lf 133605092925651) (lf 3195173) (lf 1400875))) (node (node (lf 96217938927759) (lf 4094107701) (lf 139103053766861) (lf 3375473)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 129758144512170) (lf 138549069316126)) (node (lf 88521357631633) (lf 15906513101) (lf 16980549869) (lf 88521357631633)) (node (lf 1053944579064430763) (lf 14295916693) (lf 3522863) (lf 1053944579064430763))) (node (node (lf 7674638256168252850316) (lf 3825655847) (lf 1585320401323098192) (lf 3391869)) (node (lf 14698373275) (lf 127007486189767) (lf 139104127639725) (lf 123157785346106)) (node (lf 1417385) (lf 1712209) (lf 3227907) (lf 1417385)) (node (lf 12684992653) (lf 118761685926038) (lf 3547567) (lf 12684992653)))) (node (node (node (lf 1269901) (lf 7583703087) (lf 1558296054712647754) (lf 3539287)) (node (lf 17044108140551) (lf 1531963) (lf 128108608643271) (lf 86871619387416)) (node (lf 1288047087694594070) (lf 15638143177) (lf 13651113095330339110962) (lf 128657491050586)) (node (lf 7046766601) (lf 123709085556881) (lf 3293467) (lf 7046766601))) (node (node (lf 112710479126669) (lf 11289920813158069854226) (lf 68725718605909) (lf 3162467)) (node (lf 31337759301653) (lf 8389107771) (lf 131957033337000) (lf 138548935098396)) (node (lf 2214846481) (lf 15772278987) (lf 942183) (lf 138554169589866)) (node (lf 1342130966160048171) (lf 133055269994707) (lf 3326245) (lf 1342130966160048171))) (node (node (lf 13892837519) (lf 12416622771) (lf 123709890863261) (lf 3539313)) (node (lf 50031738707987) (lf 175925887434784) (lf 68727060930667) (lf 1425454)) (node (lf 123705863954577) (lf 1695823) (lf 16980484285) (lf 123705863954577)) (node (lf 4094042157) (lf 14832803989) (lf 3211577) (lf 4094042157))) (node (node (lf 5570207763) (lf 3691307031) (lf 15101305049) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 126457663258823) (lf 1974385) (lf 1523770)) (node (lf 1368103) (lf 62127843434569) (lf 3350935) (lf 1368103)) (node (lf 1433647) (lf 53332287348821) (lf 3260741) (lf 1433647))))) (node (node (node (node (lf 1543626759) (lf 1360112928808026126) (lf 12691760790363645214744) (lf 3342663)) (node (lf 5570256915) (lf 101167352135830) (lf 1859683) (lf 100065222246416)) (node (lf 121508719763613) (lf 5973352521) (lf 16175177905) (lf 128656685744206)) (node (lf 127005875314855) (lf 62128917192777) (lf 3244301) (lf 127005875314855))) (node (node (lf 1663119) (lf 97318524526737) (lf 121510733439131) (lf 3473755)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 127558852591782) (lf 131951596797976)) (node (lf 720663361889681550) (lf 58829979639883) (lf 134156727894226) (lf 128657893703776)) (node (lf 12416589993) (lf 132506252353681) (lf 3359007) (lf 12416589993))) (node (node (lf 43433863553039) (lf 102266796671155) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 1630362445917470794) (lf 117658348077086)) (node (lf 2214830097) (lf 7315529805) (lf 712759) (lf 2214830097)) (node (lf 12550774955) (lf 6241853525) (lf 3162411) (lf 12550774955))) (node (node (lf 82209907429036952849055752) (lf 16443187381) (lf 8265136760400524181660) (lf 3277175)) (node (lf 120407194837147) (lf 1679561) (lf 68727060930605) (lf 126456051843126)) (node (lf 1008894837821505688) (lf 114912858300615) (lf 2072817) (lf 1008894837821505688)) (node (lf 7315234829) (lf 5839151127) (lf 3522875) (lf 7315234829)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 123709622509721) (lf 3457359)) (node (lf 99516339658901) (lf 3825655833) (lf 16242229475) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 16174948529) (lf 126458199326806)) (node (lf 126456052383911) (lf 114912858316945) (lf 3490065) (lf 126456052383911))) (node (node (lf 909820593553129612) (lf 132503030849681) (lf 120960977551514) (lf 3318163)) (node (lf 118208171548823) (lf 103366643826842) (lf 62129454243881) (lf 102265050841116)) (node (lf 87421510402190) (lf 129206509478091) (lf 2007157) (lf 128658296356966)) (node (lf 15637881001) (lf 1728595) (lf 3490079) (lf 15637881001))) (node (node (lf 10671497359) (lf 3825639475) (lf 123709890977949) (lf 3244397)) (node (lf 17044376608787) (lf 139100906021021) (lf 130307900334251) (lf 128653464518686)) (node (lf 6509830169) (lf 14832738507) (lf 1711436585663037500) (lf 6509830169)) (node (lf 129205167055019) (lf 14564368595) (lf 3408175) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 9298167940976408625308) (lf 3187075)) (node (lf 12550660251) (lf 1630279) (lf 132507057873101) (lf 113262180548666)) (node (lf 368681) (lf 114363102478478) (lf 3162371) (lf 368681)) (node (lf 15906218155) (lf 119311441649815) (lf 3473729) (lf 15906218155)))) (node (node (node (lf 109962438246537) (lf 3288719405) (lf 1008925627771322520) (lf 3342675)) (node (lf 116560313417877) (lf 101717107974297) (lf 7047274535) (lf 1179664)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 7852679219) (lf 1753174)) (node (lf 7046766631) (lf 132506252353743) (lf 3277079) (lf 7046766631))) (node (node (lf 13758505101) (lf 1080961228892078224) (lf 53332555817037) (lf 3490145)) (node (lf 117658348617879) (lf 4094124085) (lf 132506789404841) (lf 126454307012636)) (node (lf 53328528793629) (lf 15772262603) (lf 139104664576213) (lf 138553901154406)) (node (lf 32438747504683) (lf 133605361361107) (lf 3227941) (lf 32438747504683))) (node (node (lf 113810124972175) (lf 3825639445) (lf 121510733389981) (lf 3457393)) (node (lf 32437673615379) (lf 1135011022429847708) (lf 129758144315562) (lf 100067235512366)) (node (lf 123705863954589) (lf 15906611405) (lf 16980549853) (lf 123705863954589)) (node (lf 3288703019) (lf 14832836821) (lf 3162419) (lf 3288703019))) (node (node (lf 7674638256168252850312) (lf 3825655831) (lf 1585320401323098144) (lf 3416479)) (node (lf 981886983952629915) (lf 127008023060679) (lf 1080994218401956012) (lf 126456320278586)) (node (lf 1482921) (lf 53331750412365) (lf 3260675) (lf 1482921)) (node (lf 15906349229) (lf 118761685827734) (lf 3178821) (lf 15906349229)))) (node (node (node (lf 1400973) (lf 62125695688721) (lf 1558296054712647706) (lf 3211609)) (node (lf 30238650343447) (lf 33539064422427) (lf 128108608413863) (lf 102264782405656)) (node (lf 1288047087694594062) (lf 14564270217) (lf 134706483716307) (lf 131956025983066)) (node (lf 11879653543) (lf 132505178579089) (lf 3375389) (lf 11879653543))) (node (node (lf 1171471) (lf 102816619602099) (lf 68725718605853) (lf 3309923)) (node (lf 48932092846101) (lf 68723570860061) (lf 1925227) (lf 95668115193886)) (node (lf 53328528793617) (lf 15772377291) (lf 942167) (lf 1966192)) (node (lf 1342130966965354539) (lf 133055538430163) (lf 3162407) (lf 1342130966965354539))) (node (node (lf 13892968591) (lf 12685058227) (lf 139103322218653) (lf 3359091)) (node (lf 10404224882845128286226) (lf 175925887369248) (lf 62129722712141) (lf 102266795671606)) (node (lf 88521223381137) (lf 1504246261309063238) (lf 16980353213) (lf 88521223381137)) (node (lf 3288702989) (lf 1761367) (lf 3359035) (lf 3288702989))) (node (node (lf 1812127763) (lf 101717107957927) (lf 15101305041) (lf 83572547584016)) (node (lf 85837127663781805736230924) (lf 126458200129735) (lf 1657386792527921232) (lf 138550948364346)) (node (lf 56628003282983) (lf 62128917192783) (lf 3482023) (lf 56628003282983)) (node (lf 26941189349391) (lf 53332287348809) (lf 3293509) (lf 26941189349391))))) (node (node (node (node (lf 2617368583) (lf 97318524477583) (lf 123709622509781) (lf 3162443)) (node (lf 5570453523) (lf 101167352037526) (lf 194621209362531) (lf 102264245534736)) (node (lf 121506572181645) (lf 7047094345) (lf 132507057660081) (lf 131955220676686)) (node (lf 127005875364007) (lf 62128917192721) (lf 3293453) (lf 127005875364007))) (node (node (lf 1400987) (lf 132503030849709) (lf 120960977617098) (lf 3490139)) (node (lf 47832447049751) (lf 103916399583387) (lf 127008761233574) (lf 1245208)) (node (lf 87971601793174) (lf 1486237360290627659) (lf 134156727894194) (lf 131956428636256)) (node (lf 11879653513) (lf 8265082710607389065360) (lf 3408159) (lf 11879653513))) (node (node (lf 43432789794823) (lf 133053122248883) (lf 123709890978005) (lf 3457387)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 1630362445917470762) (lf 119857371365406)) (node (lf 53328528777233) (lf 5436448781) (lf 1684408939645157430) (lf 53328528777233)) (node (lf 129205167038635) (lf 7852466261) (lf 3244331) (lf 129205167038635))) (node (node (lf 114908697043081) (lf 12685058197) (lf 9298167940976811344028) (lf 3309943)) (node (lf 12550643867) (lf 1745097) (lf 13429734148749316948012) (lf 131953610063926)) (node (lf 1008894837821505680) (lf 114912858300559) (lf 2072801) (lf 1008894837821505680)) (node (lf 11879686315) (lf 5839052823) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 92919001391241) (lf 96768768655502) (lf 119311441666201) (lf 3490127)) (node (lf 117108525703317) (lf 3825639449) (lf 16242262243) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 1085497268139327664) (lf 128657222615126)) (node (lf 126456052433063) (lf 123709085573321) (lf 3277077) (lf 126456052433063))) (node (node (lf 1207006484530069517) (lf 132503030833297) (lf 120410617757850) (lf 3375457)) (node (lf 118209782161559) (lf 103366643761306) (lf 62129453998121) (lf 117658213859356)) (node (lf 1318945) (lf 13893214411) (lf 68727329415253) (lf 131956831289446)) (node (lf 15637749897) (lf 12470512451469814947858) (lf 3522847) (lf 15637749897))) (node (node (lf 11745239183) (lf 4094074931) (lf 139103053766869) (lf 3309933)) (node (lf 32437673631771) (lf 139100905906333) (lf 130307900137643) (lf 131951999451166)) (node (lf 6509830161) (lf 15906480331) (lf 1711436585662906428) (lf 6509830161)) (node (lf 15772016811) (lf 14832804051) (lf 3457327) (lf 15772016811))) (node (node (lf 7674566190327676371080) (lf 1499191) (lf 1843297) (lf 3219847)) (node (lf 14698143899) (lf 12027736550504451858438) (lf 132507057873069) (lf 117660227125306)) (node (lf 434221) (lf 114363102445710) (lf 3187075) (lf 434221)) (node (lf 12685025453) (lf 118211661586583) (lf 3506497) (lf 12685025453)))) (node (node (node (lf 109962438312073) (lf 3288719401) (lf 1794139) (lf 3359063)) (node (lf 1237015) (lf 101717107875993) (lf 6913024039) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 64329148424243) (lf 123159932829786)) (node (lf 3825606697) (lf 123709085573265) (lf 3293463) (lf 3825606697))) (node (node (lf 13758603405) (lf 1466419) (lf 68725987057755) (lf 3514795)) (node (lf 117659959279767) (lf 4094124077) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 2214846489) (lf 129207314800843) (lf 139104664576181) (lf 131957099724906)) (node (lf 58827026571307) (lf 133605361377491) (lf 3260709) (lf 58827026571307))) (node (node (lf 113811198713999) (lf 7852204085) (lf 139103053766813) (lf 3482023)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 129207784521898) (lf 123156980039726)) (node (lf 88521357598865) (lf 15906480269) (lf 16980549821) (lf 88521357598865)) (node (lf 4094009387) (lf 16443449557) (lf 3277107) (lf 4094009387))) (node (node (lf 7674638256168252833928) (lf 3691405351) (lf 1585320401323032608) (lf 3506557)) (node (lf 1286173) (lf 127008023109831) (lf 1135037413930401964) (lf 128655343566906)) (node (lf 1482925) (lf 62127843434573) (lf 3293443) (lf 1482925)) (node (lf 15906218125) (lf 118211594469526) (lf 3195205) (lf 15906218125)))) (node (node (node (lf 1663117) (lf 7583703085) (lf 1558296054712582170) (lf 3293529)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 127008828350631) (lf 113259898847256)) (node (lf 1288047087694561294) (lf 15638012041) (lf 134706483716275) (lf 1785946)) (node (lf 12416524455) (lf 132506252353737) (lf 3391773) (lf 12416524455))) (node (node (lf 43431850270727) (lf 133602945179827) (lf 68725987057749) (lf 3211625)) (node (lf 119307280490633) (lf 8389107765) (lf 59930565173291) (lf 100066161770526)) (node (lf 6509830175) (lf 1053962173398221003) (lf 942135) (lf 1982578)) (node (lf 102816082665643) (lf 133055538446547) (lf 3211559) (lf 102816082665643))) (node (node (lf 113811198828687) (lf 16443154611) (lf 139103053717661) (lf 3309941)) (node (lf 10404369013426366930962) (lf 175925618933792) (lf 62129722712109) (lf 117659958689846)) (node (lf 123705863938201) (lf 1504246261309063182) (lf 139104664395965) (lf 123705863938201)) (node (lf 7315267629) (lf 5973401683) (lf 3391803) (lf 7315267629))) (node (node (lf 3422740499) (lf 101717107957911) (lf 15101304993) (lf 85771570872336)) (node (lf 121506840682651) (lf 1646665) (lf 1657386792527921200) (lf 119860592590926)) (node (lf 10847144912192706764806) (lf 53331750412305) (lf 3514795) (lf 10847144912192706764806)) (node (lf 1360113478899417126) (lf 53332287348761) (lf 3342661) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b5a3a1c3b707e1 0x1a0a36bc68d043a 0xd72341c2230436 0x1ca4384874586fa) (w 0x14841f947478e7a 0x159439e4521850a 0x1d2e18a82ea8e93 0x1d361b8836f065a)) (q (w 0x1d3e1b8830d06d9 0x1baa3a8c5410e29 0x16923a9c7330a86 0x1d5e2f487558cf6) (w 0x2bc3a947598236 0x14741f982f70eb7 0xbc4175832d09a2 0x1d761fc85530a6a))) (q (q (w 0x4a408a838d02d5 0x74059809306da 0x17a23afc023004e 0x1d5c16e47618cf6) (w 0x36415c811b0ec7 0x1b4437d86b9027e 0xe3434187290e3e 0x74400e836d022a)) (q (w 0x2c40498023004e 0x25c19684d50ebe 0x36408d47658e7a 0x1b4437d813f0ecf) (w 0x2c43af47698e3e 0x1dae011836c8ebf 0x1d962b385650ec9 0x15c3b6c38d06d9)))) (q (q (q (w 0x1dc62c085f08edf 0x15fc2f7477385be 0x1d923bac5ad05be 0xfcc213875d039e) (w 0xcb426a84d10a3a 0x15542a982f105d6 0xfe429b85350aae 0x147419d84d08ebb)) (q (w 0xfe43ae83f10ecb 0xc5420a475d8aa6 0x13441b4851d07e2 0x1dde29a85530ace) (w 0x13523bcc4890941 0xbac196877b8046 0x1d361f8840f0e9a 0x1d32207c40f05d5))) (q (q (w 0x1d3629a85530eca 0x11e23b2c67b0b95 0x1d54317477d827e 0x1dda3c0c11f0eff) (w 0x1df23a6c74d0676 0x1dde36887690efe 0x1a022eec67b0bb9 0x16e23bec6cf070e)) (q (w 0x1e0e0b885fd0c5a 0xbdc3a9478585c6 0x1e260cf82848f0f 0x67c0bc81c30315) (w 0x1dda3c5c289050a 0x1d7c011836d06e6 0x7443c58097015e 0xbdc2ab85670f0e))))) (q (q (q (q (w 0x1554213855309aa 0x1ca417882eb065a 0xcb4268851d0a3e 0x1d743a682f105d6) (w 0x14dc29a85530ace 0x147e3b085ca8a3b 0x1c523a6c337084d 0xa2c142451d8a3a)) (q (w 0x1d7e0d184ba8ebb 0xdbc3bbc34b0e95 0x1e3619782ea8f17 0x1ce23c7c67b0ca5) (w 0x941b7451d8a3a 0xe341c982ea8f23 0xdc43a782fc8f27 0x134401184890f2b))) (q (q (w 0x16ba3cbc33b09aa 0x198c32645af8b02 0x13a617184e90bf2 0x163632c86370b19) (w 0x1ce23ccc7650ca5 0x154c28e83dd0f2e 0x1e5e10d82de8a3b 0x1e6e38e84390d6d)) (q (w 0x1e762e786570b55 0xa1235bc2b90d6d 0x150437a479f812e 0x1d463a887328f43) (w 0x4fc3d1c0d90239 0x1e9e2a286ea8f4b 0x1e2c1b847a98e2a 0x1eae010842c8f17)))) (q (q (q (w 0x8023d6c33906e2 0x1af436087af8372 0x4fc09d868c8d7b 0x1ece0ad812a8f63) (w 0x8ec2d8866d0ba9 0x2c409645d582e2 0x1ede15d82d88f6b 0x1eda3dcc2650a71)) (q (w 0x1eee10d81ff0a3e 0x1ef6186831507e9 0x1efe106802509a9 0x47a3e0c79d0239) (w 0x91209cc139013a 0x17742f447c384b6 0x15f42e782028f8b 0x1dda3e3c11f0b56))) (q (q (w 0x61c2514777879a 0xb743ab811e8f93 0x19cc33a86308f97 0x1f3e056812a8f9b) (w 0x4a23e8c0ad024d 0x18dc31a47d380be 0x11dc3ebc5ef0fab 0x18323edc2dd0fb3)) (q (w 0x172c101460d8cae 0xb742e5c5e90b06 0x160c30483608fbb 0x18dc30747df8c5e) (w 0x80c1b0860f8ba2 0x1f8e3bf84768fc3 0x1f9633986750bd5 0x1f9e2bf863508ed)))))) (q (q (q (q (q (w 0x18d42bf85ef05b9 0x1fae33d86208fd3 0x15fc2f147ed8c5e 0x1fc633a85de8fdf) (w 0x1fbc31347f38b4e 0x1fd63f586708fdf 0x5c42c786510b6d 0xe3c175458f8116)) (q (w 0x1fde17b83688b6f 0x1b122dbc4490b6d 0xcac21647f98a7a 0x102420747fb88a6) (w 0x173e2be85ce881f 0xa823fec38905d5 0x19ac30c47ff846e 0x185e33d86168c33))) (q (q (w 0x196a2d2c78f0b49 0x17c62f885030b02 0x8322e9c5810ba5 0x61c144466b8382) (w 0x200e22982ea9003 0x19ca402c6170c5d 0x15fc2d646738cea 0x176c33785b28aff)) (q (w 0x17c09645ad82e2 0x201e02d81288bb7 0x17c106480981da 0x20362fa82e29017) (w 0x16ea407c40d0f51 0x1e0a2bdc1710af6 0x8422ddc2e304aa 0xabc155827d0042)))) (q (q (q (w 0xce4216427d837e 0x204602c81288f07 0xaaa409c5670e81 0xac240ac2ad004e) (w 0x1d9431748178046 0x206e02c812c9033 0x134a40ec1cd09a9 0x19ec304481f8912)) (q (w 0x188a411c62f1043 0x18342d548258cea 0x252414c361104f 0x20ae13383db0212) (w 0x20b61b7802506d1 0x842417c1870949 0x20ce0158831830e 0x1741b7836d05fa))) (q (q (w 0xaec15c86ba906b 0x1bd415c86b4906f 0x20ee3ba811e9073 0x832149c5ad0525) (w 0x1c4a2d6c05d0396 0xeaa389c5410a76 0xdbc1b883150696 0x20fe2be8654907b)) (q (w 0x1acc395843d0e2d 0x7a40fa84d48e2f 0x210e1a984f89083 0x211617382e90755) (w 0xa8a423c67b0c85 0xb7a424c2bd0372 0x19ec32e484b8b96 0x2b40a881268cbb))))) (q (q (q (q (w 0x190e3b086428cf7 0xb6a426c10505ad 0x211c338484f8fca 0x96c13082ac90a3) (w 0xb6c3e282a090a7 0x215e336856c90ab 0x21660b880030b62 0x147c16e41b7836e)) (q (w 0x15b4001485b8402 0x19d42e6456d8ade 0x11b22efc5df0adf 0xa34353485d879e) (w 0x21863e282a290bf 0x218e37d81b90db5 0x1792432c39105d5 0x13642a845818b02))) (q (q (w 0x219e2ee86708bcb 0x21a6013802909ad 0x135a435c33706e1 0x1822436c023004a) (w 0x15f42f646098f1e 0x113c401457d8caa 0x191a32ac427089f 0x200e2f0878f8cae)) (q (w 0x21be0f481ef0419 0x842438c19d0419 0x6e42644873804e 0x132440182a290eb) (w 0x21de33a86449007 0x80227ac50709e9 0x15bc32247998f32 0x17d433686128adf)))) (q (q (q (w 0x181e33686068c27 0xc9e17183270bea 0x1a4a2dbc4470b6d 0x86c322c6d90432) (w 0x1a0c32246d983f6 0x1a0e26d85508c8b 0xfcc178840705d5 0xc3c17d487987ee)) (q (w 0xfd243dc3f707e6 0x21fe205887d85e2 0x1402440c3b7085d 0x1e240c5488389b6) (w 0x221617b83708f13 0x109a443c44905d5 0xf541754889888e 0xd443de83f31117))) (q (q (w 0x223e02f836c911b 0x8d2448c2f106d1 0x1ddc1fa489382ee 0x101c20582ea8eef) (w 0x225e11b8288912b 0xbaa44cc1730531 0x111c443489b879e 0x227e23f8128913b)) (q (w 0x1ff2450c1cf0421 0x1e6428047fd871e 0x228e1ca83688f33 0xa22452c19f0315) (w 0x19c42a848a78f12 0x215c2fa45838b06 0x14e22fac2e30006 0x22a62af885784d2))))))) (q (q (q (q (q (q (w 0xa22455c04d0251 0x90c15848ad8486 0x1340ad8128915f 0x157c13482d69163) (w 0x1fa63f484749167 0x119e23382e908d1 0xdc2234c38708f1 0x18dc32c48b58052)) (q (w 0x22de1db83f28cb3 0x114e22983310859 0x10ac45cc3d90a49 0xcdc1b448bb876a) (w 0xfdc18783f2917b 0x84c1068644917f 0x10bc1a6842a9183 0x2316121852a9187))) (q (q (w 0x1292463c6750b4d 0xa8a464c317061a 0xa421348cb8fe6 0xb0c16d48cd8856) (w 0x13de1aa84f6919f 0x1882468c0f10559 0x11ca2c1c41b0b06 0x234e1be835f1046)) (q (w 0x5a46ac4db0989 0x231c31148d78626 0x36420f87670c47 0x104c20882ea918f) (w 0xc94068841e8823 0x191c32b86248827 0xc94265841b0c8f 0x97c13482aa91b3)))) (q (q (q (w 0x23763bf847891b7 0x10c1bf88df823a 0x238e067811a91c3 0x842472c2f707ed) (w 0x159c16b487190e2 0xa4010836c91cf 0x10743f6847491d3 0x560d5801491d7)) (q (w 0x154476c1570255 0x18d632c863491df 0x48a32cc2430a4d 0xd72091c04d02ae) (w 0x46a478c4791046 0xdf427e48f391ba 0x23de0e888ae91eb 0x23e60c284b50945))) (q (q (w 0xb8a47dc63108e9 0x1f942a845ff8bfe 0x23fe01e811e91fb 0x18bc480c37308ed) (w 0x1dfc08d490386da 0x18e43b888ce8eff 0x241e0978128920b 0xa82482c90508e9)) (q (w 0xbec1f84909857a 0x24361be85009217 0x62a487c18b0505 0x14e2488c28302ea) (w 0x244e292852b04be 0x1fb423b49158912 0x24660d28286922f 0x246e26b80270859))))) (q (q (q (q (w 0xb8a48ec1850945 0xbe425045f98bf2 0x12843af84a6923f 0x6cc19084d48ebf) (w 0x1dee3bd836c9243 0x109a491c0d90549 0x12da492c3310892 0x36420f44b78346)) (q (w 0x17f62fe82e2924f 0x24a61af882308ed 0xdfc09e892b8086 0x184e30982e2925b) (w 0x189a3efc7df08f1 0x3cc21746278c6e 0x18863b08620925f 0x13423b0c4071215))) (q (q (w 0x24ce26989318056 0x153a49ac2f707e1 0x1224498493790ce 0x10c08e4931903e) (w 0x24ee17683609273 0x472146c28d05bd 0x5a414c0431052 0xf64454493d8342)) (q (w 0x228602c88a09153 0xa2bbc5770005 0x15c400145798af2 0x15ce2b980028ae3) (w 0x5c2001c5750005 0x16cc0b845758b62 0x16ce2da81708b63 0xb8a0b8c5b902e1)))) (q (q (q (w 0x17ec17145b58bee 0x16e6332854685c7 0x151a2fbc6670a8d 0x19d42cf45478cd2) (w 0x162e32b858a8b3f 0x168a2d0c6370b41 0x19b431d45a38be6 0x17ee33686008be7)) (q (w 0x16f22c4c66d0b11 0x19b42e245bd8cda 0x15c633785708b8b 0x16d22d8c66f0b61) (w 0x198c2b945b58cde 0x16ce33185b28ae7 0xa2fcc6630bf1 0x194417140038ca2))) (q (q (w 0x161e316858685c7 0x165a2c8c62d0b21 0x18b42cd45978c5a 0x1806316861e8b37) (w 0x17f22bbc62d0aed 0x179c2e145fd8c5a 0x17662f385d88b87 0x13d22bcc5e70af1)) (q (w 0xec444444f586a6 0x187e09e88e08bcf 0x2422316c8250c15 0x9fc3e1463781a6) (w 0x18ee15c82da84ff 0xb5a328c4c10aa1 0x15f4280465783d2 0xccc216466385ba)))))) (q (q (q (q (q (w 0x199e1e788b88ccb 0x19a629383d10a55 0xd8c336c8270239 0x19d631184208cdf) (w 0x107a3e1c2c10af5 0x10f406985510fea 0x640874889857a 0x24d245cc0e10252)) (q (w 0x10f420948e18766 0x24fe17b882c9213 0x24a4a0c4850a55 0x43c4a1c11304ce) (w 0x251e1218814928b 0x8dc4a4c3ad0a51 0x19b6336835e9297 0x25024a6c0430702))) (q (q (w 0x1d724a0c237075a 0x136c444475d846e 0x25463b882da929f 0x160a4a9c7f50839) (w 0x10724aac4db064a 0x254c2a749578c46 0xd8a4a9c2bd01a6 0x1dc417049598c1a)) (q (w 0x145c20e42e18cf2 0xb6a4adc54f0c6e 0x13e24aec11b0eae 0x258626b895f83da) (w 0x25c1fa496389a2 0x1e7e11b879e92cb 0x193e27385fd0c9d 0x254a3e7c1590f9d)))) (q (q (q (w 0x24dc31b4953887a 0x144e21e85190a26 0x146619080cb0859 0xfca4b1c33712c5) (w 0x34c4ad4967875a 0x17c416f495b887a 0x34421e841c8be3 0x25ae0a487e892d3)) (q (w 0xbba309c613075d 0x2b41f9496d8012 0x117c23082ea92df 0x25ce3b8861092e3) (w 0xfc24bac14d05b5 0x106c4bbc2ed075a 0xef41f849798e8a 0x139e32684e692f7))) (q (q (w 0x193617a84b30941 0x19324bec3ad0839 0x2b41fa497f8912 0x260e17a83f49303) (w 0x25b61af896d06b9 0x14924c2c48909a1 0x149a29ac5350766 0x10b229bc23f0a6e)) (q (w 0x26260948987804a 0x11162fc862b0889 0x18ae276833109a1 0x23324c5c0e90859) (w 0xd0c262498d876e 0x15ec320498f8692 0x264e17a83f09323 0x26562a787cd08e9))))) (q (q (q (q (w 0x254615d89510c71 0x10b24cbc0e91101 0x266e0798999867a 0x128a0d8c00f0361) (w 0x24424cec4a70622 0x25aa488c5390f72 0x974123499f8572 0x26861588247855e)) (q (w 0xaba4d1c7e30235 0x269e0e889a581ce 0x25ea4d4c0cb0ffd 0x23324d5c2e705ea) (w 0x90c14149ad8776 0x255e4ab811a935f 0xbaa4d8c57b0cc1 0x26d622a89b388a2))) (q (q (w 0x134426b835512bd 0x16cc2e381ba92bf 0xd7c30485008377 0x1f363e685508b8f) (w 0x26de22182bd08ee 0x9224dcc1890945 0x26ee144828704b6 0x24ea4dec28b05bd)) (q (w 0x24ee09683f5007a 0x1d2a4dfc4ed09a1 0xb6a3a5c3d506a2 0xaec16e49c18576) (w 0x27160e884d49387 0x1072007c00f018d 0xdcc3f349c78fde 0x272611e82848fcf)))) (q (q (q (w 0x153a4e5c2bb0fd1 0xa74265484f909e 0x20843f58978939b 0xd4417549798c5e) (w 0x274612182ac939f 0xd82487c243121d 0xaf44ad49d38c22 0x1540a9812892b7)) (q (w 0x275e17b84a093ab 0xdc24ecc05106e1 0xca24edc0510676 0x1d32194c80d0c0e) (w 0x1fda1e8c3d907a2 0x9a415646078f22 0x277631a85008e9b 0x135a4efc9b50859))) (q (q (w 0x47a4f0c33b0ed6 0xcb44df49e3812e 0x2796474842c937f 0xfda4f3c3390fed) (w 0xb9c23249e9875a 0x87c110857a93d7 0x27be065811c93db 0xdb24f8c24d0ba9)) (q (w 0x16c09649f38642 0xdb24fbc0b113eb 0x197c29949f980a2 0xd34445465f8bfa) (w 0x26c64d8853293f7 0x96612c83c70cbd 0xdb24fec0f311ed 0x280602889ff8676)))))))) (q (q (q (q (q (q (q (w 0x9662a882590a95 0x1db23c4c7891159 0xcb41b4476d865a 0x21961c588649407) (w 0x18e2448c3911121 0xa409447738ee6 0x2192503c371140b 0x282649a893f0766)) (q (w 0xbaa505c2f11059 0x226a506c48b0a6a 0x8dc293489b869a 0xdc42d788fe941f) (w 0x28461e683bc91ff 0x284e250831b0ebd 0x62250ac02106e1 0x18d42814a17833a))) (q (q (w 0x260620789808c6b 0x11a250cc7ef0545 0x11e24eec38713ba 0x2ac09546358c6a) (w 0x2876069841c9437 0x13e250fc4890ebd 0x28862a9853902ee 0x134511c0e10251)) (q (w 0x272e21b89ca944b 0x24fa3c3c7870f51 0x72c1574a278732 0x28ae218854e9453) (w 0xf2412a807b0b1d 0x10740cb81dd017a 0xb6c16e80fb01f2 0x18bc3b885a30fd6)))) (q (q (q (w 0x16ea05ec2b90c72 0x65c0ee83470792 0x11e20eec0fb01f2 0x241212ac36107c2) (w 0x14ec37243c98886 0x10dc3ec89c287c3 0x16ee24484d68b1f 0x270a482c2bd0aa1)) (q (w 0x74415848fd91fa 0x15f62be8882945b 0xdb20efc1df0aa1 0x147c1004a2f80ba) (w 0x28ce3c3882c9463 0x28d616482c502f1 0x153a51bc2bf05b5 0x95e15f82db04ae))) (q (q (w 0x28e610a82170ae9 0x28ee15d88611385 0x28f622d845905d5 0xb6a51fc439133d) (w 0x5c2520c2b5051e 0xac2521c215042e 0x291e1578a4584ba 0x23aa50bc207142d)) (q (w 0xf342924a498872 0x4d43554a4b87ae 0x53c10c858e8d57 0x292e2448a4a949b) (w 0xee2527c05d06e1 0x6341084a51879a 0xf544434a5390e2 0x29560aa8128910f))))) (q (q (q (q (w 0x1fb420d4a5781c6 0x208c1af4a5988ea 0x261424489609047 0x296e0c1820a92c3) (w 0x47252ec0d31091 0xbcc1754a5f81a2 0x1aa2531c7fb14c3 0x219c3414147828e)) (q (w 0x10aa424c2bd1092 0x842144867889e 0xce41b483710e96 0x299e43082dc94cb) (w 0x29a60f7825d05ad 0x10bc21683cf139d 0x149412f8244939f 0x1ddc1b74a6b8a56))) (q (q (w 0x29b61db852a8eef 0xedc292825f0a55 0x75e0eb885894df 0xedc53782450a55) (w 0x29c60e589a090b3 0x15f6111857d1385 0x294a539c187050d 0xdbc1b682f70056)) (q (w 0x281e02d8a0694eb 0x128425381a30311 0xae40a282dc94ef 0x1c9c1cc868c94f3) (w 0x13e253dc21b0432 0x177c14f4a7d86aa 0x2a062b784c894ff 0x273a541c2f7094d)))) (q (q (q (w 0x2a161b8836d061a 0x29da543c2f505d5 0x9241424a8985ee 0x26ec0c58175033e) (w 0x2a2e22188488317 0x15d2546c21d0d0d 0xd441d54a8f8b8a 0x2a4e2e981fe9523)) (q (w 0x2392146c21b0519 0x1dde17b88850eee 0xdb228fc51f03fd 0xbdc2524a95865e) (w 0xc6c18883f4952f 0x7b40fb802c9533 0x2a760fa84f89537 0x10b254fc2b310b5))) (q (q (w 0x10b2550c0e508ae 0x2a8e49783bb079e 0xeea552c37313e5 0xed443343bb879e) (w 0x5ec44b4aa785d6 0x134c1a784d6912f 0x1c442a0872e9553 0x11402486808e23)) (q (w 0x1b0c02086889557 0xe0428146c39556 0xdf441184789557 0x1b142a086ca9047) (w 0x15042a186de8d8b 0x1c342a286e48dbf 0x3b409346df8dbe 0x2ab622184748dcb)))))) (q (q (q (q (q (w 0xd7a557c4ef09a5 0x2a741574ab186fa 0xac254ecaa909a6 0x841064ab381e2) (w 0x2ade07682ae956b 0xef255ccab5055d 0xd7a55dc425079e 0xb8434146098c12)) (q (w 0xb861618145087a 0x1ee629386690f71 0x129a55ec99d05f1 0x12242514abf8912) (w 0x2b0e13082aa9583 0x2b160d2819f0415 0xaba563c3cf0771 0x2b0a564c1bf10de))) (q (q (w 0x67c1044ac384b6 0xe1c3834209834a 0x10e435d4acb86fe 0x2a6425c4acd886e) (w 0x2a66410835e8973 0xd7a567c32506b9 0x25643124ad1864a 0xaba4acc41b05da)) (q (w 0x110c3904ad381e2 0xaba390cacd0d62 0x2b3607681290046 0x252256ac0251101) (w 0xb9c23549498a5a 0x1c8438b4ad785ca 0x1c8626d86cc8e2f 0xbaa56cc0b307e5)))) (q (q (q (w 0x262a56dc39b0742 0xba41d3498b867a 0x2b761be8476874f 0x67c5628023041d) (w 0x34c4e34adf834a 0x2b86192841e938f 0x10aa1d1c3a305d5 0x6e42634ae381d6)) (q (w 0xc6c1878778898f 0x2b9e0c2824495cb 0x143a574c35313c1 0x12ec4dc4aeb896a) (w 0x2bbe143824495db 0x2bc627684b305d5 0x2bce1cb805706d9 0xb4e169817705a9))) (q (q (w 0x1ca216ac3170975 0xea21ffc6a707fe 0x1c5257ac2e705d2 0xc444854af787fe) (w 0x1643da4af987e2 0x2bf6011820a95f7 0x29d2124c2490505 0x73c3df4a7580ba)) (q (w 0x2bf657e820e8f7f 0x2bfe0d481a3041d 0x18fa580c0ed0f69 0x654581c4b10b6a) (w 0x1a040a786c8960b 0x23406447b18f62 0x2c261be8478960f 0x1f6e15c81490fb5))))) (q (q (q (q (w 0x13d2443c40b110d 0xaf428944f583e2 0xb8611182e08a27 0x149a05ec0d30179) (w 0x213a585c6690a72 0xbe43bc4b0d8586 0x2c4619b8a84961f 0xfd2136c2d304d9)) (q (w 0xac3ca42d385f6 0x2c560138ab49627 0x2c5e251899d0975 0x1996553844f0cc9) (w 0x49a553c5230919 0x26442584b198156 0x1a341c087009323 0x2c7602987b29637))) (q (q (w 0x2c7e2698aa909f1 0x1e5255ecabd094d 0xc942104b218676 0x2c9619284ca9647) (w 0xa1218fc31f002d 0x90c3dc4b27815e 0x191e32384ca9653 0x26bc58581850915)) (q (w 0x116c44a4b2b8486 0x18e2c68062965b 0x1c7a2c6c23d02f1 0xaba597c6b9087a) (w 0xedc2924b318052 0x33606685789667 0x17fc59ac09b0af1 0x2ce6075842c966f)))) (q (q (q (w 0x83259dc33d125d 0xb242c64b3d845a 0x3f259fc2b1055e 0x90c1554b41805e) (w 0x2d164f685fe9687 0xfcc1fb830f1115 0xac4010886e9117 0x7c426942ab8556)) (q (w 0x8743404b47963e 0x2d2e0d48b169693 0x16325a6c1870505 0x2d3e1428287030a) (w 0x252620e89490a9d 0x2b0e5618ac502f1 0x1962562c2c70559 0xac440474d8e9a))) (q (q (w 0x172c16c4b51804e 0x2d4e06786b085b3 0x1eba5aac11d0f46 0x200a540c1b91502) (w 0x3645a948038372 0x2d5e19288c696a7 0x1cc20c6c18d15f9 0x25c1f94b598a86)) (q (w 0x34c06c86a896b7 0x2d7e06886ac96bb 0x1a74360809f0ddd 0x8043ce87a28ddf) (w 0x206640c820096c3 0x183e100860f06bd 0x2d825b1c3210991 0x222c2154b658082))))))) (q (q (q (q (q (q (w 0x1d0a5b3c3b71186 0x1d0a5b4c3110636 0x2be25b5c30d062a 0x199c3a1849b0672) (w 0x22045b482eb13f6 0x126e1db842b1186 0x1e0656e80490f01 0xd8a4fdc21905b9)) (q (w 0x156421343638092 0xedc5a8833d09aa 0x13542ac842c95f3 0x2da619e80230042) (w 0x74426b8aa70561 0xb72553c92f01e6 0x14145a34b6d8436 0xd5c27c450589a6))) (q (q (w 0x12540ca84b086af 0x2dbe02487c6968f 0x20ea194c3430651 0x19821a1c2190082) (w 0x94411d85330bb2 0x1bc0d382328a67 0x90c29445d980e6 0x2dc60298b3c8cc3)) (q (w 0x107a44cc1771131 0x10408e4b739432 0x6e45b24b7581b2 0x2de621f85fc96ef) (w 0x2ae23e1c2bf0f85 0x134c58f850503ea 0x155c40a4b7b839a 0x2dfe01388da96fb)))) (q (q (q (w 0x2e06220843f0bfd 0x236a507c52d141d 0x19641218b0b03a2 0x2de62208b789707) (w 0x2bf253fca7f03fd 0x61c5a54b85830e 0x5fa3e4cb850f92 0x1e0ff8201000e)) (q (w 0xe1427e830908f1 0x10fc1be832689fb 0xaaa193c4370882 0x13f419342ab8396) (w 0x20fc3ea86831106 0x17ac2f685ef0ce6 0x11d2193c4db05ba 0x16f4003443f878e))) (q (q (w 0x25c08d44fd8aea 0x2e1e02981289697 0x832274c34909d1 0x2e2e4368b89839e) (w 0x832335c04f0cd5 0x2e3e0e78b8d80ba 0x2a9a302c60505dd 0x6744dc4aa7867a)) (q (w 0xdb25c8c5090946 0x2e560288b938672 0x1352273c5b309cd 0x2aaa196c4ed065a) (w 0x19a41dc45b38446 0x20944a44b978a56 0x2942b649498ce6 0x2e6e13a82da9733))))) (q (q (q (q (w 0x1e400283050be9 0x11dc2a783470796 0x3e408e811b08ea 0x15fc3ea867101f6) (w 0xa842f185dd0b42 0x1e615e80cf0886 0x24e415ec6230825 0x17d63aa811c868f)) (q (w 0x14025cec4391439 0x9c41504b9f870e 0x2a441b64ba185b6 0x9dc14f4a918e9e) (w 0x2e8e3b285dd03fe 0x1edc138827314fd 0x9c615d8ba30bd2 0x8023dbc0a11731))) (q (q (w 0x3644a44a7f8f3a 0xc945b94b99886e 0x2e963dc82849747 0x2a1255ec4891579) (w 0x2e9e26b886d004e 0x2e6606c87ff1731 0x2ea62da861d0809 0x2eae0f381f109a9)) (q (w 0x6e426d83270991 0x86c16e85e9108e 0x21c29943278576 0xe761ce83a2810f) (w 0x193c1d1c1b9053d 0xf1c32f816f04a2 0x19cc2a8854f068a 0x17a42f583050bba)))) (q (q (q (w 0xaec16e858f1396 0x20c4f8416f886e 0x1d9a041c2a3053e 0xe40394345812e) (w 0x1d9c3cf82a0878f 0xb742f487550bba 0x6b448e453381b2 0x193e24485368b1f)) (q (w 0xa0e12e82610505 0x25223cfc0490f45 0xc9443a491d887a 0x2eb624a820290eb) (w 0x6e43d785df0545 0x2ebe14a8b068bbf 0x2ec610c80450401 0x1c7a5d9c53d0e7d))) (q (q (w 0x26925dac741086e 0xbb425249a58396 0xab432b82b0894b 0x47c3ce82048caf) (w 0x2ee602087c6976f 0x1d5c08e4bbb8432 0x2efe10786da977b 0x23ac23a83e50efd)) (q (w 0xf7c1f189568eff 0x174438477f8efe 0x2f0600e811492af 0x1f2a5e1c4370a9d) (w 0x1a4a5e2c2190082 0x1a26565868906fa 0x6fc565c2250419 0x2f2642f86ea978f)))))) (q (q (q (q (q (w 0x47a5e5c17b0949 0x2f3e04f8bcd8092 0x2f461148181041d 0x2f4e39e84eb0e71) (w 0x2f5610c804510b5 0x1352486c21b1219 0x14ec3914bd7867a 0x1a5c21b868a97b3)) (q (w 0x1d9413d82028d2f 0x1f5c3cb4bdb8bd2 0x10c423b4bdd95ba 0x2f862d78a5e97bf) (w 0x29323bfc0d90efd 0x15043474a4d86fe 0x9260c2824897c7 0xa1a5f2c4390efd))) (q (q (w 0x2fa60bd8be78516 0x2fae16e829d0401 0x2fa61018be905bd 0xa8a5f6c2bb1731) (w 0x17bc2f182dd03fa 0xf1e11783c683fb 0x44a5f7cbb30e29 0x1f9c2f74bf18072)) (q (w 0x5e42c68ac48fcf 0x2fce1b98076958b 0x5e25fac7c31701 0xacc0fc425f84be) (w 0x2fe601d810e97ef 0x43a5f8c2cf17e1 0x2ff62288bfb811e 0x1dfa5ffc08d0181)))) (q (q (q (w 0x1c7c3a08c01886e 0x301643187389807 0x301e139827516dd 0xb7c604cbdb1075) (w 0xa5c0074c0b980e 0x164e2c980a8801f 0x1d543f885e91741 0x8fc5934ba18b4e)) (q (w 0xcc0374c0d852a 0x71c27781f8981f 0x166406e4c118072 0x19fa042c0850ae6) (w 0x1c1a06ec149029e 0x1cc22b9c70509b6 0x1666389870d0a7a 0x303a091c0e10245))) (q (q (w 0x211c26547058022 0x1c4e0dc89228e1b 0x249a209c4390825 0x5e2323c1b90c8e) (w 0x14fc1f0473183ce 0xf845ac86e887c3 0x4d45f086288dd3 0x6e439c49238826)) (q (w 0x1f8c52f4b598df6 0x4f433f4be18872 0x62458b4c13826a 0x2d265a486ce982b) (w 0x1d0435c8a5d0e3d 0x1cda52ec6fb0e72 0x1a0260bc6f90372 0x1be20a3cc13028e))))) (q (q (q (q (w 0x14ec3964a8d951a 0x30661be8be09827 0x1e6260dc13511c5 0x1aca3ccc1b309b2) (w 0x53434d41318262 0x27c3534c1d827e 0x23761be88dc983f 0x1a5260cc0491831)) (q (w 0x308623b870906fe 0x308e2dd81ed1309 0x1d02612c4430d71 0x1d02613cc21086e) (w 0x12452f4c25984a 0x1cf252fc6bb0e16 0x30a623b870906fa 0x15ce38585730aa1))) (q (q (w 0x188e08e862315c1 0x2e0a615c8f70915 0x148c4af4b838912 0x1c7a616c42d085e) (w 0x127c1fb4c2f984e 0x30ce1a884629863 0x10434580d90d0d 0x1cfa61ac11f0236)) (q (w 0x3a42144c378a76 0x1d0403c86b88853 0x1244114c398df6 0x1bf40dc873a9047) (w 0x30944c5871e9877 0x30f63a08431086e 0x1d7c16a89e71355 0x1d7e17b89d71426)))) (q (q (q (w 0x27a2124c1750491 0x30dc39949e785da 0x284e29d872e93d3 0x2a66317837f1531) (w 0x1cd261fc2f707e9 0x74426b4c418a76 0x1c7c60c86b89887 0x105260cc7090e7a)) (q (w 0x31161f983f7061e 0x311e281849306c1 0x312635680d10de1 0x2084101849906c1) (w 0x2aac32d86530ba6 0x1d9c3584c4b843a 0x6a42514c4d91c6 0x1f041004c4f830a))) (q (q (w 0x1a545cf873c8f83 0x1cb42a0870e973f 0x201e07088068e1f 0x1abe35a85410d5d) (w 0x314602680ef0251 0x4aa502c04d1409 0x1dda629c04d0162 0x3bc5b34c5580b6)) (q (w 0x1cc18c801698af 0x840954c5980da 0x1c2262dc0b1024e 0xc7a62ec695008a) (w 0x7dc1ab431f835e 0xd5e112866a83ef 0x1d32335c1531449 0x8bc608474d847a))))))))) (q (q (q (q (q (q (q (q (w 0x289609d8bc4845f 0x1e21a1c13b0685 0x5d45954079826a 0x6360b9818c9657) (w 0x8ba5e2c4890a49 0x5241e4422f8592 0x2f8609a8be08793 0x19fa1d3c2e7074d)) (q (w 0x5e2608c68b0872 0x34c52441ed83da 0x317e26d87249493 0x6e460b821d0d21) (w 0x2c7e0fa8b1e98c3 0x1c6635a80d30e31 0x1b22631c187162d 0x4c60a3868d0262))) (q (q (w 0x1a3a0a3c05d1641 0x2592632c72f043a 0x12ac3c2496585da 0x5f43c24c67895a) (w 0x1e1661c872882fb 0x1fac150894b1439 0x2254485494b8bba 0x1d7a492c3b7124a)) (q (w 0x1d7e4eb8a830346 0x49a61cc3b7084d 0x264c1754c6981c2 0x259e1fc89669327) (w 0xedc46686671225 0x16fc000817e98d7 0x93c0c885b10baa 0x1c4c151820503b6)))) (q (q (q (w 0x1fc42e781b90f5e 0x606c85a70b56 0x2b820c8c6bd0d99 0x76e21c8add0fda) (w 0x43cf424f81a6 0x6fc0bc40018092 0x16c60c08afc837f 0x2d441068ab515a9)) (q (w 0x2b560278b888d7b 0x1a725c4c21b03fd 0x1d345854c6d829a 0x90c47b848b18df) (w 0x1e26121878898e3 0x13541b681f11085 0x73c19d805d041a 0x31ce15982a883e3))) (q (q (w 0x277a476c05311d9 0x157c2164c7581d2 0x122c0158659172e 0x157e47b82ad0562) (w 0x31de15782cb1589 0x5e40c08209135d 0xac416382cb0042 0x82612181cb1686)) (q (w 0x2b122afc2430abd 0xbaa562cc77038a 0x2a7a3fdc2f10ff6 0x2a7e15882ad0366) (w 0x2f9e0bd8be70f2d 0x31de07680e70d51 0x2fc228fc51f05b9 0x1bc2ec801112e2))))) (q (q (q (q (w 0x25c45fd82ea98f3 0x14463c8393071a 0x1d4263cc15d0066 0x31f602c8c7b8f6a) (w 0x27a263fc43915b9 0x72c640c2b10486 0xf0405c8c449907 0x18542ca83af0152)) (q (w 0x1404085790006 0xeb42d787670f46 0x11bc23a88eb0c72 0x16242ba4c4581b2) (w 0x87c15a80050096 0x1e8c56e82230442 0x18bc16f82db0ece 0x18a43f587710b5e))) (q (q (w 0x11da025c0d9083a 0x84c55a40bd817a 0x2ad60ae810c8b13 0x32160a4813f0d51) (w 0x1b2a643c4570855 0x440374c89827e 0x323663889e89917 0x30641b584391201)) (q (w 0x1f5444086b90e3e 0xb341f782dd0bde 0x231401e802b0566 0x2a7c15882ad0da2) (w 0x23dc12180b10916 0x32343a889e90f12 0x240639e86db0436 0xdcc1c38a010d29)))) (q (q (q (w 0x30f456e84770e12 0xc9c2f787390faa 0x306610d87411386 0x280461ecc050545) (w 0x17a434a87090bba 0xb741b9838706fa 0xae421c80d30fb6 0x323637d86db0436)) (q (w 0x312c24984950fc1 0xf402d83870e12 0x86c33587b50d2a 0x125c54986288927) (w 0xdac1908647083e 0x10c44b882f10726 0xcc63c8093022a 0x2ddc5b08695007a))) (q (q (w 0x1ce460285350a6e 0x1b6c10d87330916 0x3644f487510e7a 0x13645cf43938df6) (w 0x16ac0d9883f09aa 0x125e34a8b7516ca 0xbac2b184cd0a69 0x1db4016874f12e2)) (q (w 0x147424b803300a2 0x86c1c984bd0676 0x1ae424986d113d2 0x1bec60c8751191a) (w 0xe4e39e87330db6 0x16ac41f860d188d 0x125e1be879f0092 0xa8404b8237114d)))))) (q (q (q (q (q (w 0x17a43aa85dd0ed2 0x1c241c982b305ba 0x124c36880d9092e 0x1b6c37d87510436) (w 0x1c7c64686b90e66 0x183a1c9c73d1202 0x3014368837d0092 0xce419e80b10e12)) (q (w 0xe4c4408b670642 0x1b6c10d875113d2 0x320c1c9c9010e7a 0xf0c04086128927) (w 0xe143aa804b0ed2 0x1f6c2f4828b0706 0x1b4416e8a3f0a66 0x1c7c21c86fb0572))) (q (q (w 0x30340b28c588097 0x6040e0801d02f2 0x88c57e820d0d2a 0x11bc35c804b0426) (w 0x16bc3b4404b83f6 0x311423a80970c72 0x206368871f0df6 0xbac3f5832f1205)) (q (w 0xeb41d982f1083a 0x268a1c1c3f307ea 0xe0c04b88c7154a 0x1b4406c808107f2) (w 0x319a040c71f0df6 0xb7428182b7056a 0x18cc3b88383907e 0x283224bc4790c72)))) (q (q (q (w 0xdb44ff82f1065e 0x2b7c14344cd86de 0x122c29b81790302 0xdc01681c1039e) (w 0xfd41d9836505d6 0x17426687bd07e6 0x12b415b857a8c8f 0x17fc28182dd1482)) (q (w 0x1d54201883f0bd2 0x2bc3b486a70b56 0x125c1fc8647012e 0xdcc3da86fb0e66) (w 0x5e2256c05d099a 0x6040e0848b0a6e 0x84c57e820d171e 0x10d42198741095a))) (q (q (w 0x1ed40258081086e 0xe4c39e826f00ba 0x15044f487510926 0x12e38f87330a76) (w 0x25c3f5897d10f5 0xdf456e89a30c5e 0xb40e78738895b 0xeb42108321064a)) (q (w 0x1a543f5887b0066 0x23cc30f862f012e 0x16aa266c70908f2 0xe0e3aa85e90706) (w 0x187e2018a411689 0xfd4039830d05f5 0x187c35380af02ba 0x84c11186950066))))) (q (q (q (q (w 0x1ccc3aa85e90706 0x187e1fc870906fa 0x18742bc80990809 0xbec17f85b50bfe) (w 0x1e8c04b804707ea 0x13341fc861f0ed2 0x10d41be87330a82 0x12b421c86b90866)) (q (w 0x1b44025870901b2 0x1bec3a8839315f6 0x11e38f873d0926 0x1e8c34a82230705) (w 0x10cc023803d009e 0xdf406c84ad086a 0x1cf438f804b0e12 0x1b4424986fb0e66))) (q (q (w 0x11e1c9875115f6 0x14e406784570d71 0x29bc59988bb1346 0x10c4384848b06fa) (w 0x10ac04b8339067a 0x11c1db8b671102 0x1d444f48afb0da2 0x124c37d83930e7a)) (q (w 0x12e2af8c70808f 0x18a436d877116d9 0xeb4585841d0412 0x90c32c88c511b6) (w 0x15aa1c9cb430566 0x1c22249c4d50ab6 0x124c24544ad895a 0x10e44f48b430726)))) (q (q (q (w 0x39c07986b90e3e 0xa4065873d08de 0x1f6a1c9c047004e 0x223c1b9820d0426) (w 0x1ae4646824f0e12 0x9c010802901c2 0xf7404044938df6 0x124c256c6d1095a)) (q (w 0x14ec4f480210e72 0xe4c13787510e3e 0x1ccc39e80470196 0xb744a585e88927) (w 0x13542b582130aa6 0x1ae415c8c8d041a 0x32c39e846f01c2 0x1bec01380210052))) (q (q (w 0x27a429d8493095a 0x1d4401080cb0e66 0x9bc39e80470726 0xad40be44938e3e) (w 0x7f41c281ff056e 0x16ac2bf83830b9e 0x2f9c0ff417d8436 0x17842ee85cf0bd2)) (q (w 0x86c45382370e26 0x2d840be8769012e 0x1ccc36d8c050436 0x10d421986fb0196) (w 0x10e435c80e10da2 0xe4c38f84930e72 0x2ea20bec73d008e 0x22642f880b90956))))))) (q (q (q (q (q (q (w 0xfe404b85210516 0x158c1c184970ed2 0x84c27a8373059e 0x255c10688e902f2) (w 0xf7437d80270042 0x18b456742cf81c2 0xfd41d682ed0842 0x1da41fc809707e6)) (q (w 0xdf437d8383092e 0x23ca255c71f064a 0x1b4437d87690c3e 0x12aa256c70906fa) (w 0x5f416787090b12 0x1ccc24587390a6e 0xe4c3a880270196 0x10d421984310e7a))) (q (q (w 0x11c21c86b901c2 0x124c21b874113d2 0xfe45ad417d8e3e 0xe0c24b83b30ed2) (w 0x1d3c278837305d6 0x8401484d511d2 0x1e7a167c6fb004e 0xb3c384837d0706)) (q (w 0x1b4438f86fb0436 0x100c04c8b368707 0x30341be86a7092e 0xb3c0bc8709095a) (w 0x8441098bab0302 0x5f41c186db041a 0x1d0407086d113d2 0x10e421a84370d72)))) (q (q (q (w 0x1ccc38f84930866 0x9c01080290196 0x11c1c987510df6 0x1554466417d8e7a) (w 0x27a41db8b3318d6 0x2be42b542cf8916 0x5f416784d7091a 0x11bc01480270ea2)) (q (w 0x19ac3684047808e 0x53c09f86b90d2a 0x2c62023c0470292 0xf34169417d82a2) (w 0xb3e43d83bd05ce 0x2bec058805b0f12 0xac3b543838f6a 0x11be0278b3c8727))) (q (q (w 0x31ba249c22702f1 0xac40e6848b0aca 0x141c26a44978486 0x73c19d8b8f145e) (w 0x12b611585b08957 0x13360e785051715 0x13d611581810415 0x2a8a283c0490f5d)) (q (w 0xa8a290cad30056 0x159402345398572 0x155643283688aa7 0x157e01480210f29) (w 0x158e0a7814d0cf9 0x49c09780ab1156 0x39c6424589825e 0x18761cc8a008bc3))))) (q (q (q (q (w 0x244a275c4eb09a9 0x10bc22b833d0916 0x199c231461f8856 0x12e1c1804a8c5b) (w 0x5bc1c1c5650e81 0x27a4288804b0df6 0x11c27d86950432 0x12e36d871f0b12)) (q (w 0x31f4025804d18f5 0x2b4c01187b48097 0x159463845218a42 0x1d440588b668b13) (w 0x2e52025c04b13d2 0xcec27546478732 0x5bc39c81b30e82 0x10410c8b770f82))) (q (q (w 0x1b4406c813f09f6 0xbac29a874089d7 0x122c19782f1086e 0x18741b6836f0102) (w 0x13ac34a839900a2 0x1c7c28886d1027e 0x1fc45f644eb8df6 0x1e7c2d383830c3b)) (q (w 0x162437d84eb0e12 0x9bc38f87510a82 0x1b4409f8733008e 0x13ae4f486db0096) (w 0x1ae424c80cf0cdd 0x22ec024861f176e 0x25c2458c050e12 0x2d9c190833d0672)))) (q (q (q (w 0x1b6c3a883b71102 0x13ac2c486fb0e66 0x1b4409f804713d2 0x17404044998096) (w 0x20628886d1027e 0x6cc49c846f0d29 0xc943148b730b5e 0x30ba275c0d915c2)) (q (w 0x73c30e846f0c62 0x20438484eb0e72 0x1c7c21b8c030ea2 0xaec368813f04de) (w 0x11c37d85650e82 0x122c53781788103 0x220435e833d044e 0x27a424b80810ea2))) (q (q (w 0x12c0238499095a 0xb6c3ae82a08097 0x29e2040c5ef0bc6 0x27d2237c1b910c2) (w 0x72c158449981de 0x16261098afc89d7 0xe243fe83b310f1 0x21b443487b48c3f)) (q (w 0x1d760798aa28cdf 0x17a23b5c0ef0f05 0xce44f2470d8e1a 0x1e5c10d85ca8f07) (w 0x1f6e02d89fe8b97 0x239a3f0c21b09fd 0x3b440b486183ea 0x1ff240bcb010486)))))) (q (q (q (q (q (w 0x163c12448798762 0x163e19588948493 0x257a3aec3390eb9 0x223e33389131136) (w 0x19f244dc3810af9 0x2b447648ab828a 0x236e1da88cc918f 0x23b60a0814b0cfd)) (q (w 0x2662455c8ab0d31 0xb0c341490181de 0x252e54387429207 0x1bf2264c4db0991) (w 0x1ab437b86f91206 0x25f60e58a5292e3 0x2524ccc0ed1161 0x25606180c704c6))) (q (q (w 0x22aa063c8310db5 0x86c39e48ab91da 0x2796109820d0db6 0x1a7634e81410d59) (w 0x1d0439e88490d71 0xd3419f48498e72 0x28363b88b9a867f 0x19fe09d81330cfd)) (q (w 0x1ce2517c0d90839 0x18244414a53864a 0xb4e05882d28c13 0x9c21d3c3a71865) (w 0x1fc2ea4a938372 0x136c15d87cc8bab 0x18863108ae08f9b 0x1fac33886830e79)))) (q (q (q (w 0x1a840a086b09547 0x2a9609b86988d43 0x80a569c0ad18d1 0x48c3434af99796) (w 0x48e636814f015a 0x11aa580c2270db5 0x24c424483550cce 0x1ffe3ff8948966f)) (q (w 0x2cf617282e708c5 0x106a5a2c15115a5 0x6e41d184cb1282 0x211c3f585dd064a) (w 0xe8c0b787248747 0xaec28889c30bd2 0xe8e54c847682df 0x1ca24a0c37f008a))) (q (q (w 0x27042f787d5184e 0x54457d8a999792 0x2b4c2334afb81fe 0x2d6c62d8a9896b7) (w 0x2d6a57dc46715f6 0x2bea5adc46702a2 0x2bee2b484670cd6 0x5bc10c866b0d29)) (q (w 0x13ec2188afb0db6 0x1c7c384856908ce 0x1a8c0a5868c82df 0x4bc56985638ac6) (w 0x1ce46028ba295a7 0x2b4e3358ad295f7 0x5be2b4846702de 0x2d960a880e11631))))) (q (q (q (q (w 0x118c1aa893105f5 0x2c41f983f5079e 0x2d6c38f8a99167a 0x5bc2b484670cd6) (w 0x1d042b4846715a6 0x12241aa862c82df 0x17743ff462d9262 0x27023ffc5e90bd6)) (q (w 0x24e23e2c2a10f8a 0x1baa3f1c37f0fc6 0x25c13a86270102 0x17ac5ab8ae11382) (w 0x1c24394861d0e72 0x2a6615d86d101b2 0x1b6c5adc22d1709 0x2e3e09f872896e7))) (q (q (w 0x10c454c8b958da2 0x2e6e02486da9533 0x286606c8a19145d 0x13540d982bb0da2) (w 0xf3c2318355069a 0x2a64316890b075a 0x15a40b78b3d0862 0x1a520b7c7410e3e)) (q (w 0x2a8c570489b9136 0x116422d8a869533 0x22241d686b907e2 0x1ce419284db12aa) (w 0x2226218873d0576 0x1c22551c15b18b5 0xb4a444c16f1112 0x5546344b9f95ae)))) (q (q (q (w 0x2e7e0588b9f1747 0xaec1508a0f0a9d 0x18a43f585810ce2 0x2e7c36880d9145e) (w 0x199c48983ad0ea6 0x1c7c21888890916 0x160a444c16f0ad6 0x258426c83ad0642)) (q (w 0x160e21889311326 0x13940cb80bb0525 0x270407c89c304ae 0x19c40998905189a) (w 0x1fac36885af0b46 0x1ffc50e8b9f0c52 0x1d4c06983ad04de 0x2b5c59b86b91216))) (q (q (w 0x5bc39e88890862 0x15fc3b340bb8576 0x1a9c15081370bc6 0x14a404b80af046e) (w 0x17522d1c0d907e6 0x27044e18767032e 0x41c11281f88bab 0x2ebc0bc88a71056)) (q (w 0x2bc008800f0186 0x4ec09b86950d4e 0x8dc12885d5025e 0x6cc2d785810542) (w 0xeb45178a190c52 0x28f4288852d0b46 0xaec06c87ff04de 0x248420f41078862)))))))) (q (q (q (q (q (q (q (w 0x19c42c087eb0546 0x1394083854f0cf2 0x36415d843109b2 0x1d9c09b86a6820f) (w 0xeb41f98097015e 0x19c42d787eb083a 0x36408385510cf2 0x160c3a98b9f0da2)) (q (w 0xaec05d845908b6 0x22240b784310e7a 0x4fc3188adc8177 0x1d4c16986d10c3a) (w 0x18b439487090e7a 0x5bc21880bb167a 0x4a205dc71f1112 0x16451141078046))) (q (q (w 0xdd41bc861282df 0x1fd457041f98786 0x1fc45cc42518d06 0x1b3a272c5a705a7) (w 0x2ec3a045838e42 0x4fc48b89268177 0x175623d80ba8b47 0x23ea390c1331549)) (q (w 0x1ca4368861d027e 0x119c21883f9168a 0x175459e83d5082a 0x1c9a05dc71f0176) (w 0x3fc09545d598be 0x21d230ec0b10f6a 0xc9446a47f589b6 0x2ee05d87408fff)))) (q (q (q (w 0x20ae1f980b114d5 0x2ea43ac2b90d71 0x52435c48898ace 0x159405d48fb8e52) (w 0xfd401e8958920b 0x1ce4058861d064a 0x1c2438f84310ea6 0x1ce41278728922f)) (q (w 0x1c24127c73d0d72 0x241444488fb0e3e 0xc944bc8adc9243 0x249e39e87390e52) (w 0x2b435349798862 0x18343a282ed07ea 0xc940a6841b0c4a 0x25e439e87390e52))) (q (q (w 0x117c4c983ad0862 0x222438f870908c2 0x117e05d8921120a 0x20ac1d689171241) (w 0x117e14d845f0916 0x321435981330d91 0x183417687469057 0x2b8404b862507ea)) (q (w 0x1ce406c832516ae 0x1d1e21887090da2 0x1d1a48bc13f0da1 0x241422f8889172a) (w 0x1d1e5c286da88bf 0x83a22fc45f0e3d 0x15644984889845a 0xd5429a846492f3))))) (q (q (q (q (w 0x27aa232c9310912 0x154c3a9493185ca 0x73c36d455392f2 0x27ae2b3872892f3) (w 0x117c2a98a0f8176 0xbd453b445f8176 0x1d4a50cc4890aa7 0x2a963948a1d808e)) (q (w 0x11ec482892108ca 0x15c2490c45f0176 0x2b84004860301b6 0x20843f5874512da) (w 0xdf446984730c5e 0x1c2439e8491064a 0x11a004c7530e72 0xa7440c40db905e))) (q (q (w 0x158c47584730fd2 0x1341d686d90d12 0x2c430e888b007a 0x1e7c36844738862) (w 0x307423a86390b5e 0x36c36d843108e6 0xc6c18780090e12 0x10c41ee841505fe)) (q (w 0x117c20783d507f2 0x2484230845d120a 0x2872004ca0f0176 0x103c1ea841515ca) (w 0x241422f8a0f0012 0x2ec490846108ba 0x20bc36d40098e3e 0x36e5e482de8177)))) (q (q (q (w 0xc3e32c82431221 0x119a18dc0d1068d 0x12143ff43478ad2 0x19c41d688471226) (w 0x1be4161897112aa 0x1bb437b86fd0d5a 0x1cf448186b888bf 0x17ac33987410e72)) (q (w 0x17aa230cbc905b6 0x12454f44739292 0x15cc2a880cb0b06 0xb742f586731292) (w 0x297a2b9c73d0436 0x1aec39d86d3057a 0x19f215ec5730e16 0x15ce0a081451332))) (q (q (w 0x1a6463b88b111d9 0x1aa22b9c1190ae6 0x160e390869b0282 0x316c23082b31599) (w 0x1ae416187408c07 0x118621884610c3b 0x61c155828311cd 0xaf436d46bb902a)) (q (w 0x90c40a82b30d76 0xd1c22f860308c2 0x119c23f84310012 0x19645bf8b0a857b) (w 0x122c230824318e2 0x241a3845f057a 0x15cc2c142bd8862 0xd1c22f8467057a)))))) (q (q (q (q (q (w 0x1b9215ec4310012 0x119a230c159015a 0x2a6439c46bb88fe 0x1ae2372c7090e82) (w 0x187436886e501a2 0x119c23084310c3b 0xd1c004845f057a 0x4cc36842bd8862)) (q (w 0x2144481445f8d72 0x1bf435686f90ffe 0x2b62372c6ed0dee 0x118430e46038c06) (w 0x25bc2b944618c06 0x198435d846108be 0x199c20384850dca 0xd1c15e83cf07b2))) (q (q (w 0xaf623380090862 0x1bea1a3c3cf0ec1 0xd344e284618012 0x2cdc1a3846b06aa) (w 0xaf615e8ad708ce 0x1c7a1a3c2131709 0x1f945b642bd857a 0x15ce02c802c88cf)) (q (w 0x15ce2b981cb0df5 0x1a1c37983251281 0x180e37686f70db6 0xc9439489410d29) (w 0x187636d87090e72 0xf5420a45738ae6 0x15cc38f46bb967a 0xcfc004843102a6)))) (q (q (q (w 0x15a408180ff025e 0x9040df4103857a 0xcfe1bf892a837f 0x242b9c9a50df5) (w 0x1b42372c2bd020a 0xfcc2bf8097023e 0x2e4410085230ba2 0x5e2376c6db0426)) (q (w 0x1bb40e284f715d6 0xab40d982410486 0xe9c3618603055e 0x41409780090862) (w 0x1b6c15e856901fe 0x95c51c42418206 0x1dc433882df074f 0x121c31487eb0be6))) (q (q (w 0x1ce419288d90836 0x2b6438483ad1792 0xabc15681b30486 0x10c4120815d0df6) (w 0x4bc24880090a22 0x1b6c15e80ff020a 0x90638f86e50206 0x1f542f9c4750e51)) (q (w 0x1a5237bc5d10ddb 0xabc0d982010432 0xfe421886030dee 0x1b6c361871f0db6) (w 0x90435d815d0dca 0x3fc082812f0012 0x1d0408182bd0ad2 0x2b8401f808481ff))))) (q (q (q (q (w 0x20843f5835f0836 0xc941bf84770c5e 0x2160718810807f 0xfe366803f0d01) (w 0xfc34a8a53067d 0xab201fc7290e12 0xfa081c2af037e 0x118404280f70862)) (q (w 0x2415e856901fe 0x5e40c18afc807f 0x8b44d282c9058a 0xaf4230803f037f) (w 0xfc0df87b0807f 0x15a407f8461010a 0x187201fc71f057a 0x6fe01f84310ad2))) (q (q (w 0x106c1af81f908e9 0x1d54412860d0c5e 0x25620fcc5a70b56 0x9061f983f5075a) (w 0x80c3b88673074d 0x11d437b86390c62 0x9ec3db824107f2 0x1bac0fc8bcd012e)) (q (w 0x1ce4192862301ae 0xf7438486d10092 0x19ac36d87290a22 0xaf401f8569037e) (w 0x1b201fc7410862 0x8c59582310356 0x42c16482b102f2 0x90c4a38101058a)))) (q (q (q (w 0x6fc07f82bd007e 0x1b0201fc71f08c2 0x1b6379813f0246 0x19ac09380ad0ac5) (w 0x42e2b4872881af 0xfc2b480e301ad 0x42c48b82bd01fe 0xfc004856900da)) (q (w 0x1b63a9803f857a 0x1bec03680e7092d 0x1b601f8009057a 0x1bec06bc30f0ea5) (w 0x122c333800900da 0x38c33d403f807e 0x116c596899280db 0x1e3c3ff40ff88b2))) (q (q (w 0xc9420d873d0c4a 0x121438487410e72 0x2692091c3ad0862 0x28f44ce8183146a) (w 0x116423d89930246 0x48c07f41ab88b6 0x6ac2a98a3c81ff 0x22a44a3412381fe)) (q (w 0x15ac07f81230cb2 0x2415e803f0df6 0x3fe08084ea807f 0xa32091c5d50e55) (w 0x1a7c09786890fb2 0x1c1c0368acd02a6 0x6fe23386828357 0xaf201fc03f0e3d))))))) (q (q (q (q (q (q (w 0x1d4a0fcc0090ae6 0x9ee24588a90cb2 0x1bec13d81f901ad 0x2401f848b0cce) (w 0x90c07f89468013 0x84c1598ab8807f 0x4c06440d785b6 0x2b0c01f852315b2)) (q (w 0xb2454e82b102f2 0x269408082c50212 0x2254175847f010a 0xaf422c845b0ad2) (w 0x2072009c009039a 0x1d4a01fc355069a 0x118c1e783d90cc2 0x24009862d007e))) (q (q (w 0x2864447401388c2 0x4c00487530912 0x39c63840138ad2 0x2415e80131706) (w 0xf54485401388c2 0xd344e2403f879e 0x2cf401f846306aa 0x118400980090c5a)) (q (w 0x22009c5670013 0x2b44f3403f8aca 0xf5420a88f114b2 0x249c192837d07f2) (w 0x1ca439c873d11f6 0x24c421887090e3e 0x104a042c03f0026 0x1ae43688add0fda)))) (q (q (q (w 0x1c7c39487390e7a 0xfc042882b0e12 0x1192009c0130862 0x4c3a980090ace) (w 0x1aa40a286808027 0x21606b82de807f 0x1b4410d8c0717b9 0x2b345ca40c98e7a)) (q (w 0x2f7439e40d7825e 0x1b603681ab10be 0x1ca403680c90e11 0xb3421889a50db6) (w 0x1bac004856508ba 0x35a036c01308c2 0x11740368461059a 0x2052009c0090026))) (q (q (w 0x2423082430aba 0xacc3e540098026 0xfe33f803e8027 0x1b6375853f0e7d) (w 0x32651e8b2d1355 0x215206bc7850da1 0x29cc144828b046e 0x83436d40ff830e)) (q (w 0x46c3b38b5e8203 0x6ae021811e8213 0x1fda0fcc041023d 0x30243cb427b8656) (w 0x12410d8c070436 0xaf6161854e855b 0xc3e13c827510a9 0xd8219fcbdb05bd))))) (q (q (q (q (w 0xcc08743a792ca 0x894114817887ab 0x1186010812688bb 0x17fa064c44d0191) (w 0x2702231c4010806 0x1d1a232c7a30eae 0x119e16e8b6d0426 0x20ea23fc4a506c1)) (q (w 0x15fc0404497807a 0x33c5de8a7889d7 0x15ce028836e8aa7 0x1b6a1d3c3a7023d) (w 0xf7c30945d595fa 0x10d423b46038786 0x33c08e461386ea 0x18b604c85788c3b))) (q (q (w 0x47a333c0eb167d 0x1a0e020867f94fe 0x7fa34fc8dd1799 0x64c0eb41ff8326) (w 0x80c100807d0016 0x16bc2e9811f023a 0xa5c0d841d784a6 0x26420d8c185096a)) (q (w 0x7fc27e44b58332 0xb7c0eb82dc89fb 0x174c5f441d78ee2 0x3b451646a98ee2) (w 0x1b360288c0e8d77 0x13e40fb81f5022d 0x43c05f807683ef 0x5d425d40778076)))) (q (q (q (w 0x1b961be87de817f 0x18c237bc0f10859 0x13c5e347219292 0x2b2443881788e77) (w 0xdfc1d147458396 0x129e0c384a68747 0x1a343928b770d91 0x74c02e8b128ec3)) (q (w 0x1e3e0118b128f0b 0x23a41c9805d0059 0x76415147e98672 0x3b456247ed83c6) (w 0x207602d8b929033 0x1bc2428c53b0de9 0x17c2084cc4d0212 0xc3425048558436))) (q (q (w 0x88c2804871923e 0x70e0e18aca9117 0x46a447c77108cd 0xc9430443e587ca) (w 0x234e22d8bf88c13 0x11d246ecaf51289 0xc9449648eb886e 0x1dd63ba811c91db)) (q (w 0xcfa127c24f0e3d 0x124605433f84ea 0x5d40bb823291e3 0x46c065810282ef) (w 0xb7c16e82750566 0x28c2081c7710b5e 0x8ce10d87970092 0x8440d4803d08fd)))))) (q (q (q (q (q (w 0x2982481c18314b6 0x1e4c1b6836f0656 0x242e1c38476920b 0xdba488c439083d) (w 0x1541b74917942e 0x248629e8714923f 0x15422886ab0d7d 0x1b8c0a786850f26)) (q (w 0x5ec46446ab8b6e 0x11dc31c85d30406 0x1b9c371821d0d7f 0xe441c784310d56) (w 0x1b5434289cf085a 0xdcc02e80510042 0xe461b8803d06d2 0x80c1028c611519))) (q (q (w 0x22042a287148d57 0xe461b880210722 0x17fe1fd83fd0bfd 0x244236ac02b06e1) (w 0xe7c44e46e381a6 0x24460238726873f 0xb1e16382cb02f1 0x9b2493c13b0f95)) (q (w 0x29d405b426d8562 0x9b6062826d0502 0x9b613682950f0d 0x1042495c39711d1) (w 0x9b2496caf3065e 0x28f417583d907b6 0x7c108806f0022 0x24ac1b785670726)))) (q (q (q (w 0x2bcc1cb8483069a 0x15c112892d02f2 0x8965798a050452 0x1c7c37d8b5d1091) (w 0x1b6c2ec81ef1662 0x15a42418a3d0862 0xcec03784110022 0x94015801f065e)) (q (w 0x8942b38397140a 0xaec2ef42258672 0x8941cb89f884db 0xd3609986b8844b) (w 0xf6e38e80d90df1 0x8322ecc3b70dd1 0x275c442850b0056 0x1ba602c80b114ea))) (q (q (w 0x91e35d81d1048d 0x13de0fa856109ed 0xeaa2b0c22b14b5 0x73c26b471d862a) (w 0xcdc5d348498676 0xb3407182ae9257 0x24c60e88ab6925b 0x27220fcc13b03f1)) (q (w 0x86c5df4949852a 0x217421749558426 0x1d8c49c485d885a 0x124c10549598446) (w 0x1b2227ac23d09ea 0x259660e86a3026e 0x1f9616e87e51785 0x13d2441c21b1105))))) (q (q (q (q (w 0x39c59f44f58396 0x25c610886da92db 0x209e5e6882706c5 0x1c0437f821b0fc9) (w 0x1c9a37fc7070e16 0x1c5a344c6891636 0x123a380c0f301ce 0x1c1e54188850676)) (q (w 0x1c2e3658a250d1d 0x25a23f2c43711d9 0x1fac3aa80d107ca 0x23b62f486d107cb) (w 0x8541e5c3cb1361 0x1b6c07c82bd04ae 0xf945c2859d0ce2 0x151436886eb01a2))) (q (q (w 0x65c109843d0a7a 0x264646782c305ba 0x95c2a881e50795 0x19c407d80f9057a) (w 0x1b2c06883e50b3a 0x233c16e81971322 0x10f42a0853d0586 0xb244a340fb91da)) (q (w 0x1e5c08d86ce83cb 0x2d2a15ec7710b5e 0x79435c43cb8eaa 0xd820f2cbb301f6) (w 0xc1c25a43e58702 0x794375430789fe 0x90c5cb41e58a8a 0x1abc07388f689ff)))) (q (q (q (w 0x16765d983dd0912 0x6140bc82c50d71 0x23b614b8178858b 0x26bc4568283016a) (w 0x90c40a83dd058a 0xb162ce848b1766 0x16760cf885302f1 0x7943d382c509fd)) (q (w 0x3ec20b8bb307ba 0x73c41840fb8df6 0x17c058814703cb 0x9c418855e828f) (w 0x2c5403588e8858b 0x16c62d88178902b 0x26461b8834b06dd 0x1c9c36b87c70d91))) (q (q (w 0x1b043778bb88daf 0x145c5e146ef8d0e 0x209433982a1145e 0x1e8c06c85a70fe2) (w 0x127425b4517886e 0x5e415588a6893b 0x303459380af052e 0x12de1218a090d4e)) (q (w 0x11da393c55f0095 0x17841b9871f0e42 0x23a4076870101e6 0x1a9a2f0c7410196) (w 0x26bc1418179052e 0x21941b88669093e 0xe4c0f480230056 0xac2380c9470486)))))))))) (q (q (q (q (q (w 0x251c15987010bc2 0xcb2380c5650486 0x2c2c453848b039a 0x12dc60680af081e) (w 0x90c38086a70e4e 0xd9c28741cd8aca 0x21bc11384ef1082 0x122c25c817904fa)) (q (w 0x2bc5858297114e 0xcb61218c0d164e 0xcb42af878f115d 0xcb60e686a30aca) (w 0xd9e1c988e90561 0x1a342d68a250db5 0xacc1b383990a1a 0x25c05586c9128e))) (q (q (w 0x10436444b78486 0xac434682d901da 0x714159839914f6 0xa2c121894706ce) (w 0x1b6c0bd818502f2 0x200414482851292 0x734351832d096e 0xf3433041cd8486)) (q (w 0xd9c504886507ae 0x1dc44fd42d98486 0x1a542d686390db6 0xdcc1cc850d08f2) (w 0x5344a383670566 0x2e416c8af70486 0x19a20e6c729039a 0xacc43285e11856)))) (q (q (q (w 0x1ca40e6894706ce 0x15a438485650486 0x149c5be8b28839b 0x223c30d42d98486) (w 0x155c33083ad07d2 0xcb615983ff0ad6 0x2d41968a5711cd 0xb6424588850e2a)) (q (w 0x26bc4a38283012e 0x2d21ebc73d065b 0x122c44283d7120e 0xdc417688ed05b2) (w 0x7a40e880230056 0x251c14189af054e 0xb2c476832c854f 0x1b1c26a891d0da6))) (q (q (w 0x140408d84d918ee 0x86c2f485eb0eaa 0xbb401482830f2e 0xacc07982bd0cb6) (w 0x3b404b80cb128e 0xac401082110db6 0xaf64d7828b0486 0xaf416d87590d9d)) (q (w 0xa4010837108be 0xac406580e701da 0xacc4d7828b054e 0x90c1b38373128e) (w 0x1e6c23b42a7812e 0xe5c36d8a7b16da 0xb7410988c1162a 0x17a4010802706e6))))) (q (q (q (q (w 0xe5c01f42bd8c5e 0x10e423b42d99056 0x1f5436985670d92 0xcb62f585ef123a) (w 0x2db41098b150db5 0x31dc363832d05ba 0xaf43aa811b0d9e 0x251c159824305b2)) (q (w 0x3b407380cb06e6 0x25c121836701e6 0x122c1f788c4857b 0x5e216cc3710f2a) (w 0xb640c2849f0e9a 0x7a4011802b06e2 0xa9c15e88af11ee 0x7a42ce42a7928e))) (q (q (w 0x155c59442bd915e 0x229216cc2430a4e 0xb6424f81790556 0xaf4014802106e2) (w 0xa24142819f04c2 0x1c241218947054e 0xaf44e8419f839a 0x73612182850512)) (q (w 0xa9e17383b110cd 0x29b41db8c310915 0x6c611881b08557 0x3182118c16111a5) (w 0x58c11242bd8536 0xb6609e87e2844b 0xb12196c1330aa5 0x3b429042c58042)))) (q (w 0xf5e076874486cf 0x312a03bc15d00ed 0x1641eb44b78702 0x12de02284b687af) (w 0x10410c87630239 0x14361fc8b088973 0x290c2190d05 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,26910801926),(3,747804643539490373091471999016),(4,1094496220117393614),(7,65288746528717261354746001),(9,6973085450238590894094),(10,109963579097225),(31,86871888756769),(35,131956831871073),(37,126456119378017),(49,111526358554691710335696904),(54,1982646),(59,4462667441652123926058495919726737),(60,4612122900030191558685),(64,129361814882669232803545114),(65,6368958884011645846577117779017768),(66,11806758476523107713056),(67,4317051569790614159411),(74,65289816399338940839149704),(93,1044962120432017454),(94,240188176272923195567847505949),(95,131957033337013),(99,1040432130646196270),(100,8929264586899236511901),(102,1841989291971141638),(107,76170591614823062464512032),(109,1441251946517626912),(110,85771571437601),(125,5829734127279257632800),(127,571983612963129055019895357466),(128,96768432914478),(129,8782885053764005172427450231291935),(131,94018982895770),(132,86446239720617418101612566),(133,1974368),(145,9298240005718076661856),(152,1008893188419747873),(156,10551974489564368805902),(163,8670902060383414247575),(183,96218006151325),(184,222104838832168),(187,131953543487662),(190,824246153520562329),(197,8929260061856581927062),(198,1035927981665935533),(200,747786512751789650465547075598),(207,133603213631566),(213,10551893412126692392977),(216,8892371075658583056529),(219,32340684347767820887670790),(221,3910943956098768789544),(223,37783101309053561758670880),(225,1058442131310518414),(230,1094477526070411414),(235,15975096566455256473614),(237,279806791223248854756226211866),(238,386576056749472643801173466243810168381466),(239,14020088496554242351149),(242,1058472918307430542),(246,130304208887976),(248,1135039063264977071),(251,623994324093756131316914692244),(252,1288055334031769617),(254,129357276573792385525563407),(255,11142090152090762821673),(260,1139544308938367151),(274,1013423727491358865),(279,8892389092256384262289),(280,8301958157414907936913),(281,34155069241904340769439775),(288,534855082268526168386226962446),(291,8929282580404407361690),(292,8929264587446643253417),(295,594281949282553203266154881056),(296,309519165923766794971609792538),(298,871610736541905742518072639502),(299,14020966716625668972576),(300,940872212995096054234085949512),(303,134702188298408),(310,37782879731927705001869326),(312,4611951761045194137642),(317,8523382168583667310797),(318,6936818046562217615533),(319,102266997989527),(321,103916131229862),(326,11806425144171730042905),(329,2103172047373022330904),(339,1139531116678127770),(341,73450877604221746274427030),(342,4169319975268645077023),(350,72544182901655031775617067),(354,963884131993116827),(355,139100906021032),(359,8929260079450915717270),(361,1032515439619671655611281924127),(362,131957033410728),(364,3579082724898160984081),(368,37783101309053011734274065),(369,220457719136328),(387,7464206541237453842163649529380908),(391,2213875031461878513687),(397,264946977058585738679398146065),(399,15637610633),(403,37783101309056310470631456),(404,3911128624576493871176),(406,2176931990524217401358),(415,2029358046730835386382),(417,252227419736555537),(418,10552217703737335218207),(419,127005875363889),(422,10469253151),(427,11745468561),(433,12322780866295170981919),(435,8929210523360460988575),(449,1974396),(456,73450766923752907581472950),(457,13960339627),(462,132505379938449),(463,1085491220087267537),(465,29319845682389374684241934),(467,6775032974612055878588697816588302),(477,133055739773139),(483,72845455256526777952116878),(484,563003285641297949),(485,1860069661379649562),(488,1103511116020621519),(490,8117288054694580748433),(491,102816418226335),(493,8855419042361449373723),(496,15436529779),(498,12322933991431280402446),(511,123155503587415),(519,119311441690777),(520,123709622419609),(521,104576031436796394391986205),(532,990912328639266973),(543,12987034802380415344672),(546,37480131907821365445066780),(551,139103053766856),(553,1139539913039519898),(558,98967926202513),(559,10604478497),(560,87971601760399),(561,1837521980254421017),(562,37782289436121743336136718),(563,11806956639300933353504),(564,12987016787981636993041),(567,264937304471297597586343673873),(569,794830954032359615985265115162),(575,100953866267494516076961806),(585,1085466478122492072),(587,5276021033050491314198),(588,120410416078998),(589,1094502817254269082),(590,1080992017096958119),(594,127558852329543),(595,1040455772025577647),(597,132506923425967),(598,132503433502889),(602,3874275662227241861164),(603,4169432591649756012561),(604,2213820975621899239441),(611,13355929156955920621615),(612,13356005721448724906026),(614,138554237534383),(626,710651029405472784137509625887),(627,33853944816841031007174696),(628,37480722275694266527842348),(629,86747179741253554395152410),(634,8892172917275650023590),(635,130307833176253),(638,6125540257300004097690147737665578),(639,8966135553199758074039),(642,1135036313881682090),(643,91277847339953085911261215),(646,12987485171139580911648),(649,4612203982417885093917),(651,2535585955985303143781221217329166),(652,120960976511003),(654,1139545412208287850),(655,2213825487468602114080),(656,1734183111707314012177),(665,455617246170844980279215652895),(666,1139544311555875029),(667,1139544311555612853),(668,1414162721406165018),(675,1837531326975754294),(682,1085484072322023622),(688,1085494515534741673),(689,123155504037921),(694,26105495558),(695,2973999),(696,26373931014),(697,114363102445713),(698,213308745809960),(699,27179237382),(700,27447672838),(701,224853617901608),(702,37783101309046964621672465),(703,3514655),(704,3547451),(705,86871888822305),(707,3318029),(708,11745411121),(709,3481873),(710,842273747646120104),(711,8302021240799134081227),(712,3318037),(713,118477903405421912725274630),(715,3318039),(716,16242229462),(717,3318043),(719,3416349),(720,3514653),(721,29319845736435871566487583),(722,3023135),(726,113812004274351),(727,3547423),(728,824257699667894444),(729,1657386792259280913),(730,216059672625224),(731,1013431426891784399),(732,1801502529956790326),(733,1094503917571096746),(734,3186983),(737,3350823),(738,3186987),(739,34156139261164601313984526),(741,4169216388078565064718),(743,3481903),(745,3547439),(746,11812519982),(748,1035948325248590006),(749,932341340804694166),(750,3383611),(751,32340979549718945017839630),(754,1711498158918041660),(755,1013430327111753930),(760,4169432579003828797472),(761,1585390220311461920),(762,1860004240370647054),(763,1819516928466272310),(764,218258695880776),(765,3187015),(766,222656742391880),(767,1837521980254511180),(768,3318105),(769,4206258514807447158802),(770,15053002578592818323462),(771,1040449725382910150),(772,309519165923762285324668370958),(774,3481935),(775,24181431311148993462222862),(777,12986944727088460570656),(779,3383639),(780,3449175),(782,10551803340134145040398),(783,8966131047950527881366),(784,11843291631065303212058),(785,264946977058585738679398121486),(787,3514715),(789,1085496717980950733),(790,1841989291702673414),(794,34155991763778153507848224),(795,11585118278274758623261),(797,1441184320109936669),(801,2974017),(802,131953073455153),(803,132505849684113),(806,1085494518957662409),(807,9335147005214604058805),(808,114852565031343941682167851),(810,1139531116342493384),(811,9298001285247925452954),(812,1099011914909311159),(814,3383667),(815,4317051569790144544820),(816,1099011913835569335),(817,4169450593402606714912),(818,1139544311085990042),(819,8080516178031825715357),(820,133605831123122),(821,10671595665),(822,24181431311140196295327758),(823,1058470171675910303),(825,3416445),(826,1292583126337929242),(829,968361341596418201),(831,14508844018487257410486286),(836,1080987069696835665),(843,9298140877039728304144),(846,837755302798901281),(847,279803768576604364068803043350),(848,981870490875019297),(852,130872972157180921396854798),(853,747788327911460538984306098190),(855,126458199769116),(859,1080949679992578107),(861,129205167079583),(862,1094495120404119727),(863,38385697899577824667625783032228872206),(865,927828394320977935),(866,126458199785502),(870,7674777867757506666632),(874,113812742430862),(875,326708294157513406181957256344753058005006),(876,131951059410991),(879,15436791990),(881,12765583798203610259485),(882,34155733468823776454246414),(884,596756922740532746384017973399),(886,1932167391618990112),(887,35560621806667775719124744226172354592),(891,990912328102273183),(895,41875550200192758054972048994059280416),(898,62871558931740610635374734),(899,8929264581400738447502),(901,69519064447542895225200662),(902,1445714310835290154),(903,128658297241706),(904,131956832125040),(905,94904624852840169098043423),(907,1135030266030686301),(908,8486484144393913065499),(910,8855446081008154804368),(920,98967926169768),(925,102816082665617),(929,1094495120471548102),(931,127005875372078),(932,2072688),(933,14832836817),(935,113813011112078),(936,1884374),(937,1884342),(938,3383583),(939,2629919),(941,126458266853527),(942,1089991520709894331),(943,8929305122594753274063),(944,38884462527692584542482336373040078880),(946,3383599),(947,10551947470165694996502),(948,10552519497145815670806),(949,120960977592479),(950,1058459725644046478),(951,932357836364963985),(952,3547457),(953,194067560792096),(954,2066251526631850197006),(955,1040449725315334286),(956,1094503917638443206),(957,1062978718636040394),(958,8855148803293056737310),(959,29319845736439718850330655),(960,279803768724178316658479456278),(961,120960977600719),(962,70730646913613845308473515),(963,13893165238),(964,8966153550553756844182),(965,977397681265098894),(966,116562125742280),(968,114363102486726),(969,116562259992721),(970,1035945575932575886),(971,1441214006924009504),(972,71635164107590728847581198),(974,2482463),(975,86441553765684210439553055),(976,126456320155706),(977,10551947470165694996494),(978,10551974509357457203214),(979,1491031),(980,1753270),(981,120960977551503),(982,120960977592518),(983,11142315338119512449038),(984,123155906691105),(985,1013397337400287374),(986,968374535870169230),(987,213858702843927),(988,1135040711928258738),(989,37783101092860987563130918),(990,118211527385238),(991,129758144102575),(992,14508844018487257410519054),(993,224858516987944),(994,37781145737989174551904282),(995,14508844000472858901004302),(996,1080990919330029743),(997,2213825479221526577166),(998,13023964328121953124411),(999,1013428124329910414),(1000,968361891486449817),(1001,932341340871843994),(1002,3514721),(1003,2892097),(1004,1445708812874547232),(1005,129206576603295),(1006,2213825487468333629454),(1007,29319698112943135964528654),(1008,1657386792527921199),(1010,37782879903088132489469969),(1011,1445770385861345312),(1012,986402681496395916),(1013,3383643),(1014,1414190210337841178),(1015,2842939),(1016,3416379),(1017,2580767),(1018,896306371543924372040243961903),(1019,1040449725382910154),(1020,117658348314654),(1021,76472638732920062094139546),(1022,123709286916303),(1023,109412398870107956041179215),(1024,1040432131183337622),(1025,32644945066126123295170586),(1026,2892119),(1027,113810192195741),(1028,113812004143263),(1029,932341891634380959),(1030,213310893555784),(1031,123709622239385),(1032,96218006151322),(1033,1843324),(1034,932341340938920081),(1035,1094492919501873311),(1036,1139513522344231071),(1037,96217939001494),(1038,120410483581087),(1039,1094504467595583658),(1040,3383631),(1041,279803768576604378913216659487),(1042,3416411),(1043,23879015370789649801011222),(1044,24181431293125797785845777),(1045,123155906789409),(1046,13960339654),(1047,1044962120432017583),(1048,1040432130981970062),(1049,1040443126635159694),(1050,7896143326083057901743),(1051,138548934582331),(1052,1035930179346415677),(1053,2066251526631850164238),(1054,72543814295617704243101838),(1055,3481969),(1056,129206173802669),(1057,1135039063399211180),(1058,1080987070167130256),(1059,3383659),(1060,129207784562863),(1061,2066251534878657216526),(1062,9298154412583192723617),(1063,4612208486565724749856),(1064,126456320385082),(1065,102816753819802),(1066,4169432579003828789280),(1067,138554908508349),(1068,8966135553749580988598),(1069,2213825487468602064910),(1070,76170591763467142023053466),(1071,10201014327),(1072,1067476819429982364),(1073,102266259202091),(1074,132505379938511),(1076,15772434587),(1077,1058466322848465038),(1078,15772434575),(1079,103915594293390),(1080,8560329705974331482318),(1081,96218408771726),(1082,10469482555),(1083,3416427),(1084,8302021239699354034383),(1085,1035946125889749142),(1086,972895730905194646),(1087,1013428127551529110),(1088,1094495120404332698),(1089,13577366650333239574575),(1090,1040449725315760270),(1091,1013431426891849943),(1092,1085463728604979342),(1093,1657386792527724561),(1094,995413729243439254),(1096,1085485721589465289),(1097,1080963428250878096),(1098,123709622509772),(1099,100615380688935),(1100,12416557208),(1101,43525941701110664744362016),(1102,123709890977992),(1103,1013431422864801934),(1104,129204361674911),(1105,1085491219147604166),(1107,1035928531555958934),(1108,16443482301),(1109,85772108693537),(1110,1094477526070509718),(1111,1094477526070542490),(1112,123705729695889),(1113,1103503417425625244),(1114,113812742299790),(1115,1094495120471548054),(1116,990879889623326868),(1117,1094498968963555482),(1118,1058466322915647686),(1119,118211594494102),(1121,120410617782426),(1123,968370137823649937),(1124,127007620407462),(1125,1292566082363932698),(1126,14765744338),(1127,1441220603993653277),(1128,986391685037965471),(1130,13356005721448725102666),(1131,109412682498185),(1132,32342381650910976496230442),(1133,133605428519125),(1134,39881302521181481559271841915175305356),(1135,29319698112917294823981070),(1136,8966158070098450620623),(1137,10551803340134145040406),(1138,1040449725517127830),(1140,13960339611),(1141,12987070831177367224352),(1143,932332544308986001),(1144,2914833288017047978015),(1145,29319698112917294823981078),(1146,13577312604388730871887),(1147,1094503914618151066),(1148,1085494518957400233),(1149,15033663521),(1150,37782916774041237999452192),(1151,130873857835166102444040214),(1152,129207382007967),(1153,100953829121806994521063503),(1154,8523382166934332252302),(1156,104576695564619044209549341),(1157,12987016787981905428497),(1158,13577312604388260962351),(1159,73450729886136926427529384),(1160,1080990369439998064),(1161,1135040711928479954),(1162,9298253517067185193170),(1163,7674777888649905578151),(1164,824256049930616982),(1165,1058470172011749578),(1166,1032515441575152628214060523546),(1167,936862535235395729),(1168,1753203),(1169,32342344752912628957028366),(1170,601709891971112877298493800648),(1171,2213825478671166742542),(1172,29319845686895725909377038),(1173,129207784661199),(1174,1139513521471742109),(1175,120410617757883),(1176,129205234262175),(1177,15839617250),(1178,1040450275608510671),(1179,1418702609883824188),(1180,10551893412126692425745),(1181,827009236169709322316370542671),(1182,109962371203209),(1183,127008023118031),(1184,29319845682389375690997777),(1185,544757696257672149703024877708),(1186,66498742218954119836795020),(1187,133603280773303),(1188,842273747780182166),(1189,73450766923757856256327884),(1190,34155069322960886986653713),(1191,37783101309053012942479389),(1192,1589839391898402848),(1193,4612208486017445355549),(1194,91268995489841),(1195,113811198918825),(1196,34155069259910492203466769),(1197,940939013525403965817992208413),(1198,2213861508018545573910),(1199,9298240006267967611082),(1200,76171292834334579537576138),(1201,76171182131347190535807180),(1202,123155906756641),(1203,118207567044691),(1204,12765709898993713274909),(1205,3579082729847909646365),(1206,842273747042107549),(1207,972895731106177177),(1208,93469629595694),(1209,2744641),(1210,1441205211099496473),(1211,118761684885575),(1212,15771983918),(1213,8929206035155875692742),(1214,1035930730847658126),(1215,8966203116541158547657),(1216,968386083359547545),(1217,1040450275608436886),(1218,1094504467595583690),(1219,120960977158287),(1220,990912325283471514),(1221,129207382007965),(1222,133605428519127),(1223,1630361895557636173),(1224,113813212414094),(1226,37783211944482009621430304),(1227,1094495120404332701),(1229,129207382007995),(1230,127008761258150),(1231,3579082729847842537501),(1232,1089973926376063130),(1233,29319845686869884500394006),(1235,129205234262173),(1236,1414228699687387195),(1238,1089992070801309908),(1239,1094477526137757862),(1241,995415927863967901),(1242,121510733349021),(1243,37782916796570231252451357),(1244,8560329705972183711912),(1245,1089973376687325334),(1246,175934275977248),(1247,1085496717980852429),(1248,1441220604195176480),(1249,1441220604195110944),(1251,11621863147636018077725),(1253,37782510941183409924735008),(1254,109411734719749163661615131),(1255,986403230916870298),(1256,1094478076094898330),(1257,1945599024791339022),(1258,932332544577454225),(1259,1044962122311327951),(1260,113813011087505),(1261,129206509420689),(1262,34156139337730741036646417),(1263,986399382491603098),(1264,129207784571087),(1265,1288112508703596558),(1266,131952805003313),(1268,1982694),(1269,2072672),(1270,224857711607857),(1271,1288114707726852110),(1272,34456489031063754745643026),(1273,114363101986891),(1274,113810125045910),(1275,968387731620356250),(1278,1094503916765667511),(1279,129206576603278),(1280,129206576603281),(1281,1058460275534569670),(1283,113812742340767),(1284,8966203114341128659151),(1285,118211460325577),(1286,1950091627691507735),(1288,133055538471123),(1289,131956831314032),(1290,113813011087515),(1293,824246703410585742),(1294,16108011617),(1295,8966198612941531054278),(1296,1103513866007642316),(1297,87971601817742),(1298,270241818246037521),(1299,1085494518219399313),(1300,103366643802266),(1301,1711489362825216060),(1303,12765561280206010277919),(1305,13960339638),(1306,103916399558813),(1307,1441220603993825312),(1308,213308745850927),(1309,4611951757196500664346),(1310,123709890822301),(1311,3579078226248215167005),(1312,1441184319908610073),(1313,222104838873135),(1314,851283146058317978),(1315,102816485294234),(1316,29319808829438023770046493),(1317,1094503917571219669),(1318,37782510941178462122401809),(1319,113813011087535),(1320,119861331804371),(1322,1013397337870123150),(1325,1040428282691272873),(1326,94909975052723711884099631),(1329,76473081472792229632860314),(1330,986407629500309702),(1331,2213875027614258954266),(1332,1135011021960126620),(1333,1094498968359354550),(1334,1094498968963571890),(1335,1094498968963571893),(1336,1089973926376104090),(1337,1040432681274695830),(1338,968388282986971311),(1339,1040455772025569454),(1341,8265082711149895884847),(1342,1135039063399309484),(1344,32644945066125572801159182),(1345,1040455773166624934),(1346,986402131404865678),(1347,1040449725651321031),(1348,8523413693780991590574),(1349,309519165923789295375412863002),(1351,164380478373928),(1352,72543814313632103021019278),(1353,4612167936026800947247),(1354,114363102503054),(1355,1044962121573064870),(1357,1067464173972308110),(1358,76171182131347188388020378),(1360,1139531115805270173),(1361,1013428125940572305),(1362,16108011744),(1363,129208053096635),(1364,129207784546474),(1365,13577312602188029493265),(1366,12987070831177165439005),(1367,1085496717980573866),(1368,12322934001327489499150),(1369,986391134678106271),(1370,56825306493165181198278796),(1373,133055739748507),(1374,8966176092743230144678),(1375,1094503917571063974),(1376,1094503917638443174),(1379,121510666354899),(1383,12322906976431257542726),(1384,12322906976431257542670),(1385,1008924524702572577),(1386,129204428857489),(1389,123709286916241),(1390,12987016787981905813536),(1391,12416573609),(1392,12765628834750780792858),(1393,990912328639144093),(1394,1094503917571219657),(1395,8523233530552564129959),(1396,1067482319471370445),(1398,72544072590563283458965672),(1399,6863017556719449718934),(1400,8892398125847945208020),(1401,1013423729169260689),(1403,123159664853081),(1404,91282459710525253729247246),(1405,4746544413540772804682851759382554),(1407,128104850071694),(1408,132503030833198),(1409,3874275668825586860072),(1410,3874275668825586860071),(1411,65288783476248604570755208),(1412,12987016787981637378080),(1413,1135040711928217778),(1414,4612208486565456117789),(1415,73450914556265487358607560),(1416,1058466322848104590),(1418,11812593819),(1419,1080990919329906854),(1420,824246703410593945),(1422,1013406134097330321),(1423,76171182140359338062487722),(1424,1058472370632253582),(1425,12765628834200420999194),(1426,13355924648408021327914),(1427,968375087236792473),(1428,9298253512116429856951),(1429,76171292807286590339997865),(1430,1013431426757615773),(1431,119857237434461),(1432,111613048217770),(1433,1099011914909573335),(1434,1841989291702673426),(1436,990912328102273181),(1437,129207314825403),(1440,47193029763942231168648881861938020368),(1441,1094478076094898346),(1443,197919140020263),(1444,8855148803289835233310),(1446,1040432681274720431),(1447,8523238036351483216022),(1448,133605361377451),(1449,981870484633411611),(1450,86446239585456102966550542),(1451,264946977058585753522872246294),(1452,128655343083563),(1453,1085494516071653521),(1454,711654509138894875),(1456,225322920576877649162462814222),(1457,1630414672786972714),(1458,100615985537177),(1459,1094495120403939478),(1460,139103993290895),(1461,1094495120404390089),(1462,1441214007192444960),(1463,23878056036510077672480790),(1464,1085463728873529489),(1465,1085494516071407662),(1466,86441553675605619815735313),(1468,1824026575072108616),(1469,9298240006267967332527),(1472,1837537373954220104),(1474,127005875372207),(1475,788217906391629969),(1476,1360149213027319846),(1477,129207784308911),(1478,113811266068650),(1479,15032655903),(1482,15033679905),(1483,1094498968896454834),(1485,95662813470735),(1486,12765583798204147130397),(1488,10588701346726209126426),(1489,123705729720470),(1490,9298253512116161364118),(1492,3283907800872843280408),(1494,11142306355109513519118),(1496,1360130521329647633),(1498,138553095626845),(1500,14508844000472858901004305),(1501,1734165097308804530193),(1503,96768164479022),(1504,8117414163180929892500),(1506,1099011915513651410),(1508,12215058489),(1510,10551893420373096783894),(1511,86441406191725022686732313),(1512,824254950418817166),(1513,139104126632042),(1514,2914855805465093472273),(1515,129758144454826),(1516,126458870521952),(1519,1585388571379499040),(1520,3579078221848289452046),(1521,126453501583376),(1522,29319808824921777947009053),(1525,792372901218956279758641651726),(1527,1982678),(1528,76472675437228434505547921),(1529,6493974569610130817105),(1530,4612122918723365871656),(1531,8707655931444491026493),(1533,66498779112442267255906444),(1534,66196547657538609962229900),(1535,55617266144289887205113992),(1536,37782510941182860168790047),(1538,128655344123947),(1542,1094492919233421465),(1544,8043483056850581823504),(1545,128658296430698),(1546,8855477611151536537768),(1547,8855491099955487432747),(1549,10551974491763392094230),(1550,86871619936289),(1551,83568722436119),(1552,12987435648586110173216),(1553,1094503917571096749),(1554,138548934877277),(1555,106394770212921211573985312),(1556,12987588805058301231136),(1558,623995230898868868974619549850),(1559,106394770266998495117058080),(1562,708167595791243854139286085654),(1563,1982567),(1564,1094495670428688586),(1565,9298212957725321977899),(1566,94909310753740078514135066),(1567,1040450275608486038),(1568,138553901154419),(1569,129207784521915),(1572,8043618171433854951451),(1575,1040455771018895529),(1576,120407261962385),(1577,968374535937319057),(1578,1040449725315408022),(1579,1094495120403980438),(1580,53198934889711963091353740),(1581,118209782218911),(1582,113259361722383),(1585,8855477611151603654824),(1586,8855473062466562695215),(1593,842270998262923325),(1594,120410080870557),(1599,106389641527147222668673053),(1600,1035930730914726042),(1603,1139531116342124698),(1604,1035914782559707169),(1605,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae438f89090e71 0xc6c39c45538e82 0x1ae434a871f165e 0xc4424e431b8e82) (w 0x127626d89b68623 0x157e0108025139d 0xb722cecc890e45 0x13943d2447388e6)) (q (w 0x84c23944e58576 0x3d400d811688e7 0x178606c8b22822f 0x186e5aa8c490239) (w 0x20aa341c19d1231 0x2432363c12f0226 0x1f022d2c79f0b4a 0x1312369c6c30db2))) (q (q (w 0x1c7c3848739064a 0x1d4c24482db0c86 0xb0c37e44c5890a 0x45237ec8370d5a) (w 0x442380c0190042 0x8ac2494111822e 0x122c2918934822f 0x10b41dd842e8927)) (q (w 0x1c8615d88fc8777 0x7b626881ed09ad 0x235a393c33918e9 0x1d16039807102ba) (w 0x1a323a6c3950725 0x37606e86b3028a 0x30e23acc33d132d 0xde45c04763867a)))) (q (q (q (w 0x143a3c7c47508f2 0x10ac218855109b2 0x7723cdc3b70936 0x1e4444841dd860a) (w 0x2c92182c2f110ca 0x2d7435647918366 0x3465a986f101a2 0x17a2356c13b12b1)) (q (w 0xe0444543cb8796 0x1f8e10d85008f83 0x7ae0f981eb1685 0xb6c23b81dd08e9) (w 0x167c2f4862f05ba 0x7ce15c85a70eaa 0x1a52433c8810011 0x1a52445c729029e))) (q (q (w 0x140a447c6b902a6 0x18e184830b00c6 0x1acc364832d0de5 0xcb624a84b48617) (w 0x1d4424ac48910d1 0x10241f9489197de 0x1f5c47548a58766 0xacc42f814d12ea)) (q (w 0x103c35386eb07f2 0x25d2460c2e90f52 0x1a8a42fc6a710be 0x1aca34cc6990292) (w 0x24dc15146b38282 0x234e47489f4918b 0x1b6246bc48910d9 0x135a473c397072a))))) (q (q (q (q (w 0x1b3a268c4d10f32 0x293a26bc6930276 0x23b617b87998676 0x23f65258ae505d5) (w 0x250a133c2670225 0xa5439849078066 0x86402081d69213 0x30e1e680c29233)) (q (w 0x24de35381370da1 0x1c8c37a83270e69 0x1c54388870f0a82 0x27043ab87668e1f) (w 0xb6c1098bf68e23 0xa545ff494385be 0x1b44020869492b3 0x30e1e980c292eb))) (q (q (w 0x1dea31ac21b0c69 0x1744be477b8676 0xd41c9802c92fb 0xd602888e9065e) (w 0x4024c9c0590db5 0x1ad24cbc2130436 0x5d444949998a76 0x16ec2ad8b309127)) (q (w 0x251c37e455b903e 0xabc37e49a58566 0x6b458b49ab8566 0x1f5c58441ad8946) (w 0x2c7c26947d78f2e 0x26c6288806c89a7 0x1bac5d0830f0235 0x22a4157430f8576)))) (q (q (q (w 0xedc2158a6b1666 0xb6c3f3850e9153 0x2f24534856b0e52 0x126c056855d113e) (w 0x13dc15982b10862 0x4a4082812f067a 0x2d44157842f004a 0xedc62b80ef0856)) (q (w 0x1cfc13785450e2a 0x84c06d44f78a7e 0x211c26588630d7a 0x2b431c862f0ee2) (w 0x121419e87390642 0x4bc27b8b511152 0x3bc21780250252 0x14fc39f8c57076e))) (q (q (w 0x157613785450e2a 0x2f24602870d1381 0x30842b28b710e82 0x2b444f87291852) (w 0xce4190842b0862 0x22a4242833d0e72 0x4bc27b86fb16a2 0x3bc21780250252)) (q (w 0x14fc39f8c57076e 0x157413785450e2a 0x496026812489ef 0x29aa2aecafb0df5) (w 0x1f9e53b870d87de 0x1d4c29f88d70e7d 0x21a4096489f84de 0xdf42f848a98912)))))) (q (q (q (q (q (w 0x12a45e4812f0e52 0x159c1098bd30e12 0x24cc42487791022 0x1f9c43484cd1716) (w 0x29ac45480ad07de 0x1d4c244889f097a 0x151438a853f0e7e 0x250444747e784de)) (q (w 0x1ca407b8bb51093 0x1c242b486db05ae 0x2a7426681f5025e 0x4a412e83210676) (w 0x744499855b1262 0x13dc07686bb1886 0x1d4c29f873f0912 0x9763f3889f04de))) (q (q (w 0x217a3f3c0ed0259 0xdfc34a81570572 0x1fac3b8862f08ee 0x4bc21c86e30c52) (w 0x1c7c12e8739064a 0x188431d415789ee 0x1f3c3a08bc9165e 0x1ae40ab87290ace)) (q (w 0x4bc07686fb01c2 0x1c2409680cb0256 0x1d4c2a287150eee 0x13dc38f825d0e72) (w 0x1c34250463b84de 0x1c5411185f10952 0x1d4c29f873f0a8a 0x2544613470d84de)))) (q (q (q (w 0x1c3439e85650e82 0x54c5e4872906fe 0x1c7c35c888f02aa 0x1bec09780ad09ee) (w 0x9bc2a2871506b6 0x2cbc31088ce8e1b 0x1ca42b387411792 0x1c3407b80d302ae)) (q (w 0x97439c84f70e3e 0x9bc2a28715015a 0x188637d863b025e 0x29d457f86e905a9) (w 0x2912374c9d71512 0xf5e51483d70396 0x155c16b81550ad5 0x1a522abc17302ea))) (q (q (w 0x1c361b9838100e2 0xd7430887710519 0x155c157801d0e1a 0xc7c25d81a9051b) (w 0x1ce419280ad0d4e 0x4bc27b871f04ba 0x149417a82ed0db6 0x4841eb8a7707de)) (q (w 0x18ec37487090c42 0x9bc2a287150ea6 0x6a639e853f0e7e 0x128c0ce81a10519) (w 0x1a9c39e81a91372 0x97439c8325015a 0x1b6c09784f70e3e 0x29dc1f7852505da))))) (q (q (q (q (w 0x1c24310812107ae 0x1c543a9863b0dd2 0x14fc39f826f0a8a 0x2ed45868848833b) (w 0x159439487411792 0x1494296819d0ad2 0xf5c36d8a7707de 0x97439c8325015a)) (q (w 0x48409784f70e3e 0x18ec37487090c42 0x9bc2a287150ea6 0x2b420cec53f0e7e) (w 0x93a0d0c381008a 0x6a635c87290286 0x6a42b3894f0e81 0x1ce438483250e7a))) (q (q (w 0x93e37d86b90e3e 0x2dc4146c62f1841 0x50c371855d0fd6 0x15943948717106e) (w 0x9c37d824f0ad2 0x4a435c80cb01da 0x1c24192819d1446 0x18ec05686a70dd2)) (q (w 0x1c7c3a985450e2a 0x97439c826f09ee 0x1ca406e828c833b 0x2b842b48b710fd6) (w 0x221441b87090aba 0xa401386fb165e 0x4a406580ed01c2 0x97439c84f70e3e)))) (q (q (q (w 0x1c543a985650e82 0x3082127c26f0a8a 0x5440a98bc912a2 0x9bc38481570d72) (w 0xa7442f4157825e 0x1fac423841f0996 0x11dc31c862f0ee2 0xdbc056832106e6)) (q (w 0x55c17b8777110a 0x121412e87390e3e 0x93c0978741033a 0x1c543a98565176a) (w 0x55e27b826f0a8a 0x219450488c1055d 0x22141b781210056 0x13dc38f82f70eee))) (q (q (w 0x1c543a985650e82 0x1bec127826f0a8a 0xa3629f873f02ae 0x167c04485851681) (w 0x1384271865f0bf2 0x131420084030bd6 0xb0c1e488cf161a 0xf5c36d8941111e)) (q (w 0x2b409086a71792 0x1cfc09785450e2a 0x1ce438483250a7e 0x9bc27b871f04ba) (w 0x55c37d828d0fce 0x1d040ce84f7176a 0x226085824f0aca 0x1ae434a82e11025))))))) (q (q (q (q (q (q (w 0x1f3c0aa815b1792 0x13dc38f85450e2a 0x1cf412e873904de 0x1e444cb41218112) (w 0x30a43178773108e 0x9bc5e4873d0e12 0x265c3b9847682af 0x221448f802b06e6)) (q (w 0x10e40b5815705ee 0x1d4c2a2871501ee 0x97439c84f70e3e 0x22439e819d090a) (w 0x2f240908729025e 0x66c03240f784de 0x18fc2c284b10062 0x14042da85f909be))) (q (q (w 0x162c1e28403131e 0x11e44858847107e 0x36c3b985e90bda 0x223c1c382230be2) (w 0x150c3538bc901ee 0x674242825d0e72 0x1ca409780890e7a 0x76a018c26f0242)) (q (w 0x4b435c87090196 0x1c5405681510eee 0x13dc38f87530a8a 0x22439e825d0e72) (w 0x9bc0908729025e 0x235440940318062 0x2cbc4094065864a 0x194324862715c2)))) (q (q (q (w 0x1bec44287090352 0x38407686a70052 0x4a409580cb015a 0x1214044873d0062) (w 0x1d4c2a28715033a 0x1ce413784f70e3e 0x52463f403184ba 0x2c940d9892d0d72)) (q (w 0x182c41088770c5e 0x1c7c38483251562 0xf412e873909ee 0x16c2b387290062) (w 0x16443140658062 0x2ac43058877164a 0xf42b3872900ca 0xc402d8709064a))) (q (q (w 0x13dc38f825d0e72 0x171c25f860e80cb 0x1a5436d8381043a 0x19401e804d00b2) (w 0xc402d8709064a 0x13dc38f825d0e72 0x2ed41d140658e92 0x1c24192803d0216)) (q (w 0x97439c803100b6 0x22603284f70e3e 0x2242b4814f0e51 0x22402686948113) (w 0x13401840898062 0xe0411185c681b7 0x1cf426d80db0d2a 0xc9403287410112))))) (q (q (q (q (w 0xc401e805b0e12 0x13dc38f825d0e72 0x17ca06dc6d100cb 0x230c21588950862) (w 0x32c06c87d50e3e 0x1c544e1830f0bde 0x4ec1fc826f0a8a 0x1b4411686950706)) (q (w 0x1d0207bc2130112 0x1ce410985651526 0x14fc39f84890db6 0x36418783828243) (w 0x1a541db813b0e3e 0x1c54090822d01ee 0x224368826f0a8a 0x26ca07bc53f0e7e))) (q (q (w 0x1d0c461842b05ea 0x36435c871f076e 0x4ec18780cb019e 0x151438a822d0d2a) (w 0x14fc39f80890da2 0x9bc2b2874101ee 0x3dc54986da81ef 0x122439c85650e82)) (q (w 0x3de109853f0e7e 0x9c40d985051809 0x84c14d85650e82 0x245a090c6db01ee) (w 0xbdc4eb8a830a16 0x2e8415d87408293 0x52438489390aca 0x29bc09d871f01b2)))) (q (q (q (w 0x8ac113869502f2 0x1c5407b8121045a 0x14fc39f826f0a8a 0x2e8207bc0890da2) (w 0x9d43e241218576 0xaec090876704f2 0x224368871f01b2 0x15a45ca41518e82)) (q (w 0x66e4c882ea82af 0x1cfc2a2898d0e29 0x2e540a8419d8a7e 0x2240ce85690aca) (w 0x67649f800882a3 0x674432874b11c1 0x26a43cd419d8012 0x14b42c086730a52))) (q (q (w 0x11d44ca86390c62 0x159439487410576 0x10c407b83f90ad2 0x1c540a8819d076e) (w 0x3de29f873f0a8a 0x1ca406781f31835 0xbd44da889d0d72 0x3dc45b8743012e)) (q (w 0x67421880890da2 0x1cfc2a2871502a2 0x33c4d140f78a7e 0x26d439480970d72) (w 0xdcc5b5839f111a 0x10c404486d101ee 0x1c540a8819d076e 0x55c29f873f0a8a)))))) (q (q (q (q (q (w 0x22613787530112 0x66a07bc09d0ecd 0x54649a83b305ee 0x2c620abc15b170d) (w 0x8fc5cb419b82b2 0xf4103847e8353 0x81e2b4873c83b7 0x3641928729129a)) (q (w 0x4ec37d871f0096 0x1c2434a88af1102 0x174012804f0042 0x16439f86d10e72) (w 0x6cc4318213041a 0x1fc42f482a305ba 0xa6c39c85a70eaa 0xedc2f0871e844f))) (q (q (w 0x20443d8627075a 0x8ae39c86d10e12 0x25d439e839911d1 0x9c5c686db16da) (w 0x2252127c2dd0426 0x12c394861f152a 0xa842ee85e9049e 0x97604b83f3007a)) (q (w 0x97612e82370a55 0x218c4ab82990509 0x17a42ee82a30366 0x8ec05c824b1482) (w 0xc2ca85d70152 0x9bc1ee823700fe 0x27ca001c0970536 0xeb439484210c3e)))) (q (q (q (w 0x2d9c38f825d0096 0x177431385e9049e 0x144400182a10bc6 0x8ac04b8005007a) (w 0x89c08e811b012e 0x1ce4368848b0a22 0x11c394400393d2 0x8ae2b38565044f)) (q (w 0x244a11dc2bb0e82 0x1c7c1db88bb190e 0x32c06780d90d72 0x3e0078178849f) (w 0x2bc606840d06ae 0x4ec5ca89370d2a 0xa12ec6d1025e 0x1b44245824f0476))) (q (q (w 0x8ee22b8b388007 0x10ac19084311251 0x2f7c213424f885e 0x19b43aa83210c5e) (w 0x93e12780cb023a 0x2002138c88902d5 0x18b4231427984b6 0xa761c48a02851b)) (q (w 0x76a13ec1ef04f9 0x45a0edcaab0952 0x45e5a68b85047e 0xc12170c44b0859) (w 0x8dc5a6430585ce 0xc7e55f873e861f 0xd7621984351019 0x1a8c34c866b1839))))) (q (q (q (q (w 0x29b439f439f8ac6 0xb4e169873e8747 0xf2634a80430e11 0x1a9a1ebc63908d1) (w 0x14ac39f409d813a 0x11fe0778810883f 0x128e17b8029149d 0x128e25182c50f51)) (q (w 0x25f425fc19f186d 0x128e251873306b6 0x12841b7850b05a9 0x22bc41889e885ab) (w 0xb542078492898b 0xac4059833b1322 0x1e1c0188777110a 0x1bac4be806d0f52))) (q (q (w 0x255c02e8b8d098a 0x104c4f540318946 0x1ce435c871f0aa6 0xd34081862885ab) (w 0x84c0c185bb05aa 0x2c5410886eb00da 0x8401887091062 0x1b4401480e701e6)) (q (w 0x11cc58a410381da 0x9743a082b3165e 0x1d441048b430486 0x1c7c081875313d2) (w 0x32c07980e701da 0x29cc13e81788207 0x18340ed42098d06 0x25c08f85ab107e)))) (q (q (q (w 0x8f439e83810412 0x84c01e818709ea 0x1b4402786950276 0x61c10582b100b2) (w 0x40c0188709098a 0x84c493869483b7 0x844105803d009e 0x1efc18d42098566)) (q (w 0x7d439d86bd069a 0x5e40f782c90596 0x240c4b9808483eb 0x1a541c082750276) (w 0x60c114873d0412 0xabc0fa8a5b0ac2 0x1b43d480db148e 0xc438481db0dd6))) (q (q (w 0x32043a940318206 0x1b42018c1030062 0xc2036c6950276 0xa45fd40318396) (w 0x19f2042c01f15b6 0x1a6a081c681026e 0x40e081814b0276 0xa820c1c57d0e71)) (q (w 0x145a0e5c0d90576 0x19540f841db8576 0xce43a787950762 0x4d609a849c83eb) (w 0x82619c89b50851 0x4d41cf88c70d95 0x82435a849d0286 0x1bd439a81f50e5a)))))))) (q (q (q (q (q (q (q (w 0x1e4c1d8892f0caa 0x1e541b6874f06e6 0xce40288af30e46 0x1e209ac6470e5e) (w 0x123429486cb046e 0x2c444b183d101de 0xba43978a8b0e5a 0x195439a892f0dea)) (q (w 0x1e619c82e70762 0x14403c85e70e45 0x1443ca86470672 0x1e609a86db0672) (w 0x1ad403c879306d9 0x4d638180510672 0xce43c18879084d 0x22742db8a0a8287))) (q (q (w 0x207c39f41438286 0x82e1db873e83eb 0x1cfa114c23f0e7d 0x149439f423f8a4e) (w 0x9d6294873e84bb 0x123a13ec4890e7d 0x148c39f42c98a22 0xb5628883bc8597)) (q (w 0x1cfa18dc51d0e7d 0xed439f43b38766 0xede28883be876b 0x1cfa121c2430e7d) (w 0x144424643bd9102 0xf4645d873e877f 0x1cfa209c9130e7d 0x22b439f442991ee)))) (q (q (q (w 0x122648a873e88e7 0x1cfa246c51112f5 0x25fc39f448f8a6a 0x128e3bc873e8927) (w 0x1cfa262c6690e7d 0x1d0c39f44e1930a 0x13d628889ac89c7 0x1cfa27bc90f0e7d)) (q (w 0x216439f4505943e 0x62e288818a8a3b 0x1cfa291c5111375 0x1444538452592c2) (w 0x14a62888aba8a4f 0x1cfa295c7b90e7d 0x2c2c39f45359652 0x154e587873e8a8b))) (q (q (w 0x1cfa2abcb330e7d 0x196439f45618cca 0x16564d7873e8b0b 0x1cfa2dbcb2b0e7d) (w 0x29ac39f45c78cc2 0x179e5a8873e8baf 0x1cfa2f8c8b70e7d 0x2dac39f449b8936)) (q (w 0x17e65b3873e8be7 0x1cfa305c64f0e7d 0x16ec39f45378a6e 0x183e5d2873e8b77) (w 0x1662310cc0d0e7d 0x308c39f45998a22 0x18ee28889e88c5b 0x1cfa327c5110ebd))))) (q (q (q (q (w 0x249439f4659978a 0x1986616873e8cbf 0x1cfa332cc570e7d 0x187c39f46698f12) (w 0xb3e28882ce8c3f 0x9221b3c51106cd 0x205c39f42498a22 0x1a06288875c8cfb)) (q (w 0x1cfa004c0090e7d 0x30e439f468391b6 0x1a6e4a3873e8d33 0x1cfa351c94b0e7d) (w 0x2b0439f46bd915e 0xe461c8873e8d97 0x91a371c9d10e7d 0x67c39f42478a22))) (q (q (w 0x1ba648e873e833f 0x26820e6c1cd0e7d 0x144450847038a22 0xaae155873e8e1b) (w 0xeea383c5110e0d 0x1d8c39f43bb8a22 0x1cbe433873e8e47 0x1cfa39dc7590e7d)) (q (w 0x139439f41eb83d6 0x6760ce873e89cb 0x1cfa2adc55b0e7d 0x269439f4743931a) (w 0x6a60d4873e8eb3 0x1cfa3aec8fd0e7d 0xc39f4495892a 0x5460a8873e8007)))) (q (q (q (w 0x1cfa3afc9fd0e7d 0x13fc39f4763914a 0x32628880c889ff 0x1cfa08bc1170e7d) (w 0x1adc37c4511957a 0x18de4e386368d6f 0x1ae237cc0e11035 0x9c5e0473f8282)) (q (w 0x24604881148ee7 0x1ae421c80bd1491 0x248205ec6fb0e52 0x1df42804779910a) (w 0x1ae23bec6cf0d92 0x14023c1c729173a 0x2b6c2414307860e 0x7be0f782d08f13))) (q (q (w 0xec03384110905 0x22033c011147a 0x26e2208c7a91362 0x22437d479196f6) (w 0x7060e08b8c8113 0x34e35c80d30e3d 0x1aca3caca8714ed 0x1ae20a6c39f029a)) (q (w 0x104a0a2c695028a 0x2a241f0439f8ace 0x208457c83608d67 0x1ee64de8a728f37) (w 0x1c7a3dfcbb50e51 0x7640de47c5864a 0x2006206896e8fcf 0x1ec2408c44d15c5)))))) (q (q (q (q (q (w 0x1a041db481780a2 0x155240fc35b033e 0x15ca182c3050f1a 0x1e4c1b545738f26) (w 0xdcc280436b80a2 0x1ce426a836909b2 0x1b6401186fb0f5e 0x47c2d585cf107e)) (q (w 0x25c3fe8965007a 0xd6c0cf8555015e 0x155439e86db06d2 0x1e3636889d900ba) (w 0x20de49f88c9139d 0x1bd449581b91825 0x18ea424c3bf0a76 0x20de3e3817b106e))) (q (q (w 0x123441b81430f61 0x1b6c36c878d0042 0xfac04b855500ba 0x1e3601e86d113b2) (w 0x1d0241bc5651355 0x1ae438f856712d2 0xeb43e582b3022a 0x1b4408f85a7104a)) (q (w 0xf3c0108019012e 0x1e3401e83b107a6 0x43c41b87ca90b3 0x2bc42c81690756) (w 0xf3c01080230032 0x1e3417382e907a6 0xf4368809713b2 0x43c01f43ab86d2)))) (q (q (q (w 0x304423b4837825e 0xdcc0878a7b0432 0x18bc451836902d2 0x47c1d587550db2) (w 0x8400c86db106e 0x27640578097149e 0xf4c1d8803d0da2 0x5a61b8878d079e)) (q (w 0x30d41d5c0d90ce9 0x12fc33ac68b0d0e 0xc841ad868f0672 0x1e3631d819e897f) (w 0x304c29d87af0de9 0x305c196850290b3 0xecc175886505fe 0x1e3419d837310b2))) (q (q (w 0x94c1ad85211772 0x7842e7883f0686 0x7e42d5858b00c2 0x289410c83730082) (w 0x542030c3ad097e 0x19d20f0c7071192 0x5ec1408bbb0562 0xce4015802903c2)) (q (w 0x40c19083ad00c2 0x2bc0b4899106de 0x18604b86d107d6 0x1bec0f0c3ab0ecd) (w 0x42a0fcc103075a 0xaa443782350096 0xa044ab871f03f2 0xa4418820d0422))))) (q (q (q (q (w 0x18436d83390056 0x1b440b48321015e 0x1860b48025012e 0xb24327804b17b1) (w 0xe5c3c983990766 0xcec030805106de 0x1eb2030c1690052 0x205c1b84169889a)) (q (w 0x5a619c834d02d2 0x1ec401988b5021d 0x7e622f812f102e 0x8360108019106d) (w 0x8d600f8029021d 0x120c1cb820d06e1 0x4bc22f823503f2 0x294456383b907a6))) (q (q (w 0x20c43a8416982d2 0x7e6012802b00c2 0x14e2106c15f0469 0x1c6c37886b10372) (w 0x169c3f888250842 0x19d2068c10901a2 0x4540ae82b3144a 0x7e436d80d1046a)) (q (w 0xc8419d801f0052 0x2d40b483ad012e 0xee41e98ac70da2 0x1482068c061103e) (w 0xdc20fcc6db0372 0x1b6c51282b30e02 0x8d64ec8695149e 0x1504154c8390e15)))) (q (q (q (w 0xdc402880230b76 0x1bea196ca4f0db6 0x159c1d5c71f0f06 0x293c36d8a5d075a) (w 0x4242d388250fe2 0xee41e98235065a 0x207c38a80d1158e 0x1b440308169076e)) (q (w 0xc2c34640d1812e 0xdcc3fe803d08ee 0x1b6c36c882d06e2 0x18e211ac555149e) (w 0x10c411a830b91fe 0xce41b58a15085a 0x113422b856a846b 0x155411a80e9085a))) (q (q (w 0x1b440b48097076a 0x34419c8061103e 0x18603087150a7a 0x1a542dd8c050a41) (w 0x8c36d80d18ea2 0x2a1419c805100ba 0x1ec20b4c4250672 0x113418683130d9a)) (q (w 0x5a4097834d0e4e 0x8d609a82a882d3 0x150411a890501a1 0x9c07486db08be) (w 0x10b406582c50042 0xce41ad83b502d2 0x207c38a853d0e2a 0x1841f786d1012e))))))) (q (q (q (q (q (q (w 0x8d60ae83d482d3 0x32c11a819f0211 0x67a154c35b0236 0x30f437d432d86b6) (w 0x57408882b307ab 0xa401380f50b76 0x3d619680cb058a 0xcb407a82350755)) (q (w 0xe5c0b1848281eb 0xf4c1d680f50757 0xedc1dc82e705fa 0xaa207aca51158e) (w 0x18a42d782a9972a 0xf4c52883ab01ea 0x3d656383b70772 0x3d42f1857f0551))) (q (q (w 0xf4c5638a510756 0x1a5207ac3b9076e 0x57c08842a98276 0x119c15982b90d72) (w 0x20c21d5c7550bd2 0x1b6c0af810f003a 0x30d408480cb007a 0x1bea084c11b023e)) (q (w 0xaa4084873d0756 0xf4c5638569103e 0xc840f041098772 0x1b6c38f86fb01a2) (w 0xeb442288350726 0xca2068c7b105ce 0x28bc0f081f907fa 0x1bec38f86950e52)))) (q (q (q (w 0x16a4412861907d2 0x1c5436d8c350b4e 0x12b4484811682bf 0x1744188187041e) (w 0xeb41ad80d102be 0x3463d883c105da 0x3420afc64505b9 0xbf407a8109065a)) (q (w 0x5a41dc83b705ce 0xfbc05a86d1012e 0x34605b806180c2 0x3d6346869708ed) (w 0x1d4c476827d14ed 0x42603080d107de 0x18bc3948bb508ed 0x20b408f83730eaa))) (q (q (w 0x23b44be40418082 0xcec185847682d3 0x1041b9868d0d2e 0x5a60b486db105a) (w 0xdcc317804101e9 0x10661a882d0eaa 0x5a402087990db5 0x211449f83e08083)) (q (w 0x10602086d081eb 0x1ec4020856501e9 0x4242468061012e 0x276c06883eb07de) (w 0x1df2020c0d107de 0x16bc41f811f1692 0x1b5c23b86390c66 0x5cc42184570262))))) (q (q (q (q (w 0x10c426c817b0312 0x1b6c21684d51192 0x84011855f077e 0xf419b892b0f32) (w 0x1e4c45e837310d6 0xec419b88bd0aaa 0x18404b80410416 0xf82020c0d107de)) (q (w 0x293c35940f59506 0x82c16483ef00c2 0x42619c804101a2 0x14fc37081e10db9) (w 0x16b419087b10263 0xb245448149149e 0x52641683e10732 0x5a62938a89031d))) (q (q (w 0x8d40b4882b0261 0x1441b883210052 0x2cc4168149108a 0x1b4403083ad012e) (w 0xf3c1e980410592 0x3441f583ef091a 0x18416480f50212 0xac2014c04101a2)) (q (w 0xac18b89d70596 0x3d6303837102a2 0x19143e582cb18e5 0xf402e80231512) (w 0x3d61d9830501ea 0x1d4c07a80211169 0x1b441f580970ae6 0x3441f780290766)))) (q (q (q (w 0x42438f40f580c2 0xa9413b86848213 0x4c628182bd043a 0x1b9c39b82770e25) (w 0x5ec54b84a90262 0x364442803d0d56 0x173c52786db0ea6 0x16ac19087f1107e)) (q (w 0x4c63b381e10b4e 0x784098832106d5 0xc141d681090df6 0x1b4401480f50766) (w 0x18406883ef0082 0xdcc5194041812e 0xbaa020c0610082 0xdac197801f1916))) (q (q (w 0x4bc3d8879300a2 0xfbc03080b30082 0xa606880290766 0x20b43fe89b10765) (w 0x18401480d107de 0x10637580650053 0x1d0460280d31475 0x1b6c36c80d18df6)) (q (w 0x2954173812f106a 0x23a41dc81291162 0x1f6c40e805b103e 0x10405885670ad2) (w 0x22ac06840f58052 0x149416286db11ce 0xd9417e8129076e 0x281c45c805b0ed6)))))) (q (q (q (q (q (w 0xe3c2b384811012 0xf4c1c48395072e 0x1c52068c7fd079e 0x1e12084c0290162) (w 0x4c610781c1030e 0x2ac05880d101e9 0x202a068c0290082 0x2a1207ac05f0262)) (q (w 0x5261dc81318672 0xdcc1d680bd0e3d 0x19ac0a680b1103e 0xed401480ab01a2) (w 0x546084853d0f26 0x21141dc80ef0291 0xa405880d102a2 0xfa20a8c02900b6))) (q (q (w 0x2bdc0b4c479100a 0x4a409787290313 0x25c1b788e905da 0x42405580d1075a) (w 0xa40a880b100b6 0xe1c524888e831f 0xffc39e86fb0e3e 0x20744748129025e)) (q (w 0x42405580d1075a 0x544058881f00b6 0x344394818f0052 0xdcc57b847882a3) (w 0x2bdc1f4418f829e 0x1f540c7836f05da 0xeb42f485ef0c2e 0x270c3a0418f80b6)))) (q (q (q (w 0x8640c785650df6 0x1a520c7c81f029e 0x275434b41f98732 0x185c31784750e2e) (w 0x159409783ff07d2 0x23a41b7812905da 0xeb404b81f9103a 0x54408480ab01a2)) (q (w 0x12a0fcc02900b6 0x62213bc2c5105e 0xdcc285827705da 0x3d40a482e7106a) (w 0x63c36d8147058a 0x3441d68097029e 0x16c0a881090156 0x7e401480b1103e))) (q (q (w 0x3d617681688053 0xa606880290e51 0x102068c423158d 0x176436f40298052) (w 0xfb4204878a8083 0x52616a80088213 0x53e164879507c1 0xb6a086c08d0219)) (q (w 0x246431c41518f86 0x4f421684311216 0x24d40148c3e827b 0xbac1ec872282d3) (w 0x9f4249862b0aae 0x63e13e892a8313 0x22520fcc27d1511 0x22744664277853a))))) (q (q (q (q (w 0xa9610584e305ea 0x82c152847b1199 0xaf619e891a854b 0x199216ac62f08e9) (w 0x13bc49942fd8162 0xca636a88308617 0xcb60b4874b0fed 0xcbe0b4870d11c9)) (q (w 0xbdc0b484070f15 0x29dc2b384cc866f 0xb9c244436584fa 0x97c55784f30a0a) (w 0x68c13e825d083e 0x9760fa831f0946 0x6a40bc8aaf0a09 0x68c13e82e70766))) (q (q (w 0xd9412e831f0946 0xa04510823e84bf 0x97c1dc8af107ea 0x7d4554875d04ba) (w 0xd94251831f04fa 0x12ec172852484bb 0x8a429b84c515e2 0x97401584e103da)) (q (w 0xc7c25181a304fa 0x159c24441a386ca 0x2aa417582f50772 0x154a12ec1a304fa) (w 0x13e40b984bb0676 0x7d41d9856904bf 0x9741738aa90b76 0x1e442eb431f84fa)))) (q (q (q (w 0xfcc58b84bb0502 0x15a427c825f02e6 0x2aa43ae85bb03ea 0x9f412e84c505ce) (w 0x138212ec567063e 0x149212fc25d0056 0x159c174831f8ad2 0xd9612e825f099e)) (q (w 0x9f40ba82291371 0xe2457381ec8713 0x2bba0f6c27d0d96 0xc4425d81ad02ea) (w 0x2bb20d6c27d03da 0x6b42a2860f02ea 0xbe41f784cd03a2 0x9f417584ed0912))) (q (q (w 0x97c26785670346 0xc7a0d1c36504ba 0x97c267856705ca 0x2ba417541ad84ba) (w 0x97c0d681a304fa 0x26459a41a386ca 0x1dc44aa87b88133 0x23cc31c803d012e)) (q (w 0xdf40c38b0911be 0x9761d882ea835b 0x46a0a9c15318a5 0x1d744c1425f9196) (w 0xcd4270431185d6 0x9f4247831109e2 0x91405f81ec863f 0x15140ba8c14817f))))))))) (q (q (q (q (q (q (q (q (w 0x2aa41a781cf017e 0x175c1d9831105ca 0xecc1f940bf84fa 0x2fa122c75d0622) (w 0x9f4276834f1886 0x13441ed40bf848a 0x1a2436c86d30d86 0x313c0d786c700e2)) (q (w 0x15140bc82d103da 0x1b6c13e886d0346 0x1e7430d41af8da2 0x1bf437f8049040a) (w 0x215c13586c70ee6 0x2c5c11f817b0a5a 0x1b440d781750452 0x1b6c27680bf0f6a))) (q (q (w 0x2784436801d0e5e 0x7240e884e106a6 0xba4013802b039e 0x9f41228aa90366) (w 0x2aa42f3831f0346 0x2c9205fc27d048a 0x184412a41af908e 0x7b63c98a008393)) (q (w 0xfc402888950e39 0x20a114c37106d2 0x160416e82db032e 0x1f644e040838ee2) (w 0x19c039423f886e 0x19e1cb822500ea 0x1b6a03acb4d0db5 0x4fc60042458972)))) (q (q (q (w 0x9ae07386bc84ab 0x156a0a4c149158d 0xd9c34d42e983a2 0x1264014842e8623) (w 0x23a218fc33901de 0x1adc25c86930f26 0xb1436d80cb0d9e 0x1a3c237872c866b)) (q (w 0x4d45908c651072 0x32c1ad86f50d6a 0xb1436d802101d2 0x17a42ee83d4826b) (w 0x1bea1a7c6db16da 0x16ec1a786b90572 0x1c5419c8541026a 0x117c19a80270196))) (q (q (w 0x67c18f83b501d2 0x4d610582c506b6 0x8409a886506d9 0x12e209ac3b50672) (w 0x1b4434a86fb019e 0x117c37e86db0d72 0x67c53182f30e4e 0x1554323831f06b6)) (q (w 0x2a1402e842f076a 0x12e45f142c58672 0x1abc3d080cf0572 0x1b6c22f86c50e2a) (w 0xef41628750866b 0x1e4c38242c58672 0x11343d88965102e 0xd3e097845f0e4e))))) (q (q (q (q (w 0x1fa403881e703a5 0xdac0198313005a 0xce4028879303da 0xda41b986be83a7) (w 0xd6c0cf870f05e6 0x1bcc390872a83cf 0xd6c0cf81e70246 0x229a091c6450db6)) (q (w 0x17409185250cc2 0x115c0e98131007a 0x1841de835b033e 0xed41a782c50862) (w 0xc7c19c842d085e 0x21d43ee412385ca 0x232404a817b0dde 0xbcc1b4874b0632))) (q (q (w 0x17436d83350c8a 0x59c1ad819f007a 0xef4091813100a2 0xed41a782c500c2) (w 0xc7c19c842d085e 0x1a4409e872480c3 0x30ec3b281bf0322 0x57c42d85e9182e)) (q (w 0x10c401e80510c8a 0x2a1436d8339085a 0x20d437e83550ef6 0x15844e7872705d6) (w 0xef41ad819f00c2 0x10bc1da834f058a 0x18618f8339085a 0x17419a82f31059)))) (q (q (q (w 0x1ff444e813100a2 0xef41da8061089a 0x67c19c842f085a 0x1d3a030c31f06b6) (w 0x25603080210672 0xf6413a823701ad 0x22741b6835105d6 0x233422f80950caa)) (q (w 0x1840748021026a 0xce41ad819f063e 0xc141e68a6480c3 0x18449082f702d2) (w 0x25431d8060812b 0x1fe44428848812b 0x18419c86c114ce 0x48e07780210196))) (q (q (w 0x1a1c53387791091 0x32c03083390972 0x25436c81230042 0x15f439a41238dfa) (w 0x284c29d8c130d1e 0x1fa40f8837310a2 0x18409186db1062 0x6c0108027012a)) (q (w 0x266429d80788247 0x1dbc418874f05d6 0x9c06580610672 0x86c51d40798042) (w 0x284c42486f50e6a 0x14f429d8715110a 0x18401080cb0672 0x48c03c86db012a)))))) (q (q (q (q (q (w 0xe5c112807280f3 0x4bc415803f0b06 0x8400d80ef00f2 0x4bc09486d080f3) (w 0x16c01f4123869a 0x10b2091c12300a2 0x212438a8135865a 0x18419c885b0a7a)) (q (w 0x14402e86db0db2 0x1e40918095007a 0x1e603c81310dfa 0xce4091c05d1509) (w 0x8a2098c07901d2 0xce410482e505e2 0x57e3de8368827b 0x4f40b3c0290315))) (q (q (w 0x4f6030859900c2 0x4f409a892100c1 0xce403c80e90262 0x6fc6204079812a) (w 0xacc6098a130db6 0x50c0118817055e 0x254218831f150a 0x184340832d154e)) (q (w 0x1e40798339085a 0xce403c80f30246 0x10b4196863a80f3 0x18419c868101e6) (w 0x113c3fd815e812b 0x10bc21682a70052 0x1e403083390776 0xdbc18a83f08247)))) (q (q (q (w 0x4c6294844f05e2 0x22140988167084d 0x25403c80610672 0x18449081230042) (w 0x9c418863a80f3 0x18403c805d150a 0x5406240618672 0x561e683d30186)) (q (w 0xf8203cc0ad1241 0xce41de842d065a 0x184020409580c2 0xe42020c339085e) (w 0xeec03080410f0e 0x1d4a020c339012a 0x22143d4409580c2 0x10419c80610042))) (q (q (w 0x82c2154041812a 0x66426e8b0280c3 0x27c204ac5030a02 0x2ad2061c19703aa) (w 0x93a091c45d011a 0x103405b413186fa 0x2de0468b070182 0x29f2060c1cf17ad)) (q (w 0x3bc02c8a9b0ab2 0x16648080c1067a 0x2c2412983090969 0x17a431782dd05be) (w 0x4d613c8a728183 0xa32009c0970025 0x203209ec09b086a 0xd7c17783230bf6))))) (q (q (q (q (w 0x11dc317882106c2 0x16bc08f809b027a 0x4f61be84030802 0x87c25884e911e9) (w 0x78c06041438442 0x50c16e85030a02 0x18fc08e87550bd2 0x11dc2da84370832)) (q (w 0x196c1af8ad10c26 0x100409e86110c72 0x1f2a09ec37d0806 0x95c3e1817103be) (w 0x169c33987550bd2 0x15c42c94143823e 0x99412d827482bf 0x101c596894482cf))) (q (q (w 0xbd422788cc82e3 0x5a20c5c20b09c6 0x277a084c7770212 0x1c341fb41918666) (w 0x1a5c34641bf87ea 0x77e245841283a7 0x78e01d82670461 0x83c10881a50e61)) (q (w 0x2bc0c6814e834b 0x1ef40f782d10942 0xea40898317061a 0xd2c00f8adb011a) (w 0x233421683b1041a 0xb2420684830ace 0x4bc2b480e900c2 0x2e54020844d1316)))) (q (q (q (w 0x241c1e988cc803f 0x7c0818033021e 0x2e54097844d01d2 0x3144455401f88be) (w 0x2622089c12f0fa2 0x4bc0778113089a 0x5f44d885f88227 0xc74037414f815a)) (q (w 0x26d424585f30d46 0x147439d845108aa 0xcc375853f00c2 0x53c2b18c53009a) (w 0x53e00f8113025e 0x53406e80ad0249 0x7c089812f029e 0x5a00fc01f01de))) (q (q (w 0x1ce0378073034e 0xbaa06ecad311f5 0x26041f982f1002a 0x5620780ad025e) (w 0x11ac1e788011155 0x4960a586948227 0x1a9c40080150291 0x120c0898459024a)) (q (w 0x560978567112a 0x1034070803702e1 0xde097845b0906 0x22ac05684610f9d) (w 0x52092c12f0227 0x237200ac125006e 0x6423e867b0ad2 0x4bc07088071446))))))) (q (q (q (q (q (q (w 0x7c0978113002a 0x1cfc353401581ba 0x1eca01bc0150cd6 0x13406e8037015a) (w 0xde49b8015802a 0x1bec0dc87bb0e79 0x20c40bd86db0e72 0x31417d85230516)) (q (w 0x2bc1fa87630e82 0x2a4a056c12f011e 0x1bac39c86fb13ca 0x1a413080b681bb) (w 0x159c1ab8b1505a2 0x2b6c22c808f046a 0x1b6c06e874080d3 0x9c26a80ad00d2))) (q (q (w 0x44411a81f70042 0x4bc22c808f010a 0xe841d28015003e 0x159c1cd889515b6) (w 0xaa400a845f006e 0x545ca80150da2 0x1e4c3ad8762806f 0x25941c6840f02d2)) (q (w 0x14ec01b80150f62 0xe3420781690b3a 0x5401b89650f62 0x1bac057876280d3) (w 0x4ec34785430a76 0x40c3fe840d02d2 0x1a401b8397002a 0xfc201bc0150da2)))) (q (q (q (w 0x21fc17880698052 0x2b62418a3d010b 0x40c3d8803f081a 0x28f422f403f825e) (w 0xdc0978483010a 0x2de00a8b95002a 0x2dc06ec40d1729 0x225405640b7802a)) (q (w 0x2dc4b28583006a 0xdc00a812f007e 0x43c0f18092806b 0x225401d80730042) (w 0x2424184070816 0x4bc01b801f0c76 0xd44b281030b06 0x241c087403f802a))) (q (q (w 0x1ce01d80730042 0x120a056c0151729 0x18ec00480ad081a 0x7c0978035007e) (w 0x32422f4035806e 0x7c09784830012 0xd40b48037002a 0x37400a8b95003f)) (q (w 0x2cb40394035802a 0x7c44a84070816 0xd44b285830206 0x560978015006e) (w 0x120c08783d315b5 0x11640428148803f 0x7e00f8a3d089a 0x8d4241808f15b5))))) (q (q (q (q (w 0x240118702806b 0x28f4008808500de 0xfcc057803508fa 0x39c019801f1022) (w 0x2e542068015025e 0x7e22f806d126e 0x2c401ac0650dd5 0x4bc00a80ed024e)) (q (w 0x19ac2b14015803e 0xde0cb81fe803f 0xb7201fcc0101f5 0x15ec3c7406d856e) (w 0x85c2f4862f1482 0x2f3c3e58755042a 0x1be15d809f0092 0x318a01fc119007d))) (q (q (w 0x2f9435c40738492 0x1c5439486fb0e3e 0x23e0d28a72810b 0x26d423b801117e5) (w 0x72204fc15d0862 0x10c3aa85af0c5e 0x1f7a056c37f0356 0xdfc05bc3e307ce)) (q (w 0x37610a80828193 0x23a081c0ff0db5 0xf22047c187026a 0x1d02087c03d1112) (w 0x43c089c56503b6 0x44a092c35b030e 0x1bec09286db0092 0x26c438f8729172a)))) (q (q (q (w 0x9fc29541138232 0x1bea092c27d017e 0x49417c413581b2 0x61c08b84a7133a) (w 0x16243ba412584fa 0x74c5ab41498516 0x23c44480970d22 0x4940a4803d0086)) (q (w 0x1bec3758187022e 0x44c1ad8565026a 0x13943a040438112 0x12437d8729026b) (w 0x44c02186db0aca 0x10e38f8119172a 0x43c04b85890f95 0x2482087c18701fe))) (q (q (w 0x25c07f4113802a 0x10e2b480428293 0x1c440e5828b061d 0x5243b385a70fe2) (w 0x1c520a4c0d90576 0x53e04b80a7017e 0x2482021c0430e11 0x1f540fe41719506)) (q (w 0xfe436d851711d6 0x5a406c81490576 0x248439486fb0e82 0x15a42b28043031b) (w 0x103c04e41a79362 0x6ae1fc872911e6 0xcec0d4862d02f1 0x26fc3ae816904fa)))))) (q (q (q (q (q (w 0xca20e9c27d11f2 0x29ec3b0405d80ba 0xecc472809711e6 0x24fc1b9839910ca) (w 0x5a41fc80d90232 0xbdc02e86db0ad2 0x1bec0d3804303a6 0x1d0412a810a83b7)) (q (w 0x159437d81db0e2a 0x23cc388872a83b7 0xecc5e488e5012e 0xdcc1c58865081e) (w 0x3640b483f9127e 0x15940d386fb0ad2 0x1ea2021c1db0086 0x172021c04303b6))) (q (q (w 0x10c38f405d85ee 0x10c09f810a8087 0x10d40318ba88087 0x88c16c83c5027a) (w 0xf2434a873d11be 0x364248892107ba 0x18e39487090d12 0x1cc164804f03c9)) (q (w 0x8040ec80c08217 0x169441f85cf0a06 0x16ac3aa837d0436 0x1b6c024879f0e7a) (w 0x1ca438484910216 0x5243a0406380c6 0x1bec031871e827b 0x12d2031c9b10086)))) (q (q (q (w 0xad441f85b30606 0x1ab42d58775056e 0x1e8c11183811052 0x69e06c83c90d2a) (w 0xaec3cf875708cd 0x159c09e87410db6 0x10c37d87090e7a 0x18e38f89b100c6)) (q (w 0x20f41c3803d11bd 0x4f61fc87290d2a 0x13a20edc05703c9 0x196c23a83070866) (w 0x237c0eb83850c72 0xcec44241e38436 0x78c15a846683cb 0x1dd43aa81b50bd2))) (q (q (w 0x79401e87a316c2 0x4f40ed86db0436 0xfe41648549097a 0xbdc32780d9031a) (w 0x1cf438f872902d2 0x18c02184911242 0xd14047418d8df6 0x1dd42f4803d0eaa)) (q (w 0xb220dac0d905be 0xbdc3278895053a 0x6340edc92102d2 0x9da031c0630086) (w 0x26c20c6c16905ee 0x144033406380c6 0x78e09784d70d4a 0x422031c11300c5))))) (q (q (q (q (w 0x10c39e4109807a 0xdf4060850283cf 0x27b42ff85468183 0x119c15b82b50182) (w 0x1d5421a883f0bd2 0x1d9c4d188f30b56 0xdf406c826f0922 0x1b6c01e808e83db)) (q (w 0x124419280010cda 0x1b6a000c0d904de 0xf402481ef811e 0x1ce405f8715016e) (w 0xdf40f680970002 0x637d87090e52 0xcc0e7886d0059 0xeb40f088690642))) (q (q (w 0x2b3a016c27d0bae 0xb439c85e112ee 0xfe4412860d0d72 0x23cc2d385ab0872) (w 0x1ea439487671346 0x2c22016c6fb01b2 0x18343178acf0602 0xebc2f086250fd6)) (q (w 0x1edc2bc835d0c2a 0x1ce419285a30866 0xb40a780a50142 0x1bac0d382ad0db6) (w 0x1ca41be87a70922 0x600086fb0e12 0x1c7a016c27d0f91 0xb436d40018002)))) (q (q (q (w 0x79c03180008143 0x40a488128003 0x159c61d40a58df6 0x86c02489c316c2) (w 0x1d542f480a50db6 0x18c00081a303ce 0x25c04740a58df6 0x1e8c3b386db007a)) (q (w 0x1c2437d80a50f3e 0x48440940a58e3e 0x1d8c3c440b78dd6 0x1a9c04b880f02c6) (w 0x69c05b80f70ece 0x3643d487090dd6 0x29438f84110df6 0x18c24881e70002))) (q (q (w 0x2961b9882c8003 0xc1c0d984d903e9 0x1e5c15b82b509fa 0x20fc2e785e908ce) (w 0x9bc24885ab0eaa 0x2fc400740f78436 0x1d04218815d0c16 0x1d7401f877f183e)) (q (w 0x1db438a80851122 0x25c01e8695017e 0x3dc3b487a516ea 0x1bec394802d0db6) (w 0x10c03180010e7a 0xff404a400f8232 0x88c1c38469036a 0x18bc2d5883f0922)))))))) (q (q (q (q (q (q (w 0xfe3bf84330eaa 0x9c00e81230169 0x15c418808f041e 0x17438a803f0d2a) (w 0xacc39c8119030e 0x17a423382b90d72 0x13f43cb403f8eaa 0xfc36d8c050436)) (q (w 0x17a423382b7056a 0x12442d587550b9e 0x12bc31a403f84de 0xad41ae8575070a) (w 0x86c533856d056e 0x30141f1877f0146 0x1ddc04787150db6 0x1e9404b803d000a))) (q (q (w 0x364394803f0ed2 0x10c000873d0df6 0x204a002c00f0232 0x23c602400f8576) (w 0xfe151803d012e 0x1d542ee87a30ece 0x36400784670bd2 0x140d1873d0df6)) (q (w 0x1638f80630086 0x2163c3813d0e79 0xdcc1c681ab0dd5 0x1ea40b48085127e) (w 0x204a042c71f01b2 0x203c01e8bc908ca 0x1bec0b48085066e 0x4021871f0f52)))) (q (q (q (w 0x68c3944001800a 0x1532042c13f000b 0x19c40e585e1010e 0x192442385810c4e) (w 0x1f2424287ff0c96 0x944401843b0db6 0xc943a082bb09b6 0x1ca439e87390ace)) (q (w 0x364137813f0e12 0x2d4141810c810f 0x23c22e80270066 0x23e0c3820f1062) (w 0x10c37d8085010d 0x141a042c00100c6 0x1c7a043c6db0436 0x543d44085810a))) (q (q (w 0x5404287a8812b 0x13cc0fa40858002 0x6145c481790366 0x12051c60b02f6) (w 0x16000813f00c6 0x202bc057011d 0x86c1364063971e 0x159c01e86db0e82)) (q (w 0x1ce4033805701b2 0x1a5437d871f126e 0x1409d8015025e 0x4dc22f806303c6) (w 0x4640218001010a 0x600080150f52 0x33c15c810f0489 0x20bc48c86da800b))))) (q (q (q (q (w 0x11dc25982f50c72 0x1ae44c58431136a 0x1bec394837f000a 0x449087090d2a) (w 0x10e2f284d4800b 0x8c4c5833d0862 0xdd4220847680c7 0x216231878e80cf)) (q (w 0x2d6033828f0af6 0xe41e38bfd0739 0x92c0bc803982ba 0x2d435382930362) (w 0x1d0415d89c100c6 0x2fac2b28217042a 0x19cc2e785e90c5e 0x9bc2d385ab0eaa))) (q (q (w 0x1f7207bc0cb0db6 0xa44147817f1486 0x19c146878e821b 0x4344e085ef0faa) (w 0x2642b885770b7e 0x27a086c2bb0136 0x18c4c586770faa 0xcc420740198032)) (q (w 0x23400880c513be 0xe40bc8959052a 0x2c3ee82130032 0x1a9c0af81b102ba) (w 0x15943a082bb021a 0x1ae407b811f012e 0x124406580cf01aa 0x1b6c29e870904de)))) (q (q (q (w 0xa4a008c92116b6 0x85411c8019816a 0x270c4e082a1042e 0x18bc2b287410576) (w 0x169c3aa87f10bd2 0x1c241378011023a 0x1b6c0248b5b0db6 0x1c2437d872916b6)) (q (w 0x1f2a002c0050002 0xf243a082bb068e 0x1600289b08023 0x262a031c6530181) (w 0x23615c86b908ae 0x13a422280cf0fd9 0x2c2418483c50692 0x20fc3ea850315ba))) (q (q (w 0x17a42f685ef0bba 0x105c04684670cc6 0x1cf41be8549097a 0x1b6c0858694811b) (w 0x1cf4046821b0446 0x26c437d80050002 0x142b5408d8e12 0x1cc36d4005811a)) (q (w 0x160028728811b 0x75c19086111561 0x1d1204fc21b09a2 0x21b434a885d0066) (w 0x1f741098219067a 0x2674251887102f6 0x18ac1e882eb0966 0x15940c4827d11f2)))))) (q (q (q (w 0xaec02488910067 0x159409287410db6 0x1400086fb0312 0x1400081890f52) (w 0x1cf41be809e8183 0x9f401686db0092 0x18a016c0c1000a 0x1ea2031c5e900da)) (q (w 0x4016806d8a3a 0x16394800504fa 0xa0436588690935 0xb613e80bf0746) (w 0x402080050e11 0x33c1e58466800b 0xbd435c86fd07ea 0x444e844d0896))) (q (q (w 0x1d5430e409f8df6 0x1b6c23380490bd2 0x8435c88310572 0x27c216898b004e) (w 0x4002833d0df6 0x17a402485f4804f 0xaec07f84670db6 0x109c3a080cb07d6)) (w 0x9c4438567085a 0x1bec19e85690e7a 0x248400080050e12 0x279362))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008224264223),(1,579425459553110007126321225760),(2,8671010169315196665887),(3,747804643539490373091471999016),(4,995415378846400626),(7,15099994171),(8,41875367613929904531170873339485085718),(9,6973549329796370259982),(10,1761313),(12,58488567355921000876043713688398790688),(15,1008893738242736161),(19,71032915225965303364321311),(20,14161666199),(22,8671010166568364990578),(24,1532079),(25,22016489064315682414849040934225250535725892632590),(26,1491103),(27,1360118426701742121),(28,596753294007457792766359249038),(31,52176945490389722454589977425499840527),(32,1794255),(33,114856623742925006692909116),(35,131956831871073),(37,126456119378017),(43,4685766519349013472295415683719313),(44,1080993117883457695),(46,1040449725315604655),(48,990912328974418034),(49,1020096748289130143426336391200),(50,1302583),(51,12987070831176561827872),(52,972895730905170071),(54,1017933924792713330),(55,20771155045774608691807956631845855257),(57,72544072590555586944688243),(58,1040432681274720302),(59,4462667441652123926058495919726737),(60,87421443301491),(64,129361814882669232803545114),(65,1072090530620873365907048841248),(66,1010265462141119302712112185369),(67,91280319356807740681314335),(68,16174759991),(70,72544072590555586944196654),(71,4685766512095163339147367293264014),(72,66498779238556251163148428),(74,1490977),(76,224852208459799),(78,83566574952471),(80,8855495628298891706414),(81,6125914168995597992823235353124911),(82,13893156945),(86,29319661214925547777474577),(90,7139717694814575302245931530059801),(91,10589444508284958801946),(93,1044962120432017454),(94,67706708789826228889190432),(95,1058472920454709362),(97,34456489031063755081211922),(99,1040432130646196270),(100,29319661214925547240562702),(102,1841989291971141638),(104,121510397894859),(105,119857236893723),(107,76170591614823062464512032),(109,450590),(110,8782565626846194613513293222199328),(122,492729455333725819393146093590),(125,5829734127279257632800),(128,96768432914478),(129,571983612040386526817326202906),(131,94018982895770),(132,1040449725315358735),(135,40047679119725645205549836262900490266),(136,544759510679549847462653173908),(137,942113),(139,8892371076209278574706),(152,542281209981927381692559122446),(154,76166532930269639377936398),(156,10551974489564368805902),(161,8296505821227602034684847896838158),(162,10470162465),(163,8670902060383414247575),(166,123155772538913),(168,15090877872898406940704),(169,968374535870193809),(171,1013406134097363089),(179,115461137539186),(180,127008090284239),(183,96218006151325),(184,1040455772629418099),(187,131953543487662),(190,824246153520562329),(193,70726772642424976425877521),(197,9335092953221976219762),(198,1058472921126330575),(199,1058472920723611762),(200,986401031759044762),(205,1013410532143874201),(206,8892371096552592826482),(207,102816619053134),(208,100949475383917387656323089),(209,1058472921126355058),(210,833264898855452814),(212,8338910223695510675570),(214,38385170492560083569136931201177870362),(215,15237492543926395592746),(216,8892371075658583056529),(219,32340684347767820887670790),(221,3910943956098768789544),(223,981902929555538035),(224,113811266068653),(225,1058442131310518414),(228,1069686582993754852333218693134),(229,11585118278274758623263),(230,842273745968218226),(233,72846451641947425848352882),(235,15975096566455256473614),(237,1080990919263117427),(238,47189460052425859396275059923991371802),(239,9298212981920484704370),(242,1058472920455176334),(245,842273747243212914),(247,1040432129304018990),(249,86744006640063546397007898),(250,1062978720179241074),(252,71032915266509249380204658),(259,1843312),(261,120410953375858),(275,131956832207031),(277,16980426935),(279,8892389092256384262289),(281,34155069241904340769439775),(285,1139531115805499549),(287,37782510941179011878289440),(288,534855082268526168386226962446),(289,102816619585650),(291,8670811987840037240947),(295,542281209391555010140188172302),(299,14020966716625668972576),(300,940872212995096054234085949512),(302,986406530055766216),(303,18136064199188913963876374),(309,842273747042017394),(312,596754805238559823592804253838),(314,134154512908402),(317,8523382168583667310797),(318,129208120270962),(321,103916131229862),(329,2103172047373022330904),(338,1040455223679311986),(341,70730241089731879131857010),(342,4169319975268645077023),(350,129207784669403),(355,139100906021032),(356,15705333875),(357,124808731189362),(359,8486484176836486152307),(361,1032479775902164654429017956383),(362,1855536378965327904),(368,1139534415481356442),(369,220457719136328),(372,1139539913844678770),(382,986406528176349298),(386,1085485721925050566),(387,911158025053400114022767263788),(389,132506923581613),(392,986391685038006431),(397,1139545409791606890),(403,37783101309056310470631456),(407,8523377664983972364403),(411,1040455223410811022),(415,2029358046730835386382),(417,252227419736555537),(433,12322780866295170981919),(449,1974396),(457,13960339627),(462,132505379938449),(463,1017937225072656498),(465,1017933926738837618),(467,6775032974612055878588697816588302),(474,120410819158130),(478,986406529451376754),(483,72845455256526777952116878),(484,113259361591311),(490,11585609222868661927962),(491,15938495839775165251601),(496,15436529779),(498,12322933991431280402446),(511,123155503587415),(519,119311441690777),(532,1058448729051447410),(543,12987034802380415344672),(551,139103053766856),(553,1139539913039519898),(559,10604478497),(563,11806956639300933353504),(564,12987016787981636993041),(569,842273746773524594),(575,120408268603551),(580,9298217486069867888754),(583,1139534964968824946),(586,129208119681138),(587,5276021033050491314198),(589,1049459124130234482),(590,309519165923789306921090285597),(594,127558852329543),(595,1040455772025577647),(597,132506923425967),(598,132503433502889),(603,4169432591649756012561),(611,13355929156955920621615),(612,13356005721448724906026),(614,138554237534383),(617,9298240006267967348906),(627,33853944816841031007174696),(629,86747179741253554395152410),(634,990912328907784307),(635,69520134538887693346340978),(638,6125540257300004097690147737665578),(639,8338910223695779127410),(646,12987485171139580911648),(648,8671010163818981802098),(649,4612203982417885093917),(652,120960976511003),(655,2213825487468602114080),(657,837770147146154099),(665,455617246170844980279215652895),(666,9298176929482153582706),(668,1414162721406165018),(675,1837531326975754294),(686,579412159856051367759137177626),(695,2973999),(699,27179237382),(701,224853617901608),(706,1099002566443196530),(707,3318029),(710,842273747646120104),(711,8302021240799134081227),(712,3318037),(714,842274297670320242),(715,3318039),(717,3318043),(719,3416349),(720,3514653),(727,3547423),(728,824257699667894444),(731,76170960554222431746990194),(732,1801502529956790326),(734,3186983),(737,3350823),(738,3186987),(739,1098993770350174322),(741,4169216388078565064718),(743,3481903),(745,3547439),(746,11812519982),(749,932341340804694166),(750,3383611),(751,32340979549718945017839630),(760,986407080079573106),(763,1819516928466272310),(764,986406526230118514),(766,222656742391880),(767,1837521980254511180),(768,3318105),(769,4206258514807447158802),(770,15053002578592818323462),(772,309519165923762285324668370958),(774,3481935),(777,12986944727088460570656),(782,10551803340134145040398),(783,8302003222002040750194),(784,968374537346556018),(785,264946977058585738679398121486),(787,3514715),(789,1085496717980950733),(795,37782326473739374294351901),(797,1884275),(801,2974017),(806,1085494518957662409),(807,8855477611153751400563),(808,114852565031343941682167851),(811,9298001285247925452954),(812,1099007517198532722),(814,3383667),(815,581901340000777810079152406642),(817,4169450593402606714912),(819,8080516178031825715357),(820,8486344547653704138866),(821,10671595665),(823,1058470171675910303),(825,3416445),(830,968376736504078450),(831,14508844018487257410486286),(833,120960977641586),(844,990912328974811250),(845,103366643867762),(846,837755302798901281),(847,279803768576604364068803043350),(848,981870490875019297),(849,69823546729544850863652978),(852,130872972157180921396854798),(854,4169319978016350355473),(861,129205167079583),(862,842273747041992818),(865,927828394320977935),(876,131951059410991),(881,846779546565034098),(882,34155733468823776454246414),(884,1032495794575179479080858001434),(886,1932167391618990112),(891,990912328102273183),(892,96217939026070),(894,138550948626493),(902,119861331779699),(904,37782289436121743336136726),(907,1135030266030686301),(908,8486484144393913065499),(913,1058466873409724530),(929,120960977657970),(931,127005875372078),(932,2072688),(934,132506252337323),(936,1884374),(937,1884342),(938,3383583),(940,1135007721881223229),(943,1058466321506164850),(945,968391028141899890),(946,3383599),(947,10551947470165694996502),(952,3547457),(954,2066251526631850197006),(960,279803768724178316658479456278),(961,12766155791091555254331),(967,123323420671523352985853984),(971,1441214006924009504),(973,8377382952218088548518203918508046),(975,86441553765684210439553055),(980,1753270),(981,120960977551503),(983,11142315338119512449038),(984,123155906691105),(986,968374535870169230),(991,138553499271261),(992,1657386792527716369),(993,224858516987944),(994,119853948723275),(995,14508844000472858901004302),(996,1080990919330029743),(997,2213825479221526577166),(998,13023964328121953124411),(999,1013428124329910414),(1001,932341340871843994),(1002,3514721),(1003,34155733468823775514845216),(1006,2213825487468333629454),(1008,1657386792527921199),(1009,1657386792527724591),(1010,37782879903088132489469969),(1011,1342132619454136363),(1013,3383643),(1015,2842939),(1016,3416379),(1017,2580767),(1018,896306371543924372040243961903),(1027,113810192195741),(1031,123709622239385),(1033,1843324),(1034,932341340938920081),(1036,1139513522344231071),(1037,96217939001494),(1040,3383631),(1041,279803768576604378913216659487),(1042,3416411),(1043,23879015370789649801011222),(1045,123155906789409),(1049,1040443126635159694),(1053,2066251526631850164238),(1055,3481969),(1056,129206173802669),(1058,1080987070167130256),(1059,3383659),(1061,2066251534878657216526),(1062,9298154412583192723617),(1063,4612208486565724749856),(1065,102816753819802),(1066,4169432579003828789280),(1069,2213825487468602064910),(1070,76170591763467142023053466),(1072,1067476819429982364),(1074,132505379938511),(1076,15772434587),(1078,15772434575),(1081,96218408771726),(1082,10469482555),(1085,1035946125889749142),(1086,972895730905194646),(1089,13577366650333239574575),(1091,1013431426891849943),(1093,15033565217),(1095,88521356574736),(1097,131953543487632),(1099,100615380688935),(1100,12416557208),(1101,43525941701110664744362016),(1104,129204361674911),(1112,123705729695889),(1113,1103503417425625244),(1119,118211594494102),(1122,37783211921946417352228890),(1127,1441220603993653277),(1128,986391685037965471),(1129,114363102126230),(1132,32342381650910976496230442),(1135,29319698112917294823981070),(1137,10551803340134145040406),(1138,1040449725517127830),(1140,13960339611),(1141,12987070831177367224352),(1143,932332544308986001),(1144,2914833288017047978015),(1145,29319698112917294823981078),(1148,1085494518957400233),(1152,129207382007967),(1158,13577312604388260962351),(1160,1080990369439998064),(1164,1950084479322415121),(1168,1753203),(1169,32342344752912628957028366),(1176,129205234262175),(1177,15839617250),(1179,10604445729),(1181,827009236169709322316370542671),(1182,109962371203209),(1184,29319845682389375690997777),(1185,96722773211589328304013344),(1188,842273747780182166),(1193,4612208486017445355549),(1194,91268995489841),(1197,940939013525403965817992208413),(1198,2213861508018545573910),(1199,9298240006267967611082),(1202,123155906756641),(1203,118207567044691),(1204,12765709898993713274909),(1205,3579082729847909646365),(1206,842273747042107549),(1208,93469629595694),(1212,15771983918),(1219,120960977158287),(1221,129207382007965),(1225,10671480878),(1226,37783211944482009621430304),(1227,93468018745393),(1229,129207382007995),(1231,3579082729847842537501),(1235,129205234262173),(1237,1135000575055970365),(1240,1491059),(1242,121510733349021),(1248,1441220604195176480),(1249,1441220604195110944),(1253,37782510941183409924735008),(1254,109411734719749163661615131),(1257,1945599024791339022),(1258,932332544577454225),(1262,34156139337730741036646417),(1263,986399382491603098),(1265,1288112508703596558),(1271,1288114707726852110),(1274,113810125045910),(1275,968387731620356250),(1279,129206576603278),(1286,1950091627691507735),(1293,824246703410585742),(1294,16108011617),(1299,1085494518219399313),(1301,1711489362825216060),(1306,103916399558813),(1307,1441220603993825312),(1308,213308745850927),(1311,3579078226248215167005),(1312,1441184319908610073),(1313,222104838873135),(1315,102816485294234),(1318,37782510941178462122401809),(1326,94909975052723711884099631),(1331,2213875027614258954266),(1339,1040455772025569454),(1344,32644945066125572801159182),(1347,1040449725651321031),(1348,8523413693780991590574),(1351,164380478373928),(1352,72543814313632103021019278),(1360,1139531115805270173),(1361,1013428125940572305),(1362,16108011744),(1363,129208053096635),(1364,129207784546474),(1365,13577312602188029493265),(1366,12987070831177165439005),(1367,1085496717980573866),(1369,986391134678106271),(1386,129204428857489),(1390,12987016787981905813536),(1391,12416573609),(1403,123159664853081),(1408,132503030833198),(1409,3874275668825586860072),(1410,3874275668825586860071),(1412,12987016787981637378080),(1414,4612208486565456117789),(1420,824246703410593945),(1422,1013406134097330321),(1424,1058472370632253582),(1427,968375087236792473),(1431,119857237434461),(1437,129207314825403),(1443,197919140020263),(1447,8523238036351483216022),(1452,128655343083563),(1453,1085494516071653521),(1457,1630414672786972714),(1458,100615985537177),(1460,139103993290895),(1462,1441214007192444960),(1463,23878056036510077672480790),(1465,1085494516071407662),(1468,1824026575072108616),(1476,1360149213027319846),(1479,15032655903),(1482,15033679905),(1485,95662813470735),(1486,12765583798204147130397),(1489,123705729720470),(1492,3283907800872843280408),(1494,11142306355109513519118),(1496,1360130521329647633),(1503,96768164479022),(1508,12215058489),(1510,10551893420373096783894),(1512,824254950418817166),(1514,2914855805465093472273),(1520,3579078221848289452046),(1530,4612122918723365871656),(1538,128655344123947),(1554,138548934877277),(1559,106394770266998495117058080),(1569,129207784521915),(1576,120407261962385),(1578,1040449725315408022),(1580,53198934889711963091353740),(1581,118209782218911),(1582,113259361722383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122204fc5690009 0x9f4223895f01a2 0xb404f8567057a 0x9c13e8001000a) (w 0x4013827d00da 0x2e3c002c0010082 0x1ae4226898a804f 0x40028133004e)) (q (w 0x9e3268920800b 0x2312016c2c9089e 0x33c28a810f180a 0x4643a086b901ae) (w 0x1bec01686fd00db 0xb621880050002 0x7cc30e84a71735 0x1ca435c82f5019e))) (q (q (w 0x1d0204fc9210e12 0x1ae41be844f093a 0x1cf404f87290e72 0xb2401686fb0e12) (w 0x26c40008431000a 0x141648026805b 0xc9c25386da804f 0x1ca439c874105ea)) (q (w 0x1bec16489210e7a 0x115c4da80271362 0x2e540028001005a 0x309439440278232) (w 0x1bec2b286fd00da 0x193427a402d800a 0x64412e406d85ce 0xb449080e90856)))) (q (q (q (w 0x40368001004e 0x26c401380050592 0x187401f88e2804f 0x119c2f487550bba) (w 0xb637d80cf0572 0x86c03187650401 0x1ca439e8c050092 0xfe36d87090df6)) (q (w 0x14164849100e6 0x9e08989b1004e 0x9e01380410001 0x93a036c64f1241) (w 0x1c2434a83c906fe 0x153c21f82e2813f 0x19e42dc85f716f2 0xdd410a80830c72))) (q (q (w 0x124127885b06f2 0x27c5ad86db180a 0x82c2b287410576 0x1ca437d84910e2a) (w 0xf5204fc70904de 0x33c15c861d0fe6 0x32400840c18df6 0x1bec5ad86950792)) (q (w 0xec1ac40118e12 0x12cc4da868305d6 0xdcc26c83210a1e 0x192c0e484c70996) (w 0x84c10a80830c72 0x30442d86950d72 0x1b6c602804917aa 0x15943a082bb0022))))) (q (q (q (q (w 0x9bc39c87290df6 0x2e54242809f0e12 0x400280270232 0x17fc2fe81428077) (w 0x3161f183fb08e2 0x132c1e383210f55 0x18f4125848702f2 0x10c45bc857b02ba)) (q (w 0x1bc23a878f0d4e 0x19c1b98379018a 0x20c31c864b0392 0x216c35c8215042e) (w 0x2f5402486950182 0x4415d86db180a 0x1bec24885650e82 0x23e4384826f0e72))) (q (q (w 0x4013809f0076 0x143948119172a 0xee027808e8023 0x2bdc056869502ba) (w 0x13e38a811907c6 0x10b423383211399 0x18bc0658771108e 0x13c58481ad0c72)) (q (w 0x1f2422b84850e86 0xfc01686b90ad6 0x124438480110e7a 0x4645ca80270002) (w 0x1439c87290df6 0x1baa008c0010082 0x18e201fc0110112 0xfe458488f3141a)))) (q (q (q (w 0xae424e87410316 0x1bac37d86b9019e 0x1d02027c7a906fa 0x10c422b8add0f9a) (w 0x1bec3d4804f0e86 0x1cf438487390e52 0x2e540138001007e 0x10400880050232)) (q (w 0x3c42d40118002 0x1b6c60280490436 0x1bec2b4873d00e6 0x1400882c90e12) (w 0x9e2b48010801f 0x1a8a01fc5670021 0x13e2238449110e 0x1a540b0803b010d))) (q (q (w 0x17b43b2883f0f82 0x119c26d86b90bd2 0x1d0415d8739005a 0xa9438486fb0e7a) (w 0x440028027007e 0x3e08c8001001e 0x86c54085190bbd 0xec26d86db0092)) (q (w 0x1cf434a87390576 0x4643a087090df6 0x54097813b089a 0x3c22f85670ad2) (w 0x1408c80010022 0x26c4002c0010082 0x27440785f0801f 0x32c05b811b012e)))))) (q (q (q (q (q (w 0x1bec375804f00c2 0x3c00280110f52 0x163c34c40018002 0x1404a8000801f) (w 0x1d4a002c63b0003 0x4600087410456 0xf2436d822d15a9 0x15a439481350092)) (q (w 0x9e1ad871f0a92 0x93410f82210375 0x17a40e589c316da 0x97c2d387550fe2) (w 0x36415d87110ece 0x98c0b08110805b 0x25a429986b904c2 0x73c0bc83ad132e))) (q (q (w 0x2045e8887b0c4e 0x1e7c01e86db0386 0xb404b84eb023a 0x1cf411386ad0d2a) (w 0x12f40008119004e 0x1c7c06c80110576 0x141ad80090df6 0x270c03f80c2804f)) (q (w 0x17a40e582a31382 0xaec2d387550fe2 0xdcc474403b81b2 0xb4c025863108ee) (w 0x1c7c2a487290f7e 0x1bec15d8569007f 0x1be30f89fe809f 0xec08e803d007e)))) (q (q (q (w 0x13c39e802d012e 0x1425e80270e12 0x1c7c06c875304de 0x400886fb0576) (w 0xa013c0010ea2 0x9c00086fb0232 0x1d4c0008751000a 0xcf40ef40038002)) (q (w 0xef403086b908a2 0x33c3a880cb0416 0xc00285490002 0x62013c0110df6) (w 0x270c126819703aa 0x1fc42f4862f0542 0x257412f85a70eaa 0x21ea016c2bb0236))) (q (q (w 0x9bc1ad802d012e 0x104384402d8416 0x28ac391402d805a 0xe8c13a848b0a5a) (w 0x1fc433982a1046e 0xd6c43d403b8416 0xfc0078708807f 0x46c04b85f1110e)) (q (w 0xb4394803b0b4e 0x9c3a8820b0576 0x4400280010df6 0xe00087530006) (w 0x18bc20e896711d5 0x10dc2d38755104a 0x103c43e82ea800b 0x82c45f865e801f))))) (q (q (q (q (w 0x5400087508023 0x543a840018006 0x18e42d783a68007 0x10b2013c62f1042) (w 0x3a40c8402d92be 0xfe06284748077 0x254c21e85150c6d 0xfd41d88a86809f)) (q (w 0x1292039c40f07e6 0x2aac1f2817b0952 0x1a4007407f8406 0x3e17582f1081e) (w 0x9ec19583510d31 0x8740228bac80d3 0x5a43994083896e 0x17c138408787f2))) (q (q (w 0x21c57b40898db6 0x1d044ad871e810f 0x60436d408f8df6 0x2b60c386da813f) (w 0x1b6a029c0530db5 0x228436d405f80be 0x3060fd84f6816f 0x2a22061c1fb14ed)) (q (w 0x2b7c36d40c583f6 0x33e2ed86da8193 0x1b6a068cb1d0db5 0x12ac36d40d58f92) (w 0x36625686da81af 0x1b6a074c4cd0db5 0x7ec0bb40f78fa6 0x42e40a86da81ff)))) (q (q (q (w 0x1b6a086c5b10db5 0x7ec334410f828e 0x46e0fd855c8223 0x1b6a090c16f0db5) (w 0xc436d412382ae 0x45e08b86da8063 0x1b6a092c81b0db5 0x1be436d41338382)) (q (w 0x4de43986da826b 0x1b6a09dc1fb03f1 0x69436d405980b2 0x4fe41986da827b) (w 0x1b6a02ec05d0db5 0x15c36d414388fe 0x51e02d8b2080af 0x3a027c513009d))) (q (q (w 0x1f54617400f8ec6 0x3bc01641498bde 0xb04183402d867a 0x406d414f89b6) (w 0x17c09b80ce82af 0x600086d0819f 0x17c4d8810f03dd 0x55c375410f8002)) (q (w 0xa7c23c86f282bb 0x17a42f785dd0faa 0x45411b82b305ba 0x211409e809300ea) (w 0x1ac0b58a911126 0x3dc1098af706e6 0x2ac0d9801d0726 0x4dc09f8bbf0162))))))) (q (q (q (q (q (q (w 0x57405681ef018e 0x1ae552800100be 0x20aa03ac1330219 0x5409787b100ae) (w 0x3da00ac1570dd6 0x5402bc993026e 0x4bc3758aa5015a 0x234a00ac15700d6)) (q (w 0x43a880b10c3e 0x1ae00a815d0c76 0x3da046c2c90119 0x25c409b83930902) (w 0x574056800100be 0x1d200ac06b002a 0x5406c81791602 0x4d4085816a80d7))) (q (q (w 0x2c43da86210256 0x10403581a900be 0x5406b848b0ad2 0x1ae0ae863b0002) (w 0xb240b84075821e 0x1ac0ae80ad00ea 0x17bc21886ec80eb 0x2bdc04482df0122)) (q (w 0x2ac10988650506 0x4f43a6801d01ee 0x33c5df813f06da 0x402f8971026e) (w 0x45c14580ad00ba 0x57400a806b00ea 0x2b402b8000802b 0x54375812f00d6)))) (q (q (q (w 0x2c4037401582ae 0x40238729028e 0x402d863b0ea6 0x38443a8a6680af) (w 0x6e405889f50196 0x1cf437d87510436 0x15c3a987390002 0x5aa02bc003002a)) (q (w 0x4ac1cc838b001e 0x16c46980e10ad2 0x18ec3a880b113ea 0x3e000875300ae) (w 0x544d8813b0f51 0x21a44fa4057801e 0x15ac18d86590052 0x400784bd04fa))) (q (q (w 0x1aa41eb86948053 0x2c401e805507f2 0x86c39481e502d2 0x15c014873d1242) (w 0xa6000800f002a 0x3c02dc0b118a9 0x63c0e9405d8002 0x174490405f801e)) (q (w 0xa6014805700be 0x24840588041065d 0x15e000815d001e 0x1a541c38b650179) (w 0xf7c04380ab11de 0x1cf4020871f0922 0x57402d87290e2a 0x13f202ec00f0002))))) (q (q (q (q (w 0x1dc42e987971482 0x11a44ee863909be 0x2d944ea86a70d2a 0x28fc35c821b01c2) (w 0x86c020871f00ba 0x1ca424881570e7a 0x1ce400a8b590df6 0xa4007800102ba)) (q (w 0x29743f7878280bb 0x541ef808716ca 0x17e000800f0922 0x272c035c0dd0c71) (w 0x1c7c15d805f11d6 0x1742b280410e82 0x1c5439486fb16b2 0xa40ae805700b6))) (q (q (w 0x4007801502ae 0x24840c781a28053 0x3e014800f031a 0xdcc4238b6306d9) (w 0x216c33185e9007a 0x1d0415d84db1386 0x1ce439e821b0ace 0x1bec0078b590ad2)) (q (w 0x68a007c0150052 0x286c35340158226 0x1ae40a2814100aa 0x1bac0978001100e) (w 0x11d2007c157001e 0x94c0a7402984b2 0x15e05888e480ab 0xb3c05880ef0249)))) (q (q (q (w 0x3c0588523015a 0x16e000815d1242 0x1760778b690f69 0x148c0df849f0cdd) (w 0x5742b5805d0162 0x5ec291405d8002 0x1d9402e8b591712 0x14ec37d821b00c6)) (q (w 0x3c02d87090c76 0x1760ae80010162 0x274a02fc50d1275 0x174490406f8d52) (w 0x13436c86a880bb 0x1cf203ac0b1007a 0x4d202ec72900ba 0x264c0f740878162))) (q (q (w 0x24605880470113 0x572049c20b10f5 0x1d44048c0010122 0x10c44cf86fa817b) (w 0x33e550842d0d72 0x2c2439c81af0c5d 0xffc06787090e3e 0x4dc4aa80ab0366)) (q (w 0x264c0f780c7027e 0x24438a80d5090a 0x5740508001015a 0x15ac007805d017a) (w 0x24e05880928123 0x215205ec00f0e11 0x1c5c48037032a 0x2d6403185c30eca)))))) (q (q (q (q (q (w 0x2f41be86fb0a8e 0x86c0ae80b1017e 0x24402e800102ae 0x1e1ee8a1d0922) (w 0x14e201bc04d0259 0x4ac096888f0196 0x17743d78bb1007a 0x2d6439c80630eca)) (q (w 0x28c28840c78436 0x1d94063800f0ad6 0x124402e86fb00c6 0x57405e80010436) (w 0x18e0488a1d000e 0x6cc0dc81f50e71 0x94c15b84d909fa 0x174c41f8b6d121a))) (q (q (w 0x1bec31c86330ee2 0x2ac1ff87d71612 0x55c0ae80bd00c6 0x2874248805d0002) (w 0x24410d80070e2a 0x3bc01b40078e7a 0x1e0038728806f 0x86c4e186430fe9)) (q (w 0x55c04986ea80bb 0x431d8751001e 0x2460aa812080c7 0x40414288930531) (w 0x3a416587cf013e 0x21ec4c980b712f2 0x2c4068800f0ace 0x1ce444d88128127)))) (q (q (q (w 0x2c40688093013f 0x1c243a8873d0df6 0x18ec003800f0ea6 0x56c62840938002) (w 0x101c245839e8147 0x82c05885f10022 0x1c0aa8c5a8023 0x2de00087530ea2)) (q (w 0x1f72041c0830d29 0x1c6402282a1112e 0x1d942ee80830d1e 0x2dc43a8b6d0bd2) (w 0x2c4008821b1546 0x1d44384873d0df6 0x24c00780070c76 0x4da008c7530002))) (q (q (w 0x1c091805380a6 0x286a041c011015a 0x2de0cd80938042 0x159c01640c782b2) (w 0x44003827d0346 0xae40698102805b 0x1bec35c80590162 0x244008808d1242)) (q (w 0x60a02cc0070002 0x1bec34a87410702 0x16405085670e12 0x1c007815d0106) (w 0x16639e80010022 0x28c0a9808f0d71 0x1a5462e807e8107 0x1fac339883f0106))))) (q (q (q (q (w 0x17b43b285dd1042 0x1d044e185e90bd6 0x3c384821b02ba 0xb42b386fb1242) (w 0x1c00880590002 0x1ce402e88128023 0x3c05187090e3e 0x1c02c80010df6)) (q (w 0x27c384402d8022 0x3c37d8011005a 0xc003c73d000e 0x5340498b188023) (w 0x4097866b005b 0x1660ab80070dd6 0x14e09180ad00a5 0x4402c80a30029))) (q (q (w 0x16200ac0070002 0x55c3758001018e 0x34c597811a80bb 0x159c37e87090e82) (w 0x5402e869d0d42 0x19ac02c80a300a6 0x1bac0088001001e 0x1a008c157000e)) (q (w 0x2da00ac0111116 0x1bac0008015025e 0x1a9a00ac00702ae 0x4400a86950296) (w 0x19c0424007800e 0x562b280068023 0xda029c0ab006d 0x44d889210162)))) (q (q (q (w 0x5ec058852280b3 0xaec10c87dd1242 0x1bec3a0869518ba 0x26c40038565001e) (w 0x16602d80590002 0x1c7c35c804f0705 0x19ac02c80070df6 0xdfc037404f8002)) (q (w 0x1ba022c0450432 0x8641bf81bf05da 0x1c2434a8c5d0162 0x16402d800f1242) (w 0x1ca402780011362 0x13e08980070ad2 0x202cc0b10bf1 0x21c000405b8cd6))) (q (q (w 0x1d04526871e80bb 0x3c38480150d2a 0x1d4402e866b0df6 0x1763a9800100c6) (w 0x23ac03d83790c05 0x3e45ce861308ee 0x2042d086270faa 0x1d0435c871f01a6)) (q (w 0x17443a80150e2e 0x1bec3a880b10e52 0x13c00780630e12 0x1c2b480010ea6) (w 0x2ac0b58142802b 0x40038b730112 0x21a419e885c80bb 0x13bc0d4817880c7)))))))) (q (q (q (q (q (q (q (w 0x23e443689330f6a 0x13c003827d092a 0xeb407a406f8002 0x14240b3837f0176) (w 0x32414c8695012e 0x45c5b980890e8e 0x40038015009e 0x2f540198b5880f7)) (q (w 0x1ec335869518ba 0x1ca4072817d15ee 0x1c5415d800f0e12 0x159417e87410df6) (w 0x5740038015009e 0x18ac03140338002 0x25aa031c56504fa 0x14c57b8aad00d6))) (q (q (w 0x18c5ac8bd50d2a 0xcc02e86b9184a 0x1c243a086fb0576 0x3c0ab82fd0e52) (w 0x1c00a804f0aca 0x8fa019c00102ba 0x1c7c37d869506fe 0xa2c39487090e82)) (q (w 0x13c2b2800f022e 0xcc02d8007002a 0x293437d404f82ba 0x1d0438f86950e52) (w 0x16c027800f0e12 0x3e01980070aca 0x1bec57b8a3f0d71 0x2ac05882130e3e)))) (q (q (q (w 0x2b404485d50e52 0x34c08d404f8002 0x1bc05e86fb0e3e 0x3c37e8717009e) (w 0x540ae85650066 0x3e0038569000e 0xb4007805b1115 0x3c3758001025e)) (q (w 0x6003856902ae 0x2a9c00040078536 0x5611e8000801f 0x2016c1c70001) (w 0x3cc000403383a2 0x14e0758000809f 0x202dc0f10001 0x39c000405d81da))) (q (q (w 0x1ae071800080c7 0x2037c2af0001 0xac4000407b859a 0x20600381bc80ff) (w 0x2041c00701bd 0x71400040858486 0x2262148000810f 0x2046c4730001)) (q (w 0x269c000408f9336 0x24e06080008123 0x204fc8530001 0x163400040a18a6a) (w 0x2b659d80008147 0x205bc5850001 0x16dc00040bb8b2a 0x3062e38000817b))))) (q (q (q (q (w 0x2063cb4f0001 0x1a6c00040c9845e 0x34632b8000819f 0x2069cc430001) (w 0x1aec00040d58d7a 0x366333800081af 0x206ec6f70001 0x28d400040df9032)) (q (w 0x38e371800081c3 0x3ea072c2470001 0x25b400040e7800e 0x3ae498800081d3) (w 0x2076c19f0001 0x73400040ef858e 0x3ce4a4800081e3 0x207ac8d10001))) (q (q (w 0x7ac00040f78222 0x3ee174800081f3 0x2080c75f0001 0x19f4000410389fe) (w 0x43652380008217 0x2018c0310001 0xc44000410f9566 0x1e00387e68223)) (q (w 0x208ac26b0001 0x13243a040018476 0x1f1439c41178e72 0x53208bc1170e12) (w 0x10dc16a401f803e 0x76454780068237 0x12a43b2879a800f 0x86c3cb88550bd2)))) (q (q (q (w 0x48e22980728243 0x202003c007060d 0x17042e4817f02da 0x49611985cb0aee) (w 0x23a095c1b70409 0xdf40138add0862 0x33417f8604804f 0x409186b9082a)) (q (w 0x237c00683210196 0xfac34f86e51046 0x4c41d8802707f2 0x1c54248803106fa) (w 0x1c2439480310092 0x242000c53d0e7a 0x1c7c5f086b900f6 0xc4384804906fa))) (q (q (w 0x15ac39e80010e52 0x61401681788003 0xa14144807f013e 0xb040c98006804f) (w 0x2dbc33f883b057e 0x86c0eb865b0f96 0x2c09240078092 0x1243ba884b00fa)) (q (w 0xb0c35c40918436 0x5ec0c287dd01d2 0x25c048828b050e 0x9bc10d8741000e) (w 0x1240198491097a 0x159c01887090e7a 0x18ec36889b10002 0x6641848b028003)))))) (q (q (q (q (q (w 0x1f8c28183c509ba 0x196c090847908ee 0x1ca40eb837d0c72 0x124410d80490e72) (w 0x4018863b0e12 0x1542e540078e7a 0x3a202ac21b0fba 0x1aa2048c42d0056)) (q (w 0x153204fc5af13c6 0x2c14320852f0f86 0xdec1bb8b47032a 0x136c44180550fc2) (w 0x19e439c85670e82 0x86c024809f0cb6 0xc44d884910e12 0x1cf431d80070002))) (q (q (w 0x2d40a840018da2 0x18bc0088215042e 0x5fc09540078bd2 0x15610b8a390b7a) (w 0x1dc402a828f146d 0x26c04c80110c72 0x1d5408e8bcd00fa 0x1c3b28049000e)) (q (w 0x1561bc8ba88023 0x233a04cc5771485 0x309435c82570526 0x3cc0bc80c90137) (w 0x1a5435381b1015e 0x85410c8217000e 0x15943a0892104de 0x1d542f485a70ce6)))) (q (q (q (w 0xb040c98018816b 0xb74101801984a6 0x17a431780b505be 0x9bc2d587550b9e) (w 0x81205ac5650e82 0x2642e2800b0102 0x2e10a807d1472 0x206218808f0f7d)) (q (w 0x31c143849f0615 0x213c1fc828b07ea 0x23e29882bf132a 0xde42a5852f0809) (w 0x19c23b847509ce 0x1d9433987d5000e 0x2c30085cd0ba2 0x2e10a82171486))) (q (q (w 0x1bc19082b30085 0xfd4176803306c6 0x18e433c847507f2 0x23c005809f0c22) (w 0x47404b80cb0102 0x13ec25e80b5179a 0x248429e80310092 0x2e2b287410e52)) (q (w 0xc8419289df0e3d 0x1ae41fa82ed104e 0xa4c3c788cf07f2 0x1d5431785e90af6) (w 0xe2021c049023e 0x10c461287bf130e 0x10c125825702f2 0x169c33987410e52))))) (q (q (q (q (w 0x12408f87550bd2 0x1c7a01cc6a70062 0xe40658005009e 0x4434a86a7015e) (w 0x9bc10a8219042e 0x15943a087290922 0xb2432688f90e72 0x26c449080010016)) (q (w 0xe60188049023e 0x2dbc3e580191075 0x47c3aa862f0072 0x1ca4018804904de) (w 0x26c400085650e82 0x10dc22180828033 0x167c04580fc8073 0x2c3401785eb0a5e))) (q (q (w 0x20c1a089ab119e 0x32c20b807301b2 0x20841fc811a805f 0x12419283630482) (w 0x3cc04381788087 0xe4021871f005e 0x165c2cd80a9001a 0x290c14985870b22)) (q (w 0x85c10c8215012e 0x1d0424880110d4e 0x1f4018826f0e72 0x309404887be801b) (w 0xd8a017c7290862 0xbb4102851b0986 0xfcc1fa817b075a 0x174c410865d050e)))) (q (q (q (w 0x19c4145824d07f2 0x153c42789950cf2 0x3429882bf005e 0x1ca401880490196) (w 0x3604b87390e82 0x17a4039803b0135 0x169c3aa871f0ce6 0x1a9c006811d000a)) (q (w 0x9bc10a82170022 0x1ca401880490922 0x3604b87390e82 0x1ae4161865110b5) (w 0xd8c38f832113be 0xfe41fa82ed0086 0x1d04394802f08ea 0x27c33c86390c22))) (q (q (w 0x1438f40118092 0x44065804f023a 0x193400c8097001a 0x2c164873911f2) (w 0x14f449087290e82 0x1244d880010aca 0x1c2400085690062 0x1fa000c6d10c76)) (q (w 0x1a52002c42f0056 0xfe431c846900a2 0x86c0f28169013e 0x1cf40ed89210e52) (w 0x2e4d880010062 0x2c01e81e51241 0xb24036400b8002 0x34a005c0010016))))))) (q (q (q (q (q (q (w 0x2c31d400d8676 0x1c7c47587408017 0x289c34a40118e52 0x4431c89190033) (w 0x24840b483f90aca 0x2c01880410ad2 0x44c368863b0002 0x44fb89208003)) (q (w 0x1ca41be805e8017 0x1d438486110c72 0xc449080b10f6a 0xbe39e89b10002) (w 0x248402b870d02d1 0x401780410c76 0x44c000805d1362 0x4bc58c801e805f))) (q (q (w 0xee07280008073 0xcf448088411099 0x49c01380150222 0x42b2800f0162) (w 0x3e49089b1005e 0xa1c145814905b5 0x21b4075849f0566 0x2c43da81bf009a)) (q (w 0x2484000804b0aca 0x1ca400789b1005e 0x562b2802e801f 0x130435486790aa1) (w 0x1ce44a0821917aa 0x1ca438486950e82 0x44406e82b30862 0x1ed401b803d004a)))) (q (q (q (w 0xc400a89210162 0x3e00789b10002 0x1ca438480450d29 0x2c40df804d05da) (w 0x3c00080310f6a 0x2482007c9211362 0x26c400080158162 0x174007800113ea)) (q (w 0x1352007c1130002 0x3ac012810d10c2 0x401d87b50066 0xea013c921001e) (w 0x40138ba3002a 0x68438f4015801e 0x1a54384873d0e72 0xb842b280750c22))) (q (q (w 0x963da8025009a 0x1a5439e84db0f81 0x196c39c87410e12 0x2264051402780ea) (w 0x5ec47c8289050e 0x86416187dd0c76 0x9c34a87410d72 0x2e8c01e804d004a)) (q (w 0x248416480b10f6a 0x400780151362 0x3141f040258062 0x9400a82c90062) (w 0x2e012800b1242 0x2c0ac8079024d 0x174089800f0002 0xbd406140018002))))) (q (q (q (q (w 0x2e000803104fa 0x43a980b3017d 0x407d400f8f52 0x33c0248012802b) (w 0xc410d86d101ee 0x259439e800101da 0x25c06580f08027 0x3b40188bcd023a)) (q (w 0x3b401880490002 0x159c00940258002 0x4e0078565002a 0x9a42698aaf02f1) (w 0x2ec0678033030a 0x413e80b70142 0x8140d98114804f 0x5d40b9817b05ae))) (q (q (w 0x404980bb019e 0xacc067402f8062 0x17a4017828b05b6 0x942d587550b9e) (w 0xc400080ed0092 0x259401bc6d1004e 0x1cf201dc013001e 0x17a4017828b0f2e)) (q (w 0x942d587550b9e 0x407680310092 0x15a400980270da2 0x9c001800f0076) (w 0x1baa001c013001e 0x1c2439e8031055a 0x4e2007c9650aca 0x23c435380070eaa)))) (q (q (q (w 0x1ca43a086eb0092 0x3c4b287090062 0xab410340078da2 0x1c38486eb0062) (w 0x2ea003c6d1012a 0x1e5c101828b02f6 0x3e00080310436 0x1d542e785e90e92)) (q (w 0xc401280490b56 0x2594000800701da 0x316434540138da2 0x13c00d80210dd2) (w 0x1ae40d980d50196 0x5ec070820502ca 0x84c10c80bb017a 0xacc16d82dd0516))) (q (q (w 0x169c3a08085019e 0x16ac2e787550bd2 0x3b40188049004a 0x4c00189650002) (w 0xa92001c6d1000e 0x17a400740138002 0x1242d587550b9e 0x40768031004a)) (q (w 0xc49b8207001f 0x42c001c6d1000e 0x404280d6800f 0x8610580ac8037) (w 0xee37580650005 0xf639487d70e79 0x2bdc0c280bb0516 0xc400080ed01be)))))) (q (q (q (q (q (w 0x3fc00b80708083 0xb5c172835102ea 0x2dc245804108da 0xed4082816b1166) (w 0x7400280dd0252 0x2240f4802b0046 0x43c07a803900b2 0x214001803100b6)) (q (w 0xa00bc0010076 0x401d808501ae 0x4003803a8083 0xf657b803c800f) (w 0x2ec067818501dd 0x40c245803d0516 0x3b40188041000e 0x15ac00b80010076))) (q (q (w 0x5340358038800f 0x1e01d8003000e 0x147a00bc0010215 0x24f4038817b0426) (w 0x34417283510506 0x4a4082846d02d6 0x7415983b501ba 0x140d9802b0046)) (q (w 0x21402d810f01ea 0x1c2b280310002 0x1ce2002c0030076 0x3041d6871f11b2) (w 0x38c06881b304d2 0x1214076808501aa 0x438b805d0206 0x2f5434a4017802e)))) (q (q (q (w 0x38c0d982b3003b 0x5c03581150cd6 0x3b4001801b000a 0xec00385650062) (w 0x16001801f0002 0x6cc15988b10039 0x407680d501c6 0xec001805d0062)) (q (w 0x41c06a4005800a 0x14097805d0002 0x11e2001c0030076 0x1ca42f787d5014a) (w 0xbdc018873d0f2e 0x3b45e4816907f2 0x16000800306b6 0x1410d8497066d))) (q (q (w 0xd6c0768bc90e7a 0x6400180310002 0x1ea40188bc90686 0xc000835b01da) (w 0x1404e86ea800b 0xc000835b01da 0xd6c07687530da2 0x3b404a80010006)) (q (w 0x16000800306b6 0xd6c07680db0dd5 0x1408c80010006 0x1ea400080208007) (w 0x20ea002c0010202 0x2aa2003c7c704e6 0x123c00582eb0066 0x209a005c00104fa))))) (q (q (q (q (w 0x10dc3c040178642 0x2c04b87090e82 0x1cf438f80bf0276 0xc436887a90e52) (w 0x163a980050002 0x244400780470d91 0x162b58005002a 0x30c176801701a5)) (q (w 0x1ea438480bf012e 0x34000827d0062 0x1b443a9800104fa 0xb427789428017) (w 0xa5c14a817901f2 0x173c2f4802f0516 0x9402485ab0eaa 0x9c07680030062))) (q (q (w 0x2c00280010aca 0x2c01b85670da2 0x452005c095000b 0x117c00580010066) (w 0x17e438a4005800a 0x1a005c097014e 0x1c240848007867e 0x1ea439e82ad0436)) (q (w 0x3637580310006 0x27bc00540158aca 0x10c426c80288017 0x19cc24d80610a1e) (w 0x5e3aa862f0b4e 0xb0c55681dd119d 0x32c02986b9184a 0x167c2f4862f002e)))) (q (q (q (w 0x84c3a085a70eaa 0x2c5e6401786e6 0x93c1ba8379002e 0x1ca438488f10092) (w 0x82c00680150062 0x1a4207400b8002 0xc000800b02d2 0x152005c6eb0f52)) (q (w 0xd7c00880670786 0x2094306862f0836 0x10dc2d385ab0eaa 0xe7403b840e8023) (w 0x2f3404b87630482 0x1ae434a80cb0022 0x248c3f286230426 0xc402488f1064a))) (q (q (w 0xf7400180b90002 0x10241824011886e 0x44384816905ee 0x1ca439c871f0e82) (w 0x340008003033a 0x1ea400280150016 0x2e36887530dd6 0x36005800f0e91)) (q (w 0x460d9804f01a9 0xc05782ab0119 0xfa00ac001010a 0xb7c16d821717ea) (w 0x5ec0088204802f 0xde400b828b0176 0x1ca403387150392 0x18bc2f485af002a))))))))) (q (q (q (q (w 0x942d585cf0eaa 0xc400080ed0092 0x5607387148023 0xa2c031875905b5) (w 0xc0578b2701e2 0x1c7a00bc001010a 0x1d040088017002a 0x943aa85e9001a)) (q (w 0x2e368800b000a 0x1ec067400d812a 0x4005845f001a 0x414b80bc8023) (w 0x1400680158006 0x38406740118022 0x4006800b08be 0x362b3800b8022))) (q (q (w 0x1ea2003c6d9000d 0x1822008c00b0026 0x1c7c3a087090092 0x1cf41b9821b0e72) (w 0xc40b185690906 0x5a4004800d000a 0x440058003081a 0x15a400340098002)) (q (w 0x5a400486c30dd6 0x2c0018031081a 0x25436887530f52 0x1c007873c800f) (w 0x14c07080e28013 0x45c2b78200801b 0x6cc006873d0436 0x117c2b38115002a)))) (q (w 0x2c1ad85690012 0x3b40188049000a 0x163688001000e 0x1740784007806a) (w 0x400280070156 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h60 h69 h96 h97 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1153 u31 31) u55 55),Z2236,Z3642⟩,⟨(R u1 Z421 1),Z1381,(R u128 Z2481 128),Z3897⟩,⟨Z707,(R u34 Z1801 34),(R (R Z2883 u55 55) u64 64),Z4105⟩,⟨Z948,Z2021,Z3339,Z948⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u32 Z1200 32),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨Z751,Z1852,Z2948,Z4132⟩,⟨(R u82 Z999 82),Z2055,Z3456,(R u82 Z999 82)⟩⟩,⟨⟨Z308,Z1268,Z2343,Z3800⟩,⟨Z612,(R u32 Z1515 32),Z2710,Z3965⟩,⟨(R u32 Z789 32),Z1905,(R u63 (R u59 Z3035 59) 63),(R (R Z4167 u60 60) u124 124)⟩,⟨(R u69 Z1052 69),Z2117,Z3505,(R u69 Z1052 69)⟩⟩,⟨⟨Z377,(R u82 Z1325 82),Z2375,Z3849⟩,⟨(R u69 Z646 69),(R (R u32 Z1632 32) u64 64),Z2761,Z4040⟩,⟨Z818,(R (R Z1983 u47 47) u55 55),Z3223,Z818⟩,⟨(R u18 Z1093 18),(R u59 Z2178 59),Z3594,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),Z2253,Z3680⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),Z2525,Z3906⟩,⟨Z716,(R u34 Z1813 34),(R u128 Z2903 128),(R (R Z4112 u60 60) u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),Z2039,Z3382,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1214,(R Z2324 u111 111),Z3741⟩,⟨Z536,(R Z1494 u95 95),Z2647,Z3940⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1875 u5 5) u33 33),(R (R Z2961 u123 123) u125 125),(R (R Z4139 u60 60) u124 124)⟩,⟨(R u82 Z1009 82),Z2060,Z3463,(R u82 Z1009 82)⟩⟩,⟨⟨Z320,(R (R Z1286 u73 73) u81 81),Z2357,Z3808⟩,⟨Z617,Z1534,(R (R Z2724 u55 55) u61 61),Z3972⟩,⟨(R u32 Z793 32),(R u34 Z1922 34),Z3177,(R u32 Z793 32)⟩,⟨(R u69 Z1059 69),(R u34 Z2132 34),Z3524,(R u69 Z1059 69)⟩⟩,⟨⟨Z398,(R u82 Z1332 82),Z2379,Z3857⟩,⟨(R u69 Z653 69),(R u98 Z1739 98),(R Z2778 u50 50),Z4047⟩,⟨(R Z828 u96 96),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),(R Z828 u96 96)⟩,⟨(R u82 Z1107 82),(R Z2192 u47 47),Z3614,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2262,Z3688⟩,⟨Z504,(R u32 Z1411 32),Z2594,Z3913⟩,⟨Z720,(R u98 Z1828 98),Z2912,Z4120⟩,⟨(R u18 Z971 18),Z2043,Z3418,(R u18 Z971 18)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1227,Z2329,Z3759⟩,⟨Z557,(R (R Z1499 u95 95) u125 125),(R (R Z2671 u50 50) u60 60),Z3951⟩,⟨Z779,Z1886,Z2972,Z4155⟩,⟨Z1021,Z2091,Z3488,Z1021⟩⟩,⟨⟨(R u69 Z330 69),(R u18 Z1297 18),Z2362,Z3823⟩,⟨Z622,(R Z1548 u96 96),(R (R Z2747 u119 119) u125 125),(R (R Z3979 u60 60) u124 124)⟩,⟨Z804,(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),Z804⟩,⟨(R u69 Z1069 69),(R u98 Z2151 98),Z3542,(R u69 Z1069 69)⟩⟩,⟨⟨Z402,(R u59 Z1345 59),Z2446,Z3873⟩,⟨Z660,Z1777,Z2787,Z4055⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2010 u111 111) u119 119),Z3319,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3619,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1190 32),Z2285,Z3719⟩,⟨Z513,(R (R Z1446 u96 96) u124 124),(R u59 Z2614 59),Z3918⟩,⟨Z724,(R u98 Z1838 98),(R u59 Z2928 59),Z4127⟩,⟨(R u18 Z985 18),Z2047,Z3445,(R u18 Z985 18)⟩⟩,⟨⟨Z287,Z1242,Z2333,Z3764⟩,⟨Z565,(R u32 Z1503 32),(R (R Z2697 u114 114) u124 124),(R (R Z3959 u60 60) u124 124)⟩,⟨Z784,(R u69 Z1893 69),(R (R Z3017 u114 114) u124 124),(R (R Z4160 u60 60) u124 124)⟩,⟨Z1038,(R (R Z2112 u73 73) u97 97),Z3495,Z1038⟩⟩,⟨⟨(R u69 Z340 69),(R u18 Z1306 18),Z2368,Z3831⟩,⟨Z634,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2753,Z4030⟩,⟨Z810,Z1955,(R u128 Z3217 128),Z810⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3561,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z408 1),(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨Z694,(R (R Z1794 u67 67) u97 97),(R Z2805 u114 114),Z4061⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2016,Z3327,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,Z2223,Z3635,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1154 u31 31) u55 55),Z2241,Z3644⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),(R Z2483 u111 111),Z3900⟩,⟨Z712,(R u34 Z1802 34),(R (R Z2884 u55 55) u64 64),Z4108⟩,⟨Z950,Z2025,Z3341,Z950⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1202 32),Z2307,Z3735⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R Z771 u95 95),Z1854,Z2958,Z4135⟩,⟨(R u82 Z1000 82),Z2056,Z3458,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,Z1274,Z2345,Z3801⟩,⟨Z613,(R u32 Z1516 32),Z2719,Z3969⟩,⟨Z790,(R u34 Z1910 34),(R u63 (R u59 Z3036 59) 63),Z790⟩,⟨Z1053,(R u34 Z2119 34),Z3506,Z1053⟩⟩,⟨⟨Z378,(R u82 Z1328 82),Z2376,Z3854⟩,⟨Z647,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2762,Z4041⟩,⟨Z821,(R (R Z1984 u47 47) u55 55),(R Z3228 u125 125),Z821⟩,⟨(R u18 Z1094 18),(R u59 Z2180 59),Z3595,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),Z2254,Z3682⟩,⟨(R Z483 u2 2),Z1394,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3908⟩,⟨Z717,(R u34 Z1814 34),Z2904,Z4113⟩,⟨(R (R Z966 u67 67) u81 81),Z2040,Z3395,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1215,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),Z2653,Z3944⟩,⟨(R (R Z775 u95 95) u111 111),Z1880,(R (R Z2964 u123 123) u125 125),Z4140⟩,⟨(R u82 Z1010 82),Z2063,Z3464,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z323 u5 5),Z1288,Z2358,Z3809⟩,⟨Z618,Z1535,(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨(R u32 Z794 32),(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64),(R u32 Z794 32)⟩,⟨(R u69 Z1063 69),(R u34 Z2137 34),Z3536,(R u69 Z1063 69)⟩⟩,⟨⟨Z399,(R u82 Z1334 82),Z2380,Z3861⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,(R (R Z4048 u60 60) u124 124)⟩,⟨(R Z829 u96 96),(R Z2006 u111 111),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z829 u96 96)⟩,⟨(R u82 Z1108 82),Z2200,Z3615,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨Z187,Z1182,Z2267,Z3697⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1418 u60 60),(R u59 Z2602 59),Z3914⟩,⟨Z721,(R u98 Z1829 98),(R u59 Z2915 59),Z4121⟩,⟨(R u18 Z972 18),Z2044,Z3424,(R u18 Z972 18)⟩⟩,⟨⟨(R u69 Z275 69),(R Z1230 u96 96),Z2330,Z3761⟩,⟨(R (R Z559 u67 67) u73 73),Z1500,Z2679,Z3952⟩,⟨(R u32 Z780 32),(R u69 Z1887 69),(R (R Z2989 u50 50) u60 60),(R (R Z4156 u60 60) u124 124)⟩,⟨Z1023,Z2093,Z3489,Z1023⟩⟩,⟨⟨Z334,(R u18 Z1299 18),Z2363,Z3826⟩,⟨Z628,(R Z1549 u96 96),(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨Z805,(R u98 Z1943 98),(R u128 Z3214 128),Z805⟩,⟨(R Z1071 u81 81),(R u98 Z2152 98),Z3543,(R Z1071 u81 81)⟩⟩,⟨⟨Z403,(R u59 Z1350 59),(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨(R u69 Z664 69),Z1778,Z2788,Z4056⟩,⟨(R u82 Z906 82),Z2011,Z3321,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3620,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1191 32),(R (R Z2297 u47 47) u61 61),Z3724⟩,⟨Z517,Z1447,Z2623,Z3919⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),(R Z2937 u61 61),Z4128⟩,⟨(R u18 Z986 18),Z2052,Z3447,(R u18 Z986 18)⟩⟩,⟨⟨Z288,(R Z1259 u17 17),Z2335,Z3765⟩,⟨Z568,(R u32 Z1504 32),(R (R Z2699 u114 114) u124 124),Z3960⟩,⟨(R u32 Z785 32),(R u69 Z1894 69),(R u63 (R u59 Z3029 59) 63),Z4161⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2114 u73 73) u97 97),Z3496,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z341 69),(R u82 Z1316 82),Z2370,Z3832⟩,⟨Z637,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2755,(R (R Z4032 u60 60) u124 124)⟩,⟨Z812,Z1958,(R u128 Z3218 128),Z812⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),Z3582,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z415 1),(R u59 Z1361 59),(R u128 Z2473 128),Z3881⟩,⟨Z695,(R (R Z1795 u67 67) u97 97),Z2859,(R (R Z4063 u60 60) u124 124)⟩,⟨Z917,Z2017,Z3328,Z917⟩,⟨Z1129,Z2224,Z3637,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1155 u31 31) u55 55),(R Z2247 u60 60),Z3651⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),Z2488,Z3901⟩,⟨Z713,(R u34 Z1810 34),(R u128 Z2900 128),Z4109⟩,⟨Z952,Z2028,Z3375,Z952⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1211,Z2309,Z3738⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨(R Z772 u111 111),Z1866,(R (R Z2959 u123 123) u125 125),Z4136⟩,⟨(R u82 Z1007 82),Z2057,Z3460,(R u82 Z1007 82)⟩⟩,⟨⟨Z310,(R (R Z1282 u73 73) u81 81),Z2354,Z3803⟩,⟨Z614,Z1532,(R (R Z2721 u55 55) u61 61),Z3970⟩,⟨(R u32 Z791 32),(R u34 Z1917 34),(R u63 (R u59 Z3037 59) 63),(R u32 Z791 32)⟩,⟨(R u69 Z1057 69),(R u34 Z2128 34),Z3517,(R u69 Z1057 69)⟩⟩,⟨⟨Z379,(R u82 Z1329 82),Z2377,Z3855⟩,⟨Z648,(R u98 Z1735 98),Z2768,Z4044⟩,⟨(R Z826 u96 96),Z1985,(R u128 (R u127 Z3292 127) 128),(R Z826 u96 96)⟩,⟨(R u18 Z1095 18),(R u59 Z2186 59),Z3596,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),Z2256,Z3684⟩,⟨Z497,(R u32 Z1400 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909⟩,⟨Z718,(R u98 Z1826 98),(R u128 Z2905 128),Z4118⟩,⟨(R (R Z967 u67 67) u81 81),Z2041,Z3397,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z244 69),Z1218,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z545,(R (R Z1496 u95 95) u125 125),Z2654,Z3945⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,Z2965,Z4153⟩,⟨(R u82 Z1011 82),Z2064,Z3465,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z328 69),(R u18 Z1290 18),Z2359,Z3813⟩,⟨Z619,Z1536,Z2733,Z3976⟩,⟨(R u32 Z796 32),(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),(R u32 Z796 32)⟩,⟨Z1064,(R u98 Z2145 98),Z3538,Z1064⟩⟩,⟨⟨Z400,Z1337,Z2381,Z3866⟩,⟨(R u69 Z658 69),Z1746,Z2782,Z4053⟩,⟨(R u18 Z890 18),(R (R Z2008 u111 111) u119 119),Z3317,(R u18 Z890 18)⟩,⟨(R u82 Z1109 82),Z2205,Z3617,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1184 32),(R Z2275 u124 124),Z3706⟩,⟨(R (R Z510 u66 66) u73 73),Z1423,(R u59 Z2603 59),(R (R Z3916 u60 60) u124 124)⟩,⟨Z722,(R u98 Z1836 98),(R u59 Z2916 59),(R (R Z4122 u60 60) u124 124)⟩,⟨(R u18 Z974 18),Z2045,Z3427,(R u18 Z974 18)⟩⟩,⟨⟨(R u69 Z277 69),(R Z1234 u96 96),Z2331,Z3762⟩,⟨(R (R Z560 u67 67) u73 73),(R u32 Z1501 32),Z2680,Z3955⟩,⟨Z781,(R u69 Z1888 69),Z2997,Z4157⟩,⟨Z1025,Z2096,Z3491,Z1025⟩⟩,⟨⟨Z335,(R u18 Z1302 18),Z2364,Z3829⟩,⟨Z630,(R Z1550 u96 96),(R (R Z2750 u119 119) u125 125),Z4017⟩,⟨Z807,(R u98 Z1948 98),(R u128 Z3215 128),Z807⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3553,(R u18 Z1077 18)⟩⟩,⟨⟨Z404,(R u59 Z1351 59),(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨(R Z667 u73 73),Z1780,(R Z2802 u114 114),Z4059⟩,⟨(R u82 Z907 82),Z2013,Z3323,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3632,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1192,(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨Z518,Z1455,Z2630,Z3924⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1840 98),Z2946,Z4129⟩,⟨(R u82 Z997 82),Z2053,Z3451,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1262,Z2339,Z3773⟩,⟨Z581,Z1510,Z2700,Z3963⟩,⟨Z786,(R u69 Z1898 69),(R u63 (R u59 Z3030 59) 63),(R (R Z4163 u60 60) u124 124)⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2115 u73 73) u97 97),Z3498,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1319 82),Z2371,Z3833⟩,⟨(R Z639 u5 5),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2756,Z4034⟩,⟨Z814,(R (R Z1979 u47 47) u55 55),(R u128 Z3219 128),Z814⟩,⟨(R u18 Z1088 18),Z2170,Z3589,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1369,(R u128 Z2475 128),Z3895⟩,⟨Z697,(R (R Z1796 u67 67) u97 97),(R (R Z2880 u55 55) u64 64),Z4064⟩,⟨Z924,Z2019,Z3335,Z924⟩,⟨Z1132,Z2228,Z3639,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1161,Z2250,Z3661⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3902⟩,⟨Z715,(R u34 Z1811 34),Z2901,Z4110⟩,⟨Z961,Z2031,Z3378,Z961⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1212,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z531,Z1481,(R (R Z2646 u119 119) u123 123),(R (R Z3938 u60 60) u124 124)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1874 u5 5) u33 33),(R (R Z2960 u123 123) u125 125),Z4137⟩,⟨(R u82 Z1008 82),Z2059,Z3462,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,(R (R Z1285 u73 73) u81 81),Z2356,Z3806⟩,⟨Z616,Z1533,(R (R Z2722 u55 55) u61 61),Z3971⟩,⟨Z792,(R u34 Z1918 34),(R (R u59 Z3042 59) u60 60),Z792⟩,⟨Z1058,(R u34 Z2131 34),Z3521,Z1058⟩⟩,⟨⟨Z392,(R u82 Z1331 82),Z2378,Z3856⟩,⟨(R u69 Z652 69),(R u98 Z1736 98),(R Z2776 u50 50),Z4046⟩,⟨(R Z827 u96 96),Z1988,(R u128 (R u127 Z3293 127) 128),(R Z827 u96 96)⟩,⟨(R u82 Z1103 82),(R u59 Z2190 59),Z3613,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2258,Z3686⟩,⟨Z498,(R u32 Z1406 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3912⟩,⟨Z719,(R u98 Z1827 98),(R Z2908 u119 119),Z4119⟩,⟨(R (R Z969 u67 67) u81 81),Z2042,Z3417,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1224,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),Z2666,Z3950⟩,⟨Z777,(R u69 Z1882 69),Z2971,Z4154⟩,⟨(R u82 Z1012 82),(R Z2088 u33 33),Z3467,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u18 Z1293 18),Z2361,Z3816⟩,⟨Z621,Z1546,Z2736,Z3977⟩,⟨(R u32 Z797 32),(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),(R u32 Z797 32)⟩,⟨(R u69 Z1065 69),(R u98 Z2148 98),Z3540,(R u69 Z1065 69)⟩⟩,⟨⟨Z401,Z1341,Z2435,Z3868⟩,⟨(R u69 Z659 69),(R Z1770 u33 33),Z2783,Z4054⟩,⟨(R u18 Z894 18),(R (R Z2009 u111 111) u119 119),Z3318,(R u18 Z894 18)⟩,⟨(R u82 Z1113 82),Z2211,Z3618,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1187 32),Z2276,Z3716⟩,⟨Z512,Z1428,(R u59 Z2609 59),Z3917⟩,⟨Z723,(R u98 Z1837 98),Z2922,Z4124⟩,⟨(R u18 Z981 18),Z2046,Z3428,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 Z282 69),Z1235,Z2332,Z3763⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1502 32),(R Z2696 u114 114),Z3957⟩,⟨(R u32 Z783 32),Z1892,Z2998,Z4158⟩,⟨Z1027,Z2102,Z3493,Z1027⟩⟩,⟨⟨Z336,(R u18 Z1303 18),Z2365,Z3830⟩,⟨Z631,(R Z1552 u96 96),(R (R Z2752 u119 119) u125 125),Z4025⟩,⟨Z808,(R u98 Z1950 98),(R u128 Z3216 128),Z808⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3559,(R u18 Z1081 18)⟩⟩,⟨⟨Z405,(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨Z671,Z1789,(R Z2804 u114 114),Z4060⟩,⟨(R u82 Z910 82),Z2014,Z3325,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3633,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1197 32),(R (R Z2300 u47 47) u61 61),Z3730⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),Z2636,Z3928⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1841 98),Z2947,(R (R Z4131 u60 60) u124 124)⟩,⟨(R u82 Z998 82),Z2054,Z3452,(R u82 Z998 82)⟩⟩,⟨⟨Z307,Z1265,Z2341,Z3794⟩,⟨Z606,(R u32 Z1513 32),Z2707,Z3964⟩,⟨(R u32 Z787 32),(R Z1899 u97 97),(R u63 (R u59 Z3031 59) 63),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1051,(R (R Z2116 u73 73) u97 97),Z3500,Z1051⟩⟩,⟨⟨Z346,(R u82 Z1323 82),Z2374,Z3848⟩,⟨(R Z643 u5 5),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2757,Z4039⟩,⟨Z816,(R (R Z1982 u47 47) u55 55),Z3222,Z816⟩,⟨(R u18 Z1089 18),(R u59 Z2173 59),Z3591,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1370,(R u128 Z2477 128),Z3896⟩,⟨Z701,Z1799,(R (R Z2881 u55 55) u64 64),Z4104⟩,⟨(R Z941 u17 17),Z2020,Z3337,(R Z941 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2230,Z3641,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
