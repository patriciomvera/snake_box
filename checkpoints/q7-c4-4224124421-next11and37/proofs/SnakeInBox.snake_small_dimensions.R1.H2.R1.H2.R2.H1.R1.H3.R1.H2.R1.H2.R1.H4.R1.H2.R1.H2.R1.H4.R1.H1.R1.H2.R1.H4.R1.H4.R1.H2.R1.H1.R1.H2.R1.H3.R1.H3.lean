import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2571631 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 8265082710607389065360) (lf 3473695)) (node (lf 936836693155217544) (lf 12416622771) (lf 1008925627771322520) (lf 3359083)) (node (lf 6789122479188201341064) (lf 106115557138589) (lf 1941733) (lf 131951596797976)) (node (lf 123708011454621) (lf 14564335817) (lf 68727597867093) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 8929206032956583854226) (lf 3277107)) (node (lf 14161207443) (lf 101717107957911) (lf 68725987057741) (lf 3342711)) (node (lf 50031738707979) (lf 106115557171361) (lf 1080992018976014504) (lf 128653330300956)) (node (lf 434211) (lf 8634004080183119200394) (lf 8121032761) (lf 11677925422))) (node (node (node (lf 221195) (lf 123159932829786) (lf 221195) (lf 221195)) (lf 106114751783085) (lf 5973401683) (lf 3195205)) (node (lf 17044108140563) (lf 106115288719529) (lf 9298167940976811344076) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 696393) (lf 68727060930637) (lf 15033171998)) (node (lf 11745435815) (lf 1504246261309063238) (lf 2072701) (lf 138550679928886))) (node (node (node (lf 2080514055) (lf 16107044965) (lf 2080514055) (lf 2080514055)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3473755)) (node (lf 963853893275631750) (lf 846779546229620890) (lf 123709823844560) (lf 9664659472)) (node (lf 53330676293663) (lf 14430052551) (lf 132506789224625) (lf 13825064995)) (node (lf 12416589993) (lf 132505178595533) (lf 3350935) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 15705071722) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 63228026216531) (lf 3260709)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 1558295504352788506) (lf 3539307)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 15235342503) (lf 10469228572)) (node (lf 123708011454609) (lf 14564270217) (lf 1135041811574325428) (lf 105564793733166))) (node (node (node (lf 13745036271623) (lf 133054732320846) (lf 13745036271623) (lf 13745036271623)) (lf 11745444006) (lf 7852433491) (lf 3391803)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 123709890977997) (lf 3219847)) (node (lf 120409073885339) (lf 106115490054320) (lf 1630362445917470762) (lf 138548935098396)) (node (lf 1417379) (lf 5436448843) (lf 13872496542763149099064) (lf 12214362166))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 119311441748119) (lf 3211591)) (node (lf 30238650327059) (lf 106115288604825) (lf 1843297) (lf 105562780467216)) (node (lf 2080595991) (lf 1745091) (lf 132507057873069) (lf 16107044894)) (node (lf 12282355879) (lf 13960339654) (lf 1711436585126035516) (lf 113262180548666))) (node (node (node (lf 3154370571) (lf 983141) (lf 3154370571) (lf 3154370571)) (lf 102816619602099) (lf 66526963769417) (lf 3375457)) (node (lf 84628054252200188107210772) (lf 35738222026781) (lf 123709555343520) (lf 10939990040)) (node (lf 35736342732817) (lf 13893165191) (lf 132506722107568) (lf 14630469667)) (node (lf 15637881001) (lf 114912858284177) (lf 3383707) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 16241942642) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 118211795902611) (lf 3309863)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 53332555817045) (lf 3375473)) (node (lf 50029859676187) (lf 9298010295745849426076) (lf 15570878630) (lf 102265050841116)) (node (lf 319523) (lf 58829979639883) (lf 942167) (lf 117659421818926))) (node (node (node (lf 110511187370119) (lf 123159664394326) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 14295916693) (lf 3350935)) (node (lf 86321931657363) (lf 35737953558553) (lf 121510733389981) (lf 3473789)) (node (lf 85837127663781805736280084) (lf 581699) (lf 15772442795) (lf 12214255646)) (node (lf 1876137) (lf 14832738507) (lf 2072763) (lf 119858981978166))) (node (node (node (lf 9887797121270329483274) (lf 15369764960) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849681) (lf 972895731106496662) (lf 3457359)) (node (lf 100615582834835) (lf 1531963) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 18144022470673) (lf 1745101) (lf 9298240007368016167084) (lf 11677319203)) (node (lf 3825606697) (lf 53331750412361) (lf 1139544861982818492) (lf 12483076154))) (node (node (node (lf 5301985311) (lf 15704457322) (lf 5301985311) (lf 5301985311)) (lf 133602945163411) (lf 119311441764505) (lf 3490145)) (node (lf 119307280507029) (lf 68723570860061) (lf 16309379299) (lf 105563317338136)) (node (lf 53328528744465) (lf 5973286983) (lf 16443662563) (lf 15704342563)) (node (lf 58827831861259) (lf 132506252353741) (lf 3424537) (lf 133053792796736)))) (node (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 133605092909203) (lf 3457327)) (node (lf 10403094675) (lf 3825655831) (lf 68725718605909) (lf 3506545)) (node (lf 50029859659795) (lf 1441187618913452064) (lf 62129453998121) (lf 117658213859356)) (node (lf 1368227) (lf 129207314800843) (lf 8121131113) (lf 15369355310))) (node (node (node (lf 900812294652502150) (lf 131955757547606) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446957) (lf 16443482325) (lf 3506497)) (node (lf 117110136348821) (lf 66524816023593) (lf 123709890863261) (lf 83572547584016)) (node (lf 121506572181645) (lf 1630403) (lf 62129722712141) (lf 1597470)) (node (lf 1026919682631073954) (lf 15906611405) (lf 1925339) (lf 128655075131446))) (node (node (node (lf 112710479093899) (lf 15033368672) (lf 112710479093899) (lf 112710479093899)) (lf 106114751733905) (lf 1777753) (lf 3293523)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 123709890961617) (lf 15369109520)) (node (lf 35736342749209) (lf 1630279) (lf 1657386792527921200) (lf 12483584058)) (node (lf 11879653543) (lf 62128917192781) (lf 3227907) (lf 133053390143546))) (node (node (node (lf 114910844559501) (lf 138554572243056) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 123709622493337) (lf 3309923)) (node (lf 101715094446217) (lf 106115557187757) (lf 893029) (lf 119856968712216)) (node (lf 106113677893785) (lf 14027399367) (lf 133605898215603) (lf 16241279011)) (node (lf 102816082649227) (lf 123709085524113) (lf 3522845) (lf 13826023502))))) (node (node (node (node (node (lf 1138823) (lf 15033983072) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 8855378520966094717072) (lf 3490079)) (node (lf 936845489248239752) (lf 12685058227) (lf 1558296054712647754) (lf 3391851)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 2007269) (lf 133051108442136)) (node (lf 106113677861009) (lf 15638077641) (lf 68727597867061) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 15369617486) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 8929206034056095482002) (lf 3309875)) (node (lf 12013756563) (lf 101717107859607) (lf 53332555702301) (lf 3424633)) (node (lf 102814874558611) (lf 106115557105825) (lf 1925227) (lf 131951865233436)) (node (lf 434217) (lf 8634058123378647646346) (lf 8120901689) (lf 138550143057966))) (node (node (node (lf 10403029131) (lf 14630559834) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 5973401623) (lf 3260741)) (node (lf 17044108140551) (lf 106115288719513) (lf 9298167940976811344028) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 68727060930605) (lf 827422)) (node (lf 12282306727) (lf 114363102478534) (lf 1711436585663037532) (lf 105565599039546))) (node (node (node (lf 3154370577) (lf 16108003440) (lf 3154370577) (lf 3154370577)) (lf 1466419) (lf 66526426882073) (lf 3490139)) (node (lf 963870385950048390) (lf 1548349) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 18143888220177) (lf 118210990497927) (lf 132506990739664) (lf 13825761358)) (node (lf 11879653513) (lf 114912858316945) (lf 3482023) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 102158438002440724053245970) (lf 3309861)) (node (lf 1543675923) (lf 16443187381) (lf 14698569931) (lf 3260781)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 15571108038) (lf 10940022812)) (node (lf 864779649611399312) (lf 15638012041) (lf 991347) (lf 11677491246))) (node (node (node (lf 40133852274697) (lf 13825409102) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 7852433429) (lf 3473723)) (node (lf 1220629) (lf 101167352037526) (lf 139103322218715) (lf 3375485)) (node (lf 981886983818403986) (lf 106115490054304) (lf 1630362445917274154) (lf 286750)) (node (lf 1482915) (lf 5436448781) (lf 2072819) (lf 13087719478))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 119311441649815) (lf 3342663)) (node (lf 47830836371475) (lf 864792845495992488) (lf 53332555735073) (lf 9664225296)) (node (lf 1288047087694594070) (lf 1679561) (lf 139104396091565) (lf 16241279006)) (node (lf 12282290311) (lf 13893189830) (lf 16980484317) (lf 117660227125306))) (node (node (node (lf 5301854219) (lf 1876088) (lf 5301854219) (lf 5301854219)) (lf 100617462112403) (lf 53332287234073) (lf 3408225)) (node (lf 84628054252200188107210760) (lf 68723839311931) (lf 1013430876934635680) (lf 95667712540696)) (node (lf 53328528777233) (lf 14430036103) (lf 1990771) (lf 14631067738)) (node (lf 1400875) (lf 132506252353743) (lf 3244301) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 983107) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 133605361361107) (lf 3375401)) (node (lf 5570256915) (lf 1499191) (lf 53332555817037) (lf 3408241)) (node (lf 50029725442067) (lf 1581121) (lf 15168225446) (lf 105563585773596)) (node (lf 352291) (lf 58829174300683) (lf 942135) (lf 119858445107246))) (node (node (node (lf 92919001391241) (lf 14362124374) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 14832836821) (lf 3375425)) (node (lf 99516339658901) (lf 66524816023607) (lf 139103322218709) (lf 3506557)) (node (lf 85837127663781805736280076) (lf 614467) (lf 1062978719843958954) (lf 12482723870)) (node (lf 1482925) (lf 14832771277) (lf 1990891) (lf 123157516910646))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 106114751766673) (lf 118761685926038) (lf 3539279)) (node (lf 118207768879251) (lf 33539064422427) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 35736342749213) (lf 1876173) (lf 9298226494919463764140) (lf 11678277678)) (node (lf 7046832169) (lf 62128917192783) (lf 3162371) (lf 15369453626))) (node (node (node (lf 1187857) (lf 138554169589866) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 123709622509769) (lf 3514795)) (node (lf 101715094462601) (lf 68723839311925) (lf 8929278099347788546210) (lf 13087473688)) (node (lf 53330676293657) (lf 7047028807) (lf 16309313747) (lf 15704809578)) (node (lf 102816082665643) (lf 123709085556881) (lf 3522841) (lf 12885884992)))) (node (node (node (node (lf 581639) (lf 117661569302606) (lf 581639) (lf 581639)) (lf 1433647) (lf 133605361344659) (lf 3506479)) (node (lf 12013707411) (lf 3691405351) (lf 68725718605853) (lf 3539313)) (node (lf 32437673615371) (lf 1441187618913386528) (lf 13282196222757233557544) (lf 119857237147676)) (node (lf 1400995) (lf 120410416439435) (lf 8121131097) (lf 128654538260526))) (node (node (node (lf 1138699) (lf 133055269191766) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 14832803989) (lf 3522881)) (node (lf 954862087250813074) (lf 66524816023577) (lf 139103322218653) (lf 85771570872336)) (node (lf 121508719730837) (lf 1663171) (lf 62129722712109) (lf 13825064990)) (node (lf 1368103) (lf 14832738445) (lf 1925307) (lf 131953610063926))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 53332287348821) (lf 3342675)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 123709890961569) (lf 128652524994576)) (node (lf 53328528793625) (lf 12027664485213765386246) (lf 1657386792527724592) (lf 12885426211)) (node (lf 12416524455) (lf 62128917192777) (lf 3260675) (lf 12483231802))) (node (node (node (lf 114910844559497) (lf 16241328242) (lf 114910844559497) (lf 114910844559497)) (lf 7852204085) (lf 123709622395033) (lf 3342691)) (node (lf 119307280490633) (lf 106115557187741) (lf 958565) (lf 123155503644696)) (node (lf 123705863938201) (lf 14564270279) (lf 1099011914909499570) (lf 16241680498)) (node (lf 129205167055019) (lf 132505178546321) (lf 3359007) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 1876163) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 8855446076609772716176) (lf 3522847)) (node (lf 936845490254913676) (lf 12148170901) (lf 1558296054712647706) (lf 3457387)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 15638225095) (lf 10201530392)) (node (lf 123705863905425) (lf 14027399305) (lf 112434528969722038816768052) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 11812593834) (lf 1744981) (lf 3473717)) (node (lf 14161240211) (lf 100617327796375) (lf 68725987057693) (lf 3449251)) (node (lf 102814874558603) (lf 106115288670369) (lf 59930564976683) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 8634058124478159274122) (lf 66528306077785) (lf 102266795671606))) (node (node (node (lf 11476770955) (lf 15369715802) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 5839151127) (lf 3293509)) (node (lf 30238650343447) (lf 101717107875993) (lf 9298167940976811278492) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 1646787) (lf 110016382146554406048989228) (lf 1875998)) (node (lf 11342766215) (lf 114363102478534) (lf 1711436585663037500) (lf 12482797626))) (node (node (node (lf 5301854225) (lf 16241279077) (lf 5301854225) (lf 5301854225)) (lf 63225878470707) (lf 66526963769429) (lf 3539291)) (node (lf 1253401) (lf 35738222026805) (lf 123709823844512) (lf 85772107743256)) (node (lf 35736342732825) (lf 14430101703) (lf 132506990739632) (lf 14362001443)) (node (lf 15637815465) (lf 123709085573321) (lf 3514795) (lf 117660629778496)))) (node (node (node (node (lf 1335435) (lf 16107724912) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 120410953392339) (lf 3326245)) (node (lf 3422740499) (lf 12685058197) (lf 990912328639266970) (lf 3342701)) (node (lf 1269787) (lf 139100905906333) (lf 15571108006) (lf 95667980976156)) (node (lf 1008894837687255184) (lf 8560262142083443769480) (lf 991319) (lf 13087653934))) (node (node (node (lf 84122371432583) (lf 138552290541646) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 14564368595) (lf 3506491)) (node (lf 15944596496403) (lf 100617260679318) (lf 123709890977949) (lf 3391869)) (node (lf 981886983818403978) (lf 106115489988768) (lf 1630361895557480490) (lf 1335326)) (node (lf 1417385) (lf 7315496973) (lf 2072811) (lf 113261912113206))) (node (node (node (lf 13624500363) (lf 14630715482) (lf 13624500363) (lf 13624500363)) (lf 106114751783057) (lf 118211661586583) (lf 3359055)) (node (lf 30238650327047) (lf 833265998702641304) (lf 53332287299617) (lf 13087408144)) (node (lf 1318945) (lf 1745097) (lf 132507057627309) (lf 983070)) (node (lf 6715398561535624495238) (lf 1712209) (lf 16980484285) (lf 119859250413626))) (node (node (node (lf 5301854215) (lf 16913309820) (lf 5301854215) (lf 5301854215)) (lf 133602945179827) (lf 66526963769369) (lf 3440993)) (node (lf 84122774184073) (lf 68723570860085) (lf 1859683) (lf 100065759117336)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 7852679219) (lf 15033720928)) (node (lf 32438747504683) (lf 123709085573265) (lf 3211543) (lf 128655746220096)))) (node (node (node (node (lf 873787397950750854) (lf 1597560) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906349229) (lf 133605361377491) (lf 3359023)) (node (lf 5570453523) (lf 3825655859) (lf 68725987057755) (lf 3457393)) (node (lf 50031738724379) (lf 35738221944865) (lf 1908841) (lf 13087506460)) (node (lf 417827) (lf 120410416455883) (lf 712759) (lf 123156980039726))) (node (node (node (lf 110511187435657) (lf 15369683030) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 16443449557) (lf 3408193)) (node (lf 117108525703317) (lf 66524279136281) (lf 123709890928797) (lf 3539325)) (node (lf 103914386186389) (lf 680003) (lf 1941613) (lf 12885426206)) (node (lf 1876141) (lf 15906513101) (lf 1990875) (lf 12214640694))) (node (node (node (lf 95117487743115) (lf 131956428636256) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607917) (lf 118761685827734) (lf 3162451)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 53328528793629) (lf 1876181) (lf 1974385) (lf 12214255651)) (node (lf 7046897705) (lf 53331750412305) (lf 3187075) (lf 128655343566906))) (node (node (node (lf 97316510998665) (lf 133057014022256) (lf 97316510998665) (lf 97316510998665)) (lf 8929061900174174208146) (lf 123709622509721) (lf 3539297)) (node (lf 119307280507017) (lf 68723839311901) (lf 827491) (lf 113259898847256)) (node (lf 53330676293649) (lf 5973352521) (lf 16309313715) (lf 16107044899)) (node (lf 96218878664843) (lf 132505178579089) (lf 3391773) (lf 138551351017536)))) (node (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 8929206034056162730178) (lf 3522863)) (node (lf 10403111059) (lf 3691405335) (lf 68725987057749) (lf 3342709)) (node (lf 50031738740763) (lf 1441187618644951072) (lf 16175145161) (lf 123155772080156)) (node (lf 1466531) (lf 129206509461643) (lf 8121131065) (lf 131953073193006))) (node (node (node (lf 106507) (lf 14362280022) (lf 106507) (lf 106507)) (lf 62126769446953) (lf 9003002018649834406036) (lf 3547567)) (node (lf 954862087519248530) (lf 106115288719541) (lf 139103053717661) (lf 9663922192)) (node (lf 6936696433977169445004) (lf 1728707) (lf 68726792478797) (lf 14362001438)) (node (lf 10846928731713944436742) (lf 8707854109071898132620) (lf 1794235) (lf 133053121708086))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 53332287348809) (lf 3359067)) (node (lf 118209782145159) (lf 12685107379) (lf 123709890896033) (lf 131951059927056)) (node (lf 35736342749201) (lf 118211393167559) (lf 1657386792259289136) (lf 12886237248)) (node (lf 11342766217) (lf 62128917192721) (lf 3293443) (lf 138550948364346))) (node (node (node (lf 114910844690577) (lf 138554706460786) (lf 114910844690577) (lf 114910844690577)) (lf 7852171285) (lf 1008925627905638600) (lf 3309929)) (node (lf 119309428007061) (lf 103916399665309) (lf 1876195) (lf 15369175064)) (node (lf 106113677893777) (lf 15638012103) (lf 2007157) (lf 983075)) (node (lf 129204361715851) (lf 132506252353681) (lf 3408159) (lf 14362894422))))) (node (node (node (node (node (lf 1335431) (lf 15704342595) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 1728595) (lf 3178789)) (node (lf 936845490254913672) (lf 12685090997) (lf 1558296054712582170) (lf 3506539)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 15637995687) (lf 138548666662936)) (node (lf 123708011454617) (lf 15638143177) (lf 1135041812513980596) (lf 102266258800686))) (node (node (node (lf 891803995751907463) (lf 131955220676686) (lf 891803995751907463) (lf 891803995751907463)) (lf 11812593830) (lf 5973385299) (lf 3359035)) (node (lf 14161436819) (lf 101167352135846) (lf 123709890978005) (lf 3187075)) (node (lf 120407060603019) (lf 869298094524989600) (lf 1630362445917470794) (lf 10469965852)) (node (lf 1384611) (lf 1679437) (lf 66527500640313) (lf 105565330604086))) (node (node (node (lf 13624254603) (lf 128657491050586) (lf 13624254603) (lf 13624254603)) (lf 106114751783081) (lf 119311441748167) (lf 3342661)) (node (lf 47830836387863) (lf 106115288703129) (lf 9298154428528259072156) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 1679555) (lf 110016824881924623227781164) (lf 15704342558)) (node (lf 100617059360903) (lf 13960339658) (lf 1711436585662906428) (lf 13087752250))) (node (node (node (lf 5301985297) (lf 16242221170) (lf 5301985297) (lf 5301985297)) (lf 92487031301390908245950482) (lf 53332287332377) (lf 3318163)) (node (lf 13745439023113) (lf 35738222026797) (lf 123709823778976) (lf 10200793112)) (node (lf 53328528777241) (lf 118211393151111) (lf 132506990543024) (lf 14362632278)) (node (lf 12416524425) (lf 132505178595529) (lf 3547567) (lf 119859653066816)))) (node (node (node (node (lf 1597579) (lf 16241279043) (lf 1597579) (lf 1597579)) (lf 11879686285) (lf 133605092925651) (lf 3162407)) (node (lf 5570224147) (lf 16443220149) (lf 1810525) (lf 3285391)) (node (lf 32437673631771) (lf 9298023808194401697964) (lf 127558517047462) (lf 100066027552796)) (node (lf 1008911880453030032) (lf 1663051) (lf 991287) (lf 113261375242286))) (node (node (node (lf 110510650499207) (lf 119861129461846) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 14832804051) (lf 3522875)) (node (lf 46731190542357) (lf 1515577) (lf 121510733455517) (lf 3416479)) (node (lf 981886983751221386) (lf 106115221553312) (lf 15772442827) (lf 11677319198)) (node (lf 1482921) (lf 14027432139) (lf 2072795) (lf 117659958689846))) (node (node (node (lf 909820593553113227) (lf 138553095848026) (lf 909820593553113227) (lf 909820593553113227)) (lf 132504104607919) (lf 118761685926086) (lf 3408207)) (node (lf 84023517546404981246148614) (lf 864792845361676440) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 18144022470681) (lf 1876169) (lf 9298240007368016167116) (lf 16912449566)) (node (lf 3825541159) (lf 53331750412365) (lf 139104664395965) (lf 123157785346106))) (node (node (node (lf 5301985287) (lf 131957099724906) (lf 5301985287) (lf 5301985287)) (lf 102816619585683) (lf 123709622509781) (lf 3473761)) (node (lf 101715094462613) (lf 68723570860077) (lf 13060808269526108487714) (lf 102264782405656)) (node (lf 35736342700049) (lf 1646665) (lf 64329148424243) (lf 1876131)) (node (lf 58827831894059) (lf 132505178595473) (lf 3277079) (lf 131954281152576)))) (node (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 15906218125) (lf 120410953375891) (lf 3408175)) (node (lf 10134659219) (lf 3825655847) (lf 53332555816989) (lf 3482023)) (node (lf 32437673615379) (lf 1441187618913452080) (lf 66528037642281) (lf 113260167282716)) (node (lf 811043) (lf 113813212455051) (lf 1684412238985347126) (lf 11677769774))) (node (node (node (lf 900812294115631238) (lf 128657222615126) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 14564368533) (lf 3473729)) (node (lf 117110136316053) (lf 66524816023605) (lf 139103322218701) (lf 3383707)) (node (lf 103914386137229) (lf 811075) (lf 68727060930667) (lf 548894)) (node (lf 1876149) (lf 14027432077) (lf 1990843) (lf 15369420854))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 118211594469526) (lf 3277139)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 9664503824)) (node (lf 18144022437905) (lf 1026937276964864194) (lf 1657386792527921232) (lf 12215148598)) (node (lf 89464347826477860678582280) (lf 62127843434513) (lf 3195139) (lf 131953878499386))) (node (node (node (lf 114908697043081) (lf 16107110512) (lf 114908697043081) (lf 114908697043081)) (lf 3825639475) (lf 119311441666201) (lf 3162467)) (node (lf 119309428007063) (lf 106115557187765) (lf 860261) (lf 117657945423896)) (node (lf 88521223381137) (lf 7047159881) (lf 16309182643) (lf 16107462768)) (node (lf 129204227498123) (lf 132506252353737) (lf 3490077) (lf 13825065027)))) (node (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 8043744303020015894674) (lf 3162419)) (node (lf 12013723795) (lf 101717107957927) (lf 53332555767837) (lf 3252619)) (node (lf 50031738707987) (lf 106115557171377) (lf 16175145129) (lf 15369207836)) (node (lf 1859747) (lf 8043708269824413548682) (lf 8121032793) (lf 133052584837166))) (node (node (node (lf 2885787659) (lf 138552827412566) (lf 2885787659) (lf 2885787659)) (lf 62126769446929) (lf 1761367) (lf 3178821)) (node (lf 1237015) (lf 101717107974297) (lf 139103053652125) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 1859779) (lf 68726792478765) (lf 14630469662)) (node (lf 100617059377319) (lf 1695823) (lf 1135040162709586106) (lf 12214796342))) (node (node (node (lf 112711552966797) (lf 15705350250) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 66526963769431) (lf 3391835)) (node (lf 819738705199775878) (lf 12685107371) (lf 123709622460577) (lf 133050571571216)) (node (lf 53328528793617) (lf 13893181639) (lf 132507057856721) (lf 1597603)) (node (lf 15637749927) (lf 123709085573325) (lf 3326211) (lf 12885450816))) (node (node (node (lf 792721505079361672) (lf 16912449656) (lf 792721505079361672) (lf 792721505079361672)) (lf 93091568025198314593337364) (lf 977398781112287384) (lf 3342697)) (node (lf 119309428007049) (lf 103916399599773) (lf 1908965) (lf 128653061865496)) (node (lf 123705863938193) (lf 13490512009) (lf 68727597867123) (lf 1335416)) (node (lf 8633913991695816810658) (lf 8855446076609906966728) (lf 3440927) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e22440c415089d 0x1b22441c237047e 0x220e44186c3046a 0xd5a442c3d30781) (w 0x1adc2fd48878702 0x18ca445c6331113 0x11b4380488d8d6e 0x52a447c87710aa)) (q (w 0x1f6c0b08891823a 0x18ea449c84d0e9a 0x1a94351463b8bce 0x22561c084808d47) (w 0xd5a44bc4f10a15 0x1adc30a489988ee 0x226e44486688c2b 0x19a4313c6b70c4d))) (q (q (w 0x1d241ee86bc913b 0x1914333860a913f 0xaa2450c343034a 0x77c29048a3855e) (w 0x229e1d78886914b 0xebc1e448a98792 0xf8c1f483569157 0x22be1cb8356915b)) (q (w 0x8a2302c5e70c09 0xf341e448b183f6 0x22d611a831c9167 0x1e8445bc58d0f21) (w 0x16342ca87be9173 0x20f42c787ae9177 0x22a41e547af9176 0x22f61cd83ca9153)))) (q (q (q (w 0x22fe0b0815d0da9 0xc7426a85a70ab9 0x169e31986690d22 0x99c30386a70c3d) (w 0xbac18b461f834a 0x230e14585889183 0x23162b483b50ac9 0x8c611885170ab1)) (q (w 0x115228bc01d0071 0x9ca463c3790702 0x189c31948c98502 0x23360e4850c9197) (w 0x19aa467c47b09d1 0x52468c6ad0d5e 0x1aaa469c7fd0ece 0x19cc33848d58bd2))) (q (q (w 0x194246cc63911af 0x96c19746518d2e 0x23761fb84e891b7 0x134a2fdc8d50bf5) (w 0x1abc31a48d59136 0x1adc32e48df8d5a 0x18b2471c66911c3 0x1abc31448e58bca)) (q (w 0x198a474c5fd11cf 0x1dac00a48e591ca 0x2384355476b9002 0x1e0c40c801491d7) (w 0x1f843ae80149033 0x1db440180148ebb 0x1f1c3ac80148edb 0x23b61b283c28eb3))))) (q (q (q (q (w 0x12ce25b84b306ad 0x88a44cc4711131 0xc6a477c24f0392 0x178c30c48f191b2) (w 0x4b4005812a8c33 0x4b61ef83568257 0x1dbe1ab876f0029 0x23ce41f858d10fd)) (q (w 0x23d6415858f0f59 0x1d5e3d587570029 0xcb230ec5e70c39 0x72415648f78482) (w 0x1ab635786ac91f3 0x21622f2c5e50c05 0x6e2301c8310b1a 0x1d9c0dc48fb8482))) (q (q (w 0x18fc1a14767906a 0x21b43c181b891fb 0x1f2c2c687da8f07 0x1cf42c6874c91ff) (w 0x240e23a87ae9203 0x1cc4482c58f0e99 0x6942f0860c920f 0x183612388fa8bc3)) (q (w 0x23ee0cc819d0559 0x242619c833d08ad 0x242e3f9858b0fe1 0x24363d3858f0fe5) (w 0x243e3d9858f10b1 0x1fc63f285910fe1 0x93c488c1c9044d 0x193635b864c9227)))) (q (q (q (w 0xfdc25949158cd2 0x2466357865e922f 0x1d143a789170e91 0x246e1b283c8922f) (w 0xcb248ec35d0791 0x2486183891f84aa 0x248e0cc819d054d 0xa3421d813b0179)) (q (w 0xcec1d883568277 0xa9a492c4e70786 0xf7c49249278506 0x25e04b813a924b) (w 0xec4254812b009d 0x724493860c8277 0x163441a460d9246 0x724288492390d6))) (q (q (w 0x24a60e48228924f 0x24b61e3892b809a 0x24be17582e90e51 0x24c638682f50f45) (w 0x24ce19c833f0a25 0x1d4e3a9878d0029 0x23ee48488fb0029 0x1d8e3fc87630029)) (q (w 0x210249ac2850179 0x114a49bc71d0222 0x24ee23889398822 0x24f61c083870ad1) (w 0xf2c1c083af0809 0x178c34a493f8792 0x1e4422f87a09283 0x216c24d88409287)))))) (q (q (q (q (q (w 0xd4420249458e3a 0x1adc3404405869a 0x1ade0f782d88d03 0x6cc166494785e2) (w 0x8ac1134949835a 0x6b40d982ca9297 0x253646f83188597 0xc421c6c1e90719)) (q (w 0x14042a9494f850e 0x254e46582d692a3 0x1a9c2e949558632 0x17542e9800092af) (w 0x175635686928ba7 0x802349c0230791 0x1abc30b49598412 0xacc38246178c52))) (q (q (w 0x232c18c42b18562 0x256e46582d88c53 0x25763ed81ef0f41 0x257e3c282b30f11) (w 0x18ba4b0c3e706ad 0x189c35545e78bce 0x258e1ce83ca8c5f 0x18da1ccc3990795)) (q (w 0x7ec11245e38bc6 0x178e2f1869492cb 0x1d0434ac0630da9 0x1a1634b868492cf) (w 0x99416b46978c56 0x25a60f7852a84cb 0x1a5e295869705b1 0x1fa341c6af0d05)))) (q (q (q (w 0x1a9c32a496b84b2 0xfac27046558c7e 0x25be29b85c892db 0x1fca4b8c2630551) (w 0xd7c1e442b5856a 0x25d629b855a92e7 0xd5a4bbc3650795 0xbc438949798952)) (q (w 0x25f6219835692f7 0x25fe237847306ad 0x11524c0c36708ad 0x10bc1ab498392fe) (w 0x25e62538978930b 0x4b24c3c37b0791 0x1ba400a412d87ca 0xa1c19646e98de6))) (q (q (w 0x1aac2e44989865e 0x255c31f45e98bd2 0xa431fc3430002 0x3ac05780ad0056) (w 0xcaa014c16301d2 0xae46482730506 0x2be2e7828f0b11 0x3ae02b83050279)) (q (w 0x173e229842f09c9 0xd5a0d3c1a70029 0xecc27248c987ee 0xb04195495789d2) (w 0xcbc106832a9317 0x139c1c084e4931b 0x20bc08a8718931f 0xdb61bd836c9323))))) (q (q (q (q (w 0x1312478c8f109a1 0x1352261c4c306a2 0x12c1e544c587ba 0x1a6633986989327) (w 0x1b124cac41508a5 0x8924cbc78500c6 0x226c2684999849a 0x52a4cec14b1337)) (q (w 0x9ac154499f818e 0x268e35785fc9343 0x26960c483f309cd 0x269e1c183790a21) (w 0x267c474c8e905b1 0xbd418c49a9821e 0x13940bf84029357 0x26b61a8834d09c2))) (q (q (w 0x19722a9c3b90aa5 0x10f22f4c4830bd2 0x159221ec44d0896 0x14dc29349af84b6) (w 0x7c1bf80389363 0xcaa4d9c1e7003f 0x268c32f49b582f2 0x47424388910cbf)) (q (w 0x11ec23c83569347 0xfc61f888c8936f 0x23261c88111090d 0x15a42b182110aa5) (w 0x15362a683569373 0x26ee2dc85b30841 0x52a4dec89b09a9 0x54437249bf821e)))) (q (q (q (w 0xd9422b49c18d72 0x271624a84869387 0x271e24288e309a1 0xf02338c6990ce1) (w 0x1b0a34cc4d5122a 0x26f40a5491580ca 0x70c28f850c937b 0x272e1e884d49393)) (q (w 0xcba4e6c46d09a1 0x2dc08349cf84b2 0x191e3238342816f 0x17224e8c0d90dd5) (w 0x61427449d391be 0x1b0c032872e93ab 0x226e44d814a93af 0xf224ecc2f10e19))) (q (q (w 0x8c22949db87d6 0xbc416b49dd889e 0x27861e3878e93bf 0x278e2ab8671099d) (w 0x156a4f2c14d09cd 0x238c26949e787a6 0xee41da84e093d3 0x27b60c286ea93d7)) (q (w 0x14324f7c2c1054d 0x17542e149f18386 0x17562cf859b0aae 0x144a4f9c3690a25) (w 0xf1a452c50b114a 0x19a426949f5873a 0x27e608e82da93ef 0x12024fdc11d090d))))))) (q (q (q (q (q (q (w 0x27f6227845701b2 0xc62322c6450685 0xd0a4ffc2bb02ca 0x97c36146558caa) (w 0x28060b0815f0f12 0x1972331c6730cc5 0xaec4e8465d911a 0x13a2446c78912be)) (q (w 0x113a4afc4e70866 0x18bc2e34a0386ca 0x145e0ee8516940b 0x9d204dc09b1269) (w 0x6640e64275833a 0x107e19e841e839b 0x1082279c19f09e5 0x66c0ff4421867a))) (q (q (w 0x8060cd820083ff 0x10721cfc33b073d 0xcf4211441d867a 0x161e28185868847) (w 0x230a139c19d04e5 0x140c2c448c38a06 0x80e0cd82028b13 0xe821d1c33b0745)) (q (w 0xcec1d243a18676 0x229e19d88a6874b 0x153a290c4ff0a41 0x14042a8454f8a02) (w 0x24d60cd89588aa3 0x2ba1b6c33906d9 0xcf44dd40af8872 0xcc6198835a92b3)))) (q (q (q (w 0x16121adc4f70a35 0x654133451b89f6 0x151e27c854684cf 0x102a2a2c4f90a89) (w 0x6440de440b866a 0x65e0cb84ee8323 0x245a0dec0d31275 0x67401544ef8e72)) (q (w 0x6560ca861e8057 0x26b22c2c31f0c19 0x12e409d460d896a 0x187e1a589248277) (w 0x22eec5dd0001 0x175c00045df8bbe 0x17662ec80008baf 0x692000c5db0001))) (q (q (w 0x18240d245db8c0e 0x69630581a48c0f 0x9fa0ebc61303ad 0x19041a1427f8c4a) (w 0xd0e32183428c13 0x17d22cbc6a10b2d 0x1a942f845f58d5e 0x17de33985f68be3)) (q (w 0x17e22f9c63d0be5 0x1a9c33b45f98c7a 0x183e353860e8c17 0x18222ebc6a90bad) (w 0x1a7c2ec46098d52 0x184e347868a8bb3 0x181a000c68f0001 0x1a3c1a146078d1e))))) (q (q (q (q (w 0x189633386588687 0x19122eec6670bb9 0x18c42ef463d8cce 0x6660cc80148bbf) (w 0x520d5c1ab0029 0x66c00a419f833e 0x6760ce80148337 0x520d4c1a90029)) (q (w 0x1dec00a46318e5a 0x190e3bb80148c83 0x52322c70b0029 0x1dcc00a46598efe) (w 0x5636080148ccf 0x6e2003c0070371 0x440dc400d801a 0x6e63af81b88023))) (q (q (w 0x65e27a8337032d 0x2ba279c4fd09e5 0xcfc0cf40af8a06 0x6e640281b8833f) (w 0x190227ac7390c61 0x203432146319022 0x190e38a86448c83 0x199a322c8150cb1)) (q (w 0x1b3400a46599012 0x4ee1dd813a802b 0x187a333c14f1351 0x2464327461f86a6) (w 0x19de08a89de8ce7 0x1a2e00680070339 0x159a347c2e90631 0x1943c7469f8772)))) (q (q (q (w 0x1a9615d831c8d43 0x123c25c89d90b8d 0x1aa6169852a8d4f 0x22e2357c18913ad) (w 0x8444a846c188de 0x1cba385c5630ad2 0x220c2ad47159122 0xc6a396c3cd07da)) (q (w 0x1cba3afc8831262 0xf34274814d1346 0x114c1ac80bf0782 0x198432888b9089e) (w 0x10bc3868115090e 0x1e1c2478433096a 0x23ac24347738722 0xbc424d81150b92))) (q (q (w 0x126c06389a28eef 0x61c386872f0dd6 0x1c523bdc14d0302 0x2fc1e086530c0a) (w 0x103c227845306b2 0x13941e6814d1172 0xc14196477f89c2 0x1dcc360877e900b)) (q (w 0x16cc3cd878f0722 0x1e1c3c6879906ae 0x1dce2da87930b6e 0x1dfe2178a031171) (w 0x4544cf85fb0b91 0x1cbc37582f10936 0x5340c081870e1a 0xbac2f1831a8bf7)))))) (q (q (q (q (q (w 0xfb43c488830e5a 0x20262078a028e5b 0x14dc39685fb0f22 0x13944b6814d0f3a) (w 0x1e8c3cd877f09c2 0xd5c2d987730d82 0x1e1c2d5878d0f32 0x1b062da87930b6e)) (q (w 0x2452396c49b1191 0x19ea3b9c70d02fe 0x139a3bfc1970bbe 0x204625c83f302fe) (w 0xe3c48ac39113c1 0xe44476878e922f 0x8ac18d4925871e 0x4400387529277))) (q (q (w 0x275c3c74753801a 0x267e36083f307be 0xec42d989150f35 0x75a48ac6c10766) (w 0x39c15681950376 0xa409880bf011a 0x1e1423a86eb02c6 0x1b0c2c788b90b3a)) (q (w 0x97c0f882630b06 0xb5c35385150456 0x1aac4dc856705b2 0x1e742f985f90bce) (w 0x14fc29b866511c2 0x1e6448a8777090e 0x15ac3a8878b0f2e 0x1e842d9879b074e)))) (q (q (q (w 0x4541d983b9091e 0x1e1c25c870d05e2 0x11642d587a30b6e 0x245a014c6c112ae) (w 0x167446040e78766 0x1aac2b386a70456 0x1994470879d0c76 0x39c3bb84870a6e)) (q (w 0xecc1dc848f0f42 0x39e25c870d022a 0x1e442fd85250ccd 0x1bac39782f1124a) (w 0x23b435041d7830e 0x1b0c0eb877b0f22 0x1e2401481890e5e 0x12e41d9870d01ce))) (q (q (w 0x16cc3cd86c10762 0x16dc3c385ab0f46 0x16cc48b879a8053 0xc944b840e7933e) (w 0x179c3c2856705ae 0x199405f80c50f3a 0x121c4d185350a6e 0x47424d82f10eee)) (q (w 0x5340c0872f0e1a 0x1cbc030800083af 0x102c40886570d86 0x126424d80950e1a) (w 0xb5c243848903e2 0x12663a8878b05b2 0x12642f9c11d0e5d 0xc64319862711c2))))) (q (q (q (q (w 0x75c3c482eb0576 0x22e421f84750dd6 0x1384273814d01ce 0x15ac3d08029133e) (w 0x1e8c36085b30f36 0xa62db87870b56 0x1dda073c2631145 0x16d43c941d78a6e)) (q (w 0xdac22b40298052 0x17ee171832c8933 0x162c3d046a18456 0xa4360c79f0d4f) (w 0x14dc1c885e88ef7 0x228e32f84848bd3 0x172448ac5350acd 0x15bc24249178456))) (q (q (w 0xc622b7c5c70cee 0x275a33bc14b1116 0x1504450497182fe 0x83413045418a86) (w 0xcb22a1c32f0656 0x155a450c25505f2 0x101c22945578a6e 0x126c08a856e933f)) (q (w 0xc742f1855c8adf 0x44424d84849353 0x220c35286ea935b 0x5340c0817b0f12) (w 0xb0c4da46a582fe 0x27660ad872e9377 0x196c19883410815 0x10404985df0c96)))) (q (q (q (w 0x221424184870036 0x1d4e3cc87528c97 0xcc232ac6550815 0x235c26743318036) (w 0x159c500872e93bf 0x133c26883cd13c3 0x12f425f83569403 0xcc619883c0897b)) (q (w 0x1e7a25fc5e10d19 0x1e843d185ab0b16 0xd64203844e8d1b 0x2842104a078906) (w 0x142a504c455089e 0xcb2505c3610a3a 0x16ac3d14a0d84be 0x14dc2d9879a941f))) (q (q (w 0x1e7c3d0868d0baa 0x17563ce83d30d4e 0x1592508c0930815 0x19e2509c5670706) (w 0x24c0cb840b0c4a 0x1a044e284830a4e 0x18962e186ab11c2 0x16cc3cd8391141e)) (q (w 0x1e2250ac79f0a6a 0x285e115825f063a 0x28464e28a110905 0xf542b38a170d85) (w 0x194419883cd099a 0x284433286610c76 0x18241a186490cae 0x1e2c3cb86250a7a)))))))) (q (q (q (q (q (q (q (w 0x16cc3cd868d0722 0x11a42d1859b142a 0x1a9c3cf846508be 0x192a1a1c5d50f42) (w 0x23842d9879b0722 0x133c2c686690c9a 0x1e843a8878b07a6 0x13361a186a70f3e)) (q (w 0x1dfa29ec25f0ad1 0x149c020801b0126 0x1a041e084870906 0x133c334864d11c2) (w 0x17cc3c345d58722 0x17ce3cf84870b6e 0x1a3431e85810b85 0x1aac29381970cf2))) (q (q (w 0x17cc33088e10d0a 0x1e6c3d0878b0f2e 0xf3c29a879f0b66 0x1e2c29a85d507a2) (w 0x1e6c1c883430ea2 0x1756353879f0b66 0x192420583410661 0x24c00085d70cae)) (q (w 0x121c24180410036 0x19a432688e10782 0x9b4154401b899e 0x16a43a982af111a) (w 0x145428f825704be 0x1a8c3d085630ace 0x19542148a010cda 0x1e5c24384830126)))) (q (q (q (w 0x16cc3cd83910f16 0x19a4470879f0f0a 0xf5436189e109a2 0x6c1e683d1079e) (w 0x16cc3cd83910baa 0x1e742c788b90b1a 0x1d443c58343099a 0x6e353879f0f42)) (q (w 0xaaa049c0d908a9 0x125450743318386 0x6e353879f0036 0xcba1a0c3010019) (w 0x13360be834384be 0x1e7a24cc0dd0931 0x1e4c3d0858b0b6a 0x19fa00dc01b0bab))) (q (q (w 0xd8422745f38bc2 0x171c46884d08c13 0xc6446c84d08c4b 0x192e04d81068c93) (w 0xdf6289837d0a19 0x52a33fc36b08a9 0xfc4273468d91aa 0x1d4635484868d4f)) (q (w 0x1e223bfc971098d 0x24c44ff475f8ebe 0x5a43af47978e1a 0x1d7e361870d0f12) (w 0x1e243af879713d9 0x225c29b879a8ebf 0xe0c1bc88830ab6 0x1e5e01483cd07f2))))) (q (q (q (q (w 0x150415c823d062d 0x17242e385830b02 0x1606352875e8a83 0xcac08480970215) (w 0x1a9c23784e4812f 0x13841fb877a8d4b 0xd341bc8a0887ef 0xd341b08a088ebf)) (q (w 0x5bc4e88784912f 0x223431d831d0b1e 0x231c34d86c31106 0xa43c4879707f2) (w 0x1cbc4d687728d87 0x23841b0844f080e 0x1b0c27185810c66 0x16d41fb87930f3a))) (q (q (w 0xa423987a30f42 0x6c3ca88b90d82 0x1e7436184e887ef 0x11cc3d187a111ba) (w 0x1e5445c86c10052 0x105430444e38036 0x22e4360802908e6 0x1c2a2c0c01b0f2a)) (q (w 0x1dfa304c34b0a3a 0xa41a6834b0b02 0x1e541fb84e30d82 0xfe44eb43f78036) (w 0xa423984e909c7 0x6c3ca88b90d82 0x1e541fb86af0b03 0x11cc45c43f78036)))) (q (q (q (w 0xa427184e08d5f 0x1abc00d87950d82 0x1b0400d87950052 0x1abe2c687a089c7) (w 0x444361c8a30295 0x115420380bf0e5e 0x1abc3c88361089e 0x123c0a686c10052)) (q (w 0x12ec386858109b6 0x1e5427184ab0f26 0x1a7200dc3f70036 0x12bc1ab43f78bc2) (w 0x23442e444af8962 0x129417884d30963 0x142c01281cc89c7 0xa0413a45818a1a))) (q (q (w 0x229a34ec2ad0556 0x37433f46af885a 0x10cc1d988868e17 0x1cbe17583188e1b) (w 0xc6a3b9c5070555 0x1454285477f85d6 0x220e01981088f2f 0x23c2443c34d0ef5)) (q (w 0x2fc38a488d85d6 0x228e0a680808e2b 0x171a453c8e3090d 0xe0430448d5929a) (w 0x24c6062814a91b3 0x1fa4a6c3d30aad 0xbe4194497180b6 0x27460a48484935b)))))) (q (q (q (q (q (w 0x142a2b7c2f10add 0x19c42ad49d786ca 0x27b62bf85c693c3 0x8f611c823d0bc1) (w 0x246a4ffc2770329 0x5f41954a01879a 0x28461d8897c941f 0x1d444f183cd1249)) (q (w 0x1ab42e185c90b32 0x19a433588e10d02 0x280426747518a6e 0x1e7400d878f0ea2) (w 0x1e1c3c9879b116e 0x1e8c2db85b50b66 0x16ac3ca86c10f42 0x181444847518d82))) (q (q (w 0xfde1fb851a8f37 0x146e20c80db08a5 0x163c3c283650125 0x1bac22c801b0f1e) (w 0x1e543a8894308da 0xf844b047518f42 0x6c48d878e8f3b 0x1e4c38a89c2924b)) (q (w 0x1e3c2db85b50f0e 0x103c30289d90036 0x22641ab86750dd6 0xf341f083e7099e) (w 0x1e543cc878d124a 0x6c3c787510d82 0x1e721f3c8b908b2 0x1e34501891b081e)))) (q (q (q (w 0x1c5600d878f0f32 0x22da3c3c28304e5 0x1d4436083e70e2a 0xec44c243e78f42) (w 0x1d4633884d48e2b 0x27ca0f8c1f10a59 0xda41e447938396 0x1e8c24a85d4916f)) (q (w 0x10821f3c3e70f2a 0xd944b145d5885a 0x11540508a028f2b 0x2744e148b986ca) (w 0xe1c4524925814a 0x16ac36049438a16 0xf344de43e787ce 0x221c09689728d83))) (q (q (w 0x1e343cc801b0f1e 0xf2200dc3e70ef6 0x239416c43e7825a 0x1e3613182a68ef7) (w 0x13123c7c0c51345 0x18923ccc3dd13c2 0x1482312c4a502d6 0x2292443c38703ca)) (q (w 0x2840cc48e589e2 0xd9c22a49618042 0x223624a888c93b3 0x171a4f0c3650f5d) (w 0x11524f1c3190b3a 0xaec3df49f388ea 0x1e160338784942b 0xe8a50bc24d044d))))) (q (q (q (q (w 0x172250cc3cb07c6 0x7ac1124a1b85e2 0x115421688a8943b 0x25d21b3c98106ce) (w 0xaec32449818bc6 0x46c2ef4a1f88da 0x9ec2e34a21822e 0x1dfa13dc2f30632)) (q (w 0xd5a179c2eb12b6 0x1384511c4b9096a 0x440068756944b 0x1e5a513c0070f6e) (w 0x1943d6479789da 0x28ae12882249453 0x229e08e88a7099d 0x8a2516c42d083d))) (q (q (w 0x89a49ac227126a 0xebc1d14a2f84a2 0x28c64718482875f 0x1edc5134a3389a2) (w 0x28d61f684e6944f 0x28de12c82c9065d 0x28e618082c70655 0xcaa402c2531009)) (q (w 0xc045134a3b8602 0x2640a34a3d860a 0x16942e140998286 0x28fe0e082228b4b) (w 0x289a520c115128d 0x1c22521c2c70592 0x18bc4b7416b82d6 0x22a2317c2f1128e)))) (q (q (q (w 0x258422a4a45888e 0x256c18d4a47889e 0x292e2ea84549493 0xf22526c09f0339) (w 0x1abc22a43af875e 0x26043bf46af8792 0x7241554981847e 0x66c0cc8228949f)) (q (w 0x144c0ef81cc94a3 0x185c16a41cd8a16 0x294e1c385108c2f 0xd5a52ac3650a25) (w 0xd940e64a5786c2 0x25d433884d6839b 0x13f427f89d689af 0x25dc35789c294b3))) (q (q (w 0x10b452246af86ca 0x296e12a89ac948b 0x14252ec3650a21 0x2472028c5d90bd6) (w 0x6ec3c645d9918e 0x18742f3821f05aa 0x187625a812c8bd7 0xd7c529478d89d2)) (q (w 0x44c056813086bf 0x19c03886bc815b 0x1cec03186ce8227 0x1c43a041138226) (w 0x294e02e8088923b 0x1fa439a815f0d91 0x1cec087871694bf 0x44c00d4a618f92))))))) (q (q (q (q (q (q (w 0x1f8c038873494c7 0x34003863094cb 0x9040034a6790ce 0x1c3ac4a69848e) (w 0x88a535c7d3001a 0x34003819b0332 0x10244e34a6d8372 0x29ae0088a6a8813)) (q (w 0x13d2536c01114d9 0x443a28007001a 0x443ae4a6f8e8a 0x29c63f58007001a) (w 0x15942b483b512a1 0x29d6278851294e7 0x88a53bc4f10a19 0x107a53cc1e103b6))) (q (q (w 0xc40814a7b885e 0x7840ed82268063 0xf541ee882694fb 0x125424b872894ff) (w 0x1c9c23686e49503 0x213423686f89507 0xe8424685be950b 0x178433d81968743)) (q (w 0xf061c883c0891b 0x13520e3c1c70559 0x1294427467b87aa 0x131a543ca810e36) (w 0x131a544c4e512ae 0xbdc1954a8b8866 0x2a3e16f8a78951b 0x131a548c0211161)))) (q (q (q (w 0x2512549c34b069a 0x2a4c4c74945950e 0x2a1e29b8746931f 0x2a5622989dd01bd) (w 0x2a5e1f983f906ad 0x2a66125824514dd 0x134a54dc3510801 0x9745374a9d87a6)) (q (w 0xd4081425d84ae 0xd141f88608953f 0x164c3984609869a 0x2a8e1c884869543) (w 0x1482552c3fb06ad 0x99a553c1e9070e 0x184431181910346 0xb6400c80910bba))) (q (q (w 0x1854313821f05aa 0x68e0f783170c66 0x18cc313804105b1 0x1060f783170346) (w 0x1cfa0d1c1ef0a51 0x12c0974529892a 0xf1e1f683c68c23 0x1482554c025148d)) (q (w 0x118c37d4aab8706 0x118442c446388be 0x1bda230c4630e0a 0x1b9a231c83108da) (w 0xb041974aad88da 0x1184231883c955f 0x118e47d88d288c3 0x9d2558c0db09e9))))) (q (q (q (q (w 0x2ace15582a7013e 0x29ba55ac385006d 0x237255bc3050602 0x29ba55cc34b136e) (w 0x44a55dc25b04aa 0x1d2a55ec3eb07fa 0x2b062c58abf8b66 0xb7655982dd054d)) (q (w 0xda498c14f1261 0x424012837f86fe 0x5d43a0402588aa 0x289a45fc8bf0d7a) (w 0x1cc2561c25304b2 0x11bc0964997932e 0x25fc2744ac589ce 0x98c2be8290958f))) (q (q (w 0x4c416b85c70156 0xbc42fa88e70d5a 0x28a651486c49593 0x13ca565c3d309a9) (w 0xcf44b044f3867e 0x154e280855292c3 0x297a521c2c31485 0x5e451c48bf917e)) (q (w 0x28de0c18a369473 0x1c52508c33b1421 0x443454715867a 0x71e06e81c68d17) (w 0x187a3afc3810ebd 0xcd432a461f86a2 0x291619e8a448cab 0x1a2a1b3c00906cd)))) (q (q (q (w 0x5cc50f468b8372 0x297e3e98a6a943f 0xca2535c8d709a1 0xaf45364acd857a) (w 0xe443bb4acf8582 0x2b4e14182a895a3 0x1d4e16082bd0ea5 0x2b5627f85010ac9)) (q (w 0x2b5e00681b90331 0x2b66286837d0a41 0x207a2f9c5f306b5 0xa9a56dc6d507ae) (w 0x445284add8392 0x91c0dc8a69001a 0x443224a698482 0x21ac56fc007001a))) (q (q (w 0x1e6629b879895c3 0x14b2571c3910911 0x12543fa4ae58722 0xfbc1f5818c95cf) (w 0x2bae06c82a895d3 0x67a576c4b912fd 0x13f4003800d0022 0x9a6134868a95df)) (q (w 0x2132578c0110331 0x2772579c7270936 0x9641344af5882a 0x48c1704af784a6) (w 0x71c558412385f6 0x2ac60df822685c3 0x9a257cc0db0551 0x2bee15482ab0386)))))) (q (q (q (q (q (w 0x234626888d113d9 0x27b63a585b30e8d 0xcbc27281e3012d 0x443744afd830e) (w 0x1bf400386fd001a 0x34003865895ff 0x66a580c85f0022 0x1d8a581c011000e)) (q (w 0x208c008800d000e 0x2c1e087871a960b 0x210234bc1ef0d2d 0x2c1a584c81f0722) (w 0xe444d14b07823a 0x244c289dc9617 0x18c42c58644930b 0xa2c0068011000e))) (q (q (w 0x15942e882550a06 0x1602145c5ab135e 0x140e2798adf057a 0x299a2e8c4f30b01) (w 0xaf44eec0110b16 0x1ec2281c5030ba2 0x164c3d945d18b26 0x44003876c95bf)) (q (w 0x93c2814b0d801a 0x1432587c50103c2 0x76e279850303b6 0x140e43d85930f7d) (w 0x140c2c5858f0f79 0x2c462c587028a07 0x2aa600180091551 0x2c4e42b858b10b1)))) (q (q (q (w 0x14040ed8acf0a05 0x45408e870883b7 0x2c562c5884c959f 0x76a58bc1110e21) (w 0x16b4145854b161e 0x17342b241db8b56 0x1b5218fc31f0517 0x1b822e6c15702b6)) (q (w 0x2aec03186d913ba 0x277612a825f0b56 0x2c32587c00d0029 0x27743a9485190a2) (w 0x95412789af057a 0xc7c0ed85cb0aca 0x26bc2b2824f0b02 0x13cc18f81db0b96))) (q (q (w 0xca20edc5ab0b5a 0x215a0edc1db0516 0xc0c195428b8b16 0x16060088a66863f) (w 0x172e393858b0e49 0x1d2a3a9c58b0fb5 0x1d3242bc6df00c6 0x277637089af80c6)) (q (w 0x6c12f88570b16 0x76e2d581db049e 0x2202533c3ef0ad1 0x24c21c0c3790702) (w 0x247440f4b0d821e 0x2c6611a831a923b 0x68a4e9c9d31181 0x9341964b1b8a6e))))) (q (q (q (q (w 0x2c7e129832c963b 0x20ba590c77b090d 0xadc0204b238b1a 0x2c962c5858f05ca) (w 0x2c9e10b82110109 0x1cf2594c48f0285 0x1e44595c6d100c6 0x8940f5852a965b)) (q (w 0x132e265896e965f 0x2cc6250849d0c8d 0x87a4e5c4691395 0x160c24646178c2e) (w 0x15fe2e2848d8afe 0x6610f80190321 0x620c8c5a5099d 0x52a00cc5db0c1e))) (q (q (w 0x7244584583817e 0x183e2ce85c48b4b 0x1cf2458c49509a5 0x2582599c82f023a) (w 0x166c2e34b358736 0x1acc2d18a6a966f 0x1922535c5c711aa 0x1926535859d0b36)) (q (w 0x159a08dc11b0ba5 0x27ea535c6d107fa 0x13a259cc3190cba 0x12d454b4b3b87da) (w 0x26dc59ec4e909ca 0x1b4438c8b3f9022 0x5840ae81531062 0x1bdc3fe8835029a)))) (q (q (q (w 0x14942434b4182b2 0x7ac4cc45258b92 0x2d1618287669687 0xcbc18282c90ecd) (w 0x2d1e0bc8a39065a 0x28e412382410ecd 0xc045a24b47968e 0x22c61ee88b0968b)) (q (w 0x26da5a4c0cd0ba5 0xdd431f43df87be 0xf4215808b002e 0x134426985c70756) (w 0x1aac09981310296 0x189c2fb85e511ae 0x43c25282d70c5a 0x1254346403d85e2))) (q (q (w 0x16d44174375823a 0xe2c1c285688757 0x10ae4db84e48717 0x51a2f2c10f05ad) (w 0x11e454b45f7886e 0xb5a31fc4e509ce 0x1d9a5a5c319052a 0xa6c16a4b4d860e)) (q (w 0x1c440d429b843e 0x1854313829a969f 0xa5414b86168537 0xbac14d86331182) (w 0x24f41dc8356852b 0x18c36842978ace 0xee638c817d0537 0x46a30ac25f14cd))))))))) (q (q (q (q (q (q (q (q (w 0x3245a44117822e 0x185e24a85c68237 0x28d2533c3031699 0x10cc14b4b498312) (w 0x2d360f58928852f 0x20f432484950755 0x1f2c41f82eb02c2 0xe4459043ab9062)) (q (w 0xeae1d5873c9063 0xeac5a8c58b1075 0x162c41e43ab907a 0x149416c4b539076) (w 0x2d5e1c889fa96ab 0xb52552c3f51549 0x2444ff4b5983de 0x2242048c2d905aa))) (q (q (w 0x8ac48842d5817e 0xeae1d587e493ff 0x2d3608e8b4d05b1 0x20f45adc5ab16a1) (w 0x34446943ab8756 0x27c60f489f096bb 0x24225fc4bf0a8d 0x10431982b90c4e)) (q (w 0x15a2048c1ef0636 0x15621fdc51d07f6 0x10429d85478b42 0x18dc2c589410122) (w 0xa9a29dc2350636 0x1dfa5afc283050e 0x2d3439e49ff93fe 0x162c41d85b5105e)))) (q (q (q (w 0xbac4ff86330c4e 0x20f43f287cb107e 0x15623c8c7910f5e 0x16d459949ff8b32) (w 0x8cc5354b338f96 0x14d429f80910456 0xa4c3b288330ff6 0x1f2c17583ab0f5e)) (q (w 0x15fc0d140918fca 0x8bc11686850d56 0xb64179862b0c4e 0x24459981ef05d6) (w 0x16cc41b853b1072 0x1d9441987fb0ad6 0x1f2c17587af0526 0x20fc3c8883d0fca))) (q (q (w 0x20f45ad883d16a2 0x68e1c889688123 0x18fa1d5c1bf1565 0x2d0439e453b830a) (w 0x246048857f8fca 0xeb401f820700a1 0xb642e480c10186 0x179c35689bf0266)) (q (w 0x19d433586050bf2 0x2c7a01fc10f05e2 0xaf4160876714ce 0x299a028c7af0122) (w 0x144195832f04b2 0x164443d40518122 0x125442640c18b1a 0x1943f140c390fe))))) (q (q (q (q (w 0x20aa2fcc735040f 0x18c00d463f80ca 0x20f62c686e08f23 0x1fca4b4c58d15c1) (w 0x1c44164a678b1a 0x2cce113801a94d7 0x271c26884451135 0x110422186c2888b)) (q (w 0xf7443c4445888a 0x226e032882c8d87 0x20925a0c0450289 0x1c400d4b4d80e2) (w 0x2d6e2c8872496a3 0x1b725b0ca650035 0x18c3714b6380c6 0x1aec032871696cb))) (q (q (w 0x226e44d86e296cf 0x29fc36783d30db9 0x2da603286de94ff 0x1b7c22f81110811) (w 0x102637086bb0da6 0x20a24cec1111339 0x1c44154b6b80e2 0x2dbe03186e096db)) (q (w 0x2dc637a80710dcd 0x28561588a150dd9 0xac615882b50de1 0x1d3a15ac0710de9) (w 0x2c0a5b9c82d00e2 0x1b7a581c1b9001a 0x4442224b7580c6 0x267624b899c96ef)))) (q (q (q (w 0x2c122c0c8670b01 0xacc3624b7980e2 0x8d44f34b7b8dc2 0x2df60cc82a693cf) (w 0x2a725bfc58d1055 0x1b4a338c9e70ce2 0x1d3a4f3c6e3092a 0x44442445298a52)) (q (w 0x127c3234b818e46 0x162c3a5449f8946 0x2e0e08e84448947 0x1f245c2c0710e65) (w 0x2e2603186c6970f 0x111608e84970889 0x6a5c5c0710f91 0x45438b4b85970a))) (q (q (w 0x1ab42b74b8d903a 0x70c559456f91c2 0x2e462c68726971f 0xb625c9c0650da9) (w 0x18e4316831b043a 0x1c3c2c78726843b 0x20f641e86d0972b 0x17404047918f22)) (q (w 0x212c5bb8724972f 0x3045a94b778b22 0x2e6e02d81429733 0x1c624b4c9690ecd) (w 0x162c3184b919722 0x1c0088b0e973b 0x2e7e2528724961f 0x2025d0c11d0f49)))))) (q (q (q (q (q (w 0x17409f4ba3806a 0x2e6e1868b9a974b 0x2e9e1de80990c21 0x1b025d4c4951705) (w 0x6745be46c1817e 0x21345d4887e833b 0x21c25bec8ff0b1a 0x2db400d4bab92ba)) (q (w 0x2ebe2c58828975b 0x33a162c2c51105 0x125432445ed8bda 0x239c3198b4a9107) (w 0x2baa5a5c5fd1112 0x50a5d8c2bf04da 0x2b043a64ba7974e 0x209429b88269767))) (q (q (w 0x1eb4159882a976b 0x2ede05a810a8567 0x3400380110c85 0x2d6e5ad87189773) (w 0x3400380110c81 0x21cc24a88468c83 0x2ef60aa87129777 0x1f924fcc1ef13f1)) (q (w 0x8542b24bbf8b1a 0x2c0e1048b029783 0x3400885930c61 0x29ba5e1ca27000e) (w 0x1c439f4bc596f2 0x163c5704bc7903a 0x2f2616382c91486 0x2f2e426858f0f61)))) (q (q (q (w 0x2f360aa815f0d75 0x2f3e183830315c1 0x21325e8c1830659 0x21c443f87271482) (w 0x43c4a34bd38fb6 0x1f6c43f87270e9a 0x2e165c287c897ab 0x2f5e3e0858f10fd)) (q (w 0x192e06c864b15d5 0x2f660d781b304c1 0x1af21a1c1830685 0x215a0b5cbcd02d6) (w 0x5544df48578b16 0x2f762c786e097b7 0x2f7e37180650e9d 0x163c3ed4be1905a))) (q (q (w 0x1c5a5f2c7a517c7 0x1fdc410882d007a 0x2f9e355896e8fef 0x1b1a5f4c2f9163d) (w 0x111603186bb088a 0xca25f5c0bf17b5 0x56c3784bed84aa 0x5cc3734bef82c2)) (q (w 0x163c43b417382c2 0x18c35c4bf18f76 0x96415e8ae097e7 0x2fd6196832b04a6) (w 0x4400680070ed5 0x21344ce872697ef 0x16340638704933b 0x56c0aa86e4818f))))) (q (q (q (q (w 0x1b9c0b3870897f3 0x97c0c6416797f2 0x19025fdc32b0652 0x2574333464190c6) (w 0x21da333c58d11fe 0x11b4415495d8b1a 0x2ffe0388bfd8dea 0x3006426811d0fb5)) (q (w 0x1f6a5fbc84517ed 0x11b435c4c0388da 0x134c5fe83d50dc2 0x5f40894c0589a2) (w 0x30262c686d0980f 0x2df240dcb7f1035 0x11b443f4b7d887e 0x300c3774b7f8e0e))) (q (q (w 0x302e25287269807 0x303638b84a51059 0x303e43c84a50e45 0x1c5c4168761007d) (w 0x2b245374c1180e2 0xcd4608874f0e12 0x2dc45c38acf090a 0x19a4470866b1502)) (q (w 0x94c12f86409503 0x302e605887e96e3 0x20aa609c0711045 0x2c8c4264c15975e) (w 0x2ba657485669647 0xcba60bc58b0b01 0x44c12c8c1982fa 0x2ff41e9888e9837)))) (q (q (q (w 0x307626484d109a6 0x307e0af81710dcd 0x307c35e815b0d71 0x308e12a89689843) (w 0x1c62612c2c111b5 0x290441b4c278b1a 0x23fc4798b230e32 0x20e2614cbd30b1a)) (q (w 0x2d7c559495d92ba 0x20b45da85c89857 0xaa42fe8582985b 0x2ea617c10f1592) (w 0x30c609e81430876 0x266e24a899b1121 0x30ce1828c070659 0x30d621f85b51731))) (q (q (w 0x2fda61bc17d1319 0x2df261cc3050602 0x20725bec15b186a 0x1e6261dc7c91336) (w 0x279c5dd8849046e 0x283a11bc5c1092a 0x16ac5cc47998612 0x2e3a507c43f16fa)) (q (w 0x16dc5cc4b7d835e 0x1c62507ca0f087e 0x95401e8329060a 0x1d943fd88330f96) (w 0x29825c7c767107e 0x250a530c14b00e2 0x280c06d88bd033e 0x2eee24c89c306ca))))))) (q (q (q (q (q (q (w 0xcac19482590319 0x30f60d681af0622 0x18145c38891178d 0x84c1944c3f8cea) (w 0x3072620c2530106 0x51a61fc945187e 0xc1402b8219064a 0x30fe2648c3e9887)) (q (w 0x19a447089d1178d 0x13244a28c3f183a 0x301e603814693a3 0x307419a8c11170d) (w 0x268a61fc94513a2 0x27345e94c45871e 0x17f444488e70cd2 0x271a4e6c4c9128a))) (q (q (w 0x2ffc5c38bc7023a 0x56c07284c9128a 0x47423689c6988f 0x1e0c52f8ae1092a) (w 0x212624c15b17ee 0x2ff461d4c4b82fa 0x30ee0388bfd905a 0x313e1548c4d817e)) (q (w 0x313a628c50708ad 0x3132627c15b01ca 0xca2626c15b01ca 0x301a629c2551782) (w 0x3042603c30500ae 0x304619a8b8700c6 0x301c4a289d1183a 0x10dc219868b18a6)))) (q (q (q (w 0xd84283848106aa 0xaac22b845311f6 0x9c42bb8499189a 0x3942648c4f04da) (w 0x56c50785b5169e 0xa8c226851293a3 0x115428388c4989b 0x282c12a848106ae)) (q (w 0x5f40444c4f836a 0xd2c28b811304a6 0x15c60384c10766 0x313415681cb0332) (w 0x15cc6238c490176 0xcf42038419081e 0x16d45a780e50992 0x2ee4e882bd141e))) (q (q (w 0x145e0ad80e51875 0x142424084350af5 0xab422b845306c2 0x2d3c07284c90176) (w 0x16d428b80bf141e 0x311c60884d08177 0x1a2c12a8c33128a 0x143422984ff08b2)) (q (w 0x15d42bb829f15b2 0xaf428b80bf0176 0x16d45a784c913a2 0x30f205dc15b141e) (w 0x306461e429f9836 0x132414f443584b2 0x2ee07280bb0582 0x254233846b0ca9))))) (q (q (q (q (w 0x19a44fc848509a2 0x22241d488e71232 0x22444d183750bfa 0xa7e08e849502b6) (w 0x30dc46b88b10da1 0x2e3c38c862d1072 0x9b4345803d13f2 0xa7c05f82a904c6)) (q (w 0x20d43e585b3106e 0x20fc3b287fb1066 0xea62b5815b105e 0x13444f382370d85) (w 0x27e436d423789aa 0x179c03186d30d8e 0x213a235c2370cea 0x2a0a361c7dd023a))) (q (q (w 0xa4241acc0317b6 0xcfc2b8879d0172 0xc04194856113ae 0x158457789d68173) (w 0xdd452f429184aa 0xca41828c390f06 0xa461e680b90522 0xf2c3698c450d8d)) (q (w 0x56c264894500c6 0x22542b98a028ae3 0xa44555840513ae 0xd941e48a590ae2) (w 0xea40ad80e50992 0xa4605d8a0f0b6a 0x2746152857514a9 0x2ec50783a90522)))) (q (q (q (w 0x246a148c0bf0b6a 0xc0456b4a8387de 0x30dc0be832b15af 0x211c1ba887297b7) (w 0x7bc3ee4c078faa 0x13b460389b10a5a 0xf341f48681114a 0xf2c1e48669071e)) (q (w 0x52c41a8b8109a2 0x2a0c5ed8945139a 0x1324153836514b2 0x37405f815b01ca) (w 0x16cc14889d101b6 0x283c2da80bb0752 0x223c45886e08523 0x13245bf846d150a))) (q (q (w 0x15dc4e143e981ca 0x1152447c2a9106b 0xa4444748b19286 0x2ec2da8a0f0752) (w 0x1f2c14f88368523 0xa7e417883f1066 0x15c4de810d0289 0x10dc21983cd060a)) (q (w 0x2a0c24083c90ae2 0x280c22c8aa706be 0x14442b9819f15de 0x394264836514aa) (w 0xa4415182bd02b6 0x2fc14f80db01ba 0x15ac2da80bb0b66 0x6d43ce429f941e)))))) (q (q (q (q (q (w 0xcf4203840f1892 0xea61d984c086bf 0x15c618280570289 0x1c64402c17d1009) (w 0x18c26886d1007e 0x1f2c3b38461092a 0x20bc41f87650ff6 0x223e0ad80e50992)) (q (w 0x270c1b2835f0791 0xaf4447829f0176 0xd7e50785b50522 0x17644e6c5731149) (w 0x17664e1836514b2 0x15c662180490ae1 0x8da0a4c14905b5 0xe2422a423787d2))) (q (q (w 0x17621f4c0391366 0x283c14f888f06be 0xa4415e80bb0b6a 0x96c28f8a728177) (w 0xa7e0d685b30523 0x18c369811d0d8d 0x19d4302835f8296 0x56c05f829f046e)) (q (w 0xb0421a85b30b6a 0xcc426480e50176 0x67a05dc0bb0582 0x2ea11bc0db01ba) (w 0xc0456640bb8b6e 0x6cc2a18261031a 0xdd41e688ec831b 0x66440c876b0676)))) (q (q (q (w 0x18ba14fc7950eb2 0xee2198c4a5021e 0x1fec41987cb007a 0x2f1a1dcc83f0eca) (w 0x266c417451f9502 0x20fc3e584610b72 0xa7c61d47658992 0x37406d82a70b72)) (q (w 0x56c50780bf0eca 0x14bc4bb429f81ca 0x145c417ca550ff7 0x2b82419c0bf0b72) (w 0x20bc61d499b982e 0x1d9414f82a30b72 0x2fc507815b01ca 0x20be1828340853f))) (q (q (w 0x21f24d9cbd510e1 0x11b42c584d1173e 0x222447386691366 0x44c2668a610bfa) (w 0x274605d80bf02b6 0xcbc574830515ad 0xf242b0855f0652 0x36c1b289d714b2)) (q (w 0x13cc50780e50536 0xf0a540c0210176 0x141c10a8951072a 0x97c30a85670652) (w 0x16fc4e88a8107de 0xf4c43a42158176 0x307426a858b181a 0x222447386691366))))) (q (q (q (q (w 0x2f521caca610bfa 0xe542fe846d11ce 0x2f6c30acb4d14c2 0x2d3c06d81131826) (w 0x2fc507815b01ca 0x23b24a8c0210176 0x250c2278aab0916 0x2e641b289d714b2)) (q (w 0xa9c10a89510b7e 0x85605d829f09e6 0xf3421e854d0acd 0x266c26a80ab04aa) (w 0x2ae2c380bf01d2 0x3a62798a550535 0x1b7c245c58b0dc1 0x161e05d854d80c6))) (q (q (w 0x19a4268848f0155 0x29842ff88890be2 0x2fc0ad899b100a 0xdf428984ff17fe) (w 0x13cc072850d1266 0x29545cc40ab969e 0x283c2c380ab06fb 0xabc05d829f09e6)) (q (w 0x2ae10a82a3057a 0xe542c3c8051335 0x29540ad80e517fe 0xa8c055854d1732) (w 0xa7c2798215057a 0x303a055c0bf0176 0x85660684d507a6 0x56c07288330ec9)))) (q (q (q (w 0x2ac15280bf141e 0x2b3412f854c853f 0x27c13a82a516be 0x39430a43958176) (w 0x2e640be8a5502b6 0xa7c2798395031a 0xa9413a8b5f0656 0x2fc055809f0542)) (q (w 0x2ec07284c90436 0x270c1b28a4a813f 0xa0c135832b0772 0x270a055c2a904c6) (w 0x2ac13a8b8f014e 0x44c2dc82a904c6 0x27c0ad8a0f0176 0x314c0538c508157))) (q (q (w 0xa0c3458275171e 0xa7e12f832915aa 0x56c50780bb0156 0x27c15482630556) (w 0x23b42b089d68157 0x2e640e584630736 0x13cc141826b159a 0xa9620b89c28543)) (q (w 0x16fc1508275171e 0xa8615482630556 0x2ac150829f0225 0x27c15482ab04c6) (w 0x2ae0ad8a0f0176 0x7ac2f38149170d 0xe7c26a85330cea 0x270c1e685050a2e)))))))) (q (q (q (q (q (q (q (w 0x9542a485670aca 0x12041aa83510d16 0x115c229837b08b2 0xab400580a704c6) (w 0x16e444784c90d3a 0x2ec04f80ab057a 0x52650780e502b6 0xf2422a842d0f39)) (q (w 0x24244e1836514b2 0x1fa150c113053f 0x7dc2a482190642 0x97c56a800d00aa) (w 0xd5c208845680ab 0x159c2b283f50a0e 0x1540cc80110a92 0xaf40e583fb07d2))) (q (q (w 0xa8412f8ad51212 0x27c2dc888f0292 0x2ac15e80e5141e 0x13cc52a83a080ab) (w 0xdec240843306a2 0x28c053845708a6 0x28e34e82ad0016 0x100422b85070ad1)) (q (w 0x9546278351081a 0x394264829f1336 0x5262798a0b1212 0x1f6443e84e30e49) (w 0x19d42f389b30b16 0x15941e6853509aa 0x114c28384590a7a 0x313c402840d08ae)))) (q (q (q (w 0x13cc07284c91336 0x16fc0a4825f1212 0x132407282bd0146 0x27c055805516a6) (w 0x1560ad8a0f0176 0x1c9a051c805187d 0x1df4434887f007a 0x3072055c7db1026)) (q (w 0xcac0be89450a3e 0x13240d982bd15a6 0xffc620414980e6 0x12041aa83510d16) (w 0x115c229801f06c2 0x7de1548275014e 0x1cc0a480a31335 0x27c02a84c90226))) (q (q (w 0x28e072815b0176 0x10b4297889511d9 0xd9452c84551286 0x16e45cc80a31386) (w 0x39405d809f0992 0x162c43a40a380aa 0x13541e98c0c8293 0x64c3fb421989a2)) (q (w 0xa8610f8071170e 0x186c46b821509a1 0xca40be822b0542 0xaa413182830656) (w 0x132410d82bd031a 0x8640a48c0a831b 0xfc393414989a2 0x204c3be887f1816))))) (q (q (q (q (w 0x2eba10ac15b0fb6 0x2f6c055421980e2 0x6dc0c6826b08da 0x98c0dd81cb03ee) (w 0x2e6426482a90556 0x56c05d809f00aa 0x129401f418d81ca 0x1f643bc887d0e4a)) (q (w 0x56c10a858b101e 0x5242368c0a807f 0x266c402803f183a 0x56c039818d057a) (w 0x44c02a80bb01ca 0xd9452c88b0807f 0x2e64279803f00e7 0x2ec04f80550146))) (q (q (w 0x225c59a88ec807f 0x250c4528aab1406 0x2b641b28a5913ae 0x27e2c5887c80ab) (w 0xfc16080bb16f9 0x28e10c8b6c807f 0xa8c54041498176 0x2ec2dd8a0f01d2)) (q (w 0x2a0c5a940e9807e 0x3a414f8b52831b 0x2ec5078149031a 0x9a457b89ac81d3) (w 0x7de27f850a831b 0x13cc10ac0551731 0x1e5411b42198b76 0x13cc0398b988543)))) (q (q (q (w 0x52410c85bb0643 0x3a6074803f0176 0xca40d781c305b9 0x28a0a4c2c104b6) (w 0x16ec279821986fa 0x2ec01f80e90386 0x2ee1b28454807f 0x2fb2074c5bb09e5)) (q (w 0x1e645b7437d860e 0x215a1cfc99d072b 0xe862648bfb0f32 0x340dc800715e1) (w 0xe7c1d0830305ba 0x13fc2d7814906fa 0xa8c10c42dd83b6 0x16b427980bf05ba))) (q (q (w 0xa7c5cc42198b56 0xfc2d582190146 0x2fea10cc0e502b6 0x19441e042dd872a) (w 0x280c60a860106b2 0x2fc6268891089e 0xdf414f8bfe86fb 0x152c12a8567079a)) (q (w 0x2a1416e82bd15c2 0x11640a485af179e 0x13cc43884c908c2 0x16c460185ab0b5a) (w 0x56c072821908da 0x16ac01f4219807e 0x115c1bd848085bb 0xb74051437b88a6)))))) (q (q (q (q (q (w 0xe5619d88a886fb 0x8521cfc36512ee 0x8562d684f316fa 0x85416082a315b1) (w 0xfc1be85ad09e6 0xc8210ac2dd0432 0xb7410a837d0b5a 0xfc2d88219007e)) (q (w 0x19e403785dc807f 0x14b4090811f032e 0x19a447086811546 0x1cfc294839109a2) (w 0x15ac39587370b6a 0x1ccc2d9874703de 0x1d34251803f0e76 0xb0455b406f807e))) (q (q (w 0x2ada08fc4cd141a 0x1324090c32b086a 0x29ba10ac03f01ca 0x86615e82c1100a) (w 0x307c35e803f042a 0x394037814d02ce 0x11b43a6406f807e 0x2e2037c03f00de)) (q (w 0xca455d83c904da 0x2e61b28745156e 0x15c210ac1ad0521 0x10dc27a85110abe) (w 0x126415180db0e1a 0x1e7420789c31406 0x2e415e8a6f1236 0x179c5208709042a)))) (q (q (q (w 0x1344480867506ca 0x16d43a3873f0a52 0x1ccc39c87450b66 0xfc3a6846d0e9e) (w 0xfc3a684a300de 0x307c08f86bc8173 0x39405c814d02ce 0xbbc24640b9807e)) (q (w 0x2c6c118896f0b86 0x19ac34089410d5a 0x14dc26886690cde 0x240420a8bba823f) (w 0x16cc3a3811f0a52 0x1d3c3a1872b0e8a 0x1d3208fc7490e9a 0x47c3a542318b16))) (q (q (w 0x47e3a6846d0462 0x307c35e82190241 0x2e408f814d02ce 0x1ccc07284c900de) (w 0x1d3425185ab007e 0x8c43a5406f807e 0x1bc08fc5b70173 0xc14320403f807e)) (q (w 0xc14580406f9472 0x18145f541219472 0x134413186750552 0x48439084a5007a) (w 0x21cc403877110ba 0x112c1b642198faa 0xc040b342918046 0x97c5f942dd95fe))))) (q (q (q (q (w 0x1ae40be86e485df 0xbbc38080630662 0x16cc37f832b0652 0x134444e82d885df) (w 0x1be2190c495023a 0xb8c190836d8b6a 0x1c1c37f81ef05de 0xbbe2d9803f0dde)) (q (w 0x2fc57588350225 0x18142f3835f1852 0x16d44a284d10cea 0x60c4da85b30992) (w 0x7bc190437d8656 0xc1461c8a5f0f06 0x2e1a190c2e31472 0x2bac131883516b2))) (q (q (w 0x19d42f38c2901b2 0x1324190894509a2 0xbbc1be821905c6 0x2fca10cc5b50b66) (w 0x11aa177c4c9086a 0xcbc12d82590b6a 0xbbc1be831102f2 0x6b40e182a704c6)) (q (w 0x16cc01f8219035e 0x1ae421a82dc8433 0xcac197820d0992 0x28e458742dd829a) (w 0xbbe0af8bcd0db2 0x1a6c35a84cb12e9 0x297c3c181ef0bd6 0xb8c51c812100de)))) (q (q (q (w 0xcac197820d0456 0x2ec4613406f829a 0x1ba090c3110e4e 0xcbc10682ef04be) (w 0x3022037c14d0656 0x9641558b6f01b2 0xb74090806f0386 0x57c195832f041a)) (q (w 0xfc10c814d02aa 0x98c01e406f8b66 0x5e441783268243 0x21c419887268433) (w 0xf435d432190ee 0x1b1c36586d70d7e 0xaa413180630dc6 0x19d4302835f017e))) (q (q (w 0x150c0bc894509a2 0xf2a01ec4c90436 0x179c2b7437d872a 0x19d4334866b0dca) (w 0xb7435c84d1099a 0x1c0c37c849500c6 0x234216ec6ef0e0e 0x1e0c2c082e3092a)) (q (w 0x28e44da83051872 0x2cac0318408872b 0xd7c05f8113053e 0x251426886750c0a) (w 0x2df42648b6f072a 0xfc03785b905ba 0xbbc182832a853f 0xd0c14f814d179a))))))) (q (q (q (q (q (q (w 0x1bc5be803f05ba 0x2c44382429f8b72 0x28e41ca8ae085bb 0xa0c5758b98872b) (w 0x8341ca83a18622 0xf40c1832b065e 0x266a01ec03f05ba 0x8342e583959472)) (q (w 0x5340aa832b065e 0x16e414f82dd007a 0xf60378b7d007e 0x28e44da83051335) (w 0x2ac1318c2e853f 0x1f6c5708c0b0e4e 0x48439243b990fe 0x203c3bc88650fb2))) (q (q (w 0x4865cc858b15d6 0xc8c1dc83e996ca 0x15b4312432384aa 0x21ec37087270156) (w 0x48404f43b990fe 0x48617183b9013f 0xa7c1a183230652 0xc8c090832a8647)) (q (w 0xa7c0b5829f0686 0x2df401f82dd0686 0x28ec57f412180de 0x1ae43728c3702fa) (w 0x1c0437f80630662 0x2dba191c6ef0e0e 0xfc191829f07d2 0xcbc12983a08653)))) (q (q (q (w 0xa7c19481830656 0xf401f81210646 0x172a194c06f16fa 0xc8c14f832902aa) (w 0x2df401f803d0242 0x3444d0403d80de 0x2bac13180aa80df 0x28a04fcb99013e)) (q (w 0x2ae5cc80d900e6 0x18c35c8a8317fd 0x2baa068c4c908c2 0x18c5a286d90d16) (w 0x297c3c184951706 0x26d41828c3905de 0x15dc22941219472 0x2132194c0d915d6))) (q (q (w 0xca414d845f088a 0x3441a1812102d6 0xfc2d985b5042a 0x92068c03d08b2) (w 0x117c5a2802581b2 0x26d4559830515c2 0x48622c81791472 0xca6068803f05b9)) (q (w 0x27a1d0c8e7128d 0xca41a1829f02d6 0xb7204fc0d116fa 0x5ae01f80d18b66) (w 0x2df40908c370729 0x2dc13a41218b66 0x225c0538959006e 0x364575870b08a6))))) (q (q (q (q (w 0x16e45b7845f16a6 0x41a05bcb7d08b2 0x9d613a8037050a 0x16cc01e80b702d5) (w 0x20ac4fa8644816f 0x1ec5a9807108be 0xa3457581cb0216 0xc44037828316be)) (q (w 0x1164195832f041a 0x26a037c1830242 0x2bac22981050862 0x1bc05b407b81b2) (w 0x1be01e816b0b66 0xd840bc80370c95 0x115420781c3004a 0x36438584530556))) (q (q (w 0x2dbc22f8bf30536 0x10d4191402588b2 0x1bc012809b8992 0x2de01f803d013e) (w 0x14dc35a859b0b89 0x190457081ef0bd6 0x9645808a5f0f06 0x26d419782e30456)) (q (w 0x48661b81831472 0x5ae43f83210fb5 0x1c6441f83310f95 0x5ac22f88371072) (w 0x60c090807b80f6 0x116401f8025016e 0x96037809f007a 0x114c1b080a704e9)))) (q (q (q (w 0x364575870b08aa 0x2dbc5f9845f0536 0xa7a053cb7d08b2 0x26c0c1807b16fa) (w 0x27c0378025014e 0x9601f803d08b2 0x1af434d83dd12e9 0x2aec12c85eb0e92)) (q (w 0xcbc1718ab70456 0x5e40f78a39136a 0x1d1c3a7803f0dce 0xf601287330b66) (w 0x1cec06c883515d5 0x2b3c59083911202 0x16cc3a385b50e7e 0xf438484a505e2))) (q (q (w 0x1b9c2d9874703de 0x94399874f007e 0x2fca012c0250172 0x2bfc373803d900a) (w 0x9416182c1057a 0x2cdc268406f807e 0x18b431388d70d56 0x1ee17884a5128e)) (q (w 0x1bfc2c585b30e05 0x2fe4372810f00f6 0x1bbc383870500de 0xfc01282c30dce) (w 0xb0401e8afe804b 0x18c373403d857a 0x26ec01f87990d72 0x1b9c01e80250612)))))) (q (q (q (q (q (w 0x9401f83091376 0x1be2d58024807b 0x1b8203dc03f05ba 0x27e415809b80ca) (w 0x1c7c18182591771 0x2f34195832f131a 0x2dba053c14d02aa 0x212a05bc2c30686)) (q (w 0x2e65bb8591092e 0x2e414d818300a1 0x1cc5b640b996b6 0x13cc2d780b901b2) (w 0x1c6a05bc0b70b5a 0x2da05cc9bf1122 0x9401e807b00de 0x1c43578c14816f))) (q (q (w 0x162c5cc886701b2 0x29c05b806f00f6 0x1ec161803d004a 0x1d342d584a2807b) (w 0x1c12012c03d004a 0x6345b7403d807e 0x3645758afb035a 0x94161886b1732)) (q (w 0xf6012803d0b6e 0xf401285b71621 0x296c055403f807e 0x2e6443380d915f6) (w 0xb0c2db84f30b16 0x942dd803d007e 0x70c0f2850c807b 0x1be38f8bb8807f)))) (q (q (q (w 0x9601e811f0049 0xf619d839d0339 0xfa03dc58d106d 0x25bc42440a78aea) (w 0x2de2f38c288157 0x15442a783b5164d 0x1c840d187168243 0x2f04196416b8e36)) (q (w 0xe1401c418d84aa 0x247a0d6c07f010a 0x19c4154275860a 0x9645b842858dc2) (w 0xa6e1a78608851b 0x2bf214fc3451571 0x13dc2f943038592 0xc8e0bb8b3e8643))) (q (q (w 0x2c92194c4f9097d 0xd3c14f41a18342 0xcc617589d2853f 0x2a6a14bcad5052d) (w 0x5c43774343869a 0x19c60441718d8e 0x2aba142c81b050a 0xaf418f434584b2)) (q (w 0xd3e0128602863f 0x62448080631079 0xaf4546434f869e 0xed64af847e872b) (w 0x45439443b989d2 0xed649e83b487d3 0x1392091c26f0245 0x1aea137c4b50bee))))) (q (q (q (q (w 0xc1457043f582ae 0x10264e086e687f7 0x10363a7814f0e51 0x10463a4814f0e45) (w 0xbe617c82f715c1 0x2b8220bc02512cd 0x13a2216c8050602 0x12a454b8435936e)) (q (w 0xfd2222c53b094e 0x1a9a1fac409029e 0x13a222fc4e508f2 0xed61fe825f076a) (w 0x2f6a230c9870771 0xc4455980070022 0x11e61a7898a88d7 0x1a6a230c46109d1))) (q (q (w 0x4b44ba826f016e 0x248c2da8461079a 0x16cc41b87fd11e6 0x179c5e940b7850a) (w 0x4b44ba826f0d36 0x20542da8461079a 0x163414285b310e2 0x25744798923016e)) (q (w 0x180c4b48253041e 0xb0c15e8479004a 0xcac19685b70456 0x308a05bcb99069e) (w 0x2dc195832d057a 0x27ba05bc34f08f2 0x1ea053c1d9014e 0x186410f8bab03de)))) (q (q (q (w 0x6ec2da8c290c56 0x1ee4b4830116be 0x83411588ff014e 0x86c5cc80b70b6e) (w 0x6ec2d98b988377 0x264424d862e8377 0x20dc2da87191646 0x18ba23cc8f311fe)) (q (w 0x199c3a6447f822a 0x163438288710e4e 0x2574161821b08f2 0x26241718969060a) (w 0x6ec19785b70582 0x16cc5cc80b7069e 0x16dc47f41bb9732 0x83403d44799732))) (q (q (w 0x16cc05b832f0456 0x6ec1a78c250b6e 0x1ee23c821b1732 0xed41dc83eb0509) (w 0x1ec16186030536 0x6ec1a785b3004a 0x1ee5cc85ab1732 0x24a205bc1c915b1)) (q (w 0x19437141bb8a62 0xd3e05b801a850b 0x6a1dac9110035 0xe2c01b43b99226) (w 0x11e615e832a8717 0x2dc27e8aef0b0a 0x42a246c241048e 0xa9a252c4e9156a)))))))))) (q (q (w 0x91c05b81c90aea 0x1ec5cc801b064a 0x12fe03d801b1222 0x2442265c24d0bf5) (w 0xc1447b44e3891a 0x6c25f84e289ef 0x1ec1dc44bf80f6 0x104438043b9897e)) (w 0x103620687068823 0x25fc1890225 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,50180385215554181418736295569766285346),(13,1425454),(15,109412682498185),(18,106115153797167),(20,1094498417932353582),(21,7121280982050149761170),(24,65289410570967669760229511),(30,71032029768737871476441222),(31,124257096310953),(32,155186539079191546771280519075977541050402),(40,9335016373882610393174),(42,73148867541772172833128599),(55,810742502202245148),(57,1080988169812959382),(61,117660697681967),(72,117660630597718),(73,972895730301067417),(75,66801121396443998319747208),(76,8117414157133615882380),(77,79172890910751),(79,113259362320415),(81,133054731771935),(83,1094480824605483177),(85,940906973449409311594649436220),(86,703177750965524787600633831443),(87,16443482301),(91,1080988167665213608),(92,86446239585456102966550550),(93,118761685901462),(96,1982551),(97,1135026960918650973),(99,83568722436119),(104,15771828248),(115,100615380738099),(116,16242204859),(117,58337054090517623562469515),(137,13825605679),(139,117570471193471488694116358),(141,117570471175457090184601610),(143,1531934),(144,9298240007368015610001),(145,7121285486198928941203),(149,119859250954395),(150,8412728724089973891266),(157,8302030241399372595339),(164,1090003613928317097),(179,85772108308513),(181,7342811698354348181614135569932316),(184,6862873421734660751393),(185,83569393803297),(198,1085495066498539680),(200,7708187196958688130282974519984208),(202,282280554095039643588122443794),(203,23757471843),(204,873790146729820294),(205,873792345753075846),(206,7158165463545855164550),(207,124804368777350),(208,299613830707999702000601530415),(209,109411771653779054783848495),(210,14905419600110310195234),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(214,53198934889711963091337350),(220,107214464712872),(221,129207851475119),(222,118211795427475),(227,968374537145409671),(230,8338896709048270700678),(235,37783101309053012942479389),(237,139104396050625),(248,13355924648406880313355),(251,15369781446),(255,1053944579064430763),(256,1053944578930204810),(257,1053944579064422538),(259,927847080649809937),(266,1135039612953567401),(268,564558995374124356240726499467),(270,129357461045743320324898842),(280,942110),(283,1022435325195247754),(286,123616834470152191827386402),(302,1085466478122246174),(306,11585073225236054728730),(307,11289920813158069854226),(308,8412557571359201657000),(311,8301994203254759858316),(313,837769598330101906),(314,1085473624679514269),(317,114859759342597481028821024),(319,128150416794022560659816468),(322,1134986279256711199),(325,133055940337760),(326,869293696008462448),(328,119310837670039),(330,37781330205429361757511722),(331,8892326058356624605360),(333,1135039612953829577),(335,1085491218744606873),(336,8670992149970295382167),(338,986406529786888339),(344,105563317280823),(345,927841584031473721),(346,927825089276403736),(354,65288746528717261354746001),(357,105565532897453),(362,10552217703737335218207),(366,16241590296),(368,64986515114354246910296094),(375,477896845173195353846318374943),(377,37781330205425513064038426),(380,869298644482064504),(385,1013428676367556761),(399,1139516820879220896),(400,36271648728982117673140258),(401,8412728714190879137937),(404,307042983687456028022492430370),(408,37782916774043986778587184),(416,68915893012521213693763723),(417,1008923428546789520),(418,869295344739156113),(423,1080988167665156142),(429,1621361843598065704),(431,708167595791243854139286085654),(435,1026938926433222791),(438,133600864059416),(442,309514329630138465305336471574),(445,8265109735504090431638),(446,1026940026280861894),(447,896308694488260742),(448,1094495120404390089),(453,8892123369431062618246),(454,65289669010057027776749704),(458,869297544702107808),(460,129207314800838),(463,1026940026482229455),(464,126035128862761117727039514),(465,1053962173263995018),(466,1053962173398212746),(468,9298167940976811344081),(469,73146875104243433854066857),(471,8634058125027915120778),(474,12282363950),(476,14362878135),(480,12322906976431257542726),(483,123708951314577),(495,68917073730263064254103705),(499,8412728724089839599810),(500,9297861642867312123931),(504,8892357587952331268290),(506,702645114417455135),(507,2434178864865468816020628893401122),(509,7121294491748782022776),(514,1080987070167130256),(516,702645114417455128),(517,12470512451469814947858),(518,1134992878205894689),(520,1080949682677350433),(523,1008912431685173295),(526,1089990970954121427),(527,981902380739747986),(528,1089990970819895442),(529,1089990970954113170),(533,68917073743771113484451993),(534,7121294485150973960312),(538,68917073689727917956006041),(542,73752592532275843088703636),(546,68917073739262014017183889),(559,72846193360509894789431449),(560,8301998717852657647768),(561,6752183951195412414550),(565,2810223326232950837187296888835911531877433489),(572,869298094457921696),(575,309519165923766794970267508765),(581,9664618512),(582,8855306450725860925600),(588,118211594346631),(591,123314123386407213708361757),(593,16241336350),(594,4564077006535383658608659358941318),(599,8412710713539151020189),(600,1589839395187032124),(601,9335079445721964413122),(606,9335079443521531822237),(607,1013423178809352239),(609,1135030266232520860),(610,12987016787981636993041),(613,869290946088542269),(614,1085473625417687185),(619,2535581007247682056356713288040480),(625,1080970025723355296),(631,8302030243594234626078),(633,16242262243),(634,80273610948638),(635,869290946961080477),(641,1982646),(653,1094493471136735379),(656,131957033337000),(658,7708172341677700124820318760296474),(660,1135026959375114270),(669,8412728728487013326993),(672,4237577169922119083631047376055497164277121058),(673,72542670448848202592682128),(674,13429734148749316948012),(675,13577348635934797013040),(680,1135039063399415980),(681,1135037413930541228),(683,13577366650333239771216),(703,117660629778465),(704,1089970077414260850),(705,1288112508703596570),(707,8929093425370827563153),(708,138554908508340),(715,1837534626315943990),(722,129205167120559),(723,1020099166546597742856454406176),(742,1008885483583037465),(743,8302007728900605739158),(744,119858982183002),(745,14351864145614343323654),(746,1089990971155439762),(747,14499438098204019736582),(748,1094506665276465302),(749,14315123789751604543522),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3023169),(754,11584825526706189361181),(755,3547451),(756,309519165923766794971811274812),(757,1072111691360620170398830813226),(758,118477903405421912725274630),(762,3416349),(764,113262583087121),(769,15034138720),(770,3547423),(771,14794739135668052885538),(773,3187043),(774,8855450584058294812829),(775,14020088512500382269497),(776,981896331680506002),(777,3285357),(779,14020088509750865256508),(780,3481903),(782,68917073748277462763585693),(783,1013423729370775712),(787,3383611),(788,1418669620776599584),(791,309519165923766777377276010522),(792,1089951383434608754),(797,3547457),(798,14942313105852063088706),(799,113257750978577),(801,702641815480746012),(802,80273610948728),(803,15052993570294320398402),(804,37783396411922745173442592),(806,3383631),(808,3481935),(810,282280555275775397087943393298),(812,1053922586415644778),(814,2842945),(815,2842911),(817,3514715),(824,279807093454708262015361998880),(825,2842959),(827,19647258430245742634549270),(829,12986944725439192760337),(831,118761685434503),(832,3383659),(833,3416427),(834,3481963),(837,1026919683100868776),(838,29319845686869884500394006),(839,11806208973589243494429),(841,114363102060679),(842,1008885487811026975),(843,32644945066126123295170586),(844,29319698112943136233275424),(846,8929061901822569136274),(847,1085489020191482032),(848,106113609998385),(849,3449209),(850,72846193360509896198996128),(852,109411771653769707727052827),(854,3416445),(855,125358755668118),(859,11585037196439035699226),(864,63171945428472179177283610),(865,9298140900131283918875),(884,684627416971264024),(901,118761685704839),(902,1026942225639678146),(906,1026942225236975816),(918,104576695564619044209549341),(919,11806479192865622130720),(936,1661881594719895584),(937,12483190842),(939,819735405792378934),(940,837749804301860922),(942,864771402066083904),(943,1089990971021205705),(945,927821796849270862),(947,963869287847886934),(949,981864992377716826),(950,1008886590141939808),(951,64080595611984007657504902),(953,1049448126933819542),(955,4612172457219889520669),(957,1562782060006162458),(959,11806479192865622065184),(961,1135006073687965820),(962,819750794995089425),(963,851282596369686674),(966,564568668145920500156685615261),(967,227808473021290068920909422617),(968,117659422294047),(969,124258706972807),(970,129207046365323),(971,13288415331),(973,15975290227836303171606),(974,8892357580805304344770),(983,1753270),(1016,133055269830720),(1021,129207851737295),(1026,106114483200145),(1028,1094493471136981199),(1032,123708816728209),(1036,1134987379708313724),(1037,14362984526),(1047,8412584596254762442891),(1048,264946977058585754074440089626),(1054,14362476560),(1064,1008905284121591904),(1088,1094495120471548102),(1089,37783396411922195417628704),(1090,12322934001327489499206),(1091,131957033476273),(1092,3383583),(1093,2629919),(1094,309514329630174497402702397472),(1096,10551947470165694996502),(1097,86446239720597631254667286),(1099,1089990971088363721),(1100,8412692696941886718105),(1101,1135020365459718175),(1103,1080943081916342302),(1104,1085473625619144864),(1105,936828446482432033),(1107,240188176272918691969226989599),(1109,113813212455110),(1110,8412670175645416308881),(1111,68916594069877852527411339),(1113,13893156945),(1114,11806425149669892284448),(1115,13960339591),(1116,118761685901459),(1117,1491031),(1118,120410416398475),(1119,123158188392481),(1120,11806479192865622130736),(1121,138554908508345),(1122,132506722082992),(1123,118211527385238),(1124,104576031414278396255133725),(1125,2629947),(1126,127558516924591),(1127,1013424278857842841),(1129,963850593868234838),(1130,37783211921949166198521888),(1131,3514721),(1132,1135039612953764041),(1133,1085473625417785504),(1134,1085491219751575712),(1135,3121473),(1136,3383643),(1137,2892123),(1138,8966198612941329727686),(1139,3416379),(1140,1292566082363932698),(1141,3121499),(1142,118211460325578),(1143,1085473625350725802),(1144,29319845722916825407553568),(1145,16913186940),(1146,13825917006),(1148,100617260753046),(1149,7932924192900087103622),(1150,14315123807345938333762),(1151,14362820666),(1152,1753118),(1153,123709622239385),(1154,450590),(1155,1490974),(1156,14430003350),(1157,16241918016),(1158,12886392896),(1159,15033876576),(1160,12282364079),(1161,132504104657071),(1162,132505111232621),(1163,114856845130850747745271857),(1164,3416411),(1165,14430109903),(1166,123159127523375),(1168,1139543209829310624),(1170,118211392790675),(1171,127556637876399),(1172,12282355882),(1173,111612712575115),(1174,936862534228893835),(1175,1134992872366907451),(1176,10551785325185745502233),(1177,1597606),(1178,1053944579131490442),(1179,8265123215508995563547),(1180,972895731307430035),(1181,1441249191900184608),(1183,8855446081008020537488),(1184,3481969),(1185,1080989270062866630),(1186,1135030266030686301),(1188,101717040799896),(1189,11745411121),(1190,111225787599529900205940815),(1191,9298010295746184970396),(1193,1445688469694595098),(1194,19647258443769736931311642),(1195,123709555318944),(1197,1445688469694529562),(1198,16107880560),(1200,116009685147786),(1201,129206509420683),(1202,129205167063215),(1203,123154966773807),(1204,117659825176744),(1205,7121204408759574691976),(1206,1085491220020134095),(1207,14020088508102268911676),(1208,6494033124652764766344),(1209,13960339657),(1210,13577366650333239574576),(1211,14430101706),(1212,8412728729038447247554),(1213,7084252354570109820987),(1214,8412710712439907877058),(1215,8412728726839155589314),(1216,309519165923712737481087778833),(1217,68917073721253115616313494),(1218,68916926151810173283926151),(1220,106115020226720),(1223,9298172442926029996188),(1225,113812742299787),(1226,1094495120471548054),(1227,100067236249654),(1228,106114617524369),(1229,133052987965608),(1231,118761685434451),(1233,27808651491856696322809878),(1234,1013430876196315281),(1235,14027399334),(1236,34155991687204313848217632),(1237,11806479192865420607517),(1239,8053448721),(1240,13356005721448725102666),(1242,869298094524833945),(1243,8412728726838417309849),(1244,76171219020335037466517712),(1245,869298094457725081),(1246,29319698112917294823981078),(1249,118211594543254),(1250,12765709902292852490266),(1251,29319845736440270149648410),(1252,132506319249577),(1253,12987052816778052313120),(1254,8966198609091898179782),(1255,869295894494970001),(1258,1013428677374058641),(1259,127558517186767),(1260,972895730904776839),(1261,132506252337350),(1262,9664659503),(1263,1932097572630626384),(1264,13893165238),(1265,940931148534689183821508083744),(1266,123709823778849),(1267,9298140877039728304144),(1268,1562802403186180128),(1269,130307229155533),(1270,7651278878),(1272,124257230577833),(1273,1013428126947156118),(1275,1855536378965262368),(1276,94904624852840169098043423),(1277,12765561280205473407007),(1278,67707778953249512037597367),(1279,13577348638134156230704),(1280,14430101585),(1281,118761685926095),(1282,1418702609883824188),(1283,104580053358429769665429575),(1284,8929206035155875692742),(1286,1085473625686147217),(1288,1026942225639629000),(1289,132506990485680),(1290,100065759207481),(1291,106114617491601),(1292,70730204169238078947467402),(1293,14020088505352482938909),(1294,11812593707),(1295,4464548965583463874585),(1296,123615100291544634567647238),(1297,8412728729037172129949),(1298,68917073725758914401157277),(1299,819754099772031030),(1300,927841588460568607),(1301,132502896590993),(1302,981904030141407378),(1303,132502896558225),(1304,1589821252104241226),(1305,29319845736440270149992480),(1306,1013430876330262673),(1307,106114214731921),(1308,106115020071065),(1309,869295895300276381),(1310,7121294492848293650486),(1311,96768768688297),(1312,94905289007702009469853725),(1313,869296444452053046),(1314,1026940026482221263),(1315,7969961822627082592394),(1316,19647258443765338347929626),(1318,873796744135131270),(1319,101167352111254),(1320,873794544776331398),(1321,62871706577752443885592712),(1322,124259244040358),(1323,8412683688093364576450),(1324,15369691343),(1326,127557778923686),(1327,837768498281513018),(1328,708163969013839053447290413078),(1329,13825851536),(1330,113262583087151),(1331,12885614656),(1332,1026926829993599151),(1333,1135020364116910111),(1334,8412526042313250930856),(1335,98967590600734),(1336,864790096045736000),(1337,9298244509318241452204),(1338,133606434980006),(1339,133606435258534),(1340,101716571013289),(1341,995415378779332754),(1342,12416573609),(1343,1080977169931051089),(1345,132505581248657),(1346,981868288160776281),(1347,1053911039865626654),(1348,76170628652458287555674268),(1349,9298154428528594616476),(1351,851283146326794409),(1352,1058448728514551943),(1353,1135028616763613340),(1354,7969961829223346929810),(1355,8412728724089973784721),(1356,1085466478122491934),(1358,12987016787981905813536),(1359,65289410570967669760229521),(1360,12214755358),(1361,12765628834750780792858),(1362,8892357580805304238225),(1364,118761685573767),(1365,131957033410728),(1366,684613670324084766),(1368,100617126535337),(1370,941344690761965702),(1371,869298643206905886),(1373,1085473625149415454),(1374,132506252353583),(1375,15771516958),(1376,15771574302),(1377,7121262966551994310710),(1378,564568668109031520007813087392),(1379,68917073721255315042222240),(1380,69289822828910869351608530264234631194),(1381,12987016787981637378080),(1383,85768014356507),(1384,37782916841612276182507549),(1386,16175112368),(1388,131956563312806),(1389,8265069165717538734161),(1390,101167352135855),(1391,123157517066336),(1392,98967590600824),(1393,12765628834200420999194),(1394,13355924648408021327914),(1395,9298023757610624966720),(1398,68917073748281861346967709),(1399,124806650757288),(1401,981870489063325789),(1402,1094495120471548039),(1404,968375087236792467),(1405,8412557571909225906326),(1408,1053941280395296874),(1409,1026919682966642856),(1410,927840490828922958),(1411,981870484633411611),(1412,8265123242997524987979),(1413,264946977058585753522872246294),(1414,10551803352778528759833),(1417,16242180192),(1418,14630674522),(1419,6862891406993494630427),(1420,11806425149670160719904),(1422,869298093920878737),(1423,869298093786661009),(1424,27808651491857247890653210),(1425,14631485530),(1428,6936696433977169379421),(1430,117659422294102),(1431,13356235439114648641610),(1432,123315045737123898500644930),(1433,11812519982),(1436,1866207010990629628061817726304287),(1437,1013428677307007121),(1438,68917073725751215135105169),(1440,66497856824778177679360139),(1441,106114617319467),(1443,7896075754493575372886),(1444,1013430876330533009),(1445,86742825904327642453377050),(1446,1053955569616281631),(1448,11677589535),(1450,63145348290970494991996903881989120026),(1451,104576031414278396255363103),(1454,64684283546847403920375894),(1455,103916131229862),(1456,113262583988288),(1457,1080943082922696735),(1458,1134986279256449055),(1459,927827294809219100),(1460,1089950282311917599),(1461,1089984367172116511),(1462,113257751109663),(1463,79172890648607),(1465,138552290541615),(1466,1089950282311655455),(1468,7600869300870536618015),(1469,819734301381173264),(1470,1089973376754573481),(1473,29319845736439718850330655),(1474,113262181335098),(1476,837748699420811295),(1477,927843781712404511),(1478,8043708243427744768027),(1480,14362574876),(1481,1008885487811289119),(1482,12215091228),(1483,7674768860558251925640),(1484,1982678),(1485,76472675437228434505547921),(1486,1089951383434608761),(1488,6863008500583537827867),(1489,7674750846159474008204),(1490,66498483964537087903039633),(1491,39216688545572550453213186462837874828),(1492,37782510941182860168790047),(1493,1053944579064004651),(1494,113261375586335),(1496,1094492919233421465),(1497,1925150),(1498,8855491110951476633678),(1499,65289853400915678606860424),(1502,7084252339176946802719),(1503,117660630065216),(1505,8929251052458102587560),(1506,927840490828922927),(1508,106115288629401),(1509,14631223386),(1512,869298093987930257),(1515,16912924796),(1516,1080963428250927248),(1517,4624867290104531573915252033724550),(1518,9664126992),(1519,138548129792079),(1520,138552290705532),(1521,12482723895),(1522,12483739706),(1523,15200680128819680215100),(1524,869297544030847121),(1527,864774697848676383),(1528,16107618416),(1530,7121289989797885124728),(1531,981883686357368922),(1534,41875103942605962905058186869334073366),(1536,981886981401468955),(1537,837753100084912186),(1538,106393072869272050417238048),(1545,125907906191391),(1546,16242032718),(1547,1089970077414260857),(1552,83572548182049),(1554,1085473625350676640),(1557,8929075414271926919334),(1558,940910601039015841510602686524),(1560,465519862336850895076083253388),(1562,1794135),(1563,869295894763380881),(1573,7674714826158816501900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571631,get4 s2571631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a27cc14f0e39 0x7bc2f5451780ca 0x14be20184e88a3f 0x11cc4c7838109d1) (w 0x6be0d783aa8a63 0xeae0c0817d12cd 0xa2a299c09b0e99 0x77c02a453d804a)) (q (w 0x1564eb8a5500e6 0x13cc02a84bf0a79 0x6c1dc85bb00e7 0x2dc01f891083bf) (w 0x77e2dd84f303be 0x12fe08987fb00a9 0xee40398b130312 0x44a039c01b004a))) (q (q (w 0x2df22a4c4f300aa 0x6ec279454b8582 0x152c03981bb816e 0x16d44a2407383be) (w 0x1d04429810f0c5e 0x17920efc71d0f9e 0x126c23f454d85e2 0x1ccc3a387090e7e)) (q (w 0xf944e68a0288ff 0xd9452c83c909be 0x940ef81890226 0x1cc2d985b70036) (w 0x6245b144df8772 0x9426f874910aa 0x6245b244df8036 0x9426f885b0e9e)))) (q (q (q (w 0x91c56c44df8036 0x72415389110aea 0xc9619282268a9f 0x1cc26f81c90a9e) (w 0x214412c841680e7 0x255c2974417804a 0x2bec28783610896 0x150c0d881c303ca)) (q (w 0x70e195832f041a 0x105c0e18345182d 0xcac17b832f041a 0x16ec279805500e6) (w 0x2d320e1c01b0772 0x28c25142f78a3e 0x6c27980550147 0x28c01e8976882f))) (q (q (w 0x72c1418af9082e 0x70c00d8c2b0622 0xee4195832f041a 0x154531403d80e6) (w 0xee42dd80a389e6 0x70c5f4899a8387 0xf416082bd00e6 0x72e1298b788387)) (q (w 0x242454b897f0b9d 0x3740d6428387e6 0x6d40d6c0850506 0x72c196894f0426) (w 0xb0416182bd0397 0x128c27980550036 0xf4039828b0a92 0x70c00d80250772))))) (q (q (q (q (w 0xcfc15189828387 0x296402a85110c3e 0x263c290811306ca 0x6b220bc5b90516) (w 0x6d4129832d0426 0xb0416182bd182e 0x940e1828b082e 0xee401e82c10036)) (q (w 0x11fc3a4403d80e6 0x2cec30f8a8a835b 0x77c42a41c39692 0xd940e141df90b6) (w 0x17f41d088248387 0x43e0878a6100e2 0x2e2c087814f0569 0x5ac29b8722821f))) (q (q (w 0x1c4439082f70d12 0x70c5b981ad021e 0xaa42da80bf03be 0xc441368bb117b2) (w 0xcbc171822b041a 0x6c01285b30656 0x144415185d8821f 0x72c0d6416b86ca)) (q (w 0x77c16082c3057a 0x2dcc0d6c01b004a 0x14840b585b50226 0x43c16081df0a62) (w 0x16cc2db801b004a 0xf603983b9007a 0x88c16f820b129d 0x724246832f065a)))) (q (q (q (w 0x6a01ec073007a 0x72e0c080738a7a 0x9bc21084991739 0x30c409481250516) (w 0x98410782090246 0xcb416082bd1376 0x72c195801b004a 0xaf4160858705f6)) (q (w 0x16dc17d81cb0656 0xf2091c03d0772 0x4a600d80250756 0x12fc00d85490771) (w 0x29ba0e5c3b90036 0x304a0efcab708f2 0xc04577846b00aa 0x83e402854b0656))) (q (q (w 0xaf4577805516f1 0x72c40281df041e 0x6c01e83b90a96 0x150a091c1290246) (w 0x246a053c32f014e 0x295a0b5c16b1556 0x72e484845512ae 0x29c160816b0225)) (q (w 0xa9a053c01b0772 0x36c1808bdb0d16 0x5ac2ec832b01ba 0x83e402834514b2) (w 0x2014195830116f1 0x84c15e8b788427 0xd1440281df041e 0x6c0948123014e)))))) (q (q (q (q (q (w 0x244201ec03d0772 0xf4053c1bb048e 0x153c19284e28247 0xf40e481230253) (w 0x1545d6874c807b 0x6ee2dd812389e6 0x9442c818913b9 0x1e820efc03d0f42)) (q (w 0x2db2107c03d13ba 0x9442c874d0386 0x2fd4216803d0772 0x77c09185b9041e) (w 0x1e841dc81bb0a96 0x16d40d64123807a 0x6241a2810f02d6 0x21fc2d989af0dc2))) (q (q (w 0xf43d0802510b2 0x10b41dc81230b6e 0x1b840c48bf5068a 0x1e840128859135e) (w 0x4a4053803d807a 0x216a01ec03d0392 0x28ea053c7a3004a 0x11e4570410f857a)) (q (w 0x48e61288a105f2 0x4a655e891b0225 0x94145816b8312 0x276a0d6c3b9007a) (w 0x6b400d41bb86ca 0x940b58858835b 0xf41dc81ad0f42 0x22841ca8c16835b)))) (q (q (q (w 0x85c4a741c38292 0xff419780850ace 0x4a40efca0d04be 0x6b40e18073041f) (w 0xa5a039c03d0772 0x4a427484e704be 0x6e44288129957a 0x1cc0e1c275021e)) (q (w 0xf40d68149004a 0xa6c1ab40738772 0x84e2dc84a70952 0x216409181df16dd) (w 0x2b82091c03d004a 0x1d340918275021e 0x5240d6801b00e6 0x2a0c34a4073807a))) (q (q (w 0x7bc1788b211612 0x214c4208945126e 0x1f3c05387410e3a 0x1882053c01b004a) (w 0x9f413385450c26 0x17242e381ed075a 0xb640998131015a 0x1bfc178854d0936)) (q (w 0x29a056c8730e42 0xeac2d9801b02d6 0x29a091c01b004a 0x48c00d85b3041e) (w 0x9409181c30b6a 0x16dc10a85b50036 0xf41dc80730b66 0x29e16081ae80e7))))) (q (q (q (q (w 0xf601e891300e5 0x1ce19c833b0795 0x102438481630d79 0x194363412387ea) (w 0x4ce03286b88263 0x91c19741638dce 0x2a744718aa2835b 0x1cfa0e1c115092e)) (q (w 0x24720efcacf160e 0x6c01284f300aa 0x16b400d807b0b56 0x145c3a341ed807a) (w 0x6242d680a2841f 0x6c03d81ed007a 0x2c7a051c03d0b56 0x1545e28a63060e))) (q (q (w 0x1ec18f84f30a96 0x16b405185b10036 0x28e01e85ab007a 0x16c427980a7016d) (w 0xf42d680a30b56 0x21642d5828a8147 0x5ac01e801b004a 0x29e051801b00f6)) (q (w 0x21440dc84b30d49 0x1ec053831f1242 0x16ac0a4801b004a 0xf40ed851d09fe) (w 0x9605189130146 0x1cd203dc27115f1 0x118a051cbef02e6 0x3645ae40a781b2)))) (q (q (q (w 0x5ae31d88b48293 0x5aa0b9c7510ab9 0x13540b986750b42 0x178c45a416b846a) (w 0x8d42cf85a30aba 0x2c40bb810083b7 0x504185801083db 0xcc01a84bd1736)) (q (w 0x2ef439a42158162 0x1094072837a842f 0x196c2f7840b019e 0x5c04785df0002) (w 0x19d420386051122 0x47426484d1138e 0x29e05386e88003 0xb3a067c1770279))) (q (q (w 0x6740d381ab01ca 0x58438440a7814e 0x1cea0b6c21702da 0x1f8a10bc7e302c2) (w 0x9863f687e715c6 0x9be3ae816109e9 0x2fc33a86051125 0x204c3be800109a2)) (q (w 0x63a6884d0fb6 0x6fc14480fd059d 0x1ec28d82ad0152 0x1ee06d82710832) (w 0x1922054c6730781 0x9f624a81bf85d6 0xf22145c24b1561 0xba416c42a78f3a))))))) (q (q (q (q (q (q (w 0xad63ce83c28553 0x29c215ec22b12c9 0x132445f825d02c2 0xb061f783c884bb) (w 0x18b418c80e705ad 0x56437a40e78c72 0xce419d83c28587 0xcf419c844e85bf)) (q (w 0x13fc280856285ef 0xc1e2a9856685f3 0x1c5c3e4849b1435 0x7dc4a1431f903a) (w 0x291c0cf8a5483ef 0xc7a192c3651172 0x141c156431f976a 0xdee22984550aee))) (q (q (w 0x2df21d0c79509e5 0x1a0459743ab93e2 0xe7e237839e875b 0x11cc435881506ad) (w 0xf0e1eb89808773 0x1eb43dc86c50f4a 0x11421fac7bb0f82 0xbd44b7440986c6)) (q (w 0x1f543eb87dd082f 0x10e42bd44258e22 0xe8c1e5442d885e 0x10e635089748747) (w 0xcbc1968949129d 0x218c406835688a3 0x11e62f1831688d7 0x2c8223fc9290035)))) (q (q (q (w 0x1b1c1c881ef05d6 0x1b3c36d86d30dc6 0x8ac112801b0466 0x12362c787b88467) (w 0x89400d823517e1 0x59438844978456 0xbc45eb44998dde 0x2a455144a3972a)) (q (w 0x1f343e487d5094f 0xac615887a68953 0x21fc43b862f0e4d 0x18bc3dd44bd90e2) (w 0x12fe3e087b90e1e 0x21cc4168aa3109d 0x12f42c784be89bf 0xc740f5895a897b))) (q (q (w 0xec42b3804f0456 0x13740a689eb0776 0x254c18e404f925e 0x10b411382630456) (w 0x10bc22785050a0e 0x26e40a6804f098e 0x24bc26e85b305f2 0xfa4427404f8b56)) (q (w 0x12fe31482d887d3 0x1214055c0ab108d 0x1ab448c84df09c7 0x141e2838a468a03) (w 0x143e22785730a25 0x285449788d516e5 0x123c531825f121a 0x34c2be801b029a))))) (q (q (q (q (w 0x11342bd85890356 0xbe44dc8505085a 0x16ac52684dd0b66 0x27ac2b38be50046) (w 0x2934282842d098e 0x26e4283850f0046 0x16dc26e85ab05f2 0x163c322450f8b66)) (q (w 0x114c20c867f0eae 0x145c49a850e8a2f 0xbe44dc85070b6e 0x141e26e85b30b56) (w 0x285449788d517ad 0xc7c03286ba8a1f 0x2c1c2fe86ad1592 0x2f840a689070172))) (q (q (w 0x1624287890d0312 0x10b42be80af1186 0x2fc52680d30af6 0x66420c850908a6) (w 0x123c49a8a471552 0x16dc0a685ab0b66 0x2c1c25e40af8a0e 0x123c057801b120e)) (q (w 0x2be28385b30b56 0x13ec32b81d10c0d 0x102c3bf827b040a 0x12f618c85c70852) (w 0x2be2db80af17c9 0xbce17981ef1699 0x1fd427dc53715a1 0x1c4c3f387ed0fc6)))) (q (q (q (w 0x2a8c39045078fde 0xb6417887170e36 0x2e42fe88e71232 0x13ec3a4450f960e) (w 0x1cfc39d87470e12 0x64c04a84bc8a2f 0x24bc16c850105ae 0x222431986ad11ce)) (q (w 0x24c437740958bfa 0x1b1c33281850c0a 0x1dfc0f582328327 0x2224473863305b2) (w 0x1945bd42338bfa 0x6c027851d8566 0x2c1c2db812b0226 0x4ec263404f920e))) (q (q (w 0x12fc217851f83d6 0x13c0c28a15152a 0x16ac4978907160e 0x13e00585b7029a) (w 0x159c104824f03fd 0x10bc26389eb0276 0x2c26e8187152a 0x7fc027890c83ff)) (q (w 0x2f942db85b30b56 0xc62027c0af0b6e 0x101c28086350a3a 0x8cc05c80bf08a6) (w 0x18d20ffc92f160e 0x2a5418c84070a02 0x24bc0ff8185142a 0x2c1c2db814d0b56)))))) (q (q (q (q (q (w 0x138a0ffc5b30a2e 0x18b431386630d56 0xbc45b3423385b2 0x131c09d81eb0466) (w 0x62454a8407085e 0x123c0ff890d030e 0x2c1c00585b70b56 0x16ac5eb85b30a2e)) (q (w 0x10bc28f823283ff 0x4440c94233880e 0x1f7438880650e5a 0x1e943e687c90faa) (w 0x2bc02781ff0e66 0x13e2db85b30b56 0x19643b18b0b0ed5 0x2be05f80dd09ea))) (q (q (w 0x118c2bb8aa90559 0x16cc21f80af08a6 0x278c39a41938a36 0x2384012863b0d56) (w 0x2b3c55182f10cca 0x1cec3a387090e9a 0x211a0ffc5b30e7e 0x2c1c00d81ef015a)) (q (w 0x28ac477818a815b 0x17d447386ad015a 0x2e428785fd03d6 0xdec05f80d903fe) (w 0xa4c2d985ab0ad6 0x213a056c555029a 0x1d3c439882d1616 0xdec05680bf098f)))) (q (q (q (w 0x16ac2d982f91372 0x123c0a6804f09ba 0x2fc1198452815b 0x10fc49780950172) (w 0x16dc2d5856b091e 0x8ce2d98517160e 0x16ac11980250a0d 0x123c0a681930b66)) (q (w 0x6c2bb88f88327 0x268c05f8a6b08a6 0x21cc416884f0722 0x123c05681930e9e) (w 0x13c0a685ab0b66 0x1ccc2c1837a815b 0x16cc2d589b90b6e 0x16dc3e984dd029a))) (q (q (w 0x109401287c28327 0x238430286ab0326 0x1c4408888c90cca 0x1ccc3e687c90faa) (w 0x16cc247804f015a 0x10b2027c5ab0b6e 0x16cc52689350a12 0xe2c08540ad8b6e)) (q (w 0xc6411582af147e 0x89a0c9c92f0efe 0xac127842d0a12 0x7ac3198193121a) (w 0x2a5405c850f1112 0x2af400d80ad0016 0x261421d85b3091e 0x114c05f895706aa))))) (q (q (q (q (w 0x2a4c48383fd0b6e 0x16ac544842f089e 0x1aea056c04f09d2 0x2bba0c9c15d02a6) (w 0x129428282c7031a 0x24340158303085a 0x2b409180d30326 0x261421d85b7120e)) (q (w 0x113c229895706aa 0x2a4c27483fd085e 0x2b62d5804f1512 0xff4056889b09dd) (w 0x16ac02784e90aaa 0x1c44cc801a815b 0x7ac3568507063e 0x2e428785fd012a))) (q (q (w 0x6362638517160e 0x1bfc37a84fb0df1 0x8ce28b814f0822 0x23d40388a170035) (w 0x34c015842d0a12 0x2e540a985070466 0x16ac2db80bf031a 0x145c21f848f0ad6)) (q (w 0x2a426f402b8b66 0x21cc416884f07d2 0x123c05684030056 0x13a41e689570b66) (w 0x10bc227835908a6 0x16ac0278a891526 0x1c4408884a88057 0x1f8a054c7330f9a)))) (q (q (q (w 0x1dfc3f387ed0782 0x1944319822b049e 0x22240f581c90446 0x2e4287801b0c02) (w 0xf3405481ff157a 0x48c5f085b30b6e 0x1c82056c5ab07fa 0x8cc38b871b094e)) (q (w 0x6342068517160e 0xac06c80ad0806 0x114c1ac80bf0152 0x2a241e6842f089e) (w 0x2a4c02784e912ae 0x16ac2b5848f087e 0x288a015c5b70b66 0x13e26e82f90536))) (q (q (w 0x2a601585b30b56 0x2b63db858f10d5 0x12d405484e907e2 0xf0c39a40a98056) (w 0x1cec3a387490d7a 0x208c585885e831b 0x8fc19841ff908a 0x209c36787e30566)) (q (w 0x1943694223976a 0xc0e2c788708567 0x24344d183f50722 0x2fc111c2231796) (w 0x6342db85ab091e 0x534015818102fe 0x1bf218fc5b30152 0x288a1aac7b7018a)))))))) (q (q (q (q (q (q (q (w 0x123c111835506c2 0x5fc0c6831f08aa 0x16ac0a6818102f6 0x2a42db802b0b66) (w 0x88e08e84848153 0xde422785730a15 0x2b4511431f8706 0xac05484e9063e)) (q (w 0xde60bf82848153 0xde42748a970509 0xa16436874f105a 0xac25a85ab0152) (w 0xde60bf81308153 0x2a62db80a917c9 0xe2e448865f0445 0x208c3a280650db1))) (q (q (w 0x13a21f4c3f107fa 0x13e25a83e9009e 0x217c36c83c30fd5 0xfa6512846b1046) (w 0x1bd411f82bb0661 0x209c367882b0fc6 0xbac2a04331976a 0x21743f6887110de)) (q (w 0xe4435686330ee2 0x268c2fe8889066a 0x25ba1fac8910716 0x1b6c36e86c905d6) (w 0x88c47086ab00ca 0xfd405f8453080e 0x21241e187e687eb 0xcc41fa88470da6)))) (q (q (q (w 0x5fc0c683e906de 0x53426e818102f6 0x13c25c84b5091e 0xcc62d585b30056) (w 0x63439a816f0dcd 0x231c35e802501b2 0x16cc3a28a23152e 0xc7c201418d896a)) (q (w 0x23841758be686df 0x4740128aa30fd6 0x2114411885f10c6 0x13a40c6836f152e) (w 0x12e425a848f0662 0x16cc015804f0152 0x12d42d582850b56 0xc7c274404f8056))) (q (q (w 0x1ccc3e48a2306f2 0x16dc015804f0fa6 0xbac50f882a8057 0x123c40f87e30dea) (w 0xbac50f404f8056 0x1fb443886ff0153 0xd0c1d4418d90a6 0x1aac48b88c0850b)) (q (w 0x1ee218fc2eb0c66 0x97c18343038606 0x7bc14a430784ea 0x238450383c08663) (w 0xdea1a1c3910c9a 0x9f404d436f81b2 0x2f2c487890d120e 0x26e41b7809b91ea))))) (q (q (q (q (w 0x16ac0a685b305f2 0x1eb20c7c02b031e 0x1bd45fe80c5004a 0xac2db881f0e76) (w 0x1e3c3a043798b56 0x1ecc42986fb1612 0xe444fd89068753 0x301433488e1041e)) (q (w 0xacc39f420f8752 0x5e41bc8025041e 0x130c247814d031e 0x16cc2d5802b050a) (w 0x26e45f809a831f 0x1cd43a680a90dcd 0x6fc3f3420f8e82 0x83c5858841109a))) (q (q (w 0x16cc0c6837b017e 0xdbc027836f117e 0xbe44dc848f0136 0x16cc2d5802b050a) (w 0x1bec2e687408137 0xbbc42843799842 0x96c1bc8a391576 0xea61278a6285df)) (q (w 0x26c13a85530ace 0xac14284c3031e 0x16ac5f085b30b56 0xc7c14c87be8137) (w 0x243c470890d04fa 0xc0c08e8b0b1546 0x23d42d989071796 0x20720c7c02b091e)))) (q (q (q (w 0x214a18fc81f06ea 0xc7c5e58b0b06ea 0x10bc22980bf120e 0x63c1e683b30982) (w 0xac2d585b3091e 0x85e10b881e831f 0xc7e48781611219 0xf0e42981610fd9)) (q (w 0x241a1f4c1610fcd 0xac0c7831f863e 0xfd608e84a6831f 0x26e41b7848f041d) (w 0x10462d985ab05f2 0x21343f380a90df1 0x2fc58580a99082 0xdbc2d9837b031a))) (q (q (w 0x26e41b7848f009e 0x10442d985ab05f2 0x1bea1bdc02b031e 0xdec05187e902b2) (w 0xbe44dc836f0822 0x63c01585b30b56 0x2a41fa804e86df 0xd6406c818d041e)) (q (w 0x1304217844f08a6 0x63c1b783cd0766 0xac2d985ab091e 0xecc216876e809f) (w 0x2bbc0068a130d16 0x7a41838011000e 0x2b544c4855314e6 0x97c40284cd02fa)))))) (q (q (q (q (q (w 0x1a7a054c5b30b56 0x6c1e684c104a2 0x114c03884d3085e 0x268c47080bf0cd2) (w 0x1fd41c8816113f6 0x1d3c439882d109e 0x26c054804f10b6 0xac26185b3091e)) (q (w 0xd0c4fb404f8b56 0x6361a18be68137 0x9dc14c808d0329 0x224416b81d10472) (w 0x18142f3877f0632 0xbac61686b50c76 0x209c40e87e3023a 0x25ba0c7c73b1042))) (q (q (w 0x1d0417589fb11d6 0x215442088531612 0x1cbc3f741958fd2 0x27ec33282990c76) (w 0xf4c3a487bb1616 0x83e5e583910136 0x2fc11cc66301cd 0x47458589fb05d6)) (q (w 0x26c1e987490fde 0xbac25842778722 0x21243f38a9d0a6e 0x1402107c20f04ee) (w 0x1a3433580bf133e 0x47417583d3153a 0x1d1c42387ed10de 0x16ac2b5818f041e)))) (q (q (q (w 0x632107c5b3032a 0xbac0b0874907a6 0xdcc1768320831b 0x6444b7820503a6) (w 0x1aac4ba894d0a56 0xfd44a086850cd2 0xf4c29b866111c2 0x1cd43f7875b13f6)) (q (w 0x1cfa0c6c391031a 0xf0c3a3419187d2 0x85c0c8818d040b 0x16cc2478195041e) (w 0x1d3a0c6c02b009e 0x1fd41e9809b02c2 0x21cc416884f10f2 0x16cc247818d10b6))) (q (q (w 0x63602785ab0056 0x83e04d80251795 0x114c47084070445 0xdd426980bf0cd2) (w 0xc1e2c7882a84ef 0x1eb408783451609 0x29fc402817d060e 0x207c39d881d04ee)) (q (w 0x14ac5a1801a821f 0x19434286d500e2 0x1d0429b89fb0cc2 0x215442088531612) (w 0xeec1268084860f 0x10bc03884c10036 0x5f458580bf08a6 0xf341e98a7f0e92))))) (q (q (q (q (w 0xdbe261848f0136 0xdbc42483d3041d 0xf4c13b420f891e 0x83c3a3884710de) (w 0x16cc247810f060e 0x25a087c5ab0986 0x2c1404bc0330592 0x1bd43678a39100a)) (q (w 0x207c39d815b02be 0x1a844b7420f829a 0x1a44355855b04ef 0x132c00d436f8a6e) (w 0xdbc0d1896f15b6 0x198447086850d56 0x2c243a0853713f6 0x68e42a884110a6))) (q (q (w 0xa341b9cbc9065d 0x1c0436e8a39100a 0x5343a4815b02be 0xf4c1a1836e851b) (w 0x273a1bdc14d051a 0x20145fb83c39792 0x57c37c86d31472 0x5341bd873f02b6)) (q (w 0x201404b8b0086f7 0x57c37f86db1472 0x68c1bd874702b6 0x123c087814d041e) (w 0x25e2d584c30b66 0x28e440283c30f05 0x56c0af87070dc6 0xf4c04d814d0e9e)))) (q (q (q (w 0x21cc416884f10f2 0x13c0c6809710b6 0xac26185b3091e 0x5d404d404f8b56) (w 0x1a8c2d4409787aa 0x1344000866d0576 0x2a5423384290526 0x120c08c84070caa)) (q (w 0x1f442b5843f1546 0x14541e883cf0722 0x58404d83cd1372 0x1f343e487d50e66) (w 0x1f4c247802b0f9e 0x13c37785b30b56 0x300c26840018b6e 0xec00088e10cd2))) (q (q (w 0x5dc39981610eb2 0x16cc3ea80970d8e 0x123c3e787cd0f92 0xac261804f0b6e) (w 0x24d45c240018b56 0x16dc2d980031552 0x16dc28d8be48077 0x43c01d8000821f)) (q (w 0x602785b70f86 0xf34042825116a1 0x439981610136 0x1f0c04b86c700a6) (w 0x1f343e485b30faa 0x13c2db848f0f9e 0x1d642d5802b0986 0x16dc027810f0076))))))) (q (q (q (q (q (q (w 0x297c12d85668003 0x5c413a8a390aa6 0xa141ea809b029a 0x123c00080a90d8e) (w 0x1f543e487cd0986 0x13c01587cf0b66 0x1f0a000c5b70b56 0xdbc4ba896f062a)) (q (w 0xd0c0a686910d56 0x43eb83d30136 0x1f343e487d50fba 0x123c015804f0f9e) (w 0x62db85b30b56 0x18d447086ad0a49 0x2e3425f872f0c66 0x20ac37a8a230576))) (q (q (w 0x1f8c23a847305d6 0x20944168823103a 0x2a8a015c48f103e 0x2e54319811511c2) (w 0x944364403b8efe 0x1cd452080650036 0x13e115877f0e26 0x1ca43fa82e90635)) (q (w 0x199431d85e7009e 0x13e1158acf1546 0x19400d82510da5 0x213c3f38b0705e6) (w 0x1b6a04bc22b0e7e 0xbcc032801b04a2 0x13c3a388730fda 0x288c1158097159e)))) (q (q (q (w 0x136423982f9052e 0x18ec3bf404f891e 0x27ec14b86650456 0x1fa458487410766) (w 0x130442d884110a6 0xac219848f009e 0x13e2d585b30002 0x1c6c50d88df0e5d)) (q (w 0x1be451185370576 0x213c42487e7109a 0x125c01d4097908a 0x2fc33181eb01ce) (w 0xbac58589fb1642 0xe442838517159e 0xd5417582388077 0x1fac08e89fb017e))) (q (q (w 0xec511874503fe 0x2ce201dc391091e 0x1d3c511892f0576 0x21b43fa887f0e0e) (w 0x25c24783910076 0x7447d403b891e 0x8a4040813b00f6 0x1b6c0f580bf0f72)) (q (w 0x12fc05c8b0d0036 0x1c8404a807100ca 0xbac15d83bb0256 0x1bfc4bf8a23160e) (w 0x1d1c43987ed10e2 0x11cc26d803b10be 0x123c21f84d908ea 0x16dc2d985ab0ad6))))) (q (q (q (q (w 0x65442d401d8002 0xac027801d0077 0x42d985ab091e 0x1bd40b28716803b) (w 0x1f8c23a84731446 0x2fc2015c81f1046 0x13e47086ab12de 0x288a03dc58f0f6d)) (q (w 0x2c8204ac5070fd6 0x1c6a04bc391159e 0x25c04dc73f02a6 0x53c39a4097925e) (w 0x25a073c7130de2 0x54c390409783de 0x6c07380970e8e 0xa5c511812304a2))) (q (q (w 0x136423a847305f2 0x7bc00d4097891e 0xa5c5908251021f 0x22fc1d982eb023a) (w 0x214c3f48b090e82 0x25c260885b1082 0xae0158433091e 0x145c04bc1590dc9)) (q (w 0x1bf208cc40d0466 0x464511874502b2 0xec23a8473012a 0x16ac247801d0056) (w 0x23d200ec0010b66 0x128c027402b804a 0x21c4012848c8077 0xee4012807a809f)))) (q (q (q (w 0x6a03dc4b91446 0x136c14b824f0252 0x25600e800109b2 0x207c3a080a91725) (w 0x742d580950986 0xec5518bca812b 0xee28b8025160e 0x2c2c06280250f81)) (q (w 0xec42787070e9e 0xd5208cc02b009e 0x288c3a281ff004a 0x123c23a84730232) (w 0x216c183881e8233 0x16ac24780950232 0x25600e80010b66 0xa5c511825f0245))) (q (q (w 0x136423a847305f2 0xecc17782968233 0x130c26080a904ea 0x53421985ab0232) (w 0xec11987208233 0x11cc03d802b081a 0xae219848f08ea 0xac42d81a3103d)) (q (w 0x7404a814d0232 0x42d985ab091e 0xca415c887e803b 0xc7426f82d30a56) (w 0xb9431d88e10d02 0x23c433a866905ce 0x1e04439845909a2 0x1fbc1e984d68057)))))) (q (q (q (q (q (w 0x14fc1fb403b911a 0x7443ba88610852 0x1cbc4b786170b92 0x1aa203dc2eb04f6) (w 0x1ec3f7896f0a6e 0x2a8c1c884830076 0x1a0447086750c76 0x134433586ad0cd2)) (q (w 0x1f9c17580aa8077 0x2564ef86b280f7 0x1ee424807b07a6 0x20743f182171119) (w 0x1cd2055c4c9105a 0x1dfc3f387ed16ae 0x19d4334863b11c2 0x2ec418f411989a2))) (q (q (w 0x22fc051825704ba 0x79426485b30232 0x16ac22c822b0156 0xe440b0802a8233) (w 0x21cc42787f50e9e 0xa5c11580ab0232 0x16cc24785551372 0xecc1d3835308b2)) (q (w 0x421984c90982 0x63a015c5ab003a 0x1cd2055c82d042e 0xe4401d89fb04fa) (w 0xee268866911c2 0xbac16c808f0979 0x1fb408e88910446 0x1ab401d87470ee2)))) (q (q (q (w 0x18ec30285e711c2 0x134433a86690cd6 0xf4c04a896e8077 0x25617581610e92) (w 0x1cd408cc3d3114d 0x8141c880950fde 0xee264807b0076 0x21e43a783910231)) (q (w 0xec03dc873109e 0x123c21f802b0156 0x11642d985ab0ad6 0xae00e84c90002) (w 0x8ac2ac85991055 0x30b42e182e3065a 0x19bc33589410d5a 0x209c4168bb509a2))) (q (q (w 0x2a41d482968077 0x132426083b30986 0x421985ab003a 0x5e424040958056) (w 0x130c22c848f0076 0x10cc26484c10696 0xcc12c80888077 0x1bd44028a39160a)) (q (w 0x5340af815b0d9e 0xecc261873b0076 0x10cc26484c10776 0x21245ab87488077) (w 0xe443548aa28153 0xaca055c68111c2 0xf4c21c411982fa 0x25bc055873f0232))))) (q (q (q (q (w 0x19a447080a90a6e 0x19ac356866f1282 0x2a6247845909a2 0x6c36d824d1895) (w 0x2a43a3807100ca 0x1ab413b89748153 0x133c337866b1282 0x13c0a6828d07a6)) (q (w 0x1ec22c848f0152 0xeec01580950076 0x132426184c10766 0x16cc2d5848f003a) (w 0x76000843308b2 0xc72015c58f0f49 0x1c4415d872d0cba 0x288c3ed86ef0932))) (q (q (w 0x1dca01dc7d308ea 0xe1c24089fd01b2 0x18ec3d2831d055e 0x28cc33a840717c6) (w 0xec3e7816109a2 0x26e414b83870456 0x1c342198459091e 0x1f341c880010fa6)) (q (w 0x1f0c3e485b30faa 0x7439985ab0fba 0x23ac396403b8b6e 0x1f743ea8711084a) (w 0x19a411583ac80f7 0x19c454e84d70036 0x2bb43e7816107a6 0xec3eb853700f6)))) (q (q (q (w 0x116424787c30e66 0x16ac3ee87d30002 0x16cc3ea87cd0722 0x62db801d0f92) (w 0x43ed80250055 0x1f82000c5b7003a 0x1ce4057801d82b2 0xae009800f004a)) (q (w 0x1bcc015858f0ead 0x1f1c26083b908ea 0x4c1a382f71212 0x40048349001e) (w 0x123c2d585b30b6e 0xae03286c88003 0x6c01dc2511221 0x2560c8884080f7))) (q (q (w 0x2a616b88cb0e5d 0x2ae08e877b0445 0x1e5a057c3f909d1 0xf04293894d06b2) (w 0x1ac432686811282 0x25bc29b83d30d56 0x23ac55141198722 0x2a1c3a4412992de)) (q (w 0x5844f489fa8277 0x25e0a9809682e3 0x21220bac025121d 0x6b20c6c81d07a6) (w 0xe444d8418f8592 0x6561fc89d48323 0x1f8c39d815d0d9d 0x5ae0ed816a8347))))))))) (q (q (q (q (q (q (q (q (w 0x1d020d6c58f0e09 0x5b43f4871d02a6 0x2c4069810282db 0x76e11583b483a3) (w 0x2ba0ffc1510029 0x36452740af8312 0x1b9c0b28708841f 0x24c204bc0e7012e)) (q (w 0x1c9c3a687bf0222 0x35c33f40e78e0a 0x1c240b486bc82cb 0x21640b0874c82d3) (w 0x1ecc0b087308467 0x95e03f81128473 0x21ea0b4c19302d1 0x1efa0c9c58f0b26))) (q (q (w 0x2bb444b425b8b16 0x36c0cd425d9446 0x255213bc2ad038e 0x293c15682af04c6) (w 0x7842c0427b8392 0xa160ab86c884fb 0xa363fc80710e71 0xa5e0a58891162d)) (q (w 0xb4e14e829912a9 0x4fa0e5c42f0395 0x16b427942ef80a6 0x976256825c85e7) (w 0xbe618d8b1903b5 0x11d427281cb08a5 0x20a20e5c18501b2 0x24e2183c0711236)))) (q (q (q (w 0x110432a431581b6 0x3744ec4329884e 0x37406d86308687 0xd2e1288b68868f) (w 0xd4e0c989290f79 0x9f20d7c1e1035d 0xab414082270412 0x64c3de81c90556)) (q (w 0xd2c414427d86a6 0x6bc2798977016e 0x7f4113804d0e96 0xd4c13e834703f2) (w 0x64c3de8b990392 0xc00580e084fb 0x73e0e7821e8557 0x152060c0c11075))) (q (q (w 0xd1c4bb839d09e6 0x1c441481930f7a 0xfbc13e879f0e96 0x1e7c03888290182) (w 0x1e7c183874b04fa 0x2dd4060874b04fa 0x30613e879f0e96 0x30443386af1731)) (q (w 0x1d2c13e879f16d6 0x87e0ea83208183 0x42a00cc1cf0031 0x2220e7c13f0e1a) (w 0x51a13ec1030e1a 0x3ec04042ad80f2 0xbd458c4307828e 0xd1e0ab86f08643))))) (q (q (q (q (w 0x1d721a5c3af0795 0x72428940dd81ba 0xd5632f848886a7 0x1ff2158ca150561) (w 0xa5c3e6436f85ee 0x54c38b40b98172 0xdee2c68870852f 0x1eba1c3c1c90035)) (q (w 0xf60a68051007a 0x2fa41a283950ecd 0xf63d7814d007a 0x15fa028c02d1145) (w 0x2d1c596403d807a 0x1b4439e815d0fca 0x54439e4345807a 0xf436883450e32))) (q (q (w 0x1bdc0ab873c868b 0xf601e86d1068a 0xd1614f8a2308bd 0x4fa1cac49509a1) (w 0x10ec05e43a78162 0x65623d8194817b 0xd121d4c53b0966 0x25e4272434582f6)) (q (w 0x116c22e8646875b 0xeee0a9868e8773 0x28d204dc09b0fcd 0xf0e59d847b1422) (w 0xf563f981530e4d 0x1f5a1e1c3c3078d 0x1fa21e3c849023a 0xb9411e43e997de)))) (q (q (q (w 0x10360bb8a9e87ef 0x2b2a1ffc60d07fd 0x3540a444119806 0x4141c4897c81ab) (w 0x1f415641498202 0xbe017808080fb 0x1a2a156c1830111 0x5641f44245848a)) (q (w 0x28e05186fb0e82 0x22fa1c4c5290e81 0x29521f4c14d00fe 0x93419743a18742) (w 0x22ac1e544258312 0xcbc0ec8542884f 0x10a6213835683b3 0xd9420c80db08ad))) (q (q (w 0xb0e161873a885b 0x106e20d841501c1 0x10ce12c82c9064d 0x1c4c39a81510d91) (w 0xf944b9416982d2 0x10ce0c184328873 0x84a1e1c1850785 0xd341ff42138956)) (q (w 0x125408c43ff86a2 0xb2416380068233 0x116e0c084e48883 0x1c9c426872d10e1) (w 0x434594445f90fe 0x1bea233c4890906 0x25a235c16709f2 0x51a240c14d0282)))))) (q (q (q (q (q (w 0x10e097812b0086 0x4ae37782bb0fb5 0x41c0828183006d 0x41e0bc84f6806f) (w 0x60e382858f0dd9 0x1cec40e811d0f91 0x123608e8ae2890b 0x12060a680430901)) (q (w 0x298a119c2330fe5 0xe442934247848e 0x125e5e588f50606 0x2b9224cc79b0d11) (w 0x34c0f644a39756 0x129624a882c83db 0x129e4d5865d0e59 0x24bc38882f50fb9))) (q (q (w 0x10e02181408953 0x1f9a0a0c4a51039 0x92c12244a595ce 0x20c0bb801e848b) (w 0x943d7401f810a 0x2cc2048c0910107 0x92e26884d507a2 0xf4637382bb0e99)) (q (w 0xc5a1aec35d054d 0x1ac431d89410a8e 0xff41ff44ab8d6a 0x2b1c4bf83ed152e) (w 0x1d141cf43ff9022 0x280c21783e68963 0x240400084b106ca 0x1ce44bc82310e96)))) (q (q (q (w 0x23b420e43e78e8a 0x25e42178715025a 0x1ce40ff8642883b 0x7fe004800f0026) (w 0x40a258c12d1235 0x1c4225ec1090512 0x2c1c3e68111159e 0x6e651b81b8897f)) (q (w 0x2052260c5910121 0x57436244c38b1a 0x2e843d844c78f4e 0x1d240a987228997) (w 0x11e623c855a899b 0x1f8a267c2350ab5 0x16d400042c38586 0x13662db80c089af))) (q (q (w 0x27447c44db8b26 0x256c1dd409d84e2 0x11c4229427185d2 0x281416c44dd881e) (w 0x138e15f8a7089bf 0x1d22277c19512f1 0x13e63f786dd02ba 0xd1a263c4c70e61)) (q (w 0x1fac3f086c9068a 0x1b3436c8344868f 0xd1c0ac815d0d72 0x13ee3ca8324868f) (w 0x12962da85ab0949 0x2c0a280c11d0911 0x5643a642bf857e 0x16dc07445078e0a))))) (q (q (q (q (w 0x1cbc445889081d3 0x5ce11a81728a13 0x1fac285c1530e3d 0x13a4272828307ce) (w 0x11d40b4814d032a 0x1d12141c16d012e 0xa0a285c7eb0a16 0x143e012809701b2)) (q (w 0x25c0b683c302d1 0x190a28bc0250a16 0xeb228dc75d02a6 0x7a456c43ad832a) (w 0xf7c27241e98a1a 0x1abc04843df89ce 0x1943d687b71176 0x2872286c0bf05a2))) (q (q (w 0x18cc16c877f0456 0x52c2fe888911ce 0xbac031801b0a1a 0x2d2c169814a8a1b) (w 0x302169c2eb0a1a 0x2eac418450d8b6a 0x25da28ec7db10e2 0x16cc060451f871e)) (q (w 0x2f2c08e82d28a43 0xa4c2d585b517ae 0x14960ae85930182 0x1fca293c5ab17ad) (w 0x94412786e10a4a 0x2dba292c58f0e9a 0xcc412fc90d04be 0x1d3414985ab17ae)))) (q (q (q (w 0x13c400d88710456 0x14942c785930182 0x14962d580c08663 0x5340af86a5121d) (w 0x21ac40a82930f5e 0x16cc5d5452b8b1e 0x14bc14a825e8a5f 0x30414985ab17ae)) (q (w 0x163c3a682d10b26 0xf2212fc01b0456 0xa561b289d70ac2 0x97c12886e10c7e) (w 0x1d3414987af0662 0xbac5a5425f8b1e 0x14be2c785328663 0x27140be83ff121d))) (q (q (w 0x21ac40a87af08be 0x163c438839117ae 0xb6a0bec2931796 0x224414e822503d6) (w 0x5f433286050bce 0x97c2c980c10b66 0x1d341498bcb023a 0xa64054417d8b1e)) (q (w 0xbac1988891053a 0x474297817d0fe6 0x2f5c2c7874d1796 0x63c1fd40a98526) (w 0x262419687050e4e 0x243c119815b02aa 0xa4c3d7814d0d4a 0x163c43588150e9a))))))) (q (q (q (q (q (q (w 0x5f42d580a882fb 0x2d4412f85930182 0xa662c7874d1056 0x29540e6802106cd) (w 0x2fc1ba890e853b 0xf2435783cd07d6 0xd942c7886b0e9a 0xa4c5e582930f5e)) (q (w 0xa74293825f02fa 0x21ac2c980c10532 0x16d414987af0b1e 0x143214cc5930182) (w 0x2a4251429d8b26 0x13c443884ed05a2 0x2f2c2c785930182 0x2a61498299053a))) (q (q (w 0x11641f58395121d 0x2a44158a031236 0x17f444486830cd2 0xa745e587af0b1e) (w 0x164c06085ab17ae 0x231444c40a98526 0x115c22987050a0a 0x21ac40a80bf018a)) (q (w 0x474054814a865b 0xa64196829d1796 0xa4c3d7874d04be 0xb8c28e40a98b1e) (w 0x2a0c50680c31056 0x1a94370890f0466 0x2a40a6852b02fa 0x205416887af0b56)))) (q (q (q (w 0x164c06084f110d6 0xa6414e8bcb023a 0x163c3a6829304be 0x125c55289148153) (w 0x198403286850dc2 0x20543a683bf091a 0x13c443884ed10d6 0xa6414e8bcb0b1e)) (q (w 0x2a4207840704be 0x164c06082930f5e 0x20ac1b282a682fb 0x1ebc054840f02fa) (w 0x20542c980c10526 0x2054c58f10d6 0x1c34404417d9236 0x97e000817d0f3a))) (q (q (w 0x205443580a90b6a 0x30414987af0b1e 0x31444840a98b26 0xa9e2d5885a8533) (w 0xb461b28a590851 0x42196ca03081e 0x45a1b3c301060a 0xffa030c14b00c2)) (q (w 0x4e4085411782fe 0xa0614088f886eb 0xd2e1e5804d0695 0x10d21f5c179031d) (w 0x12b42724187830e 0xffe2da8af287f7 0x1a6c31d89ab0b3a 0xbd429b85c50aae))))) (q (q (q (q (w 0x105c24784e5029a 0x10a42cc83fe8853 0xbd429b84170b8a 0xf442da845e87ff) (w 0x10a61f6882b030a 0x25e400089110f5d 0x17044d5842909ca 0x205447083ed07f2)) (q (w 0xf9c272442990d6 0x10a40a9c14d02a6 0x54c4d5442987f2 0xa411584290b42) (w 0x250426789750aae 0x1ad435586b10c76 0x14dc29183f907fe 0xc6417c8a148053))) (q (q (w 0x61420b86b50c76 0x1384274848f029a 0x1f92014c2f50052 0x24a40fe827714ce) (w 0x54e01281c90fc2 0x1a721ffc0250fe1 0x7f4581826b01ba 0x943f581af1252)) (q (w 0x16cc0a985a50392 0x1e242d983ff1222 0x9448540dd804a 0x2444136824482a7) (w 0x25dc5df41af95ba 0x78427141fd809a 0x945df4245804a 0x81a135c0250fe6)))) (q (q (q (w 0x794493873506ca 0x81e0e48227004a 0x1fcc13b81fd0bf1 0x9ac1038a7104da) (w 0x1b2449482270412 0x943c481c90fc2 0x126457241fd82a6 0x135c3f387e30902)) (q (w 0x7ac02685b512ee 0x16dc39a87c31252 0x3743f680db046e 0x91447c80bf16be) (w 0x7240f484ed0512 0x29c40a9826d15ba 0x1e2412882430492 0x1fcc5df81fd004a))) (q (q (w 0x943c48911004a 0x1bf41cf86f481bb 0x7f62c580c082a7 0x19437342078b66) (w 0x1c142db81fc8413 0x9ae2c5850c848b 0x16ac0fe43ff8e0a 0x45c35c44178e0a)) (q (w 0x10d64d281628853 0x19942b3863b1275 0x1ddc08a84870a6a 0x10a222fc2eb0936) (w 0x117c37286e700ca 0x1a940a684350de2 0xe4412286ef12fe 0x1bfc0a983ff0df2)))))) (q (q (q (q (q (w 0xfc420b870701a2 0x10d637e86f308de 0xfc421a817d03f9 0x1c1423786f30dfa) (w 0x183c23c41fd87fe 0x374175823f0956 0x19c1eb858f0dda 0x1ddc37281170d72)) (q (w 0x1c1c0fe87010a6e 0xffc37c8391082e 0x1bcc37e82450dde 0x54c06886ff0e0a) (w 0x54e1a6835c81a3 0x28220fec88104bd 0x113c21781fd0426 0x6240b141fd89c2))) (q (q (w 0x25e40be82dc82c7 0x1bf427081fd06c2 0x2b720fec6f301a2 0x82437a421384c6) (w 0x7f41fe86b90376 0x8261c0897883fb 0x1bf404b815d0851 0x91637386f10de6)) (q (w 0xcc412fc5ab0e0d 0x1bb405f811d1122 0x2bd4385867f0df2 0x14dc27886fe84c7) (w 0x8ac0f28559016e 0x72431b82271282 0x1bc4175818305f2 0x7f412f85150e02)))) (q (q (q (w 0x79637782dd048a 0x1bfc37a819106d9 0x29dc52e84ed0d02 0xbe40e488cd0c66) (w 0x105c38382eb0306 0x91437786f103ca 0x60e0fe870105ba 0x2fc20d88910df1)) (q (w 0x1c437a80bb1406 0x1c1c3bf86331112 0x60c3758235082e 0x1bbc37386f104c6) (w 0x7f438082dd048a 0xaf400d418381a2 0x25bc58c831b0dfe 0x17f444486ad0c66))) (q (q (w 0x12b405f80970296 0x7f438080d1132a 0x123c0c186e70de2 0x421c832c8323) (w 0x1c1c06886f30322 0x79620e8a028323 0x1bd409485bb0dfd 0x1bcc37e889703ca)) (q (w 0x60c0fe870101a2 0x64438386f9091e 0x37c548801a8253 0x25bc17c83210dfe) (w 0x17f444486ad0c66 0x113c05f80a10296 0x1b9404b836108aa 0x1bf409484ad12f2))))) (q (q (q (q (w 0x7f438080d10de6 0x123c0c186e70de2 0x16f437c41298e0e 0x60c37386e50222) (w 0x41f2817c8223 0x4440bec4ad1446 0x1bcc37e812905ba 0xbd40be86e48223)) (q (w 0x1bf438386f10222 0xbd4372825d0de6 0x1bcc37e87070222 0x4460c185b10de2) (w 0x60a094c5b10305 0x2024096417d8b76 0x34437986fd0dea 0x45c01486e48307))) (q (q (w 0x7f438086f30dfa 0xf3409487070de2 0x1bfc068811109c2 0x1b9c0c1813302fa) (w 0xb74068811109c2 0x17144a089fe8053 0x44618d84ab0c6e 0x1392094c2090001)) (q (w 0x1bcc37e812902c6 0x64c37a802901a2 0x4ce01480250dda 0x1bd4099816309d1) (w 0x246c099c02901a2 0x280c207819282c7 0x1bf40998163025a 0x9437680d10de6)))) (q (q (q (w 0x29d406040d18052 0x124424988fc8267 0x1b840af885882c7 0x16341ea417d8e9a) (w 0xeb4000853a8307 0x11120c8c4751676 0x25c0b4850b029a 0x24040c1803c8327)) (q (w 0x7961b781908307 0x5340c1843f08ea 0x5b404b81690a16 0x79621f81e48307) (w 0x14ea0fec2970fc5 0x82639c829f07ce 0x1ae2122ca290e61 0x1b9a12ec6bd02b2))) (q (q (w 0x5be12e816f02ba 0x97608e82eb05ad 0x30212fcaad0e99 0x9b40604263882a) (w 0xa5e2bd80c084db 0x13ca14fc4f10181 0x15e406042bd8ad6 0xbd62b980c085bb)) (q (w 0x1082190c5750181 0x103c060434d8ad6 0xd8620980c086bb 0x3021b6c56b0845) (w 0x15ac48543818832 0xf562b5875e875b 0x2e621ebc8e50181 0x15ac5e143f18ad6)))))))) (q (q (q (q (q (q (w 0x1562b5805487ff 0xeaa207c56b1829 0x15ac28143ab8ad6 0x600080c08827) (w 0x1752179c56b05e5 0x15ac1d044158ad6 0x105e21680c08743 0x302153c2a70181)) (q (w 0xcb40604419894a 0x106e26e80c0865b 0x30204ec09d0181 0x4a406041af835e) (w 0x6460c880c08253 0x3020c1c1830181 0x13bc29d40c183ca 0x126c1788b5483cb))) (q (q (w 0x90c0064115822a 0x1245a042438492 0xbc6203848c8493 0x50a20ec9770981) (w 0x1a6204cc099025e 0x164c3d3414387a6 0x108e09b807e8843 0x1cc2214c15b0e61)) (q (w 0x1cc2216c7b302be 0x10d638787b302aa 0x1eac3db825b0321 0x1b140c8c7af029a) (w 0x10d40a786ed02a2 0x5220a8c7310e1e 0x13aa12dc3510876 0x2b0a1bac9b706ea)))) (q (q (q (w 0x8e43d384359472 0x8e43d3443982a2 0x11160598ac30877 0x21c02e83750871) (w 0x5343d587b70102 0xcbc3d3437582a2 0x1e603c814d0472 0x1e44db8bb7152d)) (q (w 0x5343d587b7076e 0xc04561407982a2 0x42c386807d0876 0x5440a687ab0f6e) (w 0x1e403f8323088a 0x5343d587b706ea 0x9f40a3407982a2 0xb1c1648ac3147a))) (q (q (w 0x5440a687ab0f6e 0x289a03ec0fd01ee 0x2240a381e1050e 0x1edc54b84b90596) (w 0xd440a8814d0f56 0x1e9c03c80fd0472 0x10e64db823886eb 0x1e9c3d587b706ea)) (q (w 0xdd402e843886eb 0x5443d587b70f4e 0x290c02d807c86eb 0x1f603c815106ea) (w 0x290c3d383230471 0x5443d587b700b6 0x78403f437580f2 0xb2c0a38287144e))))) (q (q (q (q (w 0xb2e0a8814d096a 0x8e2187c20d061d 0x3bc1ba83130596 0x2b0c03f42cb80f2) (w 0x10e60a682c70627 0x11160408a970471 0x1edc21c87a70596 0xdd403c814d0f56)) (q (w 0x1eac3db844480f3 0x1e408180b506ea 0xb2e0a8807d029a 0x12f416583130f4d) (w 0x53403e837500f2 0x54451e843a80f3 0x1f60c880790066 0x8e43d380f30655))) (q (q (w 0x1e403e814d0322 0x290c1298bd08597 0xdc12d847c8627 0x5343d587b70626) (w 0x22b421a8084806f 0x104c01b80010836 0x1f40a68033005a 0x12bc0c882390f4e)) (q (w 0x1e401a87b702a2 0x52201bc2cb0f56 0xdc02e805b1486 0x5440a687ab0f6e) (w 0xb2c0c882390f4e 0x3e45618326806f 0x5260a8814d0166 0x16c03a8a43064d)))) (q (q (q (w 0x1e9c0a48037028e 0x1e40c8807d0472 0x265a01bc151029a 0x5341958a3d031e) (w 0x1eca03ac03702a2 0x17c398815f0856 0x1d45218305028e 0x5440a687ab0f6e)) (q (w 0xdc26380370d8a 0x1d601b84c680bf 0x42c52181070f09 0x5440a68403070a) (w 0x1c3401b86c500ea 0x17c1d987b70f56 0x9d452140798f5a 0xd1420083850216))) (q (q (w 0xdc0a8814d00f2 0x1edc3d5870d00ea 0x1b1203cc05f0766 0x1edc03c861d085a) (w 0x17c01b81510f56 0x10b425c818680f3 0x1edc02f807500f2 0xdc36281510f56)) (q (w 0x1d601b824480bf 0x1edc3d5812d13c9 0x1d40a8805f016a 0x1e44678a2280f3) (w 0x5343d587b7025a 0x1d40a8805f016a 0xde01b86c5085a 0x1edc3d581170f5d)))))) (q (q (q (q (q (w 0x1cc203ac15100bf 0x1bb403a86c502ae 0x10a43d94075806e 0xde01b86ed00ea) (w 0x116a03ac17f1679 0x2b1a03cc181158a 0x1e451184b907ca 0xd7409640798302)) (q (w 0x27841cf844f0792 0x1eac3db87af0826 0x17e02f8a2880fb 0x41e3d784130001) (w 0x1cc20a4c78d09c9 0x12b4000405f80be 0x17e03e805e82a3 0x1eba03ec47509c9))) (q (q (w 0x2a45f2415f9236 0x3c13788028153 0x163411941818012 0xb1c164800c830f) (w 0x59e0b387408323 0x1fd211cc0c310b1 0x304a122c4a912f6 0x13f40db896913ae)) (q (w 0x6c27f81b50362 0x29bc27f84fd119a 0x2b40db81b50362 0x6c60bf83fa815b) (w 0xdb20dac26f0ed9 0x24020dbc4d90b7a 0x96e056833d0962 0x96c137c23106b9)))) (q (q (q (w 0x9bc480425b9202 0xb2e51884d284df 0x2b40a988af0569 0x2b4456891a82a7) (w 0xc4e0b5874c856b 0xad444f89290036 0x28c3a08735009a 0x1d2406c802504b6)) (q (w 0xd0c27a826f02a6 0x240422680a10892 0x1364808977067a 0xd5212dc8ad0789) (w 0x1b1c1af826f823a 0xa1406842b58da6 0xcb2142c8bf02de 0x1362195c3a1134e))) (q (q (w 0xe6c03182b50916 0xe3c203833d064a 0x3644bb8025050a 0x2fc02684490686) (w 0x9be1378890850b 0xd0c19e892b14a1 0xa1400d80a10892 0xcf4192428592ee)) (q (w 0x28a192c4490686 0xcac1e4432d89d2 0xc941518449067a 0xd7415e80548547) (w 0xcf41e488ad07de 0x2b44bb839d050a 0x11241a182a3033a 0xd5a0cec0a1067a))))) (w 0x109c15e89a706c2 0x144c19e83990d26 0x285815a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,50180385222982426264936842372453842978),(13,1425454),(14,878307482668359705),(15,62871485216827957417484428),(18,1581239),(20,1013428126544494616),(21,864770298594459679),(23,7674750846158937096327),(24,65289410570967669760229511),(27,12214255649),(29,132503433502865),(30,14362001441),(31,124257096310953),(32,155186539079191546771280519075977541050402),(33,544759510679549847462585991314),(38,950373333110808606),(39,15705055338),(40,7674534665130150518817),(42,1080988169812959347),(47,123707273224246),(48,7890565457472423925014783756255249),(55,810742502202245148),(57,1695939),(58,8412728726287990104209),(60,68917073721254764615311517),(61,132503433257006),(62,1013430876867133593),(65,1753281),(72,14362820694),(73,972895730301067417),(74,1008926176184057889),(75,105563586494497),(76,544759510679549847462585925770),(77,981890282352754721),(78,824254949479309426),(79,113259362320415),(81,123158188458017),(83,532372856879338791031484235862),(84,132503634886711),(85,27808651527886044909617183),(86,229),(87,1013428676904624273),(91,1080988167665213608),(92,86446239720617418101612566),(93,118761685901462),(94,995394484165582994),(96,564568667961448529978687889522),(97,1135026960918650973),(99,83568722436119),(103,56825306493165181198278796),(104,123709487775768),(106,824242854582894678),(110,12281446446),(115,10552357351066153451611),(116,1859771),(117,58337054090517623562469515),(131,121510666289334),(135,95664692748331),(136,309521583996838996413585424416),(137,13825605679),(138,940939013525403961419945697309),(139,8412728725738234290321),(140,37783101309056312618377276),(141,117570471175457090184601610),(143,1531934),(144,9298240007368015610001),(145,85772108693537),(148,564568668145915997657375457394),(149,837753097937174585),(150,8412728724089973891266),(152,837748700830187551),(153,129205905178738),(157,1080992561818869790),(160,9298140911124588765262),(161,34155733468823776722993184),(164,68917073725758364242411677),(168,8302030246898272804978),(169,72845713686610036628406411),(175,13960339638),(177,117269494288334069109948482),(178,118761685459079),(179,1008892088638775326),(180,105563586428961),(181,36574175444396339576037408),(182,123158188490785),(183,83572547919905),(184,240188176272882659873069162527),(185,279805884528870633537433624608),(186,15033966688),(190,123154966970401),(192,1008913531800797217),(193,105563586183201),(195,123158187925537),(198,8855419053355559501905),(199,869290946692645017),(200,8412584594056007590027),(201,8302021228153206439969),(202,123708548259985),(203,23757471843),(204,873790146729820294),(205,873792345753075846),(206,7933050325029224898711),(207,124804368777350),(208,299613830707999702000601530415),(209,927847086018904097),(210,14905419600110310195234),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(214,10200997912),(215,8892357565410396463218),(216,1013430327178403985),(218,8265006116423945207841),(219,117661905674386),(220,7195099482442398113937),(221,132506252402895),(222,118211795427475),(223,37783396411922745173434400),(225,279806791223248854758038175773),(227,968374537145409671),(229,8412728725737496060049),(230,8338896709048270700678),(231,310372248648528833011484091986929035346056),(232,65289927079803932852248712),(235,37783101309053012942479389),(236,72542670448848202525573264),(237,12281323566),(239,119857236893723),(242,8412728727937257513105),(244,131956563452070),(246,64986551913254707258335368),(248,13355924648406880313355),(251,131956563714246),(254,7600923335263932129311),(255,107212853870625),(256,1053944578930204810),(257,1053944579064422538),(258,1053965470992777249),(259,1925241),(260,72846193360476906689011742),(263,968375087236767897),(265,101167352111155),(266,42041460236456695129922967692427534473),(267,1008919579114192929),(268,564558995374124356240726499467),(270,129357461045743320324898842),(271,36271648728984866989113378),(273,12765561280206010277919),(280,942110),(281,123158188195873),(283,1022435325195247754),(284,1135030266030391389),(286,123616834470152191827386402),(289,8412526042863006523531),(290,9298023806543120015419),(291,927847637990056080),(292,8117414163180929843339),(293,8276094665860160089353458796740640),(299,7600851279873079050287),(301,68916594069877302637379729),(302,94905288935630121780789279),(303,83569393999902),(304,856725237389638869256136818714),(305,120410953375858),(306,11585073225236054728730),(307,11289920813158069854226),(308,8412557571359201657000),(309,1794169),(310,100617462112370),(311,27506087995559712257204246),(312,19647221536763092773609498),(313,837769598330101906),(314,1085473624679514269),(315,532372856547274895651708911754),(317,453138950417373309717425946650),(318,310374242490502703344517289643383903584392),(319,128150416794022560659816468),(320,833266548525621398),(321,968379483471134753),(322,66196474082254038404096135),(325,132503433502889),(326,13826023471),(328,119310837670039),(330,1085491769440329905),(331,1099002567986659442),(332,86441553675610017862246425),(333,1135039612953829577),(334,1794103),(335,15772442738),(336,8670992149970295382167),(338,986406529786888339),(339,123153624744032),(340,11584848044703789326362),(341,117657945956491),(342,62871263855890825760309384),(344,105565331324985),(345,981863889644412959),(346,36225235769876753771149025336174493712),(350,15705333875),(351,68915597837597185557201049),(352,132505044304017),(353,927847086555775009),(354,65288746528717261354746001),(357,29319845736436971480891424),(360,968390482010374338),(361,450647955630083836779513987089),(362,10552217703737335218207),(366,124808731189362),(367,13960339651),(368,64986515114354246910296094),(375,66496823744058005491163275),(376,104579868404599722252656671),(377,16980402291),(378,15235440754),(379,14497276099),(380,11806740428032691372064),(385,15704965226),(387,4462667441651496664702395689869452),(391,9298023808194401697969),(393,34155733432787281310384158),(394,972895731307700371),(399,123158188703777),(400,15235178610),(401,8412728714190879137937),(404,34458075608697675058839570),(406,7969930294128874291233),(408,86745039536134485736423450),(416,68915893012521213693763723),(418,8892357587951122882713),(419,72846082531392026856136735),(421,1053962173465280683),(422,981901281160478835),(423,1080988167665156142),(425,124258102993071),(429,1621361843598065704),(430,118211795902578),(431,708167595791243854139286085654),(435,8412584596254762442899),(438,981902380672106611),(439,14497112150),(441,869291496649785497),(444,123155504037921),(445,15704342615),(446,1026940026280861894),(447,896308694488260742),(448,118211661160562),(451,12282290222),(452,1135030266030170142),(453,27808651527885493341773846),(454,65289669010057027776749704),(458,12987070831177367224352),(460,129207314800838),(465,8634058125027982229642),(466,1053962173398212746),(467,66496823744058005826723980),(468,9335079445720152088721),(469,1017915782649421939),(470,12885844032),(471,8634058125027915120778),(474,12282363950),(476,123314123386405015691821122),(477,11806208973589243486237),(480,12322906976431257542726),(481,1026944423991386257),(483,8855419042361449373723),(488,83567246254110),(490,981902930294153331),(491,8855495626650765803634),(495,68917073743772762751893657),(499,123709890822174),(500,8265006132916753858593),(501,869290946692620441),(504,1753203),(506,264946977058590268120166260767),(507,1012669107979486760398422941730),(511,8412535051711327567987),(514,1080987070167130256),(516,7969961829224621981831),(517,12470512451469814947858),(518,65289410557456870878118033),(519,13825368142),(520,871566008315838952282819870752),(521,1491059),(522,981904029939548275),(523,968387731620257906),(524,864753807128240192),(525,968391028141899890),(526,113813010989171),(527,981902380739747986),(528,105565331021888),(529,57128238951367436309504136),(530,1013416031379906705),(537,869298093518168209),(542,73752592532275843088703636),(544,8412584594056007590023),(552,623980117333636611726734753944),(559,4888575735318684794046332956573725),(560,8301998717852657647768),(561,6752183951195412414550),(563,856711332602670283501880361034),(565,1008892088638775327),(575,12282314798),(578,981897980947316763),(581,9664618512),(582,104576031409769848825667615),(591,123314123386407213708361757),(595,2535566147130843148933458909454365),(596,1135009371148263485),(601,9335079445721964413122),(606,7969808679346279465096),(607,981886983817388059),(609,1597527),(610,12987016787981636993041),(613,8043618185727237677083),(614,1080949679992610849),(620,1532018),(621,1531959),(623,37783211921946417352228890),(634,80273610948638),(635,869290946961080477),(636,1080969473349779489),(637,8670942610374394396806),(640,12765556771658043711519),(643,83570937307169),(644,309512515282083774287235506198),(646,1794162),(647,118209782186017),(651,113811735674913),(653,58034195383254618657267743),(655,14430101579),(656,1925234),(658,2072690),(660,1135026959375114270),(669,8412728728487013326993),(680,1135039063399415980),(683,13577366650333239771216),(708,138554908508340),(715,1837534626315943990),(723,1020099166546597742856454406176),(744,119858982183002),(745,14351864145614343323654),(747,14499438098204019736582),(749,14315123789751604543522),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(755,3547451),(756,309519165923766794971811274812),(758,118477903405421912725274630),(769,15034138720),(770,3547423),(773,3187043),(776,981896331680506002),(780,3481903),(787,3383611),(797,3547457),(798,14942313105852063088706),(802,80273610948728),(803,15052993570294320398402),(804,37783396411922745173442592),(806,3383631),(808,3481935),(817,3514715),(827,19647258430245742634549270),(829,12986944725439192760337),(832,3383659),(834,3481963),(838,29319845686869884500394006),(839,11806208973589243494429),(841,114363102060679),(843,32644945066126123295170586),(850,72846193360509896198996128),(854,3416445),(855,125358755668118),(859,11585037196439035699226),(864,63171945428472179177283610),(865,9298140900131283918875),(902,1026942225639678146),(919,11806479192865622130720),(937,12483190842),(939,819735405792378934),(940,837749804301860922),(942,864771402066083904),(949,981864992377716826),(951,64080595611984007657504902),(961,1135006073687965820),(963,851282596369686674),(968,117659422294047),(969,124258706972807),(974,8892357580805304344770),(983,1753270),(1026,106114483200145),(1036,1134987379708313724),(1037,14362984526),(1047,8412584596254762442891),(1054,14362476560),(1064,1008905284121591904),(1089,37783396411922195417628704),(1090,12322934001327489499206),(1091,131957033476273),(1092,3383583),(1096,10551947470165694996502),(1097,86446239720597631254667286),(1100,8412692696941886718105),(1110,8412670175645416308881),(1113,13893156945),(1114,11806425149669892284448),(1115,13960339591),(1117,1491031),(1118,120410416398475),(1119,123158188392481),(1123,118211527385238),(1129,963850593868234838),(1131,3514721),(1132,1135039612953764041),(1133,1085473625417785504),(1134,1085491219751575712),(1136,3383643),(1139,3416379),(1140,1292566082363932698),(1142,118211460325578),(1145,16913186940),(1146,13825917006),(1148,100617260753046),(1150,14315123807345938333762),(1151,14362820666),(1152,1753118),(1153,123709622239385),(1154,450590),(1156,14430003350),(1158,12886392896),(1159,15033876576),(1164,3416411),(1165,14430109903),(1170,118211392790675),(1172,12282355882),(1173,111612712575115),(1174,936862534228893835),(1177,1597606),(1178,1053944579131490442),(1183,8855446081008020537488),(1184,3481969),(1189,11745411121),(1195,123709555318944),(1198,16107880560),(1200,116009685147786),(1201,129206509420683),(1203,123154966773807),(1204,117659825176744),(1205,7121204408759574691976),(1206,1085491220020134095),(1207,14020088508102268911676),(1208,6494033124652764766344),(1210,13577366650333239574576),(1211,14430101706),(1215,8412728726839155589314),(1220,106115020226720),(1225,113812742299787),(1234,1013430876196315281),(1235,14027399334),(1236,34155991687204313848217632),(1240,13356005721448725102666),(1242,869298094524833945),(1246,29319698112917294823981078),(1249,118211594543254),(1250,12765709902292852490266),(1252,132506319249577),(1253,12987052816778052313120),(1259,127558517186767),(1264,13893165238),(1267,9298140877039728304144),(1270,7651278878),(1273,1013428126947156118),(1276,94904624852840169098043423),(1278,67707778953249512037597367),(1280,14430101585),(1281,118761685926095),(1288,1026942225639629000),(1292,70730204169238078947467402),(1296,123615100291544634567647238),(1297,8412728729037172129949),(1300,927841588460568607),(1302,981904030141407378),(1303,132502896558225),(1308,106115020071065),(1314,1026940026482221263),(1316,19647258443765338347929626),(1319,101167352111254),(1321,62871706577752443885592712),(1322,124259244040358),(1327,837768498281513018),(1329,13825851536),(1330,113262583087151),(1331,12885614656),(1332,1026926829993599151),(1334,8412526042313250930856),(1340,101716571013289),(1341,995415378779332754),(1342,12416573609),(1345,132505581248657),(1346,981868288160776281),(1351,851283146326794409),(1355,8412728724089973784721),(1356,1085466478122491934),(1360,12214755358),(1362,8892357580805304238225),(1370,941344690761965702),(1371,869298643206905886),(1375,15771516958),(1376,15771574302),(1379,68917073721255315042222240),(1381,12987016787981637378080),(1391,123157517066336),(1398,68917073748281861346967709),(1399,124806650757288),(1408,1053941280395296874),(1409,1026919682966642856),(1413,264946977058585753522872246294),(1418,14630674522),(1422,869298093920878737),(1425,14631485530),(1432,123315045737123898500644930),(1433,11812519982),(1448,11677589535),(1455,103916131229862),(1456,113262583988288),(1465,138552290541615),(1473,29319845736439718850330655),(1474,113262181335098),(1476,837748699420811295),(1480,14362574876),(1482,12215091228),(1483,7674768860558251925640),(1489,7674750846159474008204),(1490,66498483964537087903039633),(1491,39216688545572550453213186462837874828),(1492,37782510941182860168790047),(1493,1053944579064004651),(1497,1925150),(1508,106115288629401),(1509,14631223386),(1512,869298093987930257),(1515,16912924796),(1518,9664126992),(1519,138548129792079),(1522,12483739706),(1524,869297544030847121),(1528,16107618416),(1531,981883686357368922),(1536,981886981401468955),(1562,1794135),(1563,869295894763380881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd44151c1330745 0x67c142841f06da 0x25840ce80a10a26 0x14c4c9813e864b) (w 0x940c1814d117e 0x11c025813e8657 0x534272832a8097 0x29ec20f836d0862)) (q (w 0xc92195c8bd145a 0x7bc15443439256 0x1f9c42387cd0e36 0x17f447389190912) (w 0xad2154c0b9097e 0xaa4025817700c6 0xe3c1ce83430036 0xcac0128407017e))) (q (q (w 0x10c453d804d0556 0x67419281b7083e 0x96a0cec3cb0142 0x22f40ce425b815a) (w 0x30d4048419d864a 0x67422680a1036e 0x5de0bb82ee8553 0x30a15ac4d90121)) (q (w 0x23fc301838b0a4a 0x101c19e853b109a 0x61427540c3815a 0x8cc06142ef87da) (w 0xbbc2c684d9004a 0x29ec1b682b5145a 0x57403180dc8187 0x9453342b5907a)))) (q (q (q (w 0x2e440bd804285df 0x18cc17c82e305d2 0x11449443259112 0x43400d817b027e) (w 0xcae0a5835f0172 0xcac4ae832511fd 0x6dc04882b505de 0x10c453d8a2d12da)) (q (w 0x24b43c841b7883e 0xafc0d742b5880a 0x24a40e482270516 0x6dc05682b50f22) (w 0xaa420f836d0186 0x8c070804d017e 0x1360ce844d0142 0x6ac0d481a712d1))) (q (q (w 0x1134011804d067a 0x1f0a026c0a1033a 0xa12061c2450952 0x28407180230042) (w 0xc15140e1809a 0x13407180230042 0x38420f835106da 0x224c3f940e18142)) (q (w 0xf341c782ca833b 0x8e01186930796 0x112419e80d709f5 0x125401141b781c2) (w 0x113401081328047 0x1340db80df01c2 0xe2c3e741338142 0x6ac1ff41b789a6))))) (q (q (q (q (w 0xcf406b81a70352 0x38409980a1009a 0x164c3e041a9815a 0x101c2e88adf0046) (w 0x1340d480df0266 0xda011c5ad0142 0x13401181a98b26 0x38422689630266)) (q (w 0x8e070844d0732 0xf2a099c96114a9 0x4ca0d5c0e1089a 0x98c15e81ab0736) (w 0xb42099c02301c2 0x11341e48961134e 0xbd44eb41ab867a 0xcf41ae82d10706))) (q (q (w 0x2a84070844d0792 0xd2c1124245809a 0x15415e81cd052a 0x8c15e804d0042) (w 0x8609980e1089a 0x12e0a6804b02d9 0x38415e802114a9 0x73626c80218046)) (q (w 0x2384241838f0795 0x176a0dbc1b70cd2 0x1840e9823b05da 0x1ab42ab897512de) (w 0x19ac36186051282 0x1a3429286750cde 0x1b4c3e6884909a6 0x1da442188471082)))) (q (q (q (w 0xf3445681b70ffe 0xd740a984070792 0x2f2a030c0ad067a 0x9ba0a9c04d0266) (w 0x14943ee41b78a3e 0x54c0db87cf092a 0x840e68061080e 0x11340118133048a)) (q (w 0xd5a011c0bf01c2 0x96c1cb80471746 0x5f2030c0ad115a 0xdc03081338b1e) (w 0xc06f8023029a 0x113402680a1067a 0x6ac070802106ba 0x86070802106ba))) (q (q (w 0xcf4096841306b9 0x84026815f015a 0x28e4006402181c2 0x862011c0ad100a) (w 0x934113807f03ba 0x7d40c8804502f2 0x11c41be404d815a 0x862030c0ad0896)) (q (w 0x9d412783eb0322 0x280a050c0ad02f2 0x9400180e30042 0x22641cb897681c3) (w 0x37c071800f01c2 0x38605680250006 0xecc12c83410085 0x16461b808100fe)))))) (q (q (q (q (q (w 0x4960568125024e 0x221c53481d90a21 0x5e4092832f1472 0x496056800f1132) (w 0x34093c18f14c5 0x5e409e8301060a 0x2b4007889900b2 0x54c12c82ac82a7)) (q (w 0x73c1808305001a 0x226402c8125027a 0xa4407880f701ea 0x37c0bc80e3001e) (w 0x2b407080250006 0x5e40f1832e80b3 0x9400180df01e6 0x3c6056882e81c7))) (q (q (w 0x26d207ac34d0001 0x3cc07180f781e2 0x38e012800301be 0x38c08580eb0321) (w 0x9400180df02f2 0x298a071c0ad00b2 0x5e41938241186e 0x34219824681d7)) (q (w 0x3840bc832701d6 0x37c07180b301de 0x3ae05680250006 0x37c0708179024d) (w 0x3ac07880250006 0x3ac078813712d6 0x37c0bc80e301da 0x298a071c0250006)))) (q (q (q (w 0xcc0ee81e30442 0x3c409a81910216 0x2b40248179060a 0x10cc123832681d7) (w 0x26d2078c1790592 0x2b411282410322 0x12407080eb14c6 0xc06f805901c6)) (q (w 0x2b408b410b804a 0x3c4011810a822f 0x38402c80e301d6 0x8e012800301be) (w 0x1660bc82c911b5 0x64412a805704ad 0x6c02c80f701e6 0x5e407080230142))) (q (q (w 0x2b4012800301be 0x15e05683568047 0x226202cc0ad0965 0x2b409640a1815a) (w 0x38e056897e81c3 0x42075c0ad06f9 0x2b40064011815a 0x1e0568006801b)) (q (w 0x1c32078c0ad0d49 0x2b41eb40f3815a 0x42e05686ae81ef 0x2a5a092c0ad1489) (w 0x2b43ce4127815a 0x4d60568a10825b 0x9a209bc0ad14d9 0x2b429d413d815a))))) (q (q (q (q (w 0x57e056832282a7 0x288a0bec0ad15d9 0x2b4552418f815a 0x6de05681ca8357) (w 0xd120e5c0ad04f9 0x2b456341cd815a 0x74e05683c2839f 0x2c0a0ecc0ad0751)) (q (w 0x2b445641dd815a 0x866056844083eb 0xf7a110c0ad06cd 0x2b40f2423b815a) (w 0x30605680c083cb 0x4a2104c0ad0411 0x2b40d74129815a 0x9060568242835f))) (q (q (w 0x1d210ac0ad0429 0x2b403c4075815a 0x526056814880f3 0x4da056c0ad0321) (w 0x13dc4c4832f14fa 0x280c01080ba826f 0xcd419985008043 0x204a0c8c7370177)) (q (w 0x149440b42438b1e 0x1cdc05d87c4848b 0x14b4343866309b2 0x14343ff83370666) (w 0x642123c521100e 0x91a0c8c63311c2 0x1484403878b03de 0xc5a123c4d90f8a)))) (q (q (q (w 0x89c157822b0322 0xbac12381c9035e 0x943ef84d90f8a 0x1ffc40b82430f52) (w 0x9120c8c5250a1a 0xcdc19988071362 0x1a1429081911016 0x1f1439b80bb0cc2)) (q (w 0x2ee28687ff09b2 0x64601080f311d9 0x2ee05d858b1025 0x90e31d894b0639) (w 0xd94010846f01d5 0x91609384ea81d7 0x28c04b811702dd 0x52e474814a848f))) (q (q (w 0x1cd2127c595006d 0x5bc37886c902ae 0x1ce400e86f282df 0x6060098180803b) (w 0xa920a5c11d0295 0x269407140db81b6 0x95e08b86e284ab 0x24212dc52510f1)) (q (w 0xebc4bb42698b1a 0x9d61b281f684df 0x5ec0e881e70209 0x63a0f3c0b108ea) (w 0x11d4229427d88f6 0x52413e823a850b 0x12dc273417b82f6 0x5845d441cf839e))))))) (q (q (q (q (q (q (w 0x9f605d85dc8477 0x18f2145c0bb0bbd 0x2ec47e42918176 0xa8e05d8646852b) (w 0x175a152c0bb0ba5 0x2ec51042a98176 0x10605d8040855b 0x2cc20d0c0bb0341)) (q (w 0x2ec08d42b58176 0xafe05d849e8237 0x92a165c0bb0771 0x2ec0b1424b8176) (w 0x8e00580228177 0x59a054c2930151 0x3d453d416388d6 0x59e012845081eb))) (q (q (w 0xbb645f834702d1 0x16f4286839b0839 0x262409b831085df 0x19f209bc24d163a) (w 0x75429c835b0522 0x6a0eac55d0ab6 0x20b45ef803b16e6 0xbd653280dc8077)) (q (w 0x372188ca2f0261 0xe4c0f8431780e2 0x21540af870083e3 0x133427c816102b2) (w 0xc8e3f78749101a 0xc9612080b3019d 0xcae3e181610e65 0xcbe3a781610fe9)))) (q (q (q (w 0x6cc1398589052d 0x67c29285210402 0x6ce0cd8349067a 0x2fc06a801d0295) (w 0x1644012846309ea 0x16b43b5881905d6 0xd4c3ae82030b72 0x7ac2c987ab004a)) (q (w 0x1d640cd8339033e 0xd4c290820281ab 0xce40cf80d50366 0xcec4bb40d58336) (w 0x13642c888d3051a 0xce41a9801b01aa 0x37a0cdc19f0336 0x67e48482f708ea))) (q (q (w 0x66c3ab84db01a9 0x9dc0e3801301ab 0x9e41bb821e8337 0x19a418d831d1596) (w 0xa0452741b38c66 0x1f9c08e87c2838f 0x1b415485ec8407 0x6a210fc06b1122)) (q (w 0xb425e4273804a 0x162c119427781ae 0xa062c7823284f3 0x2412146c58f006d) (w 0x56e012803702b6 0x56c01281ad006d 0x34606886fa82b7 0x59e08b824d02cd))))) (q (q (q (q (w 0x2fa40a78a8f00dd 0x56c0688167023e 0x10940a68b1d050e 0x164272406f822e) (w 0x73c1f983f901c6 0xb3202cc14d00de 0x3c00980d514f2 0x2c7414380590012)) (q (w 0x166012814d084a 0x1be39c81570d99 0x9401b815717b9 0x241402c815b01a2) (w 0x56c0ba8025006e 0x3560ad817480b3 0x2408fc013033d 0x35601280d5022e))) (q (q (w 0x53e012814f1729 0x11cc07183e71349 0x2bc1f341578e72 0x58c0a7815709ca) (w 0x3540ad80d1029a 0x35612a84e4815f 0x34403780790225 0x2bc1bc812302b6)) (q (w 0x54202cc0590036 0x1e4037c18f07aa 0x11d427284ad09d2 0x4a2057c47505ee) (w 0x11d427484e50042 0x16405781ff04e6 0x164c06040af829a 0x53402c8475015e)))) (q (q (q (w 0x6e2057c025006e 0x69a060ca39100a 0x402011c0d70046 0xb240f680230846) (w 0x30412c84330066 0x1dba011c14d00b2 0x2b410c805d118e 0x3bc4b8807f010e)) (q (w 0xc9c02180b501f2 0xc041828782815b 0x3465e880588183 0x72c05280ff08a5) (w 0x4402d8099019e 0x4600580d30162 0x15c0fa805d003d 0x1154206842f01ea))) (q (q (w 0x294a00fc04308a6 0x7c05080ff01e6 0x7d4044401f8086 0x114c056813901ea) (w 0x7c05a80fd01f2 0x4619382c70022 0x148409b810f1601 0x2ac33285e704ca)) (q (w 0x7e52f811d0446 0x534068830506e5 0xa7401b40ab80b2 0x2f244da40ad804a) (w 0x166055825300b2 0x15f458081ef09bd 0x7c20382970a42 0x2fdc08e849504e6)))))) (q (q (q (q (q (w 0x297c5778851015a 0x2adc11087870182 0xb8c17d83090602 0x934129801b00b2) (w 0xdc0a680230156 0xda00fc0af004a 0x5d2011c025120a 0x945ca4059815e)) (q (w 0x8c00f805902aa 0x42c0308020803f 0x11dc06b80308047 0x9409980368063) (w 0x1b5200fc0af003e 0xedc03f405993ce 0xd8c1c64061810e 0x17402d8057000e))) (q (q (w 0x13a445f405b8012 0x14600f814d00a2 0x5bc275802f031d 0x7c0a680510146) (w 0x534196402f8012 0x4e40184051803e 0xc600484eb031e 0x42408180b500b5)) (q (w 0xc445f802d04ee 0x534017805101ae 0x13a40b6402f803e 0xbe00f814d005e) (w 0x2e5a018c32b0f9d 0x2840b688bf005a 0x2400f814d08ea 0x45c0b7402f805e)))) (q (q (q (w 0x28c02dc09700a3 0xbe004801f005e 0x5a423a818f09c9 0x7c0a6816f117e) (w 0x1fe01783850012 0xb40518117012d 0xb6004801f00fe 0x1fe004801f00b5)) (q (w 0x89c11481e103b9 0x63c07a8408810f 0x2d407084e5095a 0x40c0178009000a) (w 0x53403f847501ae 0x2f427240ab805a 0x11d425e81030156 0x140a6807f01ae))) (q (q (w 0x594051407f805a 0x115a055c07f003e 0x7c03f80a301ae 0x14942d78414815b) (w 0x2cc1878060815f 0xb40a6812f027e 0xc45f83b702da 0x1401780f3015e)) (q (w 0x2ac050836b015a 0x7c03f80a30012 0x1fc00f823304d6 0xdac0e2802680c3) (w 0x1c05180d7005a 0x5b403082fd05fe 0x1362003c01f00fe 0x16f41b58457069a))))) (q (q (q (q (w 0x2ac23880d7000a 0x1600f807f0146 0x1c002826b0131 0x3cc0508233076e) (w 0x1fc051816d0156 0x5340018009005e 0x9e42864005803e 0xcbc42d4007803e)) (q (w 0xa423a81b08013 0x13d40ae8159002a 0x9e002801f0eba 0x1c256814d00f9) (w 0x7c013800f00a2 0x3c0f24027800e 0xb600f809702d2 0x9c016851b09e9))) (q (q (w 0x9e0038005003e 0xb6009801f0325 0x45c272847502dd 0x9c009802d095a) (w 0x1e00f814d000e 0x20404281e30071 0x52403784e4804f 0x13a2017c0e3005b)) (q (w 0x3c08b4039829a 0x60c28781a880a3 0x1be00f805100c3 0x29a03ec01f00c1) (w 0x10fc09380e3062a 0x1fe1f98005003e 0x1fc00e847505ed 0x47c08b407f803e)))) (q (q (q (w 0x1bc03e807f000a 0x7440f38ab480df 0x11d4002814d01a6 0x540ae875c80ff) (w 0x534016401589ea 0x540078475000e 0x5bc0b4800500fe 0x120a016c01f00de)) (q (w 0x193c48c848d0712 0xd32037c3c10722 0xd441d983b7074e 0x81413c85208133) (w 0xc41e685c100de 0xd6410b8007012a 0x1be203801f005a 0x29e0e880a50429))) (q (q (w 0x2ae186830b0019 0xe44327891908ce 0x14c2d682050782 0x1bc00480a7036a) (w 0x5342038447058a 0x25445f816d079a 0xce41ac8217000e 0xb405180d9000a)) (q (w 0x16642e2406f803e 0xbac19185370aae 0x1a4429282330012 0x193c326858b0d5a) (w 0x25401883cd0782 0x6ac1ac8217000e 0x8cc19c88bf08e2 0x28c06c806f08a6)))))))) (q (q (q (q (q (q (q (w 0x812037c01f005a 0xb4119806f040e 0x7c140406f803e 0x264052834c814f) (w 0xdc01680a68133 0x904113406f80de 0x1a5c00d81c70392 0x14dc2f48389023a)) (q (w 0xe0410281b50722 0x25445f80050a42 0xdc00f8009080e 0x241758323014e) (w 0x115c04c8525003e 0x22fc0d5816d029a 0x7c05180a108e2 0xdc06c828c806f))) (q (q (w 0x1bc10b8031000e 0x7c01680a30466 0x2661ae844e806f 0xdc0518093063d) (w 0x1bc00f802d0302 0x4fc0528452806f 0x103403b80570766 0x2c4069814d03a2)) (q (w 0x1de18b842080df 0x1484102841907e9 0xc41e6835900ee 0x1c3f48217012a) (w 0x7c01680370e6a 0xedc09f80a508ae 0x2c403780a101e6 0x5b4051814d01a6)))) (q (q (q (w 0x7c0168181117e 0x1de00f83ac80df 0x3ec1f4824116c1 0x28c0a680430166) (w 0x29e45f816d00a6 0xb6448681ef01b9 0x81413086650bce 0x27f448640ad81ee)) (q (w 0x29c17180ad080e 0x1c101803100ee 0x6d401b81ab0e6a 0x11dc45f800500de) (w 0xb40c080a301e6 0x179c35b40ad803e 0xf04486865301ba 0x29c29082e3040a))) (q (q (w 0x80c10b80950062 0x2b41ac83ad0e6a 0x60400383cd01e6 0xb403781b5006e) (w 0x1082053c01f000a 0x1c1a6845301b2 0x149400440ad803e 0x148410283f5092a)) (q (w 0x28c1e68359015a 0x1fa410b80950062 0x1bc01b8735000e 0x26053801f005a) (w 0x28c04980371219 0x24053801f005a 0x106c06c890c8013 0x28c01b800900ee))))) (q (q (q (q (w 0x82004c01f005a 0x28c45f83e30142 0xb600f80090302 0x1fc00a800f02f5) (w 0xb41f6816f02d2 0x26002801f0012 0x141c3f9402d8072 0x38c02e8026806f)) (q (w 0x7402d402788e6 0x1be07680808073 0x114c02b80a51749 0x1de06980b1037a) (w 0x10c049c30f0109 0x9e400040a580a6 0x15c1d88191014f 0x4c003801f031e))) (q (q (w 0x11dc20640ad837a 0x6c04e828c815f 0xe441de85350d2e 0x2c2908205074a) (w 0x162c10b8095021a 0x249417180310466 0x1dc09f814708ea 0x2bc02b80ad00ba)) (q (w 0x24003801f029a 0x2c40de80d30026 0x27cc1bf81d08027 0x4c45f847503ce) (w 0x34c002801f029a 0x4e00f80d30506 0xb40038021014d 0x2ac052405d803e)))) (q (q (q (w 0x2d40828043050e 0x3641628453069a 0x5b40048007029a 0x4c01681b5117e) (w 0x6a402e801f000a 0x26621e809880ef 0x27634b82510035 0x15c1de85350242)) (q (w 0xa3c14381050132 0x814055800d0722 0x14840198035041a 0x4341718081010a) (w 0x53409f804b0086 0xc421f836f0012 0x8410b8007012a 0x1400981b500a6))) (q (q (w 0x7c01688bf02da 0x1ba021c07700ba 0x6d40298009029a 0x10c45f80050026) (w 0x1be00f802d02da 0xcc04481e10211 0x1dc055809280ef 0x14c004814d00de)) (q (w 0x22fc0028013036a 0xb40b680430166 0x8445d3406f803e 0xcc01a800d00ae) (w 0x2d40378081010a 0x14c02e80430166 0xb40b688bf036a 0x7c0a6843f06de)))))) (q (q (q (q (q (w 0x4c0048007000a 0x5b40a68306801b 0x11d413c4035917e 0x4d40c88001003e) (w 0x1c23b8009006a 0x4c0da80530302 0x11d445f816d000a 0x154201ac01f001a)) (q (w 0xef41c88535013a 0x5dc0258205021a 0x14c04a80010a42 0x7c10b88bf02da) (w 0x3ec10680ab0b16 0xb4404080850066 0x8cc029803505c6 0xc40c081b500ae))) (q (q (w 0x11c423b816d117e 0x534009800d08ea 0x240038005003e 0x5bc013802c800f) (w 0x1c051801d012e 0x1400f814d0012 0x7c13c84d9000f 0x6f409384e88013)) (q (w 0x11d421f836f029a 0x13d403a851a801b 0x7c21f836f001a 0x360048475000a) (w 0x5a400a807f09d1 0x7c0a68475001a 0x7c01c8009000a 0x39402d40058012)))) (q (q (q (w 0x7c002800f0012 0x240288004801b 0x68a009c01f00c2 0x7c00987350056) (w 0x11d400981690292 0x7c0a6800d0052 0x36002800f0012 0x255c03e85bd005d)) (q (w 0x534123847509d2 0x3c0048007003e 0x115a002c00d000a 0x2862003c455024a) (w 0xe00188b706d2 0x21a004c1f30035 0x360e48a4f038e 0x27a007c3ab016d))) (q (q (w 0xefc009c1c9145e 0x562c5841316a2 0x765f281c90621 0x2f5c1758883121d) (w 0x2c2a00fc90d0f7e 0x28bc05f86db00b2 0x7242908065001a 0x54292801d003e)) (q (w 0xf200ecb510152 0x7600e8005030e 0xa9416b808d0ced 0x65c0f8806d055a) (w 0x272c14a82b50c16 0x18e4313868111ae 0xabc42383190c66 0x210c3b481af0a42))))) (q (q (q (q (w 0x12743e682eb109a 0x19245a8884f0942 0x2f2c292884f05d6 0x2543f3884d0f9a) (w 0x7600a801d1082 0xfc2009c01316a1 0x45c098401f800a 0x129c38840278f8e)) (q (w 0x1f0c0d782af004e 0x14943ee8b510faa 0x5429088ff17ca 0x2fc13d4027803a) (w 0xabc17585090057 0x47406e81af0076 0xff422f402d8436 0x17c1c886c5172a))) (q (q (w 0x24345eb830305a6 0x14841df8525005a 0x2a40138b51023a 0x63a013c01d002a) (w 0x13a425d88d90986 0xbb40c183fd09ce 0x9c0a68005007a 0x5600e80150a42)) (q (w 0x26c0ac81cd0df1 0x2e2013c7e71002 0xaca016c4bf0056 0x18cc444802d022e) (w 0x9c0d782af0e5e 0x2c8c292884f05d6 0x21342c588011796 0x543f387cd003a)))) (q (q (q (w 0xabc109401596a2 0x17f4473850904ba 0x474175802b1122 0x9e00a840e803b) (w 0xae0e48a5507e1 0xfc40318a830915 0x9c015801b005b 0xae20985ad057a)) (q (w 0x6c1ca88d70439 0x47400e82eb08b2 0x21643ed887f0042 0x9c2c583f1075a) (w 0x6ec1f8402b8056 0x9e20980270056 0x1492015c1d3018d 0x504324402f804e))) (q (q (w 0xaec1384031905a 0x209438b802903de 0x207c2908117036e 0x6c03186cf0062) (w 0x20ac3fc801d1036 0x23d43f1882d05d6 0x9c00a87c9090a 0xd2c4944029805e)) (q (w 0x6c1608b888063 0xa429083650062 0x259a019c8ff004e 0xd744e180bf137a) (w 0x246c1e683ef025a 0x3ac0108459023a 0x14841b280310036 0xd601980270052))))))) (q (q (q (q (q (q (w 0x86c06e801d11e5 0x52c01586028073 0x20f447982eb0476 0xdec53381ef00c6) (w 0xd404880390036 0xbc01485210066 0xae0148073004e 0x2fc4de850910b5)) (q (w 0x2841ae82b11386 0x246c1e683e1025a 0x3ac08e802108b2 0xbc0138be5121a) (w 0x19da013c02b0052 0x1eba017c4bf0186 0xa403980270056 0x18c54186d2804f))) (q (q (w 0xd9401840298036 0x2c542908b230057 0xa45914031903a 0x9c00a881d0062) (w 0xc650084d48053 0x9e01380291795 0x1fe410b81cd03f9 0x73423040298586)) (q (w 0xcc00286028067 0xb7c002814d02c2 0xa4176851707de 0xf45338015004e) (w 0xf41278027000a 0x3a00ac027000a 0x9e2078b5105e6 0xa600d8071081d)))) (q (q (q (w 0x6c00e858b10fd 0x2c54013840f00e2 0x9e20980150ea6 0x15415e82a10215) (w 0x9e013801507e2 0x18cc44482d50019 0x9c2094033863a 0x57c01b401f803e)) (q (w 0xd60758090804f 0x6a00fc01f0759 0xe60388037801a 0x1c400d801d04b5) (w 0x209c3eb884917e2 0x19d201dc01f002a 0x4ac20880438486 0x23e419081e88097))) (q (q (w 0x12a028c1c9149e 0x6c0e4805101b2 0x1f3c47f83d302d6 0x1572025c7c90fb6) (w 0x165a028c3d30366 0xb94028823d0596 0x250431982f905ce 0x26f430088890926)) (q (w 0x47414988910d1a 0x2fc01c405187a6 0x20ac42c80510073 0x169a028c8690efa) (w 0x22241e9816b03b6 0xbac15340539122 0x2224319805305f2 0xe402580511122))))) (q (q (q (q (w 0xaec11580328073 0x72406c86f5044e 0x12441484053801a 0x168c15c84d1034a) (w 0x5ac45a83d907b6 0xb9c17280530036 0x2084319866905f2 0x9f431140538ec2)) (q (w 0x27e40d0808d04ce 0x3400d823500d2 0x5c05f8521104a 0x14c44486271122) (w 0x24401c8761103e 0xa4c02580510b1a 0x1a3429282388073 0x2f9408e890f0097))) (q (q (w 0xf041b88aca80a3 0x198447086510cd2 0x2ec32d840b091a 0x1244035811b0516) (w 0x324438839102e2 0x1efc0288521019a 0xf4c45d88690efa 0x1465f288f5121e)) (q (w 0x169c33b83f70545 0x124424985a308d2 0x224434689bd1112 0x23c1944053823a) (w 0x19a42468acb1396 0x15e2fe88891232 0x2214172865104fd 0xd64046808b047a)))) (q (q (q (w 0x11544d4821f0546 0x166c2d1846d08d2 0x2fc2c784590b3e 0x5c4249849100a6) (w 0xbc422b405987a6 0x50c334835911c2 0x124c02b80591596 0x14843dc839102e2)) (q (w 0x1ed43aa8053017e 0x2f941e980510b1e 0x243c47a87af1176 0x10c56540398072) (w 0x213437c8a850576 0x10c06c800c8087 0x2fc00640438392 0x5ac021801a80a3))) (q (q (w 0x21045918bcb031a 0x5401c881d109a 0x4aa01cc03b003e 0xba021c2af041e) (w 0x10c03286c7022e 0x7c01c87c70a4a 0xa14167402f970a 0x23e40f48a7d05ba)) (q (w 0x10e0e48a4f038e 0x23fc01780bf170a 0xbe00f8039002a 0xbe403282570185) (w 0x74292893311e6 0x7c01c803b0392 0x22243198b51005e 0x2244028801a803b)))))) (q (q (q (q (q (w 0x76017801d00e2 0xbe17585251059 0x2fc0f780430035 0x2224313889105b2) (w 0x209401782f90c66 0x743e484851036 0xe4290803b002a 0x8ac088401d803e)) (q (w 0x213c1758537044e 0x21343e681c90a4a 0x20745a88521108e 0x7600f803b003a) (w 0x45c15883bb0e4d 0xcc43198bd703b2 0x1efc40a87af1112 0x61420d8244805f))) (q (q (w 0x224438280bf1206 0x1efc04f802f0532 0xbe08e87af102a 0x1c3c29281d70f81) (w 0xe44017858f00be 0x2f2c47a810717ca 0xe4290801d0606 0x1a00ec01f0076)) (q (w 0x246c1e689bd017e 0x2154010836508b2 0x5aa003c3c712ba 0xac017c01b1166) (w 0x841b281f7053e 0xe63ed87cf11fe 0x8201dc01f0a41 0x11740ea404384ea)))) (q (q (q (w 0x8fc1ee84c50066 0x222433486011282 0xaaa019cb830922 0x24d40248045064a) (w 0x1b84494800d044e 0x72401580910066 0x1c9c171887110d2 0x222431982f905d2)) (q (w 0x8d400c88b48067 0xb94019801b1756 0x186431982f905ce 0x21a414986011112) (w 0x14640b940198efa 0xb9405d85db07b6 0x1a452482a505ce 0x110c5c180cb046a))) (q (q (w 0x34048801b1756 0x67405f80170216 0x21a43be88590032 0x740038039023a) (w 0x6601d8015003e 0x184402381450e39 0x25dc13782e305d2 0x7d40f784371492)) (q (w 0x5ac079896710a6 0x6c1e6833f046a 0x105c015891b03ee 0x1634048802106ca) (w 0xe408e803b0032 0x7400f8015000e 0x66075895c800f 0x21fa019c0eb11fd))))) (q (q (q (q (w 0x2eaa01cc2eb0a4a 0x224416c80bf001a 0xbe431988890c4e 0xd2006c11d0072) (w 0x64019800d0b1a 0x7c00a80070a42 0x3ac4204007803a 0x7dc14f802b005e)) (q (w 0x2124591802106ca 0x7c00a8007109a 0x2c06f4007803a 0xc085802304de) (w 0xc4f0893e8007 0x1ebc01089e10007 0x840fb829f01d6 0x7c00a87af13c2))) (q (q (w 0x2432003c007003a 0x2e00387e3062e 0x42c1e486c10fd1 0x841b2845901d6) (w 0x1c3f9820304d2 0x205401340078016 0xf42c68603107a 0x5740b08183000a)) (q (w 0xf45338007003e 0x134a003c007000a 0x1a005c3cf0942 0x4c207400d8b72) (w 0xa2009c4130b16 0x4c00682bd001e 0x119412540138826 0x2e00589cb0546)))) (q (q (q (w 0x1e4c32280db07e1 0x3400382ef057a 0x36c0cc400d8826 0x563c982ef14aa) (w 0x36009858b0019 0x1a009c05507e1 0x270a003c00d0a1a 0xbbc1318015046e)) (q (w 0x560128412801b 0x1b8400cc18901a9 0x163c47a881500ca 0x1ebc00a80250002) (w 0x41c00c401d804a 0x743d58a290f5e 0x542864019804a 0x12a00cc019003b))) (q (q (w 0x4200fc17507a6 0x70402682010416 0x6c1268227044a 0x2e54370807102f2) (w 0x21c438281c300ca 0x7c05f8521018a 0x2f2c5f888151802 0x163c47a87af17ca)) (q (w 0x6401281750152 0x7e2928bd68023 0x8e0128b0b092a 0x1ecc0118521009d) (w 0x943d287ad0f62 0xa2c04682da8047 0x19a4112800b03d6 0x238400b824d0bce))))))))) (q (q (q (q (q (q (w 0x271403586c50cca 0x6c29287c100ca 0x14843dc80710722 0x643d980230f7e) (w 0x1ed426587ad0f62 0x9400887550f4a 0x20a005c01d002a 0x4600580bf0216)) (q (w 0x5e01084590061 0x19a400b80eb02e9 0x14343d888911112 0x5400580110f5e) (w 0xa008c0250f4a 0xa7c1b280210992 0x7a001c0250086 0x239c48c86ad022a))) (q (q (w 0x11d45ca80e70bfa 0xc0c001817500f2 0x2a440a8043053e 0x44012858f1796) (w 0x5400e80830042 0xe0128be50016 0xe00180050105 0x23740c7400b920a)) (q (w 0x6a008c0f102fa 0x7e400d401583f6 0x6654c801a802f 0x6a00ec2e10035) (w 0x6bc00d401f8336 0x8e0e3801a8043 0x1cc2007c00f0035 0xe00180250016)))) (q (q (q (w 0x2cca000c00101e1 0x1c482400b8456 0x14341c4401b8006 0xc0038bb2804b) (w 0xbac0058110804f 0x8c2014c74f0276 0x6fa015c003000e 0x34292874f0a52)) (q (w 0x1d34398858b1202 0x1c39987350e72 0x2402006c01b0006 0x1c006874101d6) (w 0x14480400d8006 0xc003800d000b 0xc0038730801b 0xc17a402f8036))) (q (q (w 0xba018c00d005e 0xc4c01382bd001e 0x1cec3a4874107a6 0x340018031000e) (w 0xbe0018006801f 0x1cfa018c00f0a49 0x1d3c17581190a1a 0x1cd4399800f0062)) (q (w 0x1cec01387470006 0xbc3a48741001a 0x6541f38152801f 0x149401440278e72) (w 0x1cd42c58ac1070e 0x1d3439887490e66 0xa600180070036 0xf4438482e90081))))) (q (q (q (q (w 0x44c3958027022e 0x1cd42c5823513da 0x1d3448087490e66 0x1c007800d0036) (w 0x1ce2007c0290006 0x3c0018027800e 0x3e0018007000a 0x1d3c17580250c91)) (q (w 0x1d0439a87330e9a 0x962928003000e 0x162c01240298056 0x3c48080110e9a) (w 0xa2008c003000e 0xda008c01102fe 0x9a400d873101b2 0x9600180070e9a))) (q (q (w 0xc39a800b0639 0x2e00d8731070e 0x11fa014c25f0cf5 0x2d7c144801d0492) (w 0x640c7802304da 0x14941da829b1202 0x1d040158abf0042 0x2c31c88d70052)) (q (w 0x3c1c3802507a2 0x1af4006873b0e6a 0x1c00d87310022 0x3400881130006) (w 0x460c282088017 0x200cc07b001d 0x240401487410a1a 0x640c586bd0b16)))) (q (q (q (w 0x6c398874d001e 0x18e446b800d0e76 0x1cd401283d10d1e 0x1c00587090e66) (w 0x14340ef40018006 0x13442f082be8033 0x272c18c85a3056e 0x8b411788d70c66)) (q (w 0xb64524862d0c4e 0x1af400887410032 0x162c4f681ef00ce 0x1d0c395874d001e) (w 0x1c24174800d0e76 0xc00387330e6a 0x7bc00c82d8801b 0x18cc2c5862713da))) (q (q (w 0x400683d10d1e 0x1d34005870905d2 0xc00387350e66 0x9c0018007000a) (w 0xe2dd80018006 0x2002c0150001 0x24000400789b2 0x2e00b80008013)) (q (w 0x2006c13d0001 0x104c003400181d2 0xd3c01f83b4801f 0xfc2000c00f0002) (w 0xaf44e4800d003e 0xe1c00280090016 0x3c23f800f0002 0x103c0388001800e)))))) (w 0xaf400940058462 0x2001c0050006 0x8c40028003005a 0xe)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h79 h95 h115 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571631 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,Z2059,Z3464⟩,⟨(R Z401 u71 71),(R u82 Z1316 82),(R Z2275 u124 124),Z3801⟩,⟨Z612,Z1538,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z819,(R u98 Z1836 98),Z2977,Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1176 u71 71) u95 95),Z2115,Z3559⟩,⟨(R u65 Z447 65),Z1370,Z2343,Z3857⟩,⟨Z638,Z1644,(R Z2699 u124 124),Z3956⟩,⟨(R u18 Z887 18),Z1901,(R u59 Z3080 59),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4124,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1210,(R u59 Z2173 59),Z3633⟩,⟨Z513,Z1425,Z2376,Z3899⟩,⟨Z720,(R u34 Z1720 34),Z2767,(R Z3972 u79 79)⟩,⟨(R u115 Z950 115),(R (R Z1979 u47 47) u55 55),Z3177,Z4049⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1231,Z2230,Z3738⟩,⟨(R Z560 u79 79),(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),(R Z3916 u124 124)⟩,⟨Z787,(R u115 Z1780 115),Z2904,Z3993⟩,⟨(R u82 Z1007 82),Z2040,Z3328,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2076,Z3493⟩,⟨Z405,(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3809⟩,⟨Z616,Z1542,(R u115 Z2636 115),(R Z3940 u79 79)⟩,⟨Z823,(R u98 Z1840 98),(R Z3017 u124 124),Z4019⟩⟩,⟨⟨⟨Z146,Z4111,Z146,Z146⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2125 34),Z3591⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),Z2357,Z3868⟩,⟨Z654,(R (R Z1654 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3960⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),(R Z3097 u64 64),Z4036⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,Z2200,Z3644⟩,⟨Z524,Z1437,Z2435,Z3903⟩,⟨(R u7 Z735 7),(R u98 Z1732 98),Z2783,(R Z3977 u79 79)⟩,⟨(R u115 Z961 115),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4149 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1262,Z2240,Z3758⟩,⟨Z588,Z1503,(R (R Z2486 u111 111) u128 128),Z3921⟩,⟨Z791,(R u115 Z1791 115),(R (R Z2910 u119 119) u128 128),Z3997⟩,⟨(R u82 Z1011 82),Z2044,Z3341,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),Z2094,Z3505⟩,⟨(R u1 Z423 1),Z1337,Z2330,Z3826⟩,⟨Z622,Z1551,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R u63 (R u59 Z3030 59) 63),Z4023⟩⟩,⟨⟨⟨Z176,Z4115,Z176,Z176⟩,Z1189,(R u98 Z2152 98),Z3613⟩,⟨Z486,Z1400,Z2364,Z3877⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R u125 Z2744 125),(R Z3964 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R u127 (R u125 Z3154 125) 127),Z4040⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4134,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1218,(R Z2218 u111 111),Z3684⟩,⟨Z541,Z1447,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z779,(R u98 Z1739 98),Z2801,Z3981⟩,⟨(R u18 Z981 18),Z2016,(R Z3229 u128 128),Z4057⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4160 u124 124),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1277,Z2253,Z3762⟩,⟨Z595,Z1510,(R u115 Z2525 115),Z3925⟩,⟨Z795,(R u34 Z1801 34),(R u125 Z2943 125),Z4007⟩,⟨Z1043,Z2051,Z3434,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2106,Z3540⟩,⟨(R u65 Z437 65),(R u59 Z1351 59),Z2335,Z3831⟩,⟨Z631,(R (R Z1629 u31 31) u64 64),Z2666,Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,(R u59 Z3073 59),Z4027⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4120,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1197,(R u98 Z2160 98),Z3618⟩,⟨Z504,Z1412,Z2370,Z3895⟩,⟨Z715,(R u98 (R u65 Z1689 65) 98),Z2756,(R Z3968 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R u127 (R u125 Z3164 125) 127),Z4045⟩⟩,⟨⟨⟨Z282,(R Z4139 u124 124),Z282,Z282⟩,Z1225,Z2223,Z3704⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),Z2472,Z3911⟩,⟨Z783,Z1746,(R (R Z2881 u55 55) u64 64),Z3986⟩,⟨(R u82 Z997 82),Z2025,Z3321,Z4062⟩⟩,⟨⟨⟨Z395,Z4164,Z395,Z395⟩,(R u18 Z1299 18),Z2262,Z3773⟩,⟨Z605,Z1528,(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z815,(R u98 Z1826 98),Z2958,Z4011⟩,⟨Z1063,Z2055,Z3458,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4086,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,Z2060,Z3465⟩,⟨(R Z402 u71 71),(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3803⟩,⟨Z613,Z1539,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z820,(R u98 Z1837 98),Z2978,Z4016⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),Z2116,Z3560⟩,⟨(R u65 Z449 65),Z1375,Z2344,Z3860⟩,⟨Z650,Z1646,Z2700,Z3957⟩,⟨(R u18 Z891 18),Z1903,(R u59 Z3081 59),Z4033⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4125,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,(R u59 Z2180 59),Z3637⟩,⟨Z517,Z1426,Z2378,Z3900⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2768,(R Z3973 u79 79)⟩,⟨(R u115 Z952 115),(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4146,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1235,Z2233,Z3739⟩,⟨(R Z564 u79 79),Z1500,(R Z2483 u111 111),Z3917⟩,⟨Z788,Z1781,(R (R Z2906 u119 119) u128 128),Z3994⟩,⟨(R u82 Z1008 82),Z2041,Z3335,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2088,Z3495⟩,⟨(R u1 Z408 1),(R u82 Z1329 82),(R u125 Z2319 125),Z3814⟩,⟨Z617,Z1545,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3942⟩,⟨(R Z824 u79 79),(R u98 Z1841 98),(R u63 (R u59 Z3019 59) 63),Z4020⟩⟩,⟨⟨⟨Z159,(R Z4112 u124 124),Z159,Z159⟩,Z1182,(R u34 Z2137 34),Z3594⟩,⟨Z459,(R (R Z1392 u95 95) u123 123),Z2358,Z3873⟩,⟨(R Z667 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨(R u82 Z903 82),(R u34 Z1918 34),(R u127 (R u125 Z3151 125) 127),Z4037⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,Z2205,Z3651⟩,⟨Z525,(R Z1442 u124 124),Z2450,Z3904⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z2794,(R Z3978 u79 79)⟩,⟨(R u115 Z963 115),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u125 Z3211 125),Z4054⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4150 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1264,Z2241,Z3759⟩,⟨Z590,Z1504,(R Z2487 u128 128),Z3922⟩,⟨Z792,(R u115 Z1792 115),Z2912,Z3998⟩,⟨Z1023,Z2045,Z3375,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4099 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1119 82),Z2096,Z3508⟩,⟨(R u1 Z424 1),Z1341,Z2331,Z3827⟩,⟨Z625,Z1606,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3946⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u63 (R u59 Z3031 59) 63),Z4024⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,Z1190,(R u98 Z2154 98),Z3614⟩,⟨Z497,Z1401,Z2367,Z3878⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),(R Z3965 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u127 (R u125 Z3161 125) 127),Z4041⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,Z1222,(R (R Z2219 u111 111) u123 123),Z3688⟩,⟨Z542,Z1455,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z780,(R u98 Z1740 98),Z2804,Z3982⟩,⟨(R u18 Z983 18),Z2019,Z3317,Z4058⟩⟩,⟨⟨⟨Z353,Z4161,Z353,Z353⟩,Z1282,Z2254,Z3763⟩,⟨Z599,Z1513,Z2539,Z3927⟩,⟨Z796,(R u34 Z1802 34),(R u125 Z2955 125),Z4008⟩,⟨Z1051,Z2052,Z3439,(R Z4077 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2109,Z3542⟩,⟨(R u65 Z440 65),(R u59 Z1356 59),Z2339,Z3832⟩,⟨Z632,(R (R Z1630 u31 31) u64 64),(R Z2671 u51 51),Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,(R u59 Z3074 59),Z4029⟩⟩,⟨⟨⟨Z194,Z4121,Z194,Z194⟩,Z1198,(R u98 Z2161 98),Z3619⟩,⟨(R Z509 u66 66),Z1413,Z2371,Z3896⟩,⟨Z716,(R u98 (R u65 Z1692 65) 98),Z2757,(R Z3969 u79 79)⟩,⟨Z917,(R u98 Z1949 98),(R u127 (R u125 Z3165 125) 127),Z4046⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1226,Z2224,Z3706⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),Z2474,Z3913⟩,⟨Z784,(R Z1770 u51 51),(R (R Z2883 u55 55) u64 64),Z3987⟩,⟨(R u82 Z998 82),Z2028,Z3323,(R Z4063 u124 124)⟩⟩,⟨⟨⟨Z398,(R Z4165 u124 124),Z398,Z398⟩,(R u18 Z1303 18),Z2267,Z3774⟩,⟨Z606,Z1529,(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z816,(R u98 Z1827 98),(R Z2962 u123 123),Z4012⟩,⟨Z1064,Z2056,Z3460,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2063,Z3467⟩,⟨(R Z403 u71 71),(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3806⟩,⟨Z614,Z1540,(R u115 Z2623 115),(R Z3938 u124 124)⟩,⟨Z821,(R u98 Z1838 98),Z2989,Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2117,Z3568⟩,⟨(R u65 Z450 65),Z1381,Z2345,Z3861⟩,⟨Z652,Z1649,Z2710,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),Z1904,Z3085,Z4034⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4126,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,(R u59 Z2186 59),Z3639⟩,⟨Z518,Z1428,Z2379,Z3901⟩,⟨Z722,(R u98 Z1730 98),Z2776,(R Z3974 u79 79)⟩,⟨(R u115 Z953 115),(R (R Z2006 u71 71) u111 111),(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4147,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1248,Z2235,Z3741⟩,⟨Z565,Z1501,(R (R Z2484 u111 111) u128 128),Z3918⟩,⟨Z789,(R u115 Z1789 115),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨(R u82 Z1009 82),Z2042,Z3337,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),Z2091,Z3496⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R Z2324 u111 111),Z3817⟩,⟨Z618,Z1546,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3943⟩,⟨(R Z825 u79 79),Z1850,(R u63 (R u59 Z3024 59) 63),Z4021⟩⟩,⟨⟨⟨Z172,Z4113,Z172,Z172⟩,Z1184,(R u98 Z2145 98),Z3595⟩,⟨Z460,(R (R Z1393 u95 95) u123 123),Z2359,Z3874⟩,⟨(R Z668 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),(R u127 (R u125 Z3152 125) 127),Z4038⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4131 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1216,Z2211,Z3680⟩,⟨Z529,(R Z1444 u124 124),Z2453,Z3905⟩,⟨Z777,(R u98 Z1736 98),Z2795,(R (R Z3979 u79 79) u124 124)⟩,⟨Z964,Z2011,(R u125 Z3212 125),Z4055⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4152,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1265,Z2242,Z3760⟩,⟨Z593,Z1507,Z2488,Z3923⟩,⟨Z793,Z1794,(R u59 Z2916 59),Z4000⟩,⟨Z1025,Z2046,Z3424,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4100 u124 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1120 82),Z2102,Z3536⟩,⟨(R u1 Z426 1),(R u59 Z1345 59),Z2332,Z3829⟩,⟨Z628,Z1620,Z2647,Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R u63 (R u59 Z3037 59) 63),Z4025⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,Z1191,(R u98 Z2157 98),Z3615⟩,⟨Z498,Z1404,Z2368,Z3879⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3966 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),(R u127 (R u125 Z3162 125) 127),Z4042⟩⟩,⟨⟨⟨Z276,Z4137,Z276,Z276⟩,Z1223,(R (R Z2221 u111 111) u123 123),Z3697⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z781,(R u98 Z1742 98),Z2859,Z3983⟩,⟨(R u18 Z985 18),Z2020,Z3318,Z4060⟩⟩,⟨⟨⟨Z391,Z4162,Z391,Z391⟩,Z1286,Z2256,Z3764⟩,⟨Z600,Z1516,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨Z797,(R u34 Z1810 34),(R u125 Z2956 125),Z4009⟩,⟨Z1052,Z2053,Z3452,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1132 7),Z2111,Z3543⟩,⟨(R u65 Z443 65),(R u59 Z1357 59),Z2341,Z3849⟩,⟨Z634,(R (R Z1631 u31 31) u64 64),(R u115 Z2679 115),Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R u59 Z3075 59),Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4122 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1200,Z2166,Z3620⟩,⟨(R Z510 u66 66),Z1421,Z2374,(R Z3897 u79 79)⟩,⟨Z718,(R u98 (R u65 Z1694 65) 98),Z2761,(R Z3970 u79 79)⟩,⟨(R Z941 u51 51),Z1955,(R u127 (R u125 Z3166 125) 127),Z4047⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,Z1227,Z2228,Z3733⟩,⟨Z558,(R u125 Z1480 125),Z2476,Z3914⟩,⟨Z785,Z1777,(R (R Z2884 u55 55) u64 64),Z3988⟩,⟨(R u82 Z999 82),Z2031,Z3325,Z4064⟩⟩,⟨⟨⟨Z399,Z4166,Z399,Z399⟩,(R u18 Z1308 18),(R Z2270 u124 124),Z3799⟩,⟨Z607,Z1532,(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z817,(R u98 Z1828 98),Z2965,(R Z4013 u124 124)⟩,⟨Z1065,Z2057,Z3462,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),Z2064,Z3488⟩,⟨(R Z404 u71 71),(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3808⟩,⟨Z615,Z1541,(R u115 Z2630 115),Z3939⟩,⟨Z822,(R u98 Z1839 98),(R Z3013 u124 124),Z4018⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4110,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3589⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),Z2356,Z3866⟩,⟨Z653,(R Z1653 u95 95),(R (R Z2721 u55 55) u61 61),(R Z3959 u124 124)⟩,⟨(R u82 Z901 82),Z1905,Z3091,Z4035⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4128,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1213,Z2198,Z3641⟩,⟨Z519,Z1432,Z2380,Z3902⟩,⟨Z723,(R u98 Z1731 98),Z2779,(R Z3976 u79 79)⟩,⟨Z960,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4052⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4148,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1259,Z2236,Z3756⟩,⟨Z567,Z1502,(R (R Z2485 u111 111) u128 128),(R Z3919 u79 79)⟩,⟨Z790,Z1790,(R (R Z2909 u119 119) u128 128),Z3996⟩,⟨(R u82 Z1010 82),Z2043,Z3339,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4097,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1114 82),Z2093,Z3498⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2329,Z3823⟩,⟨Z621,Z1548,(R (R u115 Z2644 115) u123 123),Z3944⟩,⟨(R Z828 u79 79),Z1852,(R u63 (R u59 Z3025 59) 63),Z4022⟩⟩,⟨⟨⟨Z174,Z4114,Z174,Z174⟩,Z1187,(R u98 Z2148 98),Z3596⟩,⟨Z472,Z1394,Z2362,Z3875⟩,⟨(R Z670 u79 79),(R (R Z1657 u95 95) u128 128),(R u125 Z2743 125),(R Z3963 u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u127 (R u125 Z3153 125) 127),Z4039⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4132,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1217,(R (R Z2217 u111 111) u123 123),Z3682⟩,⟨Z536,(R Z1446 u124 124),(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨Z778,(R u98 Z1737 98),Z2800,(R Z3980 u79 79)⟩,⟨(R u18 Z972 18),Z2013,Z3222,Z4056⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4158,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1273,Z2250,Z3761⟩,⟨Z594,Z1509,(R Z2512 u51 51),Z3924⟩,⟨Z794,Z1799,Z2922,Z4004⟩,⟨Z1038,Z2047,Z3427,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4101,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1121 82),Z2103,Z3538⟩,⟨(R u65 Z434 65),(R u59 Z1350 59),Z2333,Z3830⟩,⟨Z630,(R (R Z1628 u31 31) u64 64),Z2665,Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,(R u59 (R Z3042 u51 51) 59),Z4026⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4119,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,(R u98 Z2158 98),Z3617⟩,⟨Z501,Z1407,Z2369,Z3881⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),Z2755,(R Z3967 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R u127 (R u125 Z3163 125) 127),Z4043⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,Z1224,(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3910⟩,⟨Z782,(R u98 (R Z1745 u66 66) 98),(R (R Z2880 u55 55) u64 64),Z3984⟩,⟨Z995,Z2021,Z3319,Z4061⟩⟩,⟨⟨⟨Z392,(R Z4163 u124 124),Z392,Z392⟩,(R u18 Z1290 18),Z2258,Z3765⟩,⟨Z601,Z1527,(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z814,(R u34 Z1813 34),(R u125 Z2957 125),Z4010⟩,⟨Z1059,Z2054,Z3456,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),Z2112,Z3553⟩,⟨(R u65 Z446 65),Z1369,Z2342,Z3854⟩,⟨Z637,Z1643,(R u115 Z2680 115),Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),Z1900,(R u59 Z3079 59),Z4031⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4123,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1202,Z2170,Z3632⟩,⟨Z512,Z1423,Z2375,Z3898⟩,⟨Z719,(R u98 (R u65 Z1695 65) 98),Z2762,(R Z3971 u79 79)⟩,⟨Z948,Z1958,(R u125 Z3175 125),(R Z4048 u124 124)⟩⟩,⟨⟨⟨Z293,Z4144,Z293,Z293⟩,Z1228,Z2229,Z3735⟩,⟨(R Z559 u79 79),(R u125 Z1482 125),Z2479,Z3915⟩,⟨Z786,(R u115 Z1778 115),Z2897,Z3992⟩,⟨(R u82 Z1000 82),Z2039,Z3327,Z4065⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4167 u124 124),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1311,(R Z2273 u124 124),Z3800⟩,⟨Z611,Z1534,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z818,(R u98 Z1829 98),Z2966,(R Z4014 u124 124)⟩,⟨Z1071,Z2058,Z3463,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
