import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2539022 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 48934106587159) (lf 3293523)) (node (lf 1543675923) (lf 35737953558581) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 876591) (lf 126454441230366)) (node (lf 56628540203047) (lf 1695823) (lf 3375385) (lf 12482797626))) (node (node (node (lf 2885902347) (lf 15436054630) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 53332287348821) (lf 3440993)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 7047274567) (lf 10469212184)) (node (lf 1318945) (lf 7047028807) (lf 1666395641519816786) (lf 13825761358)) (node (lf 3825541129) (lf 53331750412365) (lf 3326245) (lf 786496))) (node (node (lf 918828892453732493) (lf 133602945179827) (lf 1558296054712582170) (lf 3342701)) (node (lf 84628054252200188107194376) (lf 68723839311931) (lf 66527500754985) (lf 983064)) (node (lf 53328528744465) (lf 58829979623499) (lf 112434528969722038816768052) (lf 1015843)) (node (lf 102815948431499) (lf 63227757748243) (lf 3424567) (lf 1015875))) (node (node (lf 113810124972175) (lf 16443154611) (lf 68725718605853) (lf 3506553)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 129207851638955) (lf 133051376877596)) (node (lf 368681) (lf 1053962173263995018) (lf 3187075) (lf 11677958190)) (node (lf 4094042157) (lf 7852433491) (lf 3547567) (lf 128657222615126)))) (node (node (node (node (lf 1543577607) (lf 15436914790) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 1540279456911376406) (lf 3424599)) (node (lf 3422740499) (lf 66524279136297) (lf 1089999767986790562) (lf 9664225296)) (node (lf 1302559) (lf 56630687899719) (lf 1648375744579616814) (lf 10604216350)) (node (lf 127005875314855) (lf 5302214727) (lf 3244315) (lf 12483035194))) (node (node (node (lf 11476770955) (lf 16241328242) (lf 11476770955) (lf 11476770955)) (lf 11879702701) (lf 66526426882121) (lf 3162467)) (node (lf 30238650327047) (lf 103916399583387) (lf 13208337187768711561254) (lf 12214255640)) (node (lf 53328528793629) (lf 7047159881) (lf 133605898215603) (lf 14631067738)) (node (lf 11342766217) (lf 53331750363153) (lf 3244331) (lf 15704342592))) (node (node (lf 25840603766799) (lf 1089971177462849698) (lf 120960977617098) (lf 3482023)) (node (lf 50031738724379) (lf 68723839311925) (lf 1049465172316979368) (lf 95667980976156)) (node (lf 10805821584) (lf 129206509478091) (lf 66528306077785) (lf 11677466670)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3391803) (lf 13825253454))) (node (node (lf 113811198697611) (lf 1499191) (lf 105180088500219139439820828) (lf 3375485)) (node (lf 120407194820747) (lf 680003) (lf 129758144315562) (lf 10940039198)) (node (lf 1417379) (lf 7315497035) (lf 3293443) (lf 113261912113206)) (node (lf 11879686315) (lf 6241820693) (lf 3260741) (lf 14630518874)))) (node (node (node (node (lf 4764917767) (lf 16242221170) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 119311441649815) (lf 3391835)) (node (lf 5570453523) (lf 35737953443865) (lf 958565) (lf 9664462864)) (node (lf 1288047087694561294) (lf 127007486189767) (lf 15906513073) (lf 12215148598)) (node (lf 1035927981128999074) (lf 114912858300615) (lf 3473695) (lf 128655343566906))) (node (node (lf 13624270987) (lf 1466419) (lf 66526963769417) (lf 3359079)) (node (lf 118209782210711) (lf 103366643826842) (lf 127008828350631) (lf 13825064984)) (node (lf 53328528793617) (lf 14564270279) (lf 133605831098546) (lf 15435874339)) (node (lf 15637881001) (lf 14027432081) (lf 3522863) (lf 13825065027))) (node (node (lf 43432789794827) (lf 7852171315) (lf 120410617757850) (lf 3506547)) (node (lf 50029859659787) (lf 68723570745373) (lf 7315742763) (lf 10469531676)) (node (lf 352291) (lf 129206375243915) (lf 1693419988130136120) (lf 119858445107246)) (node (lf 8633913991695816810658) (lf 133605361377491) (lf 3522875) (lf 133054732320846))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 53332555800657) (lf 3506557)) (node (lf 981871590655615114) (lf 696397) (lf 68726792233005) (lf 10603724830)) (node (lf 1876137) (lf 6241755149) (lf 3514795) (lf 12214640694)) (node (lf 15906250925) (lf 16443416787) (lf 3342663) (lf 128657491050586)))) (node (node (node (node (lf 1138699) (lf 1876092) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 972895731106496662) (lf 3244381)) (node (lf 17044108140551) (lf 1531963) (lf 2007269) (lf 128652524994576)) (node (lf 87971601793174) (lf 126457663258823) (lf 1712305) (lf 1335360)) (node (lf 7046766631) (lf 114363102478478) (lf 3195173) (lf 548928))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 14564360392) (lf 3309929)) (node (lf 117659959279767) (lf 1548349) (lf 127558852591782) (lf 1875992)) (node (lf 35736342732817) (lf 15638077641) (lf 66528306159669) (lf 16241279011)) (node (lf 90068884478223274941366282) (lf 63227757764691) (lf 3309875) (lf 15435874371))) (node (node (lf 87420906365067) (lf 7852236853) (lf 68725987057755) (lf 3375481)) (node (lf 85232590957988797898440714) (lf 35738222010417) (lf 7181262891) (lf 10469769244)) (node (lf 1400995) (lf 129207314768011) (lf 1711436585663037500) (lf 126455514972206)) (node (lf 3288703019) (lf 133055538446547) (lf 3440961) (lf 14362083414))) (node (node (lf 7674566190327676371080) (lf 101167352135830) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 51131384569877) (lf 1876169) (lf 15906480301) (lf 119857371365406)) (node (lf 1026919682631073954) (lf 14832771277) (lf 3457297) (lf 133053121708086)) (node (lf 1433647) (lf 14564368533) (lf 3457359) (lf 827488))))) (node (node (node (node (node (lf 1335435) (lf 983136) (lf 1335435) (lf 1335435)) (lf 3288719375) (lf 1540279456911474758) (lf 3342675)) (node (lf 1812111379) (lf 35737953558569) (lf 133606435250403) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 1630279) (lf 843855) (lf 128653464518686)) (node (lf 88859811084653856798556166) (lf 5436465227) (lf 3424537) (lf 113262180548666))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 53332287348809) (lf 3490145)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 7047274535) (lf 10603446296)) (node (lf 18144022470681) (lf 5973352521) (lf 1666395641519816754) (lf 14362001443)) (node (lf 7046897705) (lf 53331750412361) (lf 3162407) (lf 827456))) (node (node (lf 1171471) (lf 133603213615283) (lf 1558295504352788506) (lf 3244399)) (node (lf 1269787) (lf 68723570860085) (lf 13282128667113555558440) (lf 1015832)) (node (lf 53330676293657) (lf 58829979639883) (lf 112434676543674628493180980) (lf 1335420)) (node (lf 129205167038635) (lf 63228026183699) (lf 3506487) (lf 117661569302606))) (node (node (lf 113811198713999) (lf 12685090997) (lf 68725987057749) (lf 3539321)) (node (lf 120407060603019) (lf 11806208974138999439392) (lf 129758144512202) (lf 10469965852)) (node (lf 434217) (lf 1679437) (lf 3195139) (lf 102266795671606)) (node (lf 7315267629) (lf 6241853525) (lf 3178821) (lf 133055269191766)))) (node (node (node (node (lf 2617319431) (lf 15704342629) (lf 2617319431) (lf 2617319431)) (lf 11142049619144025096206) (lf 1540278906820018198) (lf 3490135)) (node (lf 5570224147) (lf 66524279136281) (lf 827491) (lf 113259361976336)) (node (lf 17044242358287) (lf 56630687948871) (lf 1941737) (lf 11677319203)) (node (lf 127005875364007) (lf 5302214671) (lf 3359007) (lf 12483076154))) (node (node (node (lf 13624254603) (lf 16241361010) (lf 13624254603) (lf 13624254603)) (lf 11879702697) (lf 66526426882073) (lf 3228003)) (node (lf 47830836371463) (lf 102816351084699) (lf 128108608643271) (lf 12482723864)) (node (lf 35736342749209) (lf 5973286921) (lf 134156727894226) (lf 786467)) (node (lf 15637749927) (lf 14027448525) (lf 3309867) (lf 16241279040))) (node (node (lf 43432789811215) (lf 1089973376486105250) (lf 990912328639266970) (lf 3359091)) (node (lf 32437673615379) (lf 35738221912093) (lf 1925227) (lf 100066027552796)) (node (lf 10805805200) (lf 113813212455051) (lf 66528305946681) (lf 11677491246)) (node (lf 129204361715851) (lf 120410953392339) (lf 3440955) (lf 15369617486))) (node (node (lf 113811198828687) (lf 1396146674501828646) (lf 121510733455517) (lf 3391869)) (node (lf 120409073901723) (lf 811075) (lf 129207784521898) (lf 95668115193886)) (node (lf 1482915) (lf 6241787981) (lf 3326211) (lf 117659958689846)) (node (lf 12684992683) (lf 7852433429) (lf 3293509) (lf 14630559834)))) (node (node (node (node (lf 4765048839) (lf 983141) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 118211661586583) (lf 3440987)) (node (lf 10182981059645553156114) (lf 66524816023593) (lf 1876195) (lf 9664503824)) (node (lf 1288046537603203086) (lf 127008023060679) (lf 1908945) (lf 12482723875)) (node (lf 1035927981531652258) (lf 114912858300559) (lf 3490079) (lf 133053390143546))) (node (node (lf 11476885643) (lf 32439284441139) (lf 66526963769369) (lf 3178857)) (node (lf 12215107735) (lf 103366643761306) (lf 127558852821190) (lf 14362001432)) (node (lf 53330676293663) (lf 15638012103) (lf 2007157) (lf 15436374118)) (node (lf 1400875) (lf 14027399313) (lf 3211569) (lf 14362001475))) (node (node (lf 25840603750407) (lf 4094107701) (lf 1810525) (lf 3539315)) (node (lf 50031738740763) (lf 103916399665309) (lf 59930564976683) (lf 113260167282716)) (node (lf 417827) (lf 129207314800843) (lf 1693419987324829752) (lf 11677728814)) (node (lf 8633859947400709554314) (lf 119861130461395) (lf 3350935) (lf 13825409102))) (node (node (lf 82209907429036952849072140) (lf 101717107957911) (lf 1585320401323098192) (lf 3539325)) (node (lf 981886983818403978) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 10603749406)) (node (lf 1482925) (lf 14027432139) (lf 3547567) (lf 15369420854)) (node (lf 12684992653) (lf 14295916693) (lf 3162443) (lf 133055537627226)))) (node (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 118761685827734) (lf 3318163)) (node (lf 30238650343447) (lf 33539064487963) (lf 1892455) (lf 133050571571216)) (node (lf 87971601793166) (lf 126458200129735) (lf 129757943038128) (lf 548899)) (node (lf 3825606697) (lf 114363102445710) (lf 3227941) (lf 13825065024))) (node (node (lf 9887797121271134789642) (lf 92487031301390908245950482) (lf 1794139) (lf 3342697)) (node (lf 48929945346057) (lf 35738222026805) (lf 127008761233574) (lf 15435874328)) (node (lf 53328528777233) (lf 15638143177) (lf 68727329415221) (lf 16241680498)) (node (lf 102816082665643) (lf 63228026200147) (lf 3326259) (lf 15704342595))) (node (node (lf 96216999387275) (lf 7852171285) (lf 53332555816989) (lf 3408249)) (node (lf 87421711769739) (lf 1441187618913452080) (lf 130307900334283) (lf 15369207836)) (node (lf 1466531) (lf 1053962173398221003) (lf 1711436585662906428) (lf 128654538260526)) (node (lf 4094009387) (lf 1744981) (lf 3473729) (lf 14362124374))) (node (node (lf 7674638247921714299016) (lf 101167352037526) (lf 1859683) (lf 86871082516496)) (node (lf 103914654638221) (lf 1745101) (lf 1067481769849749676) (lf 10603986974)) (node (lf 1368103) (lf 15906513101) (lf 3178773) (lf 12214796342)) (node (lf 26941189349415) (lf 16443482325) (lf 3539279) (lf 1876064))))) (node (node (node (node (node (lf 1327242) (lf 1015904) (lf 1327242) (lf 1327242)) (lf 3154468903) (lf 12617969311018801217558) (lf 3359063)) (node (lf 3422724115) (lf 35737953558553) (lf 1053968771944571042) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 843823) (lf 133051511095326)) (node (lf 100617059377319) (lf 5436465223) (lf 3490073) (lf 117660227125306))) (node (node (node (lf 5033517067) (lf 15704457322) (lf 5033517067) (lf 5033517067)) (lf 35737416572945) (lf 66526963769431) (lf 3514795)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 6913024071) (lf 1335320)) (node (lf 18144022470673) (lf 7047094345) (lf 1666395641519685682) (lf 14362632278)) (node (lf 11879653543) (lf 53331750412305) (lf 3211559) (lf 1876032))) (node (node (lf 17043571204107) (lf 133603213631667) (lf 121510733439179) (lf 3285391)) (node (lf 32437673631771) (lf 68723570860077) (lf 15638257865) (lf 86871887822876)) (node (lf 53330676293649) (lf 99740291179273090748661770) (lf 134706483601589) (lf 100067235512366)) (node (lf 129204227498123) (lf 102157552558725185994768402) (lf 3522871) (lf 119860592590926))) (node (node (lf 96217938911371) (lf 16443187381) (lf 68725987057741) (lf 3187075)) (node (lf 120409073885339) (lf 581699) (lf 129758144512170) (lf 10469998620)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 3227907) (lf 12214337590)) (node (lf 4094009357) (lf 7852466261) (lf 3195205) (lf 14362280022)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 119311441748167) (lf 3539287)) (node (lf 3422773267) (lf 35737953542169) (lf 860261) (lf 117657408552976)) (node (lf 1288047087694594070) (lf 98531217785703672605851654) (lf 1941713) (lf 11678277678)) (node (lf 819750800968704162) (lf 5302181903) (lf 3408159) (lf 15369453626))) (node (node (node (lf 10403045515) (lf 1015928) (lf 10403045515) (lf 10403045515)) (lf 11879702673) (lf 66526963769429) (lf 3309923)) (node (lf 47832447049751) (lf 846779546229620890) (lf 128108608643239) (lf 524312)) (node (lf 53328528793625) (lf 7047028745) (lf 134156727894194) (lf 1335392)) (node (lf 12416589993) (lf 14027448521) (lf 3326251) (lf 983104))) (node (node (lf 43433863553039) (lf 1482805) (lf 120960977617050) (lf 3391859)) (node (lf 50029859659795) (lf 68723839311917) (lf 7315742819) (lf 102265050841116)) (node (lf 1335331) (lf 129207314784459) (lf 1693419988130267224) (lf 113261375242286)) (node (lf 129205167022219) (lf 133605092925651) (lf 3473723) (lf 126457662455886))) (node (node (lf 783713206245908618) (lf 1396146674501828630) (lf 121510733389981) (lf 3416479)) (node (lf 120409073868939) (lf 598083) (lf 1941613) (lf 100066161770526)) (node (lf 1417385) (lf 7315529805) (lf 3350935) (lf 119858981978166)) (node (lf 15906218155) (lf 14564368595) (lf 3342661) (lf 15369715802)))) (node (node (node (node (lf 22541666230281) (lf 1876088) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688270) (lf 118761685926086) (lf 3490139)) (node (lf 1237015) (lf 66524816023577) (lf 1908965) (lf 15369109520)) (node (lf 88521357615255) (lf 127008023109831) (lf 1908913) (lf 12483584058)) (node (lf 1384489) (lf 113813078204559) (lf 3522847) (lf 12483231802))) (node (node (lf 13624369291) (lf 63225878454323) (lf 66526426767385) (lf 3211625)) (node (lf 14362591383) (lf 846779546229620890) (lf 127558852821158) (lf 14630469656)) (node (lf 35736342732825) (lf 13490512009) (lf 68727597867123) (lf 15704342563)) (node (lf 32438747504683) (lf 941365585509941392) (lf 3162419) (lf 14630469699))) (node (node (lf 43432789794823) (lf 7852204085) (lf 53332555817045) (lf 3309941)) (node (lf 50031738707987) (lf 103916399599773) (lf 7181459531) (lf 117658213859356)) (node (lf 811043) (lf 120410416439435) (lf 68727329235005) (lf 11677769774)) (node (lf 8633913990596238000266) (lf 133055269994707) (lf 3375425) (lf 13825441870))) (node (node (lf 82209907429036952849072136) (lf 100617327796375) (lf 1585320401323098144) (lf 3383707)) (node (lf 1286173) (lf 1679561) (lf 15906726093) (lf 113260301500446)) (node (lf 1876141) (lf 14832738507) (lf 3383707) (lf 126456051843126)) (node (lf 15906349229) (lf 14832836821) (lf 3342667) (lf 14630715482)))) (node (node (node (node (lf 2885804043) (lf 133056342933606) (lf 2885804043) (lf 2885804043)) (lf 35737416622125) (lf 118211594469526) (lf 3375457)) (node (lf 47830836387863) (lf 33539064422427) (lf 7047274595) (lf 9664659472)) (node (lf 87971601760398) (lf 1646665) (lf 1990771) (lf 1335363)) (node (lf 3288670217) (lf 113813011087502) (lf 3260709) (lf 14362001472))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3244397)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 1908841) (lf 15704342552)) (node (lf 53330676293661) (lf 15638012041) (lf 68727597867093) (lf 983075)) (node (lf 96218878664843) (lf 63228026216531) (lf 3359031) (lf 16241279043))) (node (node (lf 113809185431691) (lf 12416622771) (lf 68725718605909) (lf 3424633)) (node (lf 102815008792731) (lf 1441187618913452064) (lf 130307900334251) (lf 126454307012636)) (node (lf 1859747) (lf 981897982156300426) (lf 1711436585126035516) (lf 133052584837166)) (node (lf 3020251149) (lf 5973385299) (lf 3506497) (lf 15369683030))) (node (node (lf 7674638256168252850316) (lf 100617260679318) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 121506840682637) (lf 1876173) (lf 876647) (lf 10604027934)) (node (lf 30239724216359) (lf 15906611405) (lf 3277077) (lf 12214829110)) (node (lf 3288719403) (lf 16443416725) (lf 3162451) (lf 15435874400))))) (node (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 3154468879) (lf 1540279456911474710) (lf 3408215)) (node (lf 1812127763) (lf 66524816023607) (lf 1089997568963535010) (lf 9664200720)) (node (lf 8117414155484147122316) (lf 43435608825863) (lf 647215) (lf 10604183582)) (node (lf 127005338443943) (lf 5436465167) (lf 3522841) (lf 119859250413626))) (node (node (node (lf 9597722763) (lf 15704490090) (lf 9597722763) (lf 9597722763)) (lf 11215841098488869093392) (lf 53332287348761) (lf 3539297)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 6913024039) (lf 11677319192)) (node (lf 35736342749213) (lf 5436416009) (lf 1666395090623021106) (lf 14630469667)) (node (lf 12416524455) (lf 53331750395921) (lf 3309863) (lf 15435874368))) (node (node (lf 17043571204103) (lf 837769598330101922) (lf 121510733373595) (lf 3309935)) (node (lf 50029859676187) (lf 68723570860061) (lf 15638257833) (lf 10940022812)) (node (lf 88521357631633) (lf 120410416455883) (lf 134705476960436) (lf 102266258800686)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 3359035) (lf 13825212494))) (node (node (lf 113810124955787) (lf 16443220149) (lf 68725987057693) (lf 3219847)) (node (lf 102815008776331) (lf 614467) (lf 1062978719843958954) (lf 10603487262)) (node (lf 1384611) (lf 6241755211) (lf 3285391) (lf 12214362166)) (node (lf 7315365933) (lf 7852499029) (lf 3227973) (lf 14362312790)))) (node (node (node (node (lf 2617434119) (lf 16241279077) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 119311441748119) (lf 3359067)) (node (lf 5570256915) (lf 66524816023605) (lf 893029) (lf 119856431841296)) (node (lf 1288047087694594062) (lf 118211393167559) (lf 1941681) (lf 12214255651)) (node (lf 1035923583082487970) (lf 12322785372643846045710) (lf 3440927) (lf 126456320278586))) (node (node (lf 11476787339) (lf 11879686289) (lf 66526426865689) (lf 3342691)) (node (lf 47832446984199) (lf 103366643826858) (lf 128108608413863) (lf 548888)) (node (lf 35736342749201) (lf 14027399367) (lf 134156727763122) (lf 1876131)) (node (lf 15637815465) (lf 14027448465) (lf 3359023) (lf 1015872))) (node (node (lf 25840603750411) (lf 3825639475) (lf 120960977551514) (lf 3424627)) (node (lf 32437673615371) (lf 68723839311901) (lf 7315742795) (lf 10469507100)) (node (lf 319523) (lf 120410282221707) (lf 1693419988130267192) (lf 117659421818926)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 3506491) (lf 128656685744206))) (node (node (lf 927828394321764490) (lf 1396146674501730326) (lf 121510263619740) (lf 3441021)) (node (lf 837756402579759242) (lf 630857) (lf 68726792478765) (lf 102265185058846)) (node (lf 1482921) (lf 7315628109) (lf 3449251) (lf 12214599734)) (node (lf 12685025453) (lf 14832804051) (lf 3162439) (lf 126458467762266)))) (node (node (node (node (lf 13423149193) (lf 1015909) (lf 13423149193) (lf 13423149193)) (lf 96768768655502) (lf 118761685926038) (lf 3539291)) (node (lf 17044108140563) (lf 12416614568) (lf 1941733) (lf 126453501706256)) (node (lf 88521357582479) (lf 117661570236615) (lf 15638077617) (lf 524323)) (node (lf 3288670247) (lf 114363102478534) (lf 3178789) (lf 12483264570))) (node (node (lf 13624500363) (lf 63225878470707) (lf 119311374647496) (lf 3228009)) (node (lf 14362787991) (lf 102816283967642) (lf 1044962122311188646) (lf 786456)) (node (lf 53328528777241) (lf 14564335817) (lf 66528306159701) (lf 15704809578)) (node (lf 58827831894059) (lf 1728595) (lf 3277107) (lf 786499))) (node (node (lf 43433863667727) (lf 4094074901) (lf 53332555817037) (lf 3252619)) (node (lf 50031738707979) (lf 103915929829532) (lf 7181459499) (lf 119857237147676)) (node (lf 1368227) (lf 129206509461643) (lf 1711436585663037532) (lf 15369355310)) (node (lf 1417261) (lf 133055538430163) (lf 3408193) (lf 119861129461846))) (node (node (lf 114910844690577) (lf 101167352135846) (lf 1585320401323032608) (lf 9663873040)) (node (lf 33537319477275) (lf 1745097) (lf 15906726061) (lf 117658348077086)) (node (lf 1876149) (lf 15906480331) (lf 3178765) (lf 128655075131446)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 3359055) (lf 14630748250)))) (node (node (node (node (lf 5033287691) (lf 15436021862) (lf 5033287691) (lf 5033287691)) (lf 35737416622121) (lf 1777753) (lf 3408225)) (node (lf 30238247673863) (lf 32439015923739) (lf 57731273482279) (lf 9664692240)) (node (lf 87421510402190) (lf 5436416071) (lf 64329148424243) (lf 13825064995)) (node (lf 7046832169) (lf 1712209) (lf 3309861) (lf 14630469696))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 1558296054712647706) (lf 3309933)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 66527500755017) (lf 16241279000)) (node (lf 35736342700049) (lf 1663051) (lf 68727597867061) (lf 1335416)) (node (lf 129204361732267) (lf 50033618214931) (lf 3408183) (lf 983107))) (node (node (lf 96217938927759) (lf 12685058227) (lf 68725718605901) (lf 3449251)) (node (lf 120407194837147) (lf 1441187618913386528) (lf 130307900137643) (lf 128653330300956)) (node (lf 368675) (lf 1053955576194228362) (lf 3162371) (lf 11677925422)) (node (lf 7315234859) (lf 6241820755) (lf 3522881) (lf 126458199326806))) (node (node (lf 7674638256168252850312) (lf 1515577) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 121508719763613) (lf 1876181) (lf 876623) (lf 15369224222)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 3326229) (lf 12482773050)) (node (lf 26941189316623) (lf 1761367) (lf 3277139) (lf 15704342624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe62417c3370601 0x18c2418c39d065e 0x19d42c546318cea 0x43441ac5d51067) (w 0x20e621986ba906f 0xb7a41dc6750ba9 0x34c086483d906a 0x2106017806c907f)) (q (w 0xb842efc5730bbd 0x207c41c87fc9087 0xb842b885dc9073 0x197c32e48458b26) (w 0x1e22424c5d9108f 0x120c259484b81a6 0x16be33a85ae909b 0x1974427c65f0c41))) (q (q (w 0x214e2a8847910a3 0x187242ac13308f1 0x19d432c48579066 0x216e14a855090b3) (w 0x171a42ec6750c39 0x217e30e85c78cea 0x21862a8884905c1 0x16f2431c1a704f1)) (q (w 0x10cc359485990b2 0x219e1a9844890cb 0x1122434c27f04f1 0xdcc417486b87a2) (w 0x1af2437c39b10db 0xd2c1804871852a 0xe74418831a90e7 0x16562b9859490eb)))) (q (q (q (w 0x139243bc0d3021e 0x72410c48798366 0x21f621586b690f7 0x20fa43fc245055d) (w 0x34c0874881815a 0x21be437839c9107 0x62425c81b104ed 0x4cc0978690910b)) (q (w 0x22260ad8004910f 0x165c2dac6650b69 0x47a445c1650476 0xa1c135488d8162) (w 0x105c1fb852a911f 0x12bc2644891879a 0xb0416d48938666 0x225e1328546912b))) (q (q (w 0x226619783370835 0x226e10a803109d1 0x2276096809b0221 0x175244fc25d048d) (w 0xb7415088a18b8e 0x21b2451c1330582 0x195c2f3486d87da 0x11a623482f30c32)) (q (w 0x44230cc18b0969 0x187a452c2df106a 0x46a453c66b0cda 0x1c9400248a980d6) (w 0x1d1403587689157 0x22be0328004915b 0x1d82458c7450e22 0x19a2457c743115e))))) (q (q (q (q (w 0x189431145758aea 0x11dc45ac5dd1167 0x17e632485f8916f 0x9bc2b7c56f0b81) (w 0x22e642b84768b83 0x22ee335866d0bad 0x38c00248bd85be 0x230633a860e917f)) (q (w 0x19b42e448c38c3a 0x1e1a462c58d0b93 0x12463c715117e 0x39407087298e52) (w 0x22dc16f48c7918e 0x232e3a180049193 0x1238cc7190009 0x1c54002472d8e5a))) (q (q (w 0x17b2466c0db0e2b 0x233e2d082f30ada 0x1f1a468c315072d 0x12469c72d00ce) (w 0x19d42de472f8e5e 0x235e42c826e91ab 0x175246cc8490aa1 0x237613788db91aa)) (q (w 0x170a46fc2310545 0x164c13788e18ae2 0x239632f860891c7 0x23a620488e78b1e) (w 0x1964475c6750c09 0x23be2b7858e91db 0x23c62c988e104e1 0x16c2388c7110009)))) (q (q (q (w 0xa1c3f245b18ae6 0x9f2479c79d0ed6 0x10943bd48f58316 0x187247bc76f0ed6) (w 0x19b433548f991d6 0x15c62b8859291f7 0x200a2c9c83b0c09 0x23f63b787a1050e)) (q (w 0x85247fc0670235 0x159c2db490180d6 0x5e22b3c59d047a 0xbca2dbc7dd0e4a) (w 0x1d0c0bc47258bc6 0x141426147439032 0x5942b685a09207 0x168603482188adb))) (q (q (w 0x113a482c6050811 0x19408d490786aa 0x242e24c852c9213 0xcc157490d8926) (w 0x22d416f490f8562 0x55c0ad827c9223 0x24560e482129227 0x39c48bc065023d)) (q (w 0x246e07380049233 0x47a48ec1c909d1 0x17242df491f80d6 0x1392490c2710546) (w 0x19d42fb49238906 0x249633686108bef 0x120c29849278c0e 0x61c26384b89253)))))) (q (q (q (q (q (w 0xe5c018806c9257 0xd54224492d8736 0x24c60c584b8925f 0xdc499c18b0431) (w 0x1a41cd83990636 0x1c0428186f4926b 0x20741de87ee926f 0x1bd427f87029273)) (q (w 0xb0415f86e49277 0x1b241678760927b 0x1b7c1678826927f 0x250e283879a9283) (w 0x211408849458e92 0x25263868004928f 0x1f7a489c9130009 0x124a5c7c30a06))) (q (q (w 0x31c3f447218e42 0x1264295494d8db2 0x71c10a494f8926 0x146a4a9c06912a3) (w 0x63a27cc3ab09f2 0x13a4244418f82ae 0x10943af4955806a 0x14043ff49578e9e)) (q (w 0x1fa24adc75312b3 0x257636c880508c2 0x257e0f581f509d1 0x193a4b0c22105c1) (w 0x258e2e5864f8cbe 0x192a4b2c37306c1 0x25a62ea89678cea 0x1134228837506bd)))) (q (q (q (w 0x3fe07f82d692d7 0x16fa4b6c8bb05b9 0x192a4b7c64d0cda 0x154a2bac55b0aea) (w 0xe7c1cd464b8cb2 0x13ee24b84fa92e3 0x25ce12e82630561 0xa8a4bac8fb0cb5)) (q (w 0x1aca4bbc2dd1142 0x19942af49798286 0x594000859712f7 0x25fe25e854e92fb) (w 0x154229bc5370aa1 0x14d438349818866 0x1936336864c9307 0x1ada4c2c8590aa1))) (q (q (w 0xa1c3d44987852a 0x260c3844989904a 0x15842af80009307 0x158629a85248abf) (w 0x262e13788590aa5 0x1aca4c6c1e903a9 0xfbc237498f852a 0xa1414386c09323)) (q (w 0x265645082a49327 0x265e3ca81b70ebd 0x26663a282870e91 0xc024cdc2850ec5) (w 0x15cc2e8499d875a 0x17461a984e28ae7 0x47a4c0c28b1301 0x124c243499f812a))))) (q (q (q (q (w 0x171c334448782ba 0xcc01a84ea9343 0x269617087a09347 0x269e017803109d5) (w 0x8624d4c8510aa5 0x8524d5c17b0366 0xa1c37849ad8392 0x26c611b8526935f)) (q (w 0x26ce0f581ef0429 0xa8a4dac1a50429 0x19942fe49b7846e 0x17ca4dcc5e30bfb) (w 0x14d43ea45f38cca 0x26f603589489377 0x12da4dfc35308a1 0x5ec13744b7897a))) (q (q (w 0x270e14587ac9383 0xc624e2c3110965 0x271e20e84170662 0x63a4e4c3d108a1) (w 0xc541ce486390c6 0x273601683989397 0xc0246bc8d70a9d 0x226420b89cf87ea)) (q (w 0x1ac1cc489986f2 0x274e187839693a3 0xc024eac3750899 0x21b420d49d7868e) (w 0xa2c13d876490db 0x5b414b49d984fe 0x2776215855093b7 0x15d429249df8a6a)))) (q (q (q (w 0x27860e582188aeb 0x124f1c06b0739 0x25ec2f146a58d4a 0x122f1c2f30002) (w 0x16408d416782ce 0x2796122827c92f7 0x5924f3c245056d 0x124c24248cf919e)) (q (w 0x27a61988316890b 0x472488c91108e9 0xf4420b49eb80ce 0x27be1fd852a93db) (w 0xe5a4f8c3cf089a 0x159c0b249f386a6 0x27d642b84748acf 0x30c22989f7821a))) (q (q (w 0x27e61e889c90892 0x4324eac9d508a1 0x91429849fb813a 0x27fe258848693fb) (w 0x43a500c66d0b19 0xb0409782a3118a 0xce419784b89407 0x281646282a48673)) (q (w 0x1134224803506bd 0x9b44778110940f 0x282e16782dc9413 0xac246cc8d905b9) (w 0xcd400b4a0d81d6 0x284647c8478941f 0x28043084a138812 0x34c220883f1403))))))) (q (q (q (q (q (q (w 0xd0c0638440942b 0x140de81788687 0x99c1574a17830e 0x215c23c4a1984c2) (w 0xe9450ec10f1437 0x3140864a1f8096 0xc041e5835c9443 0x289618a841c9447)) (q (w 0x862513c4590881 0xd44e649b5936a 0x10fc4618474939b 0x15ac2e985f49453) (w 0x1d1a515c001068a 0x1841cd4a2d848a 0x28c6122852c945f 0x182a519c2310a5d))) (q (q (w 0xae415948e191c2 0x23bc1364a358e8e 0x18244278474946f 0x101c4738110909f) (w 0x286e50d810c9473 0x23a605688e90219 0x4dc37580db0d91 0x7344f34a3b825a)) (q (w 0x28fe26384b4947b 0xe8c23c4a418312 0x291622c87609487 0x19d430e8a4788ea) (w 0x1bac3a3883f0b16 0x241633a89048b17 0xbca524c4330d4d 0x50c35345ed8bda)))) (q (q (q (w 0x2732526c7491497 0x73412282b70a1a 0x1bac096858a949f 0x293e52787530b17) (w 0x1a9c52784330ea5 0x105c04a80b1000a 0x293e3af870d07ee 0x180c1e38a451451)) (q (w 0x25c000856b0ba6 0x1a9c2c5812d0132 0xffc1ed870b0e96 0x162e3a386eb01a6) (w 0x2946033850d0731 0x1d4c52480190b16 0x293c2978245000a 0x162e28e870d0ebe))) (q (q (w 0x196c527c9810d4d 0x11642ab866b0cda 0x1d84299874509da 0x21742de4a538ea6) (w 0x4b42dec26d08ea 0x19c08f485d8136 0x246e444891b14ab 0xb7452bc8bb0ab9)) (q (w 0x1d1c3a482c10286 0x116442e86eb1236 0x8c4276870d0ec2 0x19c1ce485d8516) (w 0x104400280b31237 0x1c3420f86a710ba 0x2176529852f0e8a 0x1d244cc81330b79))))) (q (q (q (q (w 0x1bac3b084590e8a 0x105c04a8a510462 0x14bc42e80051492 0x162c386875f14a6) (w 0x155a2c5c7530ea2 0x14341cb45bd914e 0x1d622c5c58b0636 0x1894305485d8a06)) (q (w 0x29460e688888c17 0x162c529c5030e99 0x26842ae458b8eb2 0x3b43a382c70546) (w 0x1b240618231000a 0x1d84297870d117e 0x1144224845307f6 0x122c5c4ed0b16))) (q (q (w 0x105418c8a5986ae 0x297652c874c94b7 0x162c3ac870d0a06 0x189c2ef8a0a8b17) (w 0x17162f085c494bf 0x11d2530c9570ea5 0xb1c1514a5f94be 0x154c251888e94c7)) (q (w 0x299e157874694cb 0x1d12534c84f0811 0x131c25a8189149e 0x19b432d84f702f2) (w 0x1c3422c85570cd6 0x14cc3a984ed0eae 0x14ac3b0875f0a8a 0x19ae3a8858b0906)))) (q (q (q (w 0x27c422480350009 0x120c29583fb0cd6 0x10522c5c70d0b16 0x184375466b8632) (w 0xc6c1cb4a4f8d02 0x11dc42b810e94d7 0x29be27a830094db 0x73a2c5c7570b16)) (q (w 0x9da538c02f14a2 0x9842a34a73831e 0x120c53ac52b0a62 0xae41608a6694ef) (w 0x3dc08186c894cf 0x3de09082b90186 0x184c523855d087e 0x19d432f861d0cd2))) (q (q (w 0xc2c20186050c12 0x255c2868a6b0e9a 0xf341f983ef0e9e 0x13d43b0830108b2) (w 0x162c1db84ed0eae 0x2972523c7530eb2 0x181c4ab84030616 0x116421e86110cda)) (q (w 0xc041e6874f0ec2 0x1c34523833f06ee 0x1d642c583b70eae 0x2b408646118ea6) (w 0x1d5c1e78a6e8cdb 0x18462c586110ea2 0x1952523c2950d4d 0xbcc2a185eb0c36)))))) (q (q (q (q (q (w 0x1884472840694bb 0x29e60c484b494df 0x12ca2f3c5e705e5 0x99c1584a7b862e) (w 0x13ac538839894fb 0x29c6241800506ae 0x90418b818d0975 0x120c53d84c702f2)) (q (w 0x1c342868a7094ff 0xfc42968a7f09ee 0x13dc27a8301079a 0x120c2c587570e1a) (w 0xcfc535458b8c22 0x11cc21e8611873e 0x19d432f861d0c26 0x156a302c6050c12))) (q (q (w 0x34c22046098a66 0x102447c84728ceb 0x29fe21c841494e3 0x15322f5c5eb05e5) (w 0x5145274a8190a2 0xbc0024a4f8266 0xd241d584e90732 0x1d5c180858b0e1a)) (q (w 0xbca541c75914a6 0x189430a49b99372 0x2a1607684508c2b 0x9b2307c83b0c1d) (w 0x217c239483b815a 0x29ac0d9839f0542 0x50c534485f89d2 0x29a63a286a70142)))) (q (q (q (w 0x1d1c1608a5910bd 0x1d24534874e94b3 0x29a41228a5894d3 0x1d2422c82310e1a) (w 0x21743a6875312ae 0x26a252cc52f0b16 0xa540a184750942 0x255c3a48a590d4e)) (q (w 0x1d643af875308b2 0xdc1ae4a598ec2 0x156a534c4e509c6 0x19bc23a8a2701ee) (w 0x3de22c86210c26 0x1544543ca470e91 0x11ca544c65f0cba 0x116431080f70c22))) (q (q (w 0x1d4c4ab8a531512 0x14cc1fe83fb0ec2 0x1d643af8a8314b2 0x1d144cc8a648c23) (w 0xb041504a598e92 0x188c31285cf0e92 0xe7c353843308e6 0x73401787470732)) (q (w 0x296c00284e90366 0x1d7c2c5870d0cd6 0x1c3629782310ea6 0xb7452c82c11459) (w 0x18942ee86610b86 0xa540a184750c46 0x1c3420f86a70e92 0x1d643af852f0462))))) (q (q (q (q (w 0x188e308875308b2 0xcfc1cf8a4f0731 0x188407b847308ea 0x2a1c2a8865d0cbe) (w 0xfec33587491492 0x188c29983f707fa 0x1d7c541875308b2 0xb7207bc7610c22)) (q (w 0x217c3a343fd9092 0x13a4228893f0556 0x219c1a9845308d6 0x255c3a485030e9a) (w 0x162c29782310ea6 0x3dc3a887591506 0xfec4338a528557 0x1d443ac8a830556))) (q (q (w 0x219c33542ab81ee 0x188e52987588c23 0x219c22983f50e19 0x1d4415587610c46) (w 0x1842311ca8301ee 0xaac31183f707f6 0x3de54180f70ea2 0x29ec4ab84bd0a99)) (q (w 0xdc4a442ab8ebe 0x188e18a84148c23 0x120c27186111245 0x156a07bc0f70b16) (w 0xa5446c46119342 0x5e0d480168cbb 0x92a0d4c15d0909 0x55c0c6424b82b6)))) (q (q (q (w 0x64e0ab8192831b 0x922242c15d0911 0x5640e7424982b6 0x7460ac81d0839f) (w 0x74a0eac15903a9 0x55c0c841d382b2 0x122624a88928323 0x225a123c15b048d)) (q (w 0x12642a3470d8932 0x132624a84c88a8f 0x26f20adc15b113d 0x5644c6485f80ce) (w 0x6e60a881b89127 0x150a261c48d0985 0xb9c1a245438922 0x15062488540868b))) (q (q (w 0x8ea11ec1530479 0x123c279423b82a6 0xf2617483c889e7 0xf1a1e2c2e90789) (w 0x53c0c143c785d2 0xc36172830c8307 0x11f223fc15508fd 0x554240447d82aa)) (q (w 0x1206246890282ab 0x1244bc06513c1 0x54c445473f8e7e 0x227e0ac88be9117) (w 0x285a45fc29513b1 0xb9c515490382b2 0x25560ae8954931b 0x22b4c5690001)))))))) (q (q (q (q (q (q (q (w 0x158c000456b8ad6 0x62b280008ac7 0x5922b2c59702c9 0x166c0b245978b32) (w 0x166e2ce81648b33 0xbca0b2c59f02c9 0x17a4179459d8bca 0x167e321850885e7)) (q (w 0x160a284c6470a11 0x19242bc45838cbe 0x161631285848af3 0x18a22c3c5e10b0d) (w 0x19942f745e18cca 0x168e33285a28bcb 0x165a2b1c6670ac5 0x199c2ce45978cce))) (q (q (w 0x17a632b862a8b3b 0x22f7c6570c6d 0x195c2cc40018cae 0x179e32b85e68b33) (w 0xbca2cdc6450b35 0x186c30042f38c8a 0x15a630d85688c03 0x15fa2f5c61b0bd5)) (q (w 0x174c2d6457f8ba6 0x16ee2e985ba8b5b 0x122b5c5d30ad5 0x5ac002415782ae) (w 0x5760ae800482d7 0x120a6c14d0009 0x5a4002415982b2 0x174e38e800482d3)))) (q (q (q (w 0x1230dc6e90009 0x1cec00246258e66 0x18ae36380048c53 0x1231bc7370009) (w 0xc0bc40058cfe 0x5e6175847e8007 0x55223ec2eb08f9 0x122c0bc415585d6)) (q (w 0x11f6245847c82f3 0x12120aac48b02a9 0x6ac244447f8926 0x12260198954890b) (w 0x2522321c131143d 0xe5a322c399005e 0x32453146478606 0x56e139815a8c93))) (q (q (w 0x2222139c9a10ab1 0xafc16e46578006 0x12fc26088ce8cbf 0xac40f581d28ccb) (w 0x15a42dc4667856e 0x154447684068b73 0x1b1e27e87588cff 0x14c2374c3ef13dd)) (q (w 0x1baa1f8c52d07e2 0xc41b0471d821e 0x1cde1cd83970e67 0x44405580a50ad5) (w 0x2556166856c8e77 0x14ba4dec56b0c5d 0x5ec25c49d9876e 0x27be18189e1897a))))) (q (q (q (q (w 0x14aa434c23110d1 0x28433f4a178a66 0x22f645e855a8cff 0x287e29a8461059e) (w 0x19fa515c0a1080d 0x17ac31c467f8516 0x13cc2f5863e94a7 0x130a52cc1e70c7f)) (q (w 0x298e2cb8a5b8c6a 0x14824dec9bd08f9 0xc44a444a5894a 0x2a0e1a9844e94cb) (w 0x148a543c3691319 0x3a44a44a8b8462 0x2a3e47d8558951b 0x10fa548c3b7082d))) (q (q (w 0x184a549c0c708c2 0x26e41e34a958c9e 0x100c1c28472878f 0x184c49288e50c3e) (w 0x2a6647c8402952f 0x10f41c1838908e6 0x68c2614a97952e 0x2a7617d84389537)) (q (w 0x13ca54fc14305b9 0x2a862ab855b03ce 0x12ca551c63d09e5 0x1d7a552c313098a) (w 0xbbc5504aa79492 0x15b431d86410986 0x15440f381a304a6 0x211c2ab855b0a9a)))) (q (q (q (w 0x11cc30f862111f6 0x11d454486209553 0x1d243b085351496 0x29143af8a4b954e) (w 0x2a962418aa49513 0x2aae3ae885d0b16 0x2aac556c4ff0eb5 0x138c1a889489557)) (q (w 0xc0428187590906 0x2aac3ab80f7079a 0x21721a8ca890eba 0x2a243ae8351154a) (w 0x29dc42e4351955a 0x1d743ab858b05ee 0x1d3c54b83b71512 0x21765568aa706a2))) (q (q (w 0x29a428184830eb1 0x10ec1c080f705ea 0x2ab454b83b70eba 0x2a241a8874f10ba) (w 0x120c2714351954e 0xd46522835090bb 0xf22522c3130971 0x2a2620184090116)) (q (w 0x2a5e2c584c51099 0x38c553c359089d 0x13fc3ad89491557 0xe8c4dc8a88955b) (w 0xf3c07b49b9870a 0x1b22557c7570602 0x1d842338aad955a 0x2a6c2a84ab188a6)))))) (q (q (q (q (q (w 0x167431a8a9b8a9a 0xd4455887508c6b 0x148404883c49563 0x2a9407b4ab38a46) (w 0xd342714ab587a2 0x23ec5504ab789ea 0x179c31a863d0cb6 0x17bc31e45e78a6a)) (q (w 0x19642f7caa11536 0x100c30388eb11f6 0xe8c1d085e70772 0x14d427f8503070a) (w 0x13fc28185351552 0x1c2c3a587550ec2 0xee6558874f0ebe 0x140c31a88ed1371))) (q (q (w 0x18ea2f3c3a10746 0x79c12981a30ada 0x156c2a685511536 0x23ac47d86590aae) (w 0x29dc1db84030c0e 0xe1428185e707b6 0x4f455645e78746 0x239431084750e92)) (q (w 0xe842f3853d1372 0x1c2c3a587550eae 0x1d6c3b0874f0ebe 0xee43ae8ab109fe) (w 0xd443a885030eb2 0x68c18e8a628bcf 0x154415581e704a6 0x1d542ab855b0a9a)))) (q (q (q (w 0xaae3ac875f0e16 0x131442e834d155d 0x285a31ac84d152e 0x211c20182ab076e) (w 0x187c31088eb11f6 0x179c3b084730c3a 0xc0c241874f0702 0x1d6427f875b0c6a)) (q (w 0x2ac41dc875d0a06 0x1a02155c3510ea2 0x484014802f00f2 0x11cc23a8949074a) (w 0x162c3108335065e 0x100c42e84eb11ca 0xc0c24183b7088a 0x18d415586e914ee))) (q (q (w 0x13fc3ac875b0906 0x2ac43a787570a06 0xd443a883b90eba 0x23ec42385ee80f3) (w 0xaae29a861f0c42 0xe841558a4d08e9 0xbc455942ab8746 0x178431e847d1542)) (q (w 0x5942b285990c02 0x15440f381a304a6 0x211c2ad85570a9a 0x187c310896711f6) (w 0x14d415584730c3a 0x1d741ff870b0eaa 0x1d6427f875b156a 0x1d7c3b087510a06))))) (q (q (q (q (w 0x1e61a880791562 0x156c0d1c8a708e9 0xb7445a847484a7 0x29dc17b80f68557) (w 0x292403c42f18eae 0x25420340798ebe 0xd462d38182866b 0xee625d83330969)) (q (w 0x151a2f3ca6f08e9 0xdd453445ef84ce 0x9221bac48310ba 0xadc300c2b304be) (w 0x1d5617a8a9c8c6b 0x9b24dcc8b90219 0x91450bc7450516 0xdc1594a498462))) (q (q (w 0x29a607082b2949b 0x1e43a94a6f839a 0x14bc06188de80f3 0xc2c2014a97889a) (w 0x2a861db8402953b 0x9da1afc35f089d 0x11ac1804aa9848a 0x16a40dc446b88da)) (q (w 0x504340446d8b32 0x46c4a486a700b2 0x15722d4c1210dd6 0x119c1638477114e) (w 0x2ab60c684b4914f 0x9f413d825d0495 0xf04052840a9563 0x2ad627a84e28783)))) (q (q (q (w 0x20be1fa8379105d 0xb7a55cc2c105b9 0x16940c14abb8582 0x2af612482ae8b4b) (w 0x2afe096809d1425 0x2a72560c2c11221 0x25b42ad4a9d877a 0x2b0e04d810c92db)) (q (w 0xac2562c3790601 0xf4c2954ac7848a 0x29ce1228a729593 0x2b2e0aa85e10ac9) (w 0x46a323c33f0c8d 0x10f2566c061028e 0x23ac46084030c8e 0x2b3e18a84b28c8f))) (q (q (w 0x4b42d48a3b1291 0xe5c1988a6a8b53 0x2b461f688669477 0x26342f882ef0619) (w 0x4401180870ad6 0x101c201843d087e 0x30c546871c8047 0x10c20183b708a2)) (q (w 0xbbe1cb83990606 0x16ca38ec1ed039d 0x2522113c2270b2e 0x17cc1a2459780ba) (w 0x109c51545b38e4a 0x2344532839a8be7 0x46c3754a2b862a 0x2b4e235844e951b))))))) (q (q (q (q (q (q (w 0x101c20180110619 0x8e1de80228023 0x13ac56ac02f0731 0xfd45684ad786ae) (w 0x2ad61a48ab495a3 0x1d7c3ae8a4b0ea5 0x2b661aa89489497 0x11d256dc5350ab5)) (q (w 0x30c0874add90a2 0x2b8628f826c95bf 0x222a571c0ad0221 0xcfc1cc488b849e) (w 0x2b9e18780f695cb 0x15062f586550a81 0xd5437585a913f1 0x1d344a480b10d4e))) (q (q (w 0x15424fcc09500f2 0x154a574c5331332 0x266444789e193c2 0x1d2411882450e8a) (w 0x14cc523855095d7 0x1502523c7490a5e 0xe6212cc25907ca 0x9642ab4aed86ae)) (q (w 0x2b9c20a42598aba 0x2b9e1f680f6882b 0x213455a83110602 0x2672577c7570906) (w 0xeac322499d8756 0x1d5c2c5830109d2 0x274a20ac415079a 0x293c23a4645875a)))) (q (q (q (w 0x191c181861d0736 0x1d243a786050806 0x210e42186268c0b 0xc5446887330735) (w 0xc041e680f68e67 0x29941cb49d38eae 0xbdc198886f14cb 0x1d6a578c75713a6)) (q (w 0x1d645788af389fa 0x1d3452587551456 0x27841374af180f2 0x1bac05887450516) (w 0xc545128095107e 0x1d444fc8a1693c3 0x254524874713c2 0x14bc0d48231144a))) (q (q (w 0x171442385a90a56 0x1a9c1e683f70b2a 0xc044e986270c42 0xe7c1d583ad08e6) (w 0x292c3a9875715e2 0x107c3af80790e9a 0xbd417d84368b53 0xe7401a811a93c3)) (q (w 0x158c0cb85a493f3 0x64057888f05c2 0x279444487451332 0x254118870b0e96) (w 0x13b428d45638e92 0x2aec160821b0aba 0x1d242b185a58e8e 0xc0c25584b10812))))) (q (q (q (q (w 0x10ec3238737077e 0x126c47580790e9a 0x24bc4a443bf8ec2 0x14bc17883bf0ea2) (w 0xfdc1fa83ed0a56 0xbc620f80790e9a 0x2bbc1cb8ad90e6d 0xbc421b84c50662)) (q (w 0x1d3c03c874d1496 0x177c3af85a913c2 0x23ec30e86270b8a 0x107c3a984750c3e) (w 0x2aec51a82de85e3 0x138428d821b0e92 0xbdc19d8a7509b6 0x11041db80c301ee))) (q (q (w 0x1d5c1a987510c8e 0x107c3b080790e9a 0x28ec579833f1182 0x18742ef82f10eb2) (w 0x292c3a984750c4e 0x1d3c20f80790e9a 0x273454642f18b52 0x1d244a48a4f0266)) (q (w 0x1c2e3a983bf8242 0xbc239bcae7086d 0xbc603c874d0e16 0xb042ae84d10541) (w 0x100c04585628e17 0x266418184b104da 0x1d1c1228aeb0e8a 0x8c429587490e16)))) (q (q (q (w 0x1d2250bc49b0a5e 0x6a450b8a35828a 0x23ac47d88470a56 0x1d6c2ef85c50ae6) (w 0x187c31083f707da 0x10dc39b86270c3a 0xebc1d684730d02 0x16a43a782f1073e)) (q (w 0x1d345258753083e 0xbc63b0875f00f2 0x188c51583cd1339 0xd244e944378eae) (w 0x29941cd4415882a 0x10541d6830f0b53 0x1d3421b875915e6 0x2b5c4a4441580f2))) (q (q (w 0x18143a844378906 0x255c21b8a6b06a6 0x210221bc0f7076e 0xcfc274839d10be) (w 0x2304201843d0606 0x2abc30e875111d6 0xe7c1d783ab08e6 0x3dc2c583b7086e)) (q (w 0x255c3a780790e9a 0x10de385874681ef 0x162e523823115d6 0x17143b0875b0e92) (w 0x187c47d86270ae6 0x181623a8621108e 0x1cde297827d15d1 0x1cdc1188563086d)))))) (q (q (q (q (q (w 0x1d1221bc749012a 0x1c2c447874713fa 0x5ec25885310462 0x10240458749086e) (w 0x126c30283030806 0x17142ef87610eb6 0x187447586270ae6 0x1884423861f11f6)) (q (w 0x275c177456388ea 0xedc3238751079e 0x18742ca88eb0ac6 0x1d343ab84750c4e) (w 0x1e43a683bf00f2 0x1b1c07b89570e9e 0x1d62177c0f70eb6 0x158e3a484fd0b16))) (q (q (w 0x157442f884114cd 0x10f419f84cf073a 0xedc1e785290ea2 0x1e43a684b30ac6) (w 0x158e3a484fd0eb2 0x223c3858a2d0e89 0x5ec25883f10462 0x100c04583b7086e)) (q (w 0x144c2b183030812 0xeac18083af0e92 0x177c3ab80790e9a 0x23ac31385730b8a) (w 0x211c30f88fb1182 0x187427e87590c42 0x1a0451a839f08e6 0x3dc3ad82ef075e)))) (q (q (q (w 0x1d3c3b080790e9a 0x13144e2408b92ae 0x279c3a240f78906 0x44444180ad0e8e) (w 0xbbc42f86ea85df 0xedc0618a7509c2 0xd4c3a886470882 0xe6c1cb8043067e)) (q (w 0x230403c874d0eae 0x14bc386827885df 0x29bc4444437848a 0xb7439b82b9127e) (w 0x1d2421b89990326 0x100c04a83b70b4a 0xbbc18183330812 0xeb417b876101ee))) (q (q (w 0x1d2447580790e9a 0x1d6418885a881ef 0x211c07b875b09fa 0x18842ef859511f6) (w 0x11d4313861d0c3e 0x22c1d689570e9e 0xefc03c874d082a 0xbc420a808b075a)) (q (w 0x1e43a68a4b0ea6 0x2304011408b8ebe 0x8e23a861d11d6 0x11e207bc2310a4d) (w 0xc0c4b84193884a 0xbc642f811e85df 0x25221dfcad9089d 0x1e43a683bf01c6))))) (q (q (q (q (w 0x11643a884670d92 0x22c22987530ec2 0x22e1f683d680f3 0x421dfca8108f1) (w 0x6940c644158bca 0x158e1bd8300886f 0x100a2c5c3bd080d 0x14d446c45a5877a)) (q (w 0x181644482b08b53 0x191e04e83bd1471 0x1a0621e89270815 0x1b1e09f829510c1) (w 0x2822385c23104ed 0x171413747378136 0x1d4e0d185568e8f 0x1aa23abc5351179))) (q (q (w 0x11643be475b8286 0x1d8615982b91222 0x22f6274850f0429 0x13fc3a287770396) (w 0x104c1ce87690a0e 0x187447584070ed6 0x113c1db845308ea 0x1da249fc09508a2)) (q (w 0xd544a4c77709fe 0x24fc08f495786b2 0x1da249fc95701d2 0x22c403389718a0e) (w 0xb043b148b18e22 0x116401a89110ec2 0x86c287877d09d2 0x1d143bb81cb042a)))) (q (q (q (w 0x2b024ccc50709fe 0x1d8c3be89c588b2 0xdc10a821b0ec2 0x275e0e584e893a7) (w 0x1dd427e87770a1a 0xc0c509876b062a 0x274c1cc839d073e 0x26643b4811f012a)) (q (w 0x24424fec93f0eda 0x85422d82bf0436 0x39c01986cb0ec6 0x24fc3b689fd01b6) (w 0x8c42e877893fb 0xe643b584590a1a 0x1dd41ab89cb0efa 0x1d1428085050eee))) (q (q (w 0x1db44cc876913fa 0x1c3c3b388b1127e 0x210c23c48b18e22 0x1aa249fc2951087) (w 0x22c44fec77b0866 0x1164227876c9163 0x119c52f4a1788a6 0xb3c23389109457)) (q (w 0x28d60a086a8945b 0xada51dc2950ef5 0x22dc55d4a478392 0x1d6c4584a4988b2) (w 0x120c27548b18eca 0x293e11682169497 0x1dba52fc2c70ab9 0xebc1cd48b19162))))))))) (q (q (q (q (q (q (q (q (w 0x299e281877494cb 0x295c55d4a6b8ed2 0xb8e14a82e294af 0x1dea540c1cd056d) (w 0xd4c3b64a8d8a6a 0x2b0627f8776955f 0x1ddc0e385010e89 0x1d8c0708a6f0566)) (q (w 0xae416782c10d96 0x1ddc27689d695b3 0x141c27f855d0e8a 0x11dc30f88fb15b2) (w 0x23411d49d78eb6 0x8540d982a1054a 0x8ee4a980690ec6 0x14143bb885d0ee9))) (q (q (w 0x1de411d87450a02 0x15942da877b0a6a 0x156c27681e304aa 0x86c3b8870f0aba) (w 0xebc1cc423b8336 0x8ec3b44ae780ba 0x23ec16f82dd13ae 0x189c30f85df0ae6)) (q (w 0x8ee56c875b08ee 0x146a4ebc0690731 0x5c17a833d09f6 0xa40de81cb00f6) (w 0x16c1168215042e 0x275c3b483a50d06 0xaaa00bc23b073e 0x1aa403dc433052a)))) (q (q (q (w 0x285c3bd875b15b2 0xcf628287748557 0xd5c574c5010eed 0xb4c0014aeb92e2) (w 0x1b2c3b182b305aa 0x1db451380c701a6 0xb7c2ea88c112ae 0x85410c821b034a)) (q (w 0xc401b8aeb0e8a 0x1bb43b982ab067e 0x69656c875b1162 0x116436580e30ed9) (w 0xe644b842ab88ce 0x8ec00b839f0e8a 0x69401680350556 0x6964fe8478802f))) (q (q (w 0x8ee06580cf0ad5 0xaae14782c905b9 0xb2416e82550ab5 0x87410f856484ab) (w 0xb044ca8aba95b3 0x11645578a1695d7 0x444007820a955f 0x3342b2855f00a6)) (q (w 0x1104166829301a2 0x23ec16f82e104aa 0x177c2d885951182 0x16c6313861d0c3e) (w 0x6cc2d881c90e89 0x1bb43b8870f0ece 0xb043b187611162 0x1dec4fe891108ea))))) (q (q (q (q (w 0xd4c3b6833f155e 0x222415b45b18eb6 0x44404c86a88ec3 0x1d1456c855f00a6) (w 0x16c412a87610392 0xd5c3b8870f0ece 0x23ec31385950bbe 0x33406880c30c3e)) (q (w 0xcfc51380d30ec6 0xd4c3b6861d1182 0x1df43b288b10dda 0x33406885688b63) (w 0xaec14682dc93fb 0x87410f8164851b 0x2bbe12f82b6955f 0xc3884af18566))) (q (q (w 0x14d42904af38ee6 0x18ec149856c95eb 0x156c54d8551059a 0x177c47d88470556) (w 0x11d4313861f0c42 0x22c437687650266 0x107c3b8870f0a6a 0x1dd44268779063a)) (q (w 0x1ddc3be83310a06 0x1dec3b7833b09fe 0x1a0c36386a8863b 0x107c10d822d0eca) (w 0x1dec29a85070e8a 0x1ddc42687790efa 0xcc4281877509fe 0xb40b546c78676)))) (q (q (q (w 0x61c10a8a1715e6 0x12e43b784dd09b6 0x1b1c28d84f70966 0x1dd43a2877d063a) (w 0x13fc28185070eee 0xc7619b83310676 0x136e1cb80310e21 0xcc417b877310de)) (q (w 0xc7618e8769066e 0x1c4221bc20f086d 0x136c1cd44dd80d2 0x1ddc27f876909b7) (w 0x113406182a48d8f 0xfdc1f6852a942f 0x191e32386a895ef 0x141c3a2805b1331))) (q (q (w 0x26663b2876f0eb6 0x30c3b0c1c90ec1 0x1bb4441810f0ec6 0x165428387451162) (w 0x1df422c84750c4e 0x2be63b787650eb6 0x85433a81c90ec5 0x266457c80430716)) (q (w 0x116423a861d1182 0x1d6c3be88b10dda 0x1d1411687650ede 0x255c388475b8a0e) (w 0x255e3ad876d0892 0xfb41fa86c7083e 0x2be24ccc4db0ed2 0x30c226876d002e)))))) (q (q (q (q (q (w 0x2664341804b0c86 0x1da43be87650ede 0x107c1fa83ed09b6 0x10e445886ed0d8e) (w 0xc7421c4017863a 0x34c321443985f6 0x1b1e3b686ed09b7 0x11241da875b0ed9)) (q (w 0xe0400b882f083e 0xc7421c830107da 0x10c56f49998ee6 0x1db410a8595089a) (w 0x21543ad84e10c4e 0xed43b284b30266 0x146428986ed0ede 0x20bc1cf841f1162))) (q (q (w 0x140c3ba8381002e 0xc041f685070e8a 0x26643b9831d0872 0x1d6e04e86a88873) (w 0xaca4ccc22d0429 0x144410a4adf8392 0x2bf62418af695f7 0x1d8a57fc3ab0601)) (q (w 0x11e448e862710ee 0x18c34181310a1a 0x21de021876f073e 0xebc286884109d1) (w 0x2106376839d10ee 0x4c422c85b110a9 0xebc341877d0eca 0x107c3b78841073e)))) (q (q (q (w 0x1bb421c8769002e 0x2b4457f45b19162 0x1da43b98017063a 0x16c43b644398872) (w 0x14d42a644398872 0x11fc25984bd0ef6 0x1ddc27e87750ef2 0x19d426c82a68b63)) (q (w 0x145c10b44d981a6 0x8a410a44ad895a 0x12b425c890315e6 0x90c26e892b0ee6) (w 0x14bc11884d90ec6 0x14043a285b115ee 0xfb41fb84fd0eea 0x1dcc18e83ab0602))) (q (q (w 0x211c3be84590ae6 0x189c30e88c10c42 0x1a0c098839f08f2 0x1da400b876f075e) (w 0x107c21c877709fe 0x177c15c82e2895b 0x1d9431381070ef6 0x86c23c86a90296)) (q (w 0xac08d82150242 0x278c1b08035006e 0x10ec25686ed115a 0x1d14417839f083e) (w 0xfe43b783af0a02 0x13fc3b483ab0602 0xc7400b84390eee 0x1a41ce40178ee6))))) (q (q (q (q (w 0x1db4388835505c7 0x13fc3a28769002e 0x5e21c87770a02 0xeac18083ed125d) (w 0x1a41cc882f063a 0x146410a44398ee6 0x1de451984d8895b 0x230408f85a50dda)) (q (w 0x187404a857311d6 0x11642398a710c4e 0x5c181841f0efa 0x1d8c1f683f7073e) (w 0x72c0e380330eee 0x5c18a876b095a 0xc043b7876d00d2 0x11ce3b9831d0756))) (q (q (w 0x13664da81910431 0x13f43bb84dd8396 0x1a41cc84730eea 0x221c4e944398872) (w 0x1d9445886ed0ede 0xd420f8215045a 0x10e41aa876d006e 0x2bb43bb443980d2)) (q (w 0x404090864688e7 0x181c4928a930d96 0x2b443b685a5077a 0xc043be83f507f2) (w 0x13a424184f50ef2 0xc0c18e877315ae 0xb4021877706ae 0x11cc03386ed004e)))) (q (q (q (w 0x5c3ba83150ed6 0x10e43a285010a0a 0x1ddc1ab8ad5083e 0x11ce21c87450a02) (w 0x11e22d8c8b10dd9 0x1694475861d146a 0xc0c20f8afd0ef2 0x2b443b68775002e)) (q (w 0xeac3b786830602 0x1dac239839f075e 0x14143bb8775062a 0x1dcc21c87450a02) (w 0x27fa21cc017063a 0x10e438844738a3a 0x191e42d86a88873 0x862420c4d10ab1))) (q (q (w 0x1bb242dc2171126 0xacc06180dd0c86 0xb3c3b186cb0392 0x177c16f8abb0572) (w 0xe940a284790c4e 0x86c11687650d06 0x1db422c855690ef 0x30c30f844d11f6)) (q (w 0x224e1d2864308f2 0x14d444989570d05 0x1bb43b287790266 0x146c45884ed15fa) (w 0x1ddc20f877d10ee 0x1d14281877509fe 0x1dec21c87690a0e 0xc7418083ed07ea))))))) (q (q (q (q (q (q (w 0x14d432348938ee6 0x1ddc20f8afd0ef2 0x1dec281877509fe 0x1da43b9831d0602) (w 0x107c42a88510872 0x224c3b2839f0efa 0x224e0c384b48c8f 0x16a2323c6470b61)) (q (w 0x1de409688ad8582 0x22443768765117e 0x1d8c20886a91162 0x12ac10981c913d2) (w 0x1df43238877095e 0xc7420f87730602 0x1dd427f8777002e 0x1da428387450a06))) (q (q (w 0x2be218ec77b0872 0x85c3b681cb0086 0x12bc2558ab709ca 0x1d1428187750a36) (w 0x13fc3bb84f50a0e 0x104443b877c8823 0x13fc3bb85070e8a 0x22c422486c68823)) (q (w 0xec448e86830ec6 0x1034208882f06e6 0x1dcc18e84f513c2 0x13fc3bb8017083e) (w 0x10e43b485070e8a 0x1ac1cd40178ede 0x10461f683d2863b 0x10f221cc8eb0c95)))) (q (q (q (w 0x191e23a84ab9186 0x192e22189270805 0x13ac272837706b9 0x1b1e0d5819086bb) (w 0xfa3a2c1870425 0xfe080810303e6 0x43a081c9cd0e21 0x5ec10c41f3818e)) (q (w 0x224609d86c490ef 0x22fe18083f50899 0xe74417802d0895 0x25b2461c355072e) (w 0xeb41cb4903859e 0x12f40bd898a9257 0x1ada4abc4b30976 0x275445f49d38136))) (q (q (w 0x107420b8331117f 0x278612f82d693ab 0x9d415b49e983de 0x23741704a338432) (w 0x113c1f78ac491bb 0x2a4e1978a3588a2 0x14c42958261048d 0x25964b2839a958b)) (q (w 0x2b5610c803310b5 0x14c2436c86d0735 0x2bde1e8852b04c2 0xf4457b82470a61) (w 0x2be60e3863495ef 0x86257fc18b04f5 0x1362580c15902ae 0xe6c1cc8315006e))))) (q (q (q (q (w 0x237614288dc9607 0x6324fcc06713f1 0x2c1625984bb0356 0x4e615f813905bd) (w 0x2c1e11083af0d21 0x138a584c37d08dd 0x12ea38ec4eb0e3a 0x2a4c1cc4b0b862a)) (q (w 0xc545824a93873a 0x69c1258278961b 0x63e558818f02de 0x1492587c50d09d1) (w 0x8dc292496392c6 0x2c4e27684e89623 0x202258ac23704d5 0x2c5e2498495159e))) (q (q (w 0xc544e5886d1449 0xfb4206886e90db 0x12e618a84b8881b 0x106a07ec0fd0071) (w 0x9aa199c33b0666 0x22fa58cc5d511aa 0x22fe20e84170626 0x2aea58dc3130835)) (q (w 0x6cc5894b1d8442 0x2c7e1aa8a929627 0x2a141ea83ef089d 0x2b961cf8ae49643) (w 0xf524bac9750ab1 0x6043fe4b2387de 0x2c9629a87f68303 0x13aa593c0db0235)))) (q (q (q (w 0x19ea594c4e506ee 0x1a2a026c04d00ae 0x13602686f50092 0x101a0c0c1810edd) (w 0x4c43434b2b815a 0x1b4a596c7a10de2 0x2cbe3c186f5018a 0x1392598c46708e9)) (q (w 0x2b45044b3389ee 0x20440018628966b 0x2ce607582b6966f 0xc0ac81570425) (w 0x2cf62128a289677 0x854109802d02ad 0x2d0607382b2967f 0x186a5a1cb3f0565))) (q (q (w 0x153a5a2c6ff0006 0x71c38c497592ea 0x1e940018718968f 0x2d2e1148b3e9693) (w 0x2d3629683f10e19 0x15425a7c06502d5 0x39c38c4add95ba 0x2d4e1dc831696a3)) (q (w 0x12d25aac4830975 0x98c1574b578906 0x6b40d3821296b3 0x2cf61de8b3c96b7) (w 0xaca5aec3ef07a5 0x2d625afc1bb1366 0x116c3724b5984ba 0x39c3964b6188b2)))))) (q (q (q (q (q (w 0x10cc3504b638f12 0x10cc35a4b658dc6 0x1940024b678fea 0x14d456e4b6980be) (w 0x2db6058891296d7 0x244a5b7c4591451 0x52a5b8c0b100b2 0x3ac1594b73820e)) (q (w 0x1b5c23387f696eb 0x26ec3e84b6196c2 0x46c01782b296ef 0x213c2c54b7981ce) (w 0x2de65bc8604909f 0xd725bdc0311391 0x724275435d8392 0x276629989d896fb))) (q (q (w 0x2dfe17c849514f5 0xb6a4aecb6112b9 0x8a45a24b199632 0x62c3804b818456) (w 0x2e0e28084fd00f2 0x138a0dfc1bf1665 0x1a8a5c2c4e5006e 0xbc0ea4b878866)) (q (w 0x5b45ad8b89842e 0xc025c5c1ad034e 0x10c10a4b8d87e2 0x3be01a80ee971f) (w 0xc025c8c1430d45 0x39422643b38766 0x2e5622c86f89727 0x2e5e36281370d45)))) (q (q (q (w 0xcee19d83311099 0x186a5ccc189048d 0xd2442e837b15ae 0x4840804b9b8906) (w 0x187432484750d8a 0x100c30688eb0ae6 0x1c2437d8459084a 0x294401980290dde)) (q (w 0x1be430d835709d6 0x1bdc1db83cf07e6 0x120c1f882310dd2 0x131c5cc84b4973b) (w 0x13ac0f68a51168a 0x186a5ccc48310ba 0x14ac2a28b9906ae 0x2e6c18083f1173a))) (q (q (w 0x1bfc18a83110e0e 0x28fa5ccc3030906 0x141c3754a3f830e 0x2e7601b861a9737) (w 0x186a5cfc9f10601 0xc4c53a83d306b2 0x2e8624186ff05ee 0x2e8e2418b331689)) (q (w 0x131c25a81871735 0xf3429585451746 0x2ca45d08301062e 0x1bd424186ff173a) (w 0x2d3413c45459732 0x1bd40e58b9a973b 0x120c5cc854509d6 0x19fe215867e8a8b))))) (q (q (q (q (w 0xc022a2c5450c35 0x9041f884f5098a 0x71442e8b05168a 0x6ac37f80370396) (w 0x151442684830976 0xfc42a341c58c36 0x142c4264b998a5a 0x120c0e284e50a8a)) (q (w 0x15161a98398838b 0x200a43ec42510f9 0x2e6e43e86c1084e 0x55a432c8650fb1) (w 0x21943f24ba181d2 0x109c35e4ba39736 0x109c4004ba58ffe 0xbc1094ba78d7e))) (q (q (w 0x92e12582769753 0x8460d980430421 0x226a581c0691605 0x2ea410b489b8396) (w 0x2eae0e287049753 0x85a5d6c0a10d45 0x12b20d5c1af0356 0x20c2256c9cd0066)) (q (w 0x2b0a5d7c2f506c2 0x1944a841238246 0x2b0e0e3888892a3 0x17d25d8c2b10566) (w 0x51437d45f58b5a 0x1da2443c8870cf6 0x1d6c3b54bb380ae 0xafc09e88c88eb7)))) (q (q (q (w 0x104620784109193 0x22aa2cbc0630b2d 0x221c5964bb58162 0x219643e8864965b) (w 0x29d2244c4930911 0xba41e3487d929e 0x15062488540878f 0x16ca53ac427157d)) (q (w 0x4f451645b385ce 0x19962468664945b 0x1aaa03dc14300f5 0x114c2264abf8136) (w 0x2ee618b884c976f 0x1b1a5ddc3531525 0xe9434f44af895e 0xe9436946c78faa))) (q (q (w 0x284c3d04bbd8cf2 0x1f541858820977f 0x2f0e12f82789783 0xc6a18cc3190835) (w 0xdc43a431b975e 0xc0c19f864a975f 0x4dc367464b8732 0x2f1e0198b3e978b)) (q (w 0x121a5e4c065164d 0xdc0e74bcb8a52 0x186a0e7c4e509c6 0xb1c56d4bcd80d2) (w 0x2054001873e979f 0x2d4e5a984ba97a3 0x1f9a5e9c35710e9 0x52a5eac7e30a6a)))))))) (q (q (q (q (q (q (q (w 0x11643d74bd781b6 0x2f6e0e48b4297b3 0x2f7610b8ba900dd 0xe6a27dc37709f5) (w 0x1ba242c217090a 0x9145a64bdf805a 0x2f8e21586a297c3 0x205440885351031)) (q (w 0x232c29a8b369033 0x206640c80030e7e 0x2f96249800302b9 0x3c25f3c23f0cad) (w 0x14aa5f4c2b3006a 0xd5c2754beb87a2 0x2fbe1ac8a8497db 0xadc15982d517cd))) (q (q (w 0xb4c11f82ac97e3 0x107419889ce855b 0xae4157441d882e 0x10ac2c549cf8462) (w 0x12de18184b697e7 0x26ce15b802d1365 0xaba156c0e10559 0x62c13b49b39366)) (q (w 0x2ede1db8bb697eb 0x2fde01780370731 0x9e413d818917cd 0x10fc4ec855a97f3) (w 0x1c140e2870293b3 0x10ac050898a97f7 0x2c457f498b8516 0x2ffe11b826c97fb)))) (q (q (q (w 0x2d6e5ac8b5b17c9 0x272253eca7d1461 0xa9a600c033006e 0x112406183b712c6) (w 0x6844674963889e 0x203400186368343 0x1f2c0018720919f 0x1414280881a9807)) (q (w 0x301e06286d6980b 0x301a604c64f0b1d 0x6cc1094c0781a6 0x26c3594c0b82f6) (w 0xc3964c0d815a 0x4ec09b8676981f 0x32406986c48277 0x304e06386cc9823))) (q (q (w 0x1aac377809d0f09 0x1d6e606875a982b 0x1892606c7fb181d 0x2752607c8090006) (w 0x88416f49d587a2 0x3066056826e982f 0x7342758bcb056d 0x1ada5e5ca8501da)) (q (w 0xebc28d4c1b8256 0xa1409582dc983b 0x308628784e4983f 0xa8415180210371) (w 0x309660d87a09847 0x1f3a588c3bd1621 0x14ba613c5070a02 0x17c4cc4c29848a))))) (q (q (q (q (w 0x276e0b989da9857 0x24fa082c4530209 0x1acc3ec87e51746 0x34c024810e927f) (w 0x121426f8c1c985b 0xebc03182150732 0x14cc2968bd4890b 0x1ac08e44df8462)) (q (w 0x14d429f8aca983b 0xb045ed87849597 0x30be3ce87e70572 0x156c2ae81e31595) (w 0x198c2ef8a9e9863 0x130414985530d66 0x30bc3ce87d90fca 0x118c2f54c338436))) (q (q (w 0x23ec0b28c31186b 0x196c14783a70752 0x2b2c2a688d9077e 0x121434681450446) (w 0x1f6c3d9894b093a 0x1f643f2849b0e46 0x86c617879d0fce 0x1f84282874f1866)) (q (w 0x30c614a8a9e877f 0x15721dfcba3077d 0x18b42f5846509e2 0x10b429a8acb02aa) (w 0xd4c3eb41558862 0x13b422c84e31867 0x30e62ac855b186f 0xd4c275889f089d)))) (q (q (q (w 0x244422984590fae 0x1b54242868d028a 0x1f9c3ec879d145a 0x252a242c94b185e) (w 0x5144e287d706a6 0x72434684e30f0a 0x1214610822d0a1e 0x1f8424d847b1746)) (q (w 0xefc3ce87e70fb2 0x2354044826e877f 0xb6c58c85d5047a 0x8c41268b988113) (w 0x2552242cb190112 0x30c4359489f8592 0x30ee3ec87e512ab 0xefe1df85050e9d))) (q (q (w 0x21262a9884905b5 0x1e140e48c211685 0x2de261ec2b90582 0x28c45ea4b7981ba) (w 0x2de436a4c3f8a66 0x484099813d0dee 0x1e1416d82e10572 0x263e4c78b79912a)) (q (w 0x2aea1dfc4fd077d 0x289c6194c4192f2 0x119423185ec9867 0x31161ac84ea9887) (w 0x2e640ab81cd1431 0x2f8451882451552 0x290e2188a429553 0x17aa61ac4651869)))))) (q (q (q (q (q (w 0x15742ad836d0a7a 0x25e45218c3508ee 0x1f643ed87b30b3e 0x30dc2ac4c478582) (w 0x16da61bc53515b6 0x15b43b581950482 0x8140da8b33111e 0x14b411882a10366)) (q (w 0x1c8c3ed85330a7e 0x30dc3f18c390582 0x1f9462385070f86 0x23542e388fb1166) (w 0x11ec2ea85d70bba 0x17a4317862d0fc2 0xb043ec83bf08fa 0x1e143ec8c41032b))) (q (q (w 0x2f5429a84849883 0x62c2ac876b11e6 0x84c3f284ed02f6 0x11ec0e484e51842) (w 0x18bc2dd87e10fbe 0x310414c83bf08fa 0x55425e8848890b 0x2240bd817d096a)) (q (w 0x14fc61f876b11e6 0x11ec39187db0f66 0x11f431785bb0fbe 0x310414c87d9077e) (w 0x30e43f284850e9e 0x141c3e187e5186e 0x1d3c3ec87e108f6 0x5562eb88fb090a)))) (q (q (q (w 0x224180817b0771 0x14ac3b588f3079e 0x1f74299853f187e 0xa641df87df08f6) (w 0x1542044c7e50fc6 0x223a242c7e51746 0x14b43b5823102fa 0x12142998bd5187e)) (q (w 0x175446a87e50526 0x30f43a785d9108e 0x15b43f08c4108f6 0x11f431787db059a) (w 0x5541648723077e 0x15b414886b282ab 0x2de416f82c9059a 0x5544bc87230fb6))) (q (q (w 0xefc23e862f0fb2 0x15745218c3482ab 0x72427284ed0b3e 0x11ec3ed87b30e9e) (w 0x11f42f4862d0fc2 0x130a242c7e5077e 0xa3c46c854f0862 0x87c10e8ad91596)) (q (w 0x18cc39187db090a 0x23ec1df847d0bc2 0x22cc2ec88470bae 0x1f644bc87e50bba) (w 0x6560ca878502aa 0x30bc1648ad90e9d 0x1f8439187db032a 0x86c1df847d0bc2))))) (q (q (q (q (w 0xb0461d419582aa 0x23ca2cfc195090b 0x30bc10982dd0316 0xaac56c874f0392) (w 0x1e143ec87e512f2 0x1c8c3ed81950b3e 0x11f42f087e10fbe 0x5560aa821b077e)) (q (w 0x133415084df0ab1 0x171c160847b09ae 0x17543f285d711f6 0xd1c044419582aa) (w 0x18bc072844f0b76 0x119c0bc87d70daa 0x157429a845308b2 0x13fc26687c30ab2))) (q (q (w 0x175c47d83bf0fb2 0x6543c281550fca 0x2f54444852c8113 0x1d3c2ac89530a66) (w 0x13fc28084cd0f86 0x23ec23d80890436 0x1e140aa87e50bae 0x3945cf4089832a)) (q (w 0x5ec3eb83630772 0x10c4447843d0bd6 0x11d411883b70c5a 0x14b429581790ed6) (w 0x14d429e8c3f0aaa 0x1f6c3d9853317aa 0xefc3ef847b0fba 0x5e64bc82cf0daa)))) (q (q (q (w 0xd1e22783551155 0x114c22c87d701ca 0x13343e181790aae 0x23543ec84ff09aa) (w 0x22cc2eb88fb1182 0x5542ea87e50bba 0xb3c36a81950f0a 0x12143c240898112)) (q (w 0x2ea445541798112 0x22461d41958316 0x1f944c787d886c7 0x71c45540898112) (w 0x1d3a242cb43077f 0x86c24284d58a02 0x5e41b182b90112 0x6cc5f6408982aa))) (q (q (w 0x14b411882a11156 0x5e6007818282ab 0x1bda044c0890fcd 0x2243ce43638eb6) (w 0x135e0e389b28113 0x2a0a26fc08f078d 0x5bc123459f81ca 0x18ce1db85208b77)) (q (w 0x1c8e43d806902b9 0x1b522d0c1cb0b41 0x116423387d70b3e 0x6cc153484988a6) (w 0xacc0618c32931f 0x9f2270c33f09c2 0x243c0ae49b3812a 0x2a0e12282df0572))))))) (q (q (q (q (q (q (w 0x23ca391c18b0e45 0x2a0e3ce82e11506 0x852565c05f0235 0x2fb64d38b9f8396) (w 0x8524edc9db03a9 0x30de0e58c3380d2 0x17fc3e18a4305e5 0x118c3eb83c510ce)) (q (w 0x244229845908ca 0x1484291855b076e 0x1f6c3d987e317aa 0x1f943f387d90112) (w 0x30ee5c288aa9873 0x143c61fcbed1155 0xf1c21e4c3b9876 0x3541b6842d0862))) (q (q (w 0x2bac52489c508b2 0xcfc1a981b30fae 0x1f6c27684e309ca 0x175446087e50fb2) (w 0xf1e3ce87e71576 0x5562ac853302a9 0x1bdc11889b31149 0x6cc021806b0542)) (q (w 0x171c1608213042e 0x25e43f38abb0baa 0x154a4d9c79d0fb2 0x90413b827f10ca) (w 0x26cc11582290b6e 0x2aec2ec88470fca 0x1e743ec89790fce 0x1ace03d86b29883)))) (q (q (q (w 0x13b4623c89b1155 0x1464107839a9893 0x5ec25483031892 0x1f7c31880891882) (w 0x30e461d84831296 0x175c47d85dd1166 0xb0455d85d512ce 0x1e743ec89790fce)) (q (w 0x9f45da80b48953 0x8ac11485b70482 0x156a318c5a11366 0x1f5c4e284590a92) (w 0x312428c820f0a8a 0x252c3f284a90c62 0x22cc61c8c3b0906 0x259c2eb88fb0bba))) (q (q (w 0x1f9c1608abb0baa 0x12a63ce87d912f2 0x6422a4c5a11155 0x12a42a48c470456) (w 0x30ec241894b09da 0x23ec2ee88b31872 0x2aec2ea89670bae 0x1f644bc87e70582)) (q (w 0x38c45544a98f3a 0x1f5c36a8353089e 0x1574229845908ce 0x30ec241894b0952) (w 0x259c47d88b31872 0x2aec2ea85d70bba 0x1f644bc87e70582 0x137c21e44a98f3a))))) (q (q (q (q (w 0xcfc1a987d7144e 0x1f6c276836d09d2 0x247226fc7e70fb2 0xae461784e10a1e) (w 0x10b421884df0aba 0x252c424847508ee 0x1f644bc87e50fce 0x2f2a26fc1c90f3a)) (q (w 0x22cc26f44e186b2 0x175c2ee88c111f6 0x25e42418a830baa 0x12a43c2879d0fb2) (w 0x308461f44df8a3a 0x12a43c281c909be 0x259c54582ae89bf 0x2de44b685d50572))) (q (q (w 0x224424872311e6 0x7243ce87d912f2 0x1f945ea84a90f0a 0x137c24387e70fc6) (w 0x223c4e78c388a93 0x23544b388fb1166 0x2de42ea85d70bba 0x5ec0c5876b11e6)) (q (w 0x1e743ec89790fca 0x137c25487850392 0xe9449f45a18fce 0x1684109822d0d1a) (w 0x25e424385490f86 0x1e140e4879d0fb2 0x175a2a4c4df0952 0xb7c27685a1951e)))) (q (q (q (w 0x2f542a48c3d09ca 0x12a43c281c909be 0x1e743f387d912f2 0x14143ef44a98fca) (w 0x12a43a7848309bf 0x171c47d81548a93 0x2aec1e385d50bae 0x1f9c3ce82c10a3a)) (q (w 0x5563ce87d912f2 0x5541e3c5070f85 0x5562a484a90e9e 0x137e25484df0e9d) (w 0xee41808a5107e1 0x2e640b7818c8c63 0x18c40bd826b0462 0x22245cc418d9552))) (q (q (w 0x142c556816f0c63 0xe7c56b818d09ca 0x1f7455a884908ee 0x23543b589790952) (w 0x2de42ee88b30baa 0x5543c28aa911e6 0x1f9c3ec879d0a92 0x12a43a783c709be)) (q (w 0x23ec4598c3882ab 0x17542eb85dd12ce 0x1e741608abb031b 0x1e743ec89790fce) (w 0x29bc45543c782aa 0xae426fc2cf0daa 0x141c3e188490eae 0x1f8c1e3878512f2)))))) (q (q (q (q (w 0x1f64254874f02aa 0x5563f2879d0fce 0xf1e3f084fd0fbd 0xdc4eb44a982aa) (w 0x25e423b839f1156 0x1f5a285c79d0fb2 0x142c2298459068e 0xa9406187e70fb2)) (q (w 0x1f9c3ce82c10366 0x12c428c839a868f 0x2e32285c219042a 0x2c64188834b0462) (w 0x1dac47984b313ae 0x142c0bd85150a32 0x1a410c82151266 0x171c45983471156))) (q (q (w 0x25e455d85d50bba 0x1e7416087d90fba 0xd2e3c284a90fce 0x134422680c315d5) (w 0x14842ac87d7076e 0x259c47d845308b2 0x2f542ea85d70eae 0x25e41a58abb0fc6)) (q (w 0x140427f874f0f86 0x1f6404487850582 0x5543f087e50f3a 0x1a4455434b8fce) (w 0xada1dfc3bf0a16 0x8a425685b70486 0x22ac4a981c700d2 0x13fc3e183bf147e)))) (q (w 0x12a41a581550fc2 0xefe0aa87e109aa 0x12a60aa84fd0fc1 0x71c03484ad056d) (w 0x22429182311156 0x1f945ea87e30696 0x3bf877e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(1,1026919682631073931),(2,9664806928),(8,846849518089030855946956030024),(11,14564114486),(17,1282437145588709876344517400990511179273355296),(31,544755278406032920444406988938),(38,927828394320977935),(60,1425454),(61,4464548965583463874585),(68,14362107990),(69,133055538471123),(119,914332989542072475),(123,1666430276136091730),(126,547230554390646771201988477067),(127,995399433578709153),(129,936862534161621046),(130,6936696433977169379421),(145,10551785325185745502233),(156,11806208973588706598929),(157,79171347030045),(166,1130531),(170,129206978265136),(171,1368202),(172,1400970),(173,102266997989527),(174,1859722),(178,14905419600110310195234),(179,1384586),(180,1417354),(181,1482890),(188,10847144907794660253719),(192,1035927976296177703),(193,10847144907794660253702),(198,97025226306669232641245216),(199,8929260061856581927062),(200,126456052383911),(201,12987052816778589241376),(202,8523359632991196667990),(208,16617053857906804222971016431100248073),(209,1715924790516842528),(210,12987327536355388866592),(212,15705358563),(213,128104850071694),(220,10994736874783114616842),(223,129207784300717),(226,1094503917570736158),(231,8707921672960638042284),(232,1053944579064430763),(233,1053937981860438154),(234,1053944578930204810),(249,10551947455322220896270),(264,792729752825061391),(275,247603725700719154157431570448),(285,123615100291544634567647238),(286,11289920815357093109778),(291,102266796671155),(292,133053122248883),(293,8929061902373466046630),(297,37783211944482009621430304),(298,114859759342597481028821024),(300,517249969341432039186687935647780430217282),(313,1418702609883955260),(326,11806208973589042167833),(341,11806479223652350337056),(342,6899906541816393212043),(369,932356186829086859),(375,113808983597127),(376,932332544376094766),(377,14794739153262386675778),(390,12027736546106405347334),(396,8486475169637231820950),(397,579425459663930110100766834826),(398,936862535235526815),(409,128107534688406),(410,1540314091594899538),(412,127007620407462),(413,1094503917571219657),(414,126456051449903),(417,104576031414278396255133725),(418,12175328513094859710474),(419,871604696229886266808495423547),(421,117660227125296),(424,14905428604010761609222),(430,71032730812578761746538634),(431,70730278001249820706291850),(433,963870386419318807),(442,73450951463264434129682638),(473,1026937277300441233),(476,127008761258150),(479,13651554498676523712560),(480,12618090908207934595091),(482,12470404365078758055954),(483,128658297241686),(484,12470512453668838203410),(504,133605831123122),(510,1697892797673570336),(518,8412692696942356586638),(520,119861331779735),(522,963220717485135060304172531784),(526,8412710711340798935190),(539,100067437764751),(540,1544801199621603384),(564,2028478672963555933725056765018140),(565,1026942225773822109),(566,2150183021712667094620374800023562),(569,124807925784691),(574,194620672491619),(575,16242262243),(576,1621353595046060072),(578,7896053243093783535702),(579,16242229475),(580,1090000867430719627),(594,13651113095330674655303),(596,117654657089584),(597,1589821252104241226),(598,932341340536160395),(599,128106460790951),(603,1040455769877454919),(604,1044962121573064870),(609,1621353597059530792),(612,128108541313192),(618,117659421990998),(619,842270998598623371),(620,1035927981598785678),(621,29319808829436374502596625),(622,8671005642625087815819),(623,581896502932296125433793486909),(624,1058472370967634059),(633,1639370194860736556),(636,1044948926762188973),(637,130307833028780),(644,1819512530419695662),(667,13872496542212319518776),(672,297140974714950986839901093940),(673,13724936101522781667380),(674,1058466322915647630),(675,16443408564),(687,14351864145614343323654),(688,13651153631026661179442),(689,1067478470241165512),(690,14315123789751604543522),(691,2312442300355490579888528234397714),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(695,3449143),(696,3514655),(697,3547451),(698,37783212025546802511446066),(700,3481873),(703,3350805),(705,3449113),(706,3514649),(707,3547417),(709,12618090910408166268950),(713,2810177),(714,3547423),(715,113809185431598),(716,14647165183078376472610),(717,14794739135668052885538),(718,14499591248083033849922),(719,8670960626971927077021),(720,1445724207648178236),(721,3186983),(722,12618090910408166268998),(724,309521584070535900715876286496),(726,3350827),(727,3383599),(728,12214255646),(729,262473514573395310948597170186),(730,3186995),(731,963869287847886934),(732,11326598117525976858630),(733,102266796662953),(734,1589839395724034140),(736,1896046233139855382),(738,3547447),(739,3383611),(740,3416379),(744,1062978719844098255),(745,1130563),(751,3547457),(752,3187043),(753,2028448957264014187361744988487686),(754,3187015),(755,29319845722928921511723030),(756,3252579),(757,14942313105852063088706),(758,15052993570294320398402),(759,16443408573),(761,12618009843415447429145),(762,2711851),(763,3383631),(764,3481935),(766,3187027),(768,8929066404873313271962),(770,103366643630218),(772,1711502556964552764),(773,3514711),(775,2842945),(776,1418702609883824188),(778,3514715),(780,1044962122311065775),(781,10604331038),(785,1040450275608510671),(786,15436169318),(788,16241475698),(789,10470113308),(792,133605830852746),(793,1666447868389384290),(794,1089973926376063130),(795,15704604778),(799,269902968788159846498022473772),(801,3579064710499651502097),(802,118211393175753),(803,29319845736440270149992480),(804,11585118278274758623261),(805,4219253764885110406635521900691482),(806,3416435),(807,3449203),(811,1026919683100868776),(814,36574286084320138514137113),(815,11806208973589243494429),(818,2454431560583041301546289728946210),(819,8633918497494601515146),(821,8486475169637500305608),(822,10551929453568162258970),(826,12765561280205473407007),(831,4464634531228745654297),(832,27808651550416138681237526),(850,1130520),(857,64681995898348245719982140),(867,927820696397815889),(884,133605831188693),(901,101167352037427),(902,16443408569),(904,12214943798),(906,12483379258),(908,1130560),(910,8670987639222433071242),(912,13825556558),(914,14315123807345938333762),(916,14630862938),(918,1130592),(919,1876106),(921,70730683825120790760251596),(923,16926990841650492131713038),(925,8296213655892576140887563882840074),(927,1130616),(929,98967590600828),(930,1040428282691272873),(931,1950089428668301334),(937,37783211994024354570240032),(938,1777869),(941,117659958239255),(944,1058448728514576522),(1036,1089970077414260853),(1047,125359158403281),(1048,113813011112078),(1049,3383583),(1050,2629919),(1051,1445673074652561430),(1052,15435874393),(1053,11437373169657520209951),(1054,1292568831210160160),(1055,10551947470165694996502),(1056,14020088509751536091179),(1057,29319698112935438443741216),(1058,1292568830941724704),(1059,3449209),(1060,581896503633272400235494875222),(1061,837722313356206107),(1062,1094503917638443206),(1063,284755528881373903497283764246),(1064,3088737),(1065,36574286124865180886564896),(1066,12986944725439260139551),(1067,2892063),(1068,3088695),(1069,8633913992245169733770),(1070,1094504467595583690),(1071,113810124955694),(1072,36574286084320138245832736),(1073,8486326530506415726742),(1074,14362288217),(1075,1058466873409683663),(1076,100615380738099),(1077,1094495670428688586),(1078,8523422700980246069390),(1079,8412692695292820635790),(1080,1053908840372248633),(1081,8412670174545636294795),(1082,1035945575932575886),(1083,96218677100583),(1084,129758144512043),(1085,1058448728514674830),(1086,133605831114962),(1087,1094478076094898346),(1088,86441553801713007995387935),(1089,10551947470165694996494),(1090,1040440377856114857),(1091,86871082803233),(1092,1466506),(1093,282280554205729115229634494482),(1094,968374535870169230),(1095,11437526296992653131814),(1096,5829873742162616893457),(1097,1044962122311000233),(1098,11806479192865622130736),(1099,1058442130840871051),(1100,8412710711340798976150),(1101,1062978716488294539),(1102,10551974489564368805902),(1103,123617277192009961460531234),(1104,2629947),(1105,309514328670813196232205615135),(1106,19647258394216945615552526),(1107,37782916796570231252451357),(1108,932341340871843994),(1109,14362427478),(1110,309521584070535900715809177632),(1111,87420771991598),(1112,12215115830),(1113,3514721),(1114,2892097),(1115,1445708812874547232),(1116,1292586425543950368),(1117,3121473),(1118,1058456974851915918),(1119,69823878784448976383066262),(1120,3383643),(1121,68916852369334729495330955),(1122,2580767),(1123,86322065391674),(1124,29319845686888028321480733),(1125,1130620),(1126,837756952402681914),(1127,1053941280395296874),(1128,1040449725382910154),(1129,87420771762254),(1130,3383607),(1131,36574286156372784414244886),(1132,36574286084320138514333728),(1133,2629943),(1134,19647073926779507122053142),(1135,1414228693312036890),(1136,2810167),(1137,1292563883072208918),(1138,3449175),(1139,2810143),(1140,26599578080272879938953242),(1141,3383639),(1142,3088727),(1143,2547999),(1144,1292563332980850710),(1145,117659958689849),(1146,1040432131183337622),(1147,117659958714422),(1148,2892119),(1149,3416445),(1150,12214599737),(1151,932333094467485835),(1152,932341891634380959),(1153,37783211921949165929889821),(1154,1860035030454681622),(1155,990912328437547147),(1156,788217906391629963),(1157,133606032556210),(1158,16309330098),(1159,103366643826827),(1160,29319845722916825407553568),(1161,12282151050),(1162,1058448728581857446),(1163,788217356300238987),(1164,842269348257251467),(1165,932356186828955787),(1167,932341340804694166),(1168,18136064257745605194104854),(1169,1094504467595583658),(1170,3416411),(1171,2842967),(1172,1094503917571162290),(1173,113813011112134),(1174,7674777888649368551568),(1175,990912328639307915),(1176,1044962120432017583),(1177,1040432130981970062),(1178,64685206127272410331078795),(1179,126457662914590),(1180,8929260079443331440723),(1181,128656686170142),(1182,85766269542459),(1184,1053928081825734717),(1185,13824950319),(1186,13825851456),(1187,19647110820264355939139598),(1188,128656686366774),(1189,126458200178774),(1190,981870487116439579),(1191,16309330130),(1192,842269899086880907),(1193,932347939015483531),(1194,96721961320622768662257724),(1195,571996609764109550677930729494),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1201,544759813427198308464242081834),(1202,70730204160228680669446282),(1203,3383667),(1204,3039553),(1205,8634062630277010899082),(1206,37783211921949166198521888),(1207,3039543),(1208,113261911916591),(1209,102816753819802),(1210,37783396497499936803749944),(1211,19647258443769736931311642),(1212,963823652343128097),(1213,720663361889640587),(1214,2028404384168011861222355525255174),(1215,1693481561117065272),(1216,13872496542762679066649),(1217,86869271273502),(1218,1400686012351053880),(1219,66526896463929),(1220,128649974456375),(1221,4464580488031405129753),(1222,262466865186225991416331452422),(1223,1414224295198343194),(1224,121510196510876),(1225,4362543159),(1226,1445688469694529562),(1227,837765196256469035),(1228,96218677125262),(1229,6863008486290155315225),(1230,125358554357967),(1231,87421510336535),(1232,3121467),(1233,129207784136843),(1234,1441204661075181600),(1235,129207784038539),(1236,1589837195895308344),(1237,96216797241383),(1238,1058448728581857422),(1239,711635265403674654),(1240,13651108582383788974135),(1242,96218677321870),(1243,11585073225236054728730),(1244,29319845686869884500394006),(1245,927808051544481870),(1246,262474119589653374185372729350),(1247,1058466323049865370),(1248,1396207697464320022),(1249,35188197744665),(1250,309514329630174497402702397472),(1251,1035946125889749142),(1252,1094495120404332698),(1253,1040449725315760270),(1254,114363102093451),(1256,936862535503962271),(1257,52780249374743),(1258,8966144560948835467414),(1259,936862535503962251),(1260,7708172377343631389729685710012442),(1261,1053944579802620042),(1262,13872496542762007986201),(1263,113643639274792352479641625),(1264,103915862720668),(1265,932356186829086879),(1266,1094477526070509718),(1267,1094477526070542490),(1268,103915862761628),(1269,932333094467453067),(1270,1094495120471548054),(1271,127000640020519),(1272,1094498968963555482),(1273,1058466322915647686),(1274,1292586425544015904),(1275,29319845722898681519357974),(1276,932353985255563403),(1277,10551929440923711389721),(1278,122407096840658888262115334),(1279,133056142303399),(1280,2842911),(1281,309504657042854804172140847118),(1282,1292566082363932698),(1283,8634067138824709456076),(1284,16926990841650492131688462),(1285,11806479192865420607517),(1286,986391685037965471),(1287,13356040329),(1288,1544788004408262688),(1289,29319698144468883111936022),(1290,27808651491856696322809878),(1291,94908794393544593559216170),(1292,134702725243050),(1293,29319698112917294823981078),(1294,29319698112917294823981070),(1295,309521584070549411513952895005),(1296,10551803340134145040406),(1297,564565645462391544464620978314),(1298,1040449725517127830),(1299,12765709902292852490266),(1300,29319845736440270149648410),(1301,37782510927659966457446429),(1302,4612122915974116933661),(1303,936862535235395729),(1304,1099011914909311159),(1305,56524034363538295227605134),(1306,8412701700842472407194),(1307,1292563883072307222),(1308,26599578134303431016497166),(1309,819690870134980633),(1310,8966176068551893532811),(1311,127008761045161),(1312,127008761110697),(1313,12987052816778052313120),(1314,1044962121573015718),(1315,1058448728716075162),(1316,309514329630138468605683433504),(1317,1094503917571096746),(1318,914334090999840907),(1319,96218408689806),(1321,13318999627365622546498),(1322,932332544376094859),(1323,309517654212968340240143351840),(1324,269902968788159846498022473789),(1325,1765468785135386664),(1326,2515308503280075497729613917339700),(1327,14020088505352482938909),(1328,117659421843502),(1329,259998239548003133278107533346),(1330,113812742217870),(1331,126456051654710),(1332,846779545692643467),(1333,126457663111222),(1334,29319845686869884500393998),(1335,1058449279075721355),(1336,29319845722928921377816598),(1337,73450729886136926427529384),(1338,3579060207452397232153),(1339,8966176092744169717970),(1340,1044962122311065769),(1341,8560329705974331457736),(1342,73450582312183786861117594),(1343,968390482211700934),(1344,1058448728715903115),(1346,986403780672577675),(1347,269902967976462551764787347462),(1348,846853145309220565352855535686),(1350,819723859510845494),(1352,118761685434451),(1353,8412701699742960402574),(1354,3039579),(1355,777500098112323837167787278395),(1356,1589819052812550214),(1357,113652309244507546731610184),(1358,103367400792108542938767439),(1359,11806353092076122865689),(1360,1540347076943732806),(1361,1783485382936592428),(1362,1094503917571203273),(1363,1058466873409224843),(1364,1094503917235429559),(1365,1058466873409249419),(1366,8560329705972183711912),(1367,122105197422654854925770786),(1368,1089973376687325334),(1369,916177787583101432530488442964),(1370,129207784562893),(1371,129207784661197),(1372,11806479192865622130720),(1373,11806479192865622065184),(1374,8929070911221921120426),(1375,837701420219359255),(1376,128655074910262),(1377,102816351117483),(1378,1094498968359354550),(1379,1094478076094898330),(1380,9003105606939157643476),(1381,788217906391629969),(1382,932332544577454225),(1383,1044962122311327951),(1384,1058466323519676623),(1385,8412701696994047139994),(1386,8633913992245169840270),(1387,1058470171206344843),(1388,117269494144196338226946082),(1389,14020088512500852293692),(1390,36574286124867380446691360),(1391,1058449279075868826),(1392,93696068076206599713513494),(1393,10551929453568162258958),(1394,113808983597131),(1395,113813010653323),(1396,128655074705455),(1397,37781330205425513064038426),(1398,1058460275534053515),(1399,851283146058317978),(1400,102816485294234),(1401,819754099772031030),(1402,13651153631026661310546),(1403,8966135553749580988598),(1404,8929066404873044705419),(1405,1067468022397354126),(1406,1094503917571219669),(1407,1040432681274695830),(1408,11745214602),(1409,7933036814229268979851),(1410,1040455772025569454),(1411,7711671320714378879023),(1412,130306960687260),(1413,1040455773166624934),(1414,8523413693780991590574),(1415,129206643671210),(1416,111829918476942290041921591),(1417,129206173147179),(1418,11437499272096421175334),(1419,125908511481958),(1421,1040450275608436886),(1422,96718677547955175890878481),(1423,8412701699739739078795),(1424,73148092724470733335642251),(1425,133055739773139),(1426,981851247072927834),(1427,720663362090942603),(1428,129207784546474),(1429,12617969311018801094687),(1430,10604380193),(1431,7600896314770914394139),(1432,12987070831177165439005),(1433,129207784284330),(1434,26296202859679909463449614),(1435,1089970077414260850),(1436,986391134678106271),(1437,8412526042313250930856),(1438,299616249703458678613349761050),(1439,96768768688283),(1440,846779545692659851),(1441,846779546095444138),(1442,810742502202261534),(1443,102816082649152),(1444,98967590600768),(1445,96218878656667),(1446,133605830893746),(1447,99517547667599),(1448,102815008776256),(1449,1040455773099507878),(1450,1094503917571063974),(1451,1094503917638443174),(1452,102816753819818),(1453,8375664084311025746090),(1454,121510666354899),(1455,842269349196808334),(1456,119857237205085),(1457,87421577068602),(1458,85768417255452),(1459,119853277724761),(1460,96217938911248),(1461,309521584070576447957808644128),(1462,118209782210698),(1463,37782510941183411468107802),(1464,968374535870095503),(1465,66497856779740531735527564),(1466,986391685037899935),(1467,1089984367642452046),(1468,792346307286115673470891655216),(1469,8966104026349072146571),(1470,1058470170803527855),(1471,1040457423172321486),(1472,810745251451093022),(1473,824250551633797150),(1474,129758144512139),(1475,711635268088307742),(1476,70729023428980979902275750),(1477,1053944579802652841),(1478,8966144564796388343986),(1479,96768768688143),(1480,711622071800832030),(1481,990912328639144093),(1482,8043492053604476100638),(1483,711654509541335070),(1484,133605830852786),(1485,729175),(1486,1094498966547349654),(1487,1058442681200525451),(1488,120407731724443),(1489,1753177),(1490,128649974718551),(1491,133048558100567),(1492,96768768655499),(1493,1058472916629209118),(1494,711616573571579927),(1495,8486466158037581283467),(1496,103366643802266),(1497,7600878243190485016591),(1498,824246153117778006),(1499,120406858768467),(1500,73450914556265487358607560),(1501,8670996655768945770638),(1502,7600761199081552486428),(1503,26599578125317124697358358),(1504,1035941172315086919),(1505,851281496925184150),(1506,702614872478982169),(1507,96768768565387),(1508,788217906391654539),(1510,932341340737495070),(1511,114852565094406981989916701),(1512,98967590600824),(1513,8671005660219421343883),(1514,1089988765688963158),(1515,725166961584111755),(1516,53332555817024),(1517,1058449279075877039),(1518,7600851288121161269392),(1519,927828395059970191),(1520,1094498966815842487),(1521,711635267551420446),(1522,124806650757288),(1523,8412557571359201657000),(1524,65893947393870761792094364),(1525,1099011914909573335),(1526,1058470169058599051),(1527,1058466323049701515),(1528,68915671624569631903293594),(1529,103367622207080622914215958),(1530,1040432681274720431),(1531,114363102224523),(1532,69823878640316744065187990),(1533,1040418382992457758),(1534,8523364137141049614495),(1535,11437499272096421175318),(1536,1094495120404078731),(1537,927840490828922958),(1538,15705358383),(1539,981870484633411611),(1540,3039519),(1541,96768767647783),(1542,98967590600800),(1543,1035926881885814886),(1544,711654509138894875),(1545,6862891406993494630427),(1546,963872585442344983),(1547,11806208974138395328529),(1548,11437373169657520111647),(1549,52780920479775),(1550,932341340871843990),(1551,11806208974138932191257),(1552,129207784317098),(1553,777516413555760094553181634604),(1554,6442721311),(1555,15705161775),(1556,1099011913835569335),(1557,96218677239953),(1558,86441553675605619815735313),(1560,11806461196059701379097),(1561,932341891634380939),(1562,122408351372412926619615298),(1563,1058459723698135179),(1565,1058470171608735830),(1567,8670987645818831757398),(1569,123315045737123898500644930),(1570,1058470171944239243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539022,get4 s2539022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec413b80e11111 0xae4167818b0daa 0x2de416f827f11e6 0x1f9c1df86530bbe) (w 0x1f643ce834b12f2 0x1c2a1a5c4a90fbe 0x1f0a1dfc18b04fe 0x5543f0834b09fe)) (q (w 0x5560aa87e109aa 0x86c3f08c371155 0x22ac1a38c328697 0x17542ee85c71166) (w 0xb740ca88f2868f 0xd2c27e87df068e 0x1f9c3c282c10436 0x6563ce87d912f2))) (q (q (w 0x13fc3f084831875 0x5540ca87c31296 0x1e74160818c832b 0x1f844aa83478fce) (w 0x25e43f382c10fca 0x1f5a1a5c79d0fb2 0x114c22c84d1142e 0x14842ad8559076e)) (q (w 0x175c2e3896711f6 0xb043ec80890baa 0x2f543f187e70f3a 0x1f941a589550fca) (w 0x1e743ec87e70582 0x22aa044c785032a 0x1f0c24183af15ae 0x141428387e10fbe)))) (q (q (q (w 0x1d3c110868d0a02 0x6563ce81550112 0xd1a1a5c0db12f5 0x25543ce87d912f2) (w 0xb043ec85010fc2 0x2243a787e70f0a 0x2263f281950f3a 0x6564a58483187d)) (q (w 0x1f840ca88490d65 0x55410d87e50fce 0x6563ec879d0112 0x1f0c1a3c9531155) (w 0x55410d819509fe 0xc445c641958112 0x2ad456b8b051112 0x1f0c1d784831552))) (q (q (w 0x141c34687e10fbe 0x1d3c11085010a0a 0x1212254c79d0fba 0x86c25481950572) (w 0x25520cac08902aa 0x25e40ca87e1031a 0x6363f2879d0fb2 0x22415c84df0fcd)) (q (w 0x6363ce87e1031a 0x14043e183470e9d 0x86c044818d09fe 0xd541cc408982aa) (w 0x157a0c6c05d02ab 0x16645514195819e 0x13d41a484e8868f 0xf161e285268693))))) (q (q (q (q (w 0x121629883f107a5 0x12a62ae84d30881 0x134e47d892513b1 0x223a26ac043042d) (w 0x2a42af44df82f6 0x34c22c89b88a17 0x166650083428a93 0x220a2d1c5a30ac9)) (q (w 0x171c4db468d971e 0x17244db46b38baa 0xa240be826a8dab 0x656065819482fb) (w 0x11f2285c0a30a15 0x148a385c5650bc2 0x18b40b2847d0a72 0x14c02785688e47))) (q (q (w 0x116406984d28eaf 0x1f662418b528ed7 0x13ac4d380331525 0x34c46f876a8fb7) (w 0x7a40f884e88ed7 0xec61d883b283e3 0xa94150808d1115 0x1f601e807c8767)) (q (w 0x9dc3eecba91111 0x6c453c48498316 0x97c13182768363 0x237e04a827a9117) (w 0x30b2479c03103e1 0x1b9248ec45913ea 0x1f4249fc6e10a6a 0x1b2a4a5c82309fe)))) (q (q (q (w 0x16e411e4955850e 0x20b422c87f48b73 0xb742aa855092f3 0x13f431b45558cb2) (w 0x71c53449b38c4a 0x42c480d8939f 0x17ac1b6855c8003 0x102a06cc281155e)) (q (w 0x1e22c4c2e505d2 0x5ec0ff89d9842e 0x16e20ffc21b0086 0xb82046c153011a) (w 0x28dc3364153844a 0x1a44da45b9815a 0x28de22c855a942f 0x1b4a528c0491149))) (q (q (w 0x71449b4a69859e 0x5ec43d41c59276 0x108c1d18a1294f3 0x8fc16b4305860a) (w 0x29461108a509507 0x3012545c5070f8d 0x109434e4a8f89d2 0x141c28287cc9547)) (q (w 0x29ec28188089553 0x124c17c84950f96 0x27de06389f694f7 0x1f1256bc4270d59) (w 0x11d423c8459074a 0x2de65d986ec9633 0x28ee4c98a3b0d51 0x270e4c989c30d59)))))) (q (q (q (q (q (w 0x2e3e1ff875b1759 0x5625d6c4ff0d79 0x116c0114bb38006 0x208c36f87bb0e6a) (w 0x2f5618185a49797 0x20424fbc45b13ed 0xd64274494f929e 0x30be0ab8276985b)) (q (w 0x1d343ae8a9d0eb1 0x1164347474d8ea2 0x2e5438447598d3e 0x2e5601680f0953b) (w 0x1eea2ccc59903e5 0x16540f94c3989fe 0xa940fe82de9877 0x163441985c90baa))) (q (q (w 0x2fee5fd8700987b 0x30fe3e280c90da5 0x2baa125c1890495 0x30f44418203040e) (w 0x153261ec2c101a6 0x1db2620c491091a 0x29623ebc7d7015a 0x29662ab855b06da)) (q (w 0x1f2623c8db1831 0x311c170407d845e 0x8042e04c478266 0x10945e545c18b1e) (w 0x310a5e5c8250fe2 0x98432b4c49913e 0x312e071872084c3 0x2092617c889185d)))) (q (q (q (w 0x8ec6214997932e 0x313e070872c989b 0xf40e184f703ed 0x4f40a28678807b) (w 0xa1c212855283ef 0x25564aa86e298a3 0x314e3b482870fa5 0x3156579828717a1)) (q (w 0x315e11b83bd0a4d 0x316641384590fe1 0x35606a80d70ad1 0x16cc4c683090781) (w 0x10fc221845508ae 0x116c36740d7877a 0xd0e22d83428613 0x2eca1e0c0e10e31))) (q (q (w 0x30ec30b498d83d2 0x7ca1a1c3430252 0x19e20f9c45b1172 0x121261dc1290262) (w 0x224433d4c5b8cae 0x49436c48919876 0x31761ac81669877 0x24725e5cbcb0fc1)) (q (w 0x4b4356491d8262 0x4cc5c84c5f8266 0x316e5f28c5a9723 0x1a82630c0030e51) (w 0x2e5e5cb812d0252 0x318e35884330fa5 0x1e52630c7ed18c1 0x10cc33b4c658866))))) (q (q (q (q (w 0x11dc63183a50d3a 0x50433c4c6788ea 0x217209dc13b0d42 0x20b2634ca4b03da) (w 0x1aaa635c6c30866 0x119c3714c6598ca 0x1b4c23387d498db 0x11d422c86c698df)) (q (w 0x11646354c7188f2 0x31b44164c7398ce 0x31ce6398c7098db 0x2f2a63ac09d0d79) (w 0x27d441f4bcb8a02 0x28f40d449f588b2 0x1c761a9871c98ef 0x1f1263cc5070de9))) (q (q (w 0x20fa4fac78313ea 0x2f4a63dc58b11ce 0x11640114c7d934e 0x208439887b9103a) (w 0x2d9c58c4c7f8fde 0x319c63987590fee 0x1f5463189f49633 0x1e5c06987f693eb)) (q (w 0x1a3c069868498cf 0x31ce088810d0092 0x1a6a640c0e30895 0x92a641c7d1074a) (w 0x141441c424b82de 0x321e18a841a990b 0x55a644c1cd09d5 0x14143804c8b8006)))) (q (q (q (w 0x323e0638786991b 0x1b5a648c5050d75 0x13aa649ca21107e 0x2e943f04c9582b2) (w 0x23fe06d88fe992f 0x47264cc06715d9 0x2c6264dcb710162 0x141c5e54c9d8c3a)) (q (w 0x2f360358bcc9797 0xd2a5c7c269171d 0x8fc53e434b828e 0xf6117803c94fb) (w 0x18fa117c2631785 0x123c1a3463f891e 0x29460978a50868f 0x12b2295c4830a55))) (q (q (w 0xb5401e44ad80d2 0x27de09489f6807b 0x7ca515c13d1455 0xbec1af41f38252) (w 0xd7e4b583d507de 0xf56347845b0cf1 0x2f2a0f6c1ed1765 0x3bc2244bc38a0a)) (q (w 0xd2c39640ef889a 0x327e2c487b29797 0x1e2248ac1851229 0x20823c2c785084a) (w 0x1c0a650c82709fa 0x13f440e4b839706 0x140c3e34ca39046 0x140c3ea4ca58ffa))))))) (q (q (q (q (q (q (w 0x12c2818696994f 0x156429a86289953 0x1a4461d86fa9957 0x1a45e948919122) (w 0x201421287e69877 0x32b622c84748fcf 0x32be3c884fd0f1d 0x32c636e84fd0dbd)) (q (w 0x32ce3f784fd0fe1 0x1fba65ac0490d31 0x2d9436c4cb788b2 0x32ee06282a29973) (w 0x107c5484cbd858e 0x2f3e2308bce9523 0xf4407786e910f9 0x330627f87cc997f))) (q (q (w 0x84a653cca71041 0x10946064b899712 0x219a606c5b717a2 0x1e52661c3b708a6) (w 0xc0c53a47858f0a 0x331601b821494eb 0x2ea244dc4ed1135 0x2cfc5bd4cc7830a)) (q (w 0x2e7a5bdcc01042a 0x2e443784b9f80b6 0x5043434cc998be 0x332e0a186a48283) (w 0x33363bf81430d55 0x28f40d48a7d1731 0x218c4f24a7d848a 0x2f846174863848a)))) (q (q (q (w 0x68c51b4ccf82ba 0x1745e94cd188b2 0x33560718ad299a7 0x28ca66bc4330d59) (w 0x17c0a54a3380ca 0x16602c811e99b3 0x1bc409483c10d9d 0x38436243c196a2)) (q (w 0x3743154b5181ce 0xedc22985e699b7 0x2bb22f3c451089e 0x5043564cdd80ba) (w 0x337e090897b0283 0x107c21284170111 0x1b3c09b86ac99c3 0x2ed44894ce381b6))) (q (q (w 0x10fc1f085b2976b 0x20fc5b343e18882 0x16ce04a86a318ca 0xada622c1cb1889) (w 0xa5a672c88902b2 0x339e617816702d6 0x1bd2184c3090f3d 0x1c62674c79b0266)) (q (w 0x50c3504ccb9996 0x338c06d813d19d7 0x33b6099861a99c7 0x33b438c43c18782) (w 0x33be032888c99db 0x1ea2678c0e70e7d 0x10240444cf389fa 0x18741cd88eb0606))))) (q (q (q (q (w 0x2e8c0a58475075e 0x19c08d811f012a 0x11d447c874c99eb 0x33d45e18a610e9e) (w 0x2424615814a8e9b 0x2d843a6474f838e 0x27823a6c74f14fa 0x73415b82b31666)) (q (w 0x1d3653e84870e9a 0x24623a7cc0500f1 0x28ce3a781c71466 0x24e4185c30b0fa1) (w 0x23ac20384090b16 0x2c6404a861d0112 0x28cc4d38c7d023e 0x1d345d1834b090e))) (q (q (w 0x8a4630493994fa 0x1944a889b5055a 0x14143a84a33838e 0x24e43f78a3314c3) (w 0x2f345e9474d8e9a 0x141427e86eb0e06 0x1c0428186f50e02 0xfb418c474d8e9a)) (q (w 0xc664e383d705ee 0x33bc058806710c6 0x141437543d7911a 0x13f438146eb8e02) (w 0x13942878bec90c7 0x1bac0e388631273 0x1d341eb84870e02 0x28cc51e88629467)))) (q (q (q (w 0xf5e3a683d70e02 0xadc1598b331505 0x33cc3d3474d839a 0x31c59e83c69467) (w 0x1d346518cb108b6 0x1f32541ca7d090e 0xe2417187cf09fa 0x169421e8303067e)) (q (w 0x11d430e88eb1182 0x11646504389877a 0x328c1e384250712 0x1e21e3ca7d0e9e) (w 0xc4da8b3d9552 0x31f459982ad092e 0xf1c0e684e5134e 0x29f424383d71506))) (q (q (w 0x31f428187c4878f 0x121c1e387ef1966 0xeac02043c794fa 0xe6401c89990452) (w 0x11040348953067e 0x2541db88c1138e 0x11d44fb8a290c3a 0x106063845b038e)) (q (w 0x254c10d8a1f104d 0x20e427e85030f9e 0x328c65880411466 0xf1c1eb874d0e9e) (w 0x16c4cc4041890e 0x285c1148002878f 0x140c40687cf12a6 0x303a1ebc1c709fa)))))) (q (q (q (q (q (w 0x1f344a98a170452 0xab41eb881b09fe 0x106020874f038e 0xd5c61082151679) (w 0x1040e689a709d6 0x1fba020ca7d090e 0xf5e02082ad8a0a 0x140c27583570f89)) (q (w 0xf5c3a881c71966 0xf5e02087ef090e 0x1041eb8a3d1965 0x336408f404199ce) (w 0x11645b543d78232 0x1d466508ca30e9b 0x1fba51ec5051041 0xc2c40e4a6194c2))) (q (q (w 0x16ca185c58b0812 0x31f43e6458b8162 0x1e424385050a0e 0x2c461e87008b67) (w 0x1e3c03c818f1042 0x1d3c2d985050f4e 0x1aea0c7c04100f2 0x54a2d9c6bd09fa)) (q (w 0xa543a841538526 0x1aea541c6bd0ea3 0x28cc54184fd0ea2 0x2a0e27e86bc8ea3) (w 0x1d4459ec8390866 0x1c7c06980d68ea3 0x35e28187830fa2 0x1e3c63f84db0d2d)))) (q (q (q (w 0x245c49b80ab01ae 0x211c620830b012a 0x187431088eb1182 0x2242128c3b18e2) (w 0x139a06bc4cb0032 0xd5c034839915f6 0x32a4088430b8396 0x24dc31389f50b2a)) (q (w 0x140c63144db98e2 0xc6404a84db1072 0xf1c06b8cef0616 0x121c0c787510396) (w 0x134423640d78082 0xa4c0f183b302a2 0xb742ae82ab1882 0x177c2b988fb108e))) (q (q (w 0x187c31089c50582 0x116423a8a330c4e 0x7e400c8ca1031f 0x1d46541883889cf) (w 0x9a46578b3d09cd 0x35c020874f0a3a 0x27d6282878e89cf 0x87c1d94a8380f2)) (q (w 0x2aec16e821d03fa 0x1e9c2ef85730582 0x11d42828627100e 0x19c4464afb88b2) (w 0x1e9c3e68c3d0e02 0x109404485050a0e 0x1e428e826915f6 0x35e02080d71506))))) (q (q (q (q (w 0x35e06b8a3d00f1 0x30dc4eb851109d1 0x1e0a288c1cb06ae 0x14445b5c78f0a06) (w 0x86c44d855c9787 0x226e22c89c50582 0x20825f6c7d50f36 0x2fb428187a71136)) (q (w 0x226e638861f11f6 0x24e25f6c22b198d 0x140c35849398396 0x226c2198839186f) (w 0x14440e583c71786 0x10602084e701ae 0x35e29a82c119a1 0x18c2273c5050c49))) (q (q (w 0x232a318c15d02d6 0x1c6438a862901ae 0x1060208ce681af 0x32cc281830b0f89) (w 0x1e424387ef0e52 0x61410942ad855a 0x141403c489b8456 0x140c28887c49787)) (q (w 0x298467387ef1966 0xdc59040418082 0x339a302cb750c0a 0x45c5804c6189c2) (w 0x31c6282881c822f 0x303a63ec4e700f1 0x31fe5af88cf09fa 0x15d2654c53504a5)))) (q (q (q (w 0xedc2298ca30a6a 0x31fc0188451089e 0x71c15b8231047e 0xae46738ca117da) (w 0x3184020874f1762 0x14143d345758082 0x11441ac86a498c3 0x2a4c3e64c7f8866)) (q (w 0x138c24b85050a0e 0x30142738359134e 0x331e0208079090e 0x113c27684530ea5) (w 0x1e6c1a9875389c6 0x14d43d38a330a06 0x121c3d58cd70f5e 0x16a414a85b299af))) (q (q (w 0x32846518caf0582 0x33661d286848b67 0x16a414a8c370c49 0xd641a98b6b0582) (w 0x32aa3a9c5350ea6 0x113c27684530346 0x1f441a9830b09c6 0x1e4c40e82c10a06)) (q (w 0x335c2d984870ea6 0x1f5418588ca8347 0x16cc0d188210a06 0x26720d1ccd7090e) (w 0x1a443a83990796 0x13f4281880d0f9e 0x15d40d18cc68b67 0x31143a841a38082)))))))) (q (q (q (q (q (q (q (w 0x331c0d1843319ce 0x333a0d1c4870082 0xd64312457594fa 0x1d4e03c8505180a) (w 0x90447583351739 0x8a455d80030baa 0x6a45198ca10436 0xd6410a8b6b14f6)) (q (w 0x2fb4018803706aa 0x10943a986310112 0xedc1e885750112 0x1040d1844d089e) (w 0x24441108696866b 0x224312842519a6 0x1f3416083531392 0x30143d3878f1042))) (q (q (w 0x114c03c85050a0e 0x1040d183350aea 0x328410d8aba8d2f 0xd6410a8b6b1466) (w 0x18c4018803706aa 0x15d423a86270bbe 0x1d4e020845108a6 0x1d4c2198c7f0ea1)) (q (w 0x330440d47518082 0x1ab22d9c5b30ea7 0x13a4276855d0582 0x2f0404e85b30396) (w 0xc0c1718b6b038a 0x245c47588fb0806 0x11d404a861d0c3e 0x18c404484250bce)))) (q (q (q (w 0x1d441db83d1088a 0xcd422985750d2e 0xe5a020c0410346 0xb3c65841a3933a) (w 0xeec1a08664866b 0x1104126854d05a2 0x1b3c29a8adb1452 0x1e7c3d787a91692)) (q (w 0x1e6438b87a70f56 0x187c47d861d1182 0x2d8423a8621108e 0xb7c19a8ca085a3) (w 0x11d431385df05a2 0x2cfc5a58b610436 0x30c01980e117da 0xb46673874f0082))) (q (q (w 0x1afc65c8a1f0d59 0x2cfc10d86b518d6 0x1d3c020803301c2 0x10cc35282d10866) (w 0xe2465142d185a2 0x2241568ca108b2 0x136c37c42ad8e9e 0x2c643138595021a)) (q (w 0x12b418c80950162 0xf1c16880c3055a 0xab602080330e9e 0xc642c588331939) (w 0x10942198089095a 0x10401983c7055a 0x1ca2156c2d10e9e 0x35e15682d101ae))))) (q (q (q (q (w 0xab406b84330d49 0x1ebc23386ce81af 0xb461cf89cc855b 0x32845198a2d1961) (w 0x301403c8b3f0436 0x2cf44d9803301c6 0x339a06bc04101ae 0x10424380d71346)) (q (w 0xcd61a98c9481af 0x1f3a1a0c2c71951 0xe263a984fd0a06 0x21d2222c8630e01) (w 0x2ed226dc035005a 0x2e622bac3ff01d2 0x28c467380331432 0x6a406b8041048a))) (q (q (w 0x18c426d83888b17 0x32ba2d9c0d70082 0x646598ca1031e 0xe241688a48831f) (w 0x31ac6598caf1466 0xcc10a821b031e 0x1041348ce7005a 0x35c3a781f90a3a)) (q (w 0x3b4667418f8b16 0x339c0718cbe85a3 0x63c16885b30aea 0x63e06b80410352) (w 0xb5c0b78b5914e5 0xcc070890f12be 0xb461228ccf006a 0x32141348afb1479)))) (q (q (q (w 0x1e428e8a611506 0x10406b818f05a2 0xb401988bc85a3 0x16ce318858b806a) (w 0x35c0c7804105a2 0x1a5e5e98aa885a3 0xfd4335850d0a89 0xf44224846f05ee)) (q (w 0x38c27484f50d2e 0x18c401a802d0066 0x35c0c7804100f2 0x35c0c785b305a2) (w 0x50c33b40418082 0x337c4bd80d7828a 0x1046648ccb0242 0x2e5c07083c0831f))) (q (q (w 0xf061d78cdc85a3 0x63c6648ce319cd 0x18c4cc40418082 0x1bfc09987a4831f) (w 0x207c282875e88df 0xbc44645b38082 0x2092302c60516ea 0x140c40f466b89fa)) (q (w 0x141440f46778fa6 0x6361d7818c8d2f 0x13f43e985111049 0x207c39f85b30a06) (w 0x21a415145b38082 0x1bfe2ee85cf05ba 0x2c023a8c0e914a9 0x71c15b475380d6)))))) (q (q (q (q (q (w 0x218e018839a8ebf 0x1122434c0ed1641 0x3a44834449869e 0xd3c076844e90eb) (w 0xd544e6844e869f 0x55c0ae8b0a917b 0x11262248a06920f 0x26da0d8c1b10495)) (q (w 0xd54434424b8186 0xd8e5c7836290d3 0x241a4bdc0951449 0x25b2503c8d106ae) (w 0x2a9a524c2cf0a6a 0x71c26c4a6181d2 0x26f617589bc94e7 0x1b0a4e1c9c30ec9))) (q (q (w 0x34c21f4a7b8136 0x2a0e025869e94fb 0x1f1a553c2c100f5 0x4cc3d44afb99d2) (w 0x51434c4b218ffe 0x2c865908702967b 0x2d2e3d481430d79 0x1ac25acc28b12ad)) (q (w 0x2e3e3e98b75852a 0x2e7660f809b106d 0x1e259ecb3d0ffd 0x4fc3484bb5984e) (w 0x1ea206bc0d70d6e 0x140c3d34bc189fe 0x2f065e0879a98ff 0x32163f884ff0f89)))) (q (q (q (w 0x1e6a1d9c5730765 0x140c3f74c7f98fe 0x13fc4134c9d8f8a 0x17243b54cab8faa) (w 0x5c424a8aac8ed7 0x2d2c3ff4cb98926 0x1b6409386fa997f 0x1bea5cbcb970f42)) (q (w 0x306e66487a11836 0x33063e384ff0ffd 0x1592663c8e30219 0x5043d04cc9851e) (w 0x28ec170414181ae 0x29a653487d49997 0x334e3c184ff0f21 0x195a66bc50700f1))) (q (q (w 0xacc15882430376 0x3840ac8b3e99bb 0x338e5d4815899bf 0x562467c4ff119d) (w 0x33a643f8ac70066 0xaba666cccd0f11 0x33ce4e7888902b2 0x56267ac0e102b9)) (q (w 0xae45a14cf7838e 0x1ea25a1c2dd0436 0xb822ccc6cf0b32 0x17a431e4b439686) (w 0x18f610d88dc8bd3 0x33e63cd89470de9 0x33ee563803310fd 0x20925bbcb770fa5))))) (q (q (q (q (w 0x192267ec7d309fe 0x2b6a5e7cbcf1342 0x29b24d0c2a31342 0x11da1c1c38b0706) (w 0x165430e810f070e 0xe0c22086171182 0x9fc11889768707 0xe2e0c58aff04fa)) (q (w 0x1e230bc09d0d7d 0xd8c3764977842a 0xb1c49043638eb6 0x239e473840a9243) (w 0x29b6086883f1825 0x13aa609c04b0221 0x44267fc1c917d2 0x22d423c4d018092))) (q (q (w 0x220c41a8ab89a07 0x4e441a810e9a0b 0x1741cd4d07818a 0xe641aa86289a13) (w 0x20a421986be9a17 0xe8422b84769a1b 0x3446062810e9a1f 0x1afa5f8c0e517e1)) (q (w 0x23c2f14d138286 0x20c2f1408f87be 0x340c4b043df87d2 0x2f4041810c8bc7) (w 0x344c3d54083812e 0x2a060738a80812f 0x2002689c0d30fe5 0x7244da4097812e)))) (q (q (q (w 0x281e50387e29a2b 0xcc619b833113e5 0x10f219bc197113d 0x134c30f4d1788b2) (w 0x3466034888889a7 0x8624b2c9650739 0x9d45f3821311e6 0x1043d048f3838e)) (q (w 0x1043d64d1b8f5a 0x347e0ab827a9a3b 0x1eba476c8ed13b9 0x14d44764d218a6a) (w 0x72426c48ed97e6 0x349622c87a09a47 0x71c5af89b50005 0x181c492843c9a4f))) (q (q (w 0x34ae0c584ba9a53 0x852696c5150969 0x8ac03c4d2f93d2 0x280650084429a63) (w 0x2eba699c0031601 0x2ebe0e881d500d2 0x1d9269ac21900f1 0xa9269bc6ad0142)) (q (w 0x270a69cc1e703be 0xdc1bf49c39476 0x186403c40298052 0x34c500888286ff) (w 0x55603381549a77 0x29b66498a6d0f0d 0x1e82649c4fd0ffd 0x237209dc13b01ae))))))) (q (q (q (q (q (q (w 0x2e7269ec09b0256 0x7245a14b9d8256 0x34fe04e86b09687 0x101a6a0cc530f35) (w 0x6e204ec42b013a 0x941b383450bea 0xa8c53e844303b6 0x19442b98615054e)) (q (w 0x76e06985270ca6 0x1e21a2c12b13f5 0x211408743679686 0x211602b810e8beb) (w 0x298a0c8c1910425 0x8c426f4a63833e 0x167e235859e89bf 0x110221bc4370735))) (q (q (w 0x2e326a1c55d099e 0xcbe4268483065e 0x213616a82d31675 0x28d25c6c15d1609) (w 0x32e45c6802d075a 0xa921d6c39d072e 0x2c4e1638a5f1626 0x2e3621084230bd9)) (q (w 0x25f265cc42708f1 0x67400381e104ae 0x2fc1708083017a 0x894664419d8222) (w 0x78616f82dd0446 0x95e1d383a90e49 0xb724bec1270cbd 0x20dc16e419d833a)))) (q (q (q (w 0x163c472809c906f 0xef4694409d877a 0x118436f4cc98b4a 0xa1c3bf4d29904e) (w 0x49c3714d458f2a 0x25c5714d478f5a 0x1e826a4c7790e0a 0x261c4014d4b98be)) (q (w 0x35361b78346930f 0x2b3c4e585171989 0x331603280b11606 0x353e54081cd0c01) (w 0x172447d88410541 0x35464628cbc9083 0x2ffa6a9c22b0e89 0x2846aac40911c2))) (q (q (w 0x2ffc46d8ab89aaf 0x175423c89a49ab3 0x26962e188d51166 0x102420583dd0791) (w 0x356e14286be87bb 0x1f8a6aec38d0811 0xaec0b24d5f90da 0x2540568d5e9ac3)) (q (w 0x227435f4d5f9022 0xd4c3ed4d638e0a 0x284650884068fb7 0x20c2681cd031861) (w 0x26c4a34d6586a6 0x4ac39b4d67850a 0x7345a04d69850a 0x34060978d009683))))) (q (q (q (q (w 0x2b8a6b5c3031425 0x11426b6c0ad11ce 0x195a4c8c44f1322 0x226c1098d6f8452) (w 0x4ac6a54d71847e 0xb7c45d8a369a97 0x35ce0e38d709177 0x1fea6baca9d0df5)) (q (w 0x3844ae446f88de 0xd5c23f4d7781da 0x13926bccb0b1396 0x25cc5d94d7b8392) (w 0x2842044d7d834e 0x24ca6c0c4271aff 0x2c45808c3b0396 0x24cc26d4c3b80d6))) (q (q (w 0x1dc4e64d838066 0x6145c44077978e 0xdcc1cd41859676 0x35445104373873a) (w 0x29f428f8a369713 0x249447d82a314fb 0x220c069858d0b92 0xc0c5504d5188b2)) (q (w 0x22144758c291543 0x236460185d50a66 0xae416a82d31862 0x50c122804119d2) (w 0x1ac414a8a2b0da6 0x1f4c3e387c3084a 0x2e4a442c79b0faa 0x114c22c87c507a2)))) (q (q (q (w 0x1b4c67482b900f6 0x1e6c21982951456 0x1f543e988850d62 0x218c0d148858f8e) (w 0xc5431183cd133a 0x361602086c099d3 0x9144868ccf19d2 0x1fd426984769b0f)) (q (w 0x35dc07682d1073e 0x20b406189cd01ce 0x107c6c38ba289a7 0x1ab406b8a129b0f) (w 0x12c404489e5012a 0xe744e583f10606 0xdc1cf83af133a 0x9144868bf7005e))) (q (q (w 0x279404a8a709b13 0xfc404483030962 0xe7c4ce89cb073a 0x27346bb8035005a) (w 0x9144868d89056e 0x29c66c28d87199e 0x36165fb89cd056d 0x1ff2538ca710d6d)) (q (w 0xcbc4ac4d878a0a 0x254c03c85050ffa 0x36141d585190a26 0x3626122890d199e) (w 0x26741fb83ed1851 0x24346678d8519d2 0xe7c6814d8b848a 0x91467d8d850572)))))) (q (q (q (q (q (w 0x340e66784330286 0x189c03c85df182d 0x146423c869d12a6 0x361415c839f075e) (w 0x50c6818ccf19f6 0x140403c4c17848a 0xcbc4a987a91a07 0x36141d585190a26)) (q (w 0x2e8c60b8ccf121a 0x362453882451b16 0x134c63b83f0865f 0x33ec6c282b9133a) (w 0x36241978041199e 0xcbe4428245121a 0x7ac6be8be51215 0x98c0d3824513ce))) (q (q (w 0x7ae62f8c24834f 0x9e413e81a7158d 0x3b431441a7848a 0x144e212847489a7) (w 0x24b20f6c49703d9 0x39c66d48859a12 0x24b60e18b329217 0x359a224c92f0891)) (q (w 0x5442364a718256 0x2b1e0938d0688db 0x360a531c48d14c5 0x39c3024c17805a) (w 0x23e174808e8c0b 0xf82612c0e71a4d 0xb6406c43e18922 0x30960328c2481b3)))) (q (q (q (w 0x43a599c1c91665 0x20f60248221107a 0x86c62fc90100f1 0x333e2128adc98ef) (w 0x1bb23afc0ed0ebd 0x87453149af935e 0x341e45a851299b7 0x3062693c8db111d)) (q (w 0x86c26a41ff83fe 0x359e1458adc89ab 0x158e41885630731 0x110c21e80c30209) (w 0x323e6038c8e820b 0x1b32541ca830e11 0x114c233844f118e 0x9542cd48c78876))) (q (q (w 0xc242cc459b843e 0xc263cf87a10f36 0x32b22ccc0c70705 0x26c35849a99352) (w 0x1ad404d876c9afb 0x1aac14a87949b07 0x224c0d787449b0b 0x1f140698782835f)) (q (w 0x93c04648938dea 0x36264d78706849f 0x151a6a2cd450ec5 0xa1c55c454787ee) (w 0x363604d86ac9b17 0x1e5a6c7c4590fa9 0x364649e86cd059e 0x35ba6c7cd8f0f89))))) (q (q (q (q (w 0x346410c4d6f8456 0x113c59184509a33 0x295e1608a569647 0x13aa0f3c1e7068d) (w 0x33520f6c4e303da 0x3a438c4cd586aa 0x365628087a89b27 0x11dc31389c30e8d)) (q (w 0x8643cf817b08b2 0x1d9438c803706aa 0x254035888d1396 0x2da3a3c079123e) (w 0x1ac1b080371266 0x10226cbc43b00f2 0x365c1ce830315ae 0x116423b861d11d6))) (q (q (w 0x254090807900d6 0xd5408b4d978f3a 0x2b5c509830313c6 0x1d1c3ce8d970f3e) (w 0x247c04a8a330756 0x4842658079073e 0x364c58f8718822f 0x1c623a3c06b0f4a)) (q (w 0x12c427547a593f2 0xd4019889709b2 0x46c61d87a50e32 0x23d23d2c06b023a) (w 0x8dc4154ad78462 0x364e15282a70582 0x365e3ba80ad0e01 0xd64444815d0a61)))) (q (q (q (w 0x310a6ccc86b07a2 0x366e23a84790746 0xa8401081d908d9 0xa543834d9d8546) (w 0x2c43514d9f8d46 0x267443186449b43 0x74c43f430f861e 0xdbc23441d399f6)) (q (w 0x218e11b8bce88d3 0x1b7a33fc3bd0cfd 0x2e54159487f89fe 0x31c60886cc972b) (w 0x1e6a063cc070f0e 0x1c1a5e7c6d3057e 0xc44834be397c6 0x2152603c8d10736))) (q (q (w 0x163c4728409070a 0x25f2608c8330c3a 0x1ab24bec2bf132a 0x265635086b7027a) (w 0x368e3b785b90df5 0xd4c6d2c50f09d1 0x36a603584d89b4f 0xcc656883310601)) (q (w 0x29e60218a790efd 0x171444e883f04de 0x32b43d74dab8b2a 0x1eb42198dab0c4e) (w 0x1d9404d8d4b1386 0x6c0004dab8d5a 0x20c1378bff001a 0x161c2e2889d021a))))))))) (q (q (q (q (q (q (q (q (w 0x2cc42a886630b2a 0x1c5c3cc87af0a6a 0x604d8d4b0866 0x22741378bff14f1) (w 0x20e04d85950b8a 0x36ac04186270001 0x1ab44e187650f5a 0x198c69089808003)) (q (w 0x29e619383de8107 0x2f4137800d009e 0x171444e810d017e 0xdac04185950b0e) (w 0x1e643d1847908ea 0x26c6a584330e2e 0x2274104826e809f 0x13c31385950b8a))) (q (q (w 0x1ab404d800100f2 0x64e187650f5a 0x1eba027c6110549 0x31fa041c6cf058e) (w 0x1a463f46118936 0x34863d38bc30e32 0xc546a5c35705c5 0x14d45884dab920e)) (q (w 0x2bf419d83009623 0x189c2b982a08677 0x36be06984429b5b 0x2c926d8c2411add) (w 0x2c962938523077a 0x1ff26d9c4250805 0x1f7e3ef881f0326 0x20fa6dac505181d)))) (q (q (q (w 0x1a7a6dbcab9106a 0x30f43f74db98092 0x219432e4dbb8e02 0x21960348a728cbb) (w 0xdf61bc837d0a35 0x29ce229844f16c1 0x36f6370886b0111 0x71c4858af11849)) (q (w 0xae467d8d909b7f 0x370e68186de9b83 0xcc0168a4b1266 0x1b8c36c8041006a) (w 0xd6443f86d29b8b 0x3714227887f86aa 0x371636c845316c2 0x2ea26e3c4ff0da5))) (q (q (w 0x1b4c0c589d70a32 0x10428084ff0d92 0x1a8228cc6e30db2 0x275e37186d900f6) (w 0x37066e286cf1b82 0x243c26b888b05ad 0x19e226bc18b1ae6 0x141c52886d315ce)) (q (w 0x1974350488b8d9e 0x25444586c50162 0x1b3c15c82d7045e 0x1e43718dc1127e) (w 0x19a46bb8556845f 0x13a44b382b309da 0x11ec23f8523039a 0x243c1188be71482))))) (q (q (q (q (w 0x24fc37086e5045e 0x1b6402084d71b82 0x13a2117c6db0dc6 0x146436f44d789ee) (w 0x70611781c109ae 0x1bfc36985711089 0x222c33c8095031a 0x1b144998079107a)) (q (w 0x29cc07480c3005a 0x1b8c36c804116c2 0x1b3c0e08d910d9a 0x135e5b28ca8845f) (w 0x1b9436c86e3045e 0x7046c88dc10dc2 0x29cc26b422f8d9e 0x7046c8822f0066))) (q (q (w 0x1b643718dc10dc2 0x1b3a0e0c6cf0dca 0xacc6c8422f93ae 0xd6461344d78572) (w 0x135c1178b6106aa 0xdc018893300f2 0x1b8c02081c1006a 0x36f20e0c6cf0db2)) (q (w 0x1b3436289b70cda 0x29cc06180ed01d2 0x175441985c710fe 0x7044aa86cb05ba) (w 0x1b645b084530d9e 0x35dc5268990845f 0x8bc15c8d91069e 0x1b3c36c845316c2)))) (q (q (q (w 0x71c0e68dc2845f 0x2a3a1a7c6cf1b22 0x27344e580790a1a 0x2241c186d3095a) (w 0x3b45a886d70b72 0xacc0618035005a 0x36444878231069e 0x255436586d90572)) (q (w 0xd3e11786cf0382 0x141c36e8ce90da5 0x1b7a28cc6db0a0a 0x13fc02d89990396) (w 0x1b2458186d3177a 0x23ec56d86e10a32 0x11dc1cf86e50bae 0x144c0448475083e))) (q (q (w 0xd3c16e85dd1166 0x1b8c36781c112aa 0x1b3c67586d9045e 0x10c6b6405b8db2) (w 0x16c31541c18606 0xb840ff8ae280b7 0x198c2ef85950b8a 0x1b4c28186dc83ff)) (q (w 0x23ac2ef8554845f 0x259c2b0434f8c1a 0x35642ea84010a33 0x2c142098ac48aab) (w 0x1b2645a8ab88d43 0x2ec461281c715dd 0x2c2c28b84368daf 0xc0221bc315159e)))))) (q (q (q (q (q (w 0xd2c58046db86e6 0x2c5c36d46ff80be 0x1b6e31183cd062a 0x191a422c18b16a5) (w 0x904242487f884e 0x120c4d180f29117 0x22d621989a881e7 0x9c2487c90119f9)) (q (w 0x48404a82df11b6 0x864454891f02f6 0x1ac67e493f99fa 0x1dec499881e9333) (w 0x20944cc893f09fa 0x1eb448787070436 0x30c4cb81b30e0e 0xa763ca829d053e))) (q (q (w 0x44408680470329 0x243e1a58628808f 0x208a49fc0650c51 0x109459849978a02) (w 0x26a614588289333 0x18a238ec7db0e39 0x141c3e849d7831a 0x20aa4ebc75d13ae)) (q (w 0x2e9c5034a4d88b2 0x3040408092940f 0x298c196853d017e 0x22d42a8857d1416) (w 0x20a412a859b052a 0x203c39c821d1056 0x177c24d87f30eba 0x187c47d86270b0e)))) (q (q (q (w 0x50c23a8621108e 0xa54414459b8f56 0x177c2cd82e11417 0x1eac0a184750c4e) (w 0x1d7463887f3149a 0x293621988288b37 0x166e4eb86bf0b36 0x12024ebca0b0f55)) (q (w 0x15442a983e714a6 0x211c45984751052 0x275c4b085d90bba 0xe7c1d383a9140e) (w 0x1afc0a1880f0f7a 0x208c2cd869b0f56 0x1d74282881d0a02 0xa5421985e28903))) (q (q (w 0x208e41485e38286 0x1eac35f875d0902 0x12063e8859b0d36 0x1eac34d83a51045) (w 0x28ac2a149d78eba 0x17ac2bf86550126 0xfa404085510bda 0x11d405f80c11052)) (q (w 0xe7c1d383a9140e 0x540b1880f0f7a 0x22cc2ec8583108e 0x20744b089970bba) (w 0x50c34d87d10a0a 0x166c4eb84810522 0x208c3d5875d0d7e 0x1eac3ae859b0d36))))) (q (q (q (q (w 0x1f8a00ac8010d7e 0x293c0a54081990e 0x5440886d68183 0x2292148c62901ce) (w 0x24543d580430436 0x18d415c88f31a2a 0x2544088adf148e 0x1f421f4c015038e)) (q (w 0x27fc22d82e30b32 0x3843f9887b0dc2 0x268c01a84d3005a 0x1c1404b801507d2) (w 0x10dc05c43e98522 0x11fc00a8ca31266 0x540e38c3300d2 0xfa44a5829107d2))) (q (q (w 0x120616f87aa87d3 0xfa640083e90c51 0x9ba269cd5b0ef1 0x311431445438516) (w 0x338c109457f802a 0x54243859b8316 0x28fc1148b368cab 0x34423aec01508fe)) (q (w 0x11da411ccbd118a 0x86c24048c588ce 0x13cc2d686408903 0x26a413745ad8372) (w 0x23ce2158d7e8c83 0x1c1248ac0e30c51 0x54021806b021e 0x9fc42484d2932f)))) (q (q (q (w 0x140c2ea881d05ba 0xb0410d82a50b8e 0x1f443d5801515d6 0x265c6af810c9353) (w 0x328c0c584d293af 0x24545dd44d3802a 0xd1a48ac81109a6 0x15741b281e3099e)) (q (w 0x289c22c825508ee 0x231212ac2dd0336 0x24542a286e1073e 0x85c12a87f309a6) (w 0x1754334899705ba 0x171c2b886151166 0xb0410d82a50b9e 0x20044d487ab15d6))) (q (q (w 0x95641580150e72 0x2b7a1a3c0a10fc5 0x133e3c98a4704be 0x23d2269c2550f25) (w 0xdc4b248c584ba 0x2ae43c94915873a 0x265e04b80151686 0xa1c3bc88490081)) (q (w 0x543d5899704fe 0xa0c68f87789353 0x102503c3e904fe 0x12bc1cd4a0b8316) (w 0x8b464144af842e 0x13aa529c381002a 0x23724ffc9e313fe 0x1de421b87ab068e))))))) (q (q (q (q (q (q (w 0x1ac10c893302f6 0x5423f894b1946 0x289a1a3c21b012e 0x25c4158abb0c1e) (w 0xcfc1a987f30f56 0x54035821913fe 0x6cc35f83470436 0x11e21a3c09704aa)) (q (w 0x2aec2ee88b3149a 0x294c3d5860f9056 0x25c35f83470fa2 0x271441543478436) (w 0x2e9c3d5821b012e 0x30c48f8cc50fc6 0x541488793068e 0x2936651894b08fe))) (q (q (w 0xd541cf8d6b13c5 0x2e9c52687f31a16 0x25c3148cc50fc6 0x254651806b08fe) (w 0xd1c061894b123e 0x293600a82910f26 0x86c04b860f0d7d 0x18a2307c7ab14a6)) (q (w 0x1eac46e817b112e 0x183c3e88c3b0ef2 0x24fc08f80950d7e 0x1e4c1a380c3149a) (w 0x25c00a821b0522 0x24040e586288523 0x18a21a3c0150522 0x20aa307c01512a2)))) (q (q (q (w 0x9bc46a85d51572 0x30c4cf87ab050a 0x1de4307879304aa 0x5ec1a38ca30316) (w 0x240403581b3042e 0x1afc1488097002a 0x11dc4878c82868f 0x2aac314460f812e)) (q (w 0x114c22c87f3121f 0xd1c4a586270c1e 0x20aa307c5df1056 0x1eac142860f132e) (w 0x183e1a3894b0d7e 0x2074148859b0029 0x18a22cdc7d10a06 0x2354137817b1752))) (q (q (w 0x197c1eb85d5012a 0xa4404b8015050a 0x1de430786e10d7e 0x166e3d583470b36) (w 0x30c12a81b3167d 0xa4404b80150b36 0x2cfc42683d68b37 0xfa45ed81c90e8a)) (q (w 0x140c40e859b0f26 0x20441a387d11296 0x2e2148c291002a 0x1a401b818b1396) (w 0x2e9c50940b99752 0xe7453a87e2868f 0xdc05c886d073e 0x54408806917ee))))) (q (q (q (q (w 0x328c4a582910e0a 0x190205cc6bf0c52 0x26c44e858f0ade 0x1de435f82910e0a) (w 0x62c10a804302f6 0x2e465180150426 0xe341c383468173 0x34c3f98bbb0fa2)) (q (w 0x352402189ad0f26 0x5440880ad0cda 0x2e41488705012e 0x15fc3f943478ef2) (w 0x85c5cf815687af 0x44460980430d36 0x1f441488705012e 0x166e05c80151b56))) (q (q (w 0x8544d681b309a5 0x25c00a80430216 0x243a269c2910e0a 0x34c37087f308d6) (w 0x291a307c811018a 0x1e4c300c1c90c02 0xc4c269810f0c1e 0x542cd80950836)) (q (w 0x2e41488705012e 0x358a1a3c3470fc6 0x26a2269c7790522 0x11e4313882b0bbe) (w 0x275a2cdc097070e 0x25c4088bbb1a26 0x1f442cd88288c1f 0x10c4d687930c1e)))) (q (q (q (w 0x541a3841f09a6 0x1de405c82910e0a 0x20ac4d48828868f 0xd1c41985d50172) (w 0x1fcc32a857e868f 0x1c1404b825501a6 0x7243c981b30522 0x2e41a3818b0426)) (q (w 0x1044144347802a 0x34141eb44d3868e 0xa443828097050e 0x10c3c987791056) (w 0x34c12a43d79052 0x8545dd81b30fe6 0x1c1404b80151022 0x140c3e880b90522))) (q (q (w 0x1eaa12ac347103a 0x121c3c9825507ae 0x180426980b9068e 0x2e605c801509a6) (w 0x2e400a8bc70c51 0x79419581a08173 0x1d423b83e306e2 0x16442bc8a1d00e6)) (q (w 0x68608788330c3a 0x1b843c989cf140d 0x20ac5168abb1892 0x203c3de873908e2) (w 0xae410d87ab05c2 0x1a6c1d480970902 0x79605c8015045a 0x1eac17082931051)))))) (q (q (q (q (q (w 0x95605c821b012e 0x1ef412c854b0aad 0x9540f3882b101e 0xea41d381e508ea) (w 0x187424082e10342 0x163441988fb0baa 0x203c3de8739021e 0x86c1488705012e)) (q (w 0x8b434d87ab0996 0x8a41158b37049a 0x18a20d0c0b9002a 0xb3c3c986e1139e) (w 0x120415c882b1576 0x543d5821b012e 0x15143f941e58172 0x25c23c8cad073e))) (q (q (w 0x189c2ef81e483cf 0x343441587d103ce 0x1a6c0d080430096 0xa443828015045a) (w 0xd4c0f841a18172 0x2b7c3c980d30fe6 0xa44382801503de 0x7960d080c30172)) (q (w 0x1fcc5dd820d1b4d 0x1c14061881101a6 0x2e400a81a10522 0x541158b37099e) (w 0x7940d080c30172 0x79e188892a83cb 0x11dc19580091899 0x15e4459807508f2)))) (q (q (q (w 0xb042ed85dd114a 0x1ef439c882b1576 0x68410d8097101e 0x1a6c02587ab14a6) (w 0x1c1405c8015045a 0x133c0f287d10522 0x30c1158229166e 0x2605c80150342)) (q (w 0x25cc57f8af90c51 0x2e4651875d002a 0x2020d0c3e90012 0x328c4a5841f174e) (w 0x83c58540818012 0x1a431441e590da 0x7c600480151296 0x187420482ef08f1))) (q (q (w 0x9562c7883311ca 0x95408680c30341 0x7943f1861703e2 0x5440883e90102) (w 0x11fc1488705012e 0x2405c8ca31296 0x118c12b84788103 0xb042ee89111166)) (q (w 0x954023882b1576 0x25c40787bd0e72 0x1a6c3d5894b0436 0x2043c98015045a) (w 0x1c1405c8617174e 0x20aa0d0c0090522 0x68402188a50582 0xa4438280970c2e))))) (q (q (q (q (w 0x1e4c05c87ab0436 0x34ac21b40818102 0x328c04087e3062a 0x2e4004847f1296) (w 0x2d6a004c801002a 0xda42d6401583de 0x295c22081df004a 0x20655d85d51182)) (q (w 0x84c5fa8015055d 0x369410940158316 0x1c6449980310316 0x25c0e58718812f) (w 0x97414b40978e92 0x6c410687491092 0x2e63a4809708fe 0x145c0d0c3991781))) (q (q (w 0x2e410b885b006e 0x25c23f86190316 0x2e63a48ac30e92 0xdc28b802f0341) (w 0x2d1c30c89db1752 0x25c23f80b917ea 0x1e6a05cc7490316 0x24cc3d4806909fe)) (q (w 0x5ac3a480b9012e 0x62c10982291692 0x2e404b847f035e 0x1a438c40b98e92) (w 0x25c5e041a18e92 0x36c442441a18342 0xc0c5df41af97ea 0x27444f18121073e)))) (q (q (q (w 0x1e7405a842b1212 0xcc04a86ad1396 0x1eb404b8bc1006e 0x8ac5a4824111ea) (w 0x68410b893303d2 0x5643a480b90316 0x25e3a481a11266 0x68600483d1152d)) (q (w 0x14ba0d8c2f7061d 0x301a0f2c3fb07de 0x302c15041e9862a 0xf0435241f1962a) (w 0x141c28086b10d7a 0x2f24352420d8d4e 0x2d54004420d841a 0x96606d815884ab))) (q (q (w 0xa4622a84570e49 0x1adc5c8820d1329 0xa82106c12101ae 0x7ee11b8b1503f6) (w 0x22177cc370d75 0x12c3b4430f8ed6 0x12c3e9432b8d06 0x10ac3fa43478d3a)) (q (w 0x126413043d78d6a 0x4945028d1084c3 0x22092c049018a 0xdd400443e98a62) (w 0x1206074890886eb 0xc5439f803505c5 0x134e335881e899f 0xef404882cb0acd)))))))) (q (q (q (q (q (q (q (w 0x102c16f82830502 0x23942ea87ad04e2 0x331c2c788330ade 0x5ec18180ad0cda) (w 0x1b8c10c839d0ef6 0x305c3f28d470fea 0x3b40708069006a 0x33c439f84cf0e0e)) (q (w 0xa64061873d1026 0x200a048cb3f0436 0x2df441242cb92f2 0x2194197848709fa) (w 0x1cfc40f8381006a 0x1a439f40918122 0x14c650b873e899f 0x2f440f78c3302d1))) (q (q (w 0x2442988af10566 0x354c298c6770123 0x62c124454b8392 0xacc5e881ef0426) (w 0x14c42418af1056e 0x2f44599854b0392 0x14c46a981c915e2 0xb439f41ef8392)) (q (w 0x7be2678cfd03de 0x2b8a124cce108e9 0x18742ca88eb1aba 0x350a267c0ad0c4e) (w 0x1e2298c92511f6 0x30f43c1454b948e 0x15fe28387d50f8a 0xa8a2c8c20d0d59)))) (q (q (q (w 0x36722cdc0d30582 0x16b60cd82370502 0x4441c683871425 0x22e460946019822) (w 0x11ac640460f874a 0x248c004461786aa 0x19065c387068c53 0x221e8c3d10011)) (q (w 0x90c00442418482 0x14b629680088487 0x22297c52f0011 0x147423f44838906) (w 0x14a6294800888ff 0x221e6c3cd0011 0x14741ec43cf879e 0x916122800887b3))) (q (q (w 0x22244c51d0911 0x147424346559392 0x197e4f88008890f 0x22335c87d0011) (w 0x29dc004469b93ca 0x1afe55280088d4f 0x22370c6e90011 0x217400443f187e2)) (q (w 0x1ba654b80088dc7 0x22382cac90011 0x2bdc004473995fa 0x1d7628e8ab08e93) (w 0x223b5c51d15f1 0x2f840044779969a 0x1e765cc80088f27 0x223d5cbb90011))))) (q (q (q (q (w 0x147440c47bd97d6 0x1f8e51880088fa3 0x223f2cc290011 0x300400447f3958a) (w 0x203e4f680089003 0x22408c9d50011 0x292c0044485890a 0x7160e280089033)) (q (w 0x2240ecc690011 0x18c4004452b8a56 0xc6628e83188c63 0x1812414cb7b0011) (w 0x147443446058a3a 0x217643580089057 0x22434ccfb0011 0x14745bb486b99ba))) (q (q (w 0x22e64f3800890fb 0x221afc51d06bd 0x147455e490f98b6 0x24a649480089247) (w 0x353a49fcb570011 0xcbc004494b8a3a 0x69e0d38008865f 0x22a31ac51d0c69)) (q (w 0x14746bc408b8a3a 0x24364868008932f 0x224cfc51d1645 0x14746c941d383a6) (w 0x222e44580089353 0x2219dc33b0011 0x1a8400440f381e6 0x1b6e36d80088d43)))) (q (q (q (w 0x2e24e4c51d13fd 0x6bc00440b98a3a 0x14763ec8008835f 0x220f2c1e50011) (w 0x1ac43640099b32 0x273e63588048fb3 0xd7431b84ff0e41 0x39c0ae80eb0ea6)) (q (w 0x27561e8896a93a3 0x29224ebc9d119c9 0x21f42a749e5850e 0x1c424f3c79b18a6) (w 0x253c36b49ed96da 0x275c677876b07a2 0x2f9449c49f193a2 0x2bc40328d1516be))) (q (q (w 0x10dc1ad49ff838e 0x254426c849305fa 0x33bc4ff89f11b7e 0xacc07d803901ea) (w 0x71c03289d11212 0xadc0328d2f13ae 0x27444eb81c70566 0xb1c25482a48073)) (q (w 0x1e82064c0c908c2 0x272c4fc8035022e 0x7e45e08b03062a 0x1c6403287a90f5e) (w 0x1b3c43187ac81f7 0x245c07480db0f3e 0x2c2208bc0390efe 0x113c22884e907de)))))) (q (q (q (q (q (w 0x1b3c324879f06b2 0x72c01c877f0f5e 0xd6407e844e86b7 0xe946d5879a81fb) (w 0x3f43cf8d2508ee 0xd6c1a586870f42 0x72c03287af022a 0x30c49086ce86b7)) (q (w 0x17241ad89091792 0x9c42e185bf1166 0x1ebc11b8117012a 0x225c0bd80390efe) (w 0x120c49c41178e32 0x3ee07d8719022e 0x245a08bc06509b9 0x4d402d435b81b6))) (q (q (w 0x1221bc995026b 0x2f24352813f0dfe 0x232221bc121086e 0x2cec23383a50436) (w 0x59c390862b0e5a 0x22bc397871502d2 0x1940fc8b69169e 0x245c0ab44a980d6)) (q (w 0x1d4c01b890089bb 0x2ea2324c06b1396 0x14d44c046ff9a5a 0x32ac55c87950d56) (w 0x86c10a81cb1982 0x23542ea865905c2 0x19437f817b04de 0xe448b8095198a)))) (q (q (q (w 0x287c3ca46ff886e 0x2c543cb87870d9a 0xb740bd85d511aa 0x2f1c6c882190436) (w 0x1bfc07480db0066 0x1bfe0328039086e 0x3562397c0b11385 0x1bfc38a88cb086e)) (q (w 0x1bfe01c80950e5e 0x44a139c2730541 0x50c106472f91e2 0x27604e89fa841b) (w 0x14d456d84690ab1 0x15640f1856c88d3 0x1dbc09685b090c7 0x270c0ce45b18d52))) (q (q (w 0x270c55c419d8eca 0x295a478c5b10eca 0x13ec28d490989da 0x18c1d78399095e) (w 0x198c2a98cfc895f 0x6f60de8c3289f7 0x6460b681bb0321 0x1e6c1fec3fd0a9d)) (q (w 0xff248bcd410fa6 0x5e41354921850e 0x50c35d417984da 0x26561a5871892a3) (w 0x164409a8bc50f41 0x1ddc27e8774826b 0x1b841e8866a93a3 0x113407687108cd7))))) (q (q (q (q (w 0x19ae1e887490cd6 0x217422680350e21 0x23c43be49d787a2 0x11d431385df0ec6) (w 0x114c20f85b10ede 0x6c0ce48f193ae 0x254354810d0222 0x1c3c3b884471022)) (q (w 0x161c2ca85df0ece 0x1dcc3b784750c4e 0x275c229841f0b62 0x5720cec8b10dda) (w 0xf44478819d150a 0x26e4376419d8cd6 0x1c4408180e9073e 0x6a43b789bf0186))) (q (q (w 0x19ac1e885b10c46 0x203c04a89d708a6 0x120c5334103833a 0x2b0408187690cd6) (w 0x1d6c081c1030ed2 0x2a3431c8a9a833b 0x1dec3b38771186a 0x2c544b78c56888f)) (q (w 0x7c611b81f08cd7 0x11fa3adc0e70ed5 0x1acc09c480f90f6 0x23c60ae8b528273) (w 0x275e660842519f9 0x25824f8caa30d21 0xef42f945938b26 0x8ac4678c028be7)))) (q (q (q (w 0x233e14382dc8457 0x1d4c48cc0b71231 0x1ac67b893293f7 0x19447889fb93f6) (w 0x25fe29a897e93ff 0x371a502c06502ad 0x281e6558d2908c2 0x16a24ffca0513fd)) (q (w 0xae45e08cab13ae 0x46c09089c319fa 0xaa64d682150552 0x2f0443d8a8102ad) (w 0x285e0738b00940b 0x281c642875f06bd 0xb7c2eb88fb15b6 0x28145238cfd1956))) (q (q (w 0xb4c12f82a90436 0x285c08d81210572 0x1ae212fc9fb0112 0x1f445e88d330cba) (w 0x8ac10b42a99692 0x97c1548d15030e 0xae450b811b0242 0x11fc25a425f93f6)) (q (w 0x61e68a81870356 0x61c5f28b7f1a65 0x2834642418793f6 0x148c2908231077a) (w 0x15441948a628357 0x177c32c82db13ce 0x13340d5865312ce 0x32ac29a8bc109de))))))) (q (q (q (q (q (w 0x13fc6a0871f19fa 0x211c4eb85508553 0xaa4266c5590cde 0x32ac29a84ff1a82) (w 0x133467e42a999fa 0x277c35e44cd9956 0x17a427949df99fa 0xb6c0d581e308fa)) (q (w 0x198c32c85df12ce 0x33f429a836f13be 0x78c2148a628357 0x211c16d85510a9e) (w 0x2b6c339866f0bbe 0x1cd44c484cd0356 0x2f0429a82a90eee 0x93424d8cfd1956))) (q (q (w 0x21ec5a081568357 0x27ec0d58186849b 0x61e12f824d0112 0x153a0d5c91902ad) (w 0x23ac423840b096e 0xaa617085d50bb2 0xedc1de896b1909 0x11fc09081150552)) (q (w 0x250427f8a68822b 0x270c04a81148553 0xaa406e811f0236 0x33f46558bc10a6a) (w 0x86410b81c70436 0x61c12680890356 0x4564ff89fb04be 0x4540c5880f1089)))) (q (q (q (w 0x45603c89fb13fe 0x20a0c3c3a508f1 0x341c46740839b22 0x93603d86b88357) (w 0x203412fcd7b00f1 0x125c24984fd0a0a 0x102e46a8b148553 0x133624b84930ba1)) (q (w 0x124c03c8aad1b69 0x5d40bb8171092a 0xc0c259880889e7 0x170c30584030552) (w 0x1ae22e8c4950926 0x30342e8826d0142 0x24341188b4918aa 0x1ef42db894f076e))) (q (q (w 0x1dcc0b8817702ea 0x174624984990fc6 0x141c40684cd0f95 0x303a266c0791a06) (w 0x13342f4c6190552 0x5d40b884950926 0x7fc2a846b982ee 0x16dc606846f168a)) (q (w 0x20243e58acf13f6 0x35ec40682a909fe 0x1dcc24b84950926 0x31542e887d1102a) (w 0x1ae40b881771692 0x30620ffc4cd02ea 0x12d42db8b4502f6 0x202456789fb11aa))))) (q (q (q (q (w 0xb84154822b0baa 0x86c1168695028a 0x5dc0b88b49092a 0x124c6bd87fb02ea) (w 0x2c5c606422b892e 0xed40a288530552 0x2d2417e82f90d2a 0x1fec0ba817702e2)) (q (w 0x1f2a17cc815073e 0x1f4417c83af09fe 0x5c424a822b0a36 0x35ec406817702ea) (w 0x9a462a84970926 0x5d40bb81711692 0x8ac2f487728457 0x5d40b884950926))) (q (q (w 0x3034664422b82ee 0x7b458b833f0b6e 0x340c283880d0f96 0x5dc40484b30606) (w 0x12540ba81710926 0x141403c87fb08b2 0x5c43a181ff0fda 0x8ac03c817702ea)) (q (w 0x1f2c1548b168457 0x13cc6bd880d09fe 0x7fc11587e30e0a 0x125c17f84990926) (w 0x1fb422c824c83ff 0x20343e581ed06a6 0x1fec24984fd0a06 0x5dc0b88b490582)))) (q (q (q (w 0x1d0c0ff878d02ea 0x20540bb817502e2 0x73c681880c8457 0x124c0ba81ff092e) (w 0x5dc123890c839f 0x203443c82a0849b 0x2c542df88410b92 0x315412687d1046e)) (q (w 0x5ec0e786190ee6 0x124c1158809096a 0x1e341608497092a 0x5c43a18b4903fe) (w 0x1cb20b8c17702ea 0x5d6596805d19da 0x1c1a0bbcbcd0dd5 0xe7c33d8da10bc6))) (q (q (w 0x1bc430d803111a2 0x2f340bb80b500f2 0xcbc41583d882ef 0x10e420341cf8702) (w 0x8ae255847683ff 0xe7c08086c508b6 0xe6c19f802b006a 0xedc0bb8149073a)) (q (w 0x306c37d861b0826 0xf2c37c83ef07e6 0xebc6844177816a 0x186c2098177049b) (w 0x21cc0d14177816a 0x5dc154c1710362 0x5de05a84130c36 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8670789433004099371039),(1,1026919682631073931),(2,9664806928),(4,1058466873409724530),(8,846849518089030855946956030024),(10,69823841746828046554751146),(11,14564114486),(17,1282437145588709876344517400990511179273355296),(20,8707854109071897878667),(28,118210050777247),(30,1058448728380383377),(31,544755278406032920444406988938),(32,126456119107681),(35,7890565457472423925014783756255249),(38,927828394320977935),(39,37783211921946417352228890),(44,716157013214765195),(45,1277980),(59,7637740264971633303691),(60,1425454),(61,4464548965583463874585),(62,7674624745370176069774),(64,170158797597620390137328398109107162447898),(65,102265050865723),(68,1753174),(69,119861331779699),(70,282270278373146871828672757766),(71,2028471242300489109506482273075206),(72,932347938948333688),(75,127005874454574),(78,299616249482075199291347124249),(92,1040432126954569774),(96,788221205060747406),(99,8043618172539943247899),(100,940939013525403961419945697309),(106,122407096840672632358789126),(107,9664208929),(108,284361177655804617240852458975203837999482091549876258),(119,8117553796211801309340),(121,71032915280008501645238386),(123,1666430276136091730),(125,571993284628053033502072299552),(126,581898013425370781073156456587),(127,995399433578709153),(129,986406528108871734),(130,856711332602670283501880361034),(138,69823362131476081516896302),(139,8671005642625087955083),(145,10551785325185745502233),(146,18136064221712409658892305),(154,1277985),(156,2332638054761113455934175862538257),(157,10470162465),(160,1179681),(166,1130531),(169,11806461178465904492561),(170,986402681496264843),(171,1368202),(172,1400970),(173,102266997989527),(174,1859722),(178,14905419600110310195234),(179,1384586),(180,1417354),(181,1482890),(184,229),(186,113810057846817),(187,7785458344844214853662),(188,767611684168065468537604784168),(190,11437526291494759424041),(192,1035927976296177703),(193,10847144907794660253702),(194,579424854020289055635369484460),(195,12986944725439192760337),(198,120410415964299),(199,113811198918801),(200,8486344547104082747565),(201,12987052816778589241376),(202,117570471193471488694116358),(206,8080493622092751953943),(208,777500097263769103972054827067),(209,1026937277166207174),(210,12987327536355388866592),(211,842273745968218226),(212,15705358563),(213,299610809352780439751368302624),(215,8523422683936205430898),(216,1026938926433640587),(220,10994736874783114616842),(222,932341891634405515),(223,129207784300717),(224,60149335686491133622616095),(226,113260301795358),(231,7896156836881067597963),(232,1053944579064430763),(233,70729097265501268822294642),(234,1053944578930204810),(237,19109802617489906538005272892369387551),(240,7870367244415686452791706793541649),(242,121510330515570),(243,127007486197961),(244,127008023118031),(245,270367),(246,1058470170803470504),(247,102816082419832),(248,6369444191570174390306302847287351),(249,3579078221848289452046),(251,702640713217089569),(253,6369444173129812637842476311650351),(255,36573843362474465589395478),(262,6510092321),(264,792729752825061391),(275,247603725700719154157431570448),(277,29319845736436971480891424),(279,126457662898204),(285,123615100291544634567647238),(286,11289920815357093109778),(288,100617462112370),(289,102816485367922),(290,102816619585650),(291,102266796671155),(292,106393220434204796455190560),(293,11585253399457786454071),(294,113812742217867),(295,282270278373169389826809610246),(297,37783211944482009621430304),(298,1058472919313989746),(299,117269494288329120636485649),(300,94018915770523),(303,1062978719843835950),(304,134702188298408),(313,37783211994004011390222378),(326,11806208973589042167833),(328,117269494288334069109948482),(334,8633913962000344662043),(340,968390482010357899),(341,11806479223652350337056),(342,85768417288256),(357,14630715485),(360,842260002139545633),(369,932356186829086859),(375,15436726296),(376,932332544376094766),(377,14794739153262386675778),(386,3579060206902842753046),(388,579421832443488121039536513038),(389,1058470171138973835),(390,12027736546106405347334),(391,1032479775902164654429017956383),(396,8486484176836486152307),(397,579425459663930110100766834826),(398,936862535235526815),(405,7600878292668978028559),(407,102816619053134),(408,8670996655769617293516),(409,128107534688406),(410,1058470171944542346),(411,1012672734756945604285275889698),(412,127007620407462),(413,8671010171516301705330),(414,126456051449903),(416,2535600816706162261670368614023197),(417,32342344752912628957028366),(418,10551929459065653248025),(419,927820696128839695),(420,129206509478058),(421,87421711687819),(423,849264650346164774728439889952),(424,14905428604010761609222),(429,788217356501565579),(430,71032730812578761746538634),(431,70730241085243671794761843),(433,117659959279639),(435,96722736381093845670412320),(441,113813212414094),(442,71335294367430789385797746),(446,127558181560496),(447,1044962122311065646),(449,29319845736435318991872026),(452,15705358542),(453,4685689757393953241241532473016346),(470,69823546689005306452033710),(472,125358554357905),(473,71946777714159531832689697108019986472),(476,127008761258150),(479,1040432130981044275),(480,129206508986507),(482,7505328435577908255056601729613842),(483,96218677125259),(484,12470512453668838203410),(486,118211795902578),(487,120410819158130),(488,120410953375858),(490,8043483056850581823504),(491,119852807954519),(492,119861130453107),(494,846853145309220564801958363154),(495,16617236399593237087901235419493253126),(496,57491484122092335728539755907505143818),(500,124258908258418),(504,124259109585010),(510,36574286156377732552261664),(517,15237528551280588808230),(518,8412692696942356586638),(520,119861331779735),(522,963220717485135060304172531784),(526,8412710711340798935190),(539,96217938272289),(546,128658296782878),(547,62477407509958680832727770880264437814),(548,1053963273782313099),(564,4237311749011185027091816076414821594164592668),(565,1026942225773822109),(566,262473513392659557448776220682),(569,124807925784691),(574,194620672491619),(575,15705333875),(576,986384536400289931),(577,129208120270962),(578,1017933376915914866),(579,15436898419),(580,1062974317032202355),(594,13651113095330674655303),(596,6862977012776387600449),(598,113811198795915),(599,70729798219254223424815249),(603,1040455769877454919),(604,1044962121573064870),(609,1621353597059530792),(612,128108541313192),(615,106690950599804599530684447),(617,15705358456),(618,96218407903247),(619,765697708895248445),(620,1035927981598785678),(621,1035945575932190859),(622,788221754682327190),(623,11437787561850562945079),(624,1058472370967634059),(627,15436169263),(636,1044948926762188973),(637,15939040835254534996024),(644,1819512530419695662),(645,117570471175457090184601610),(648,129206509232267),(649,12987052816778924843040),(652,15237573621365682618418),(654,8671010163818981802098),(660,124808731189362),(661,1099007517198532722),(662,134155586650226),(663,134154512908402),(664,126035128862779262621941786),(667,13872496542212319518776),(672,297140974714950986839901093940),(673,11437526291493953937430),(674,1058466322915647630),(675,16443449524),(676,309514329630138465305336471574),(677,1058448728715903022),(682,3579439765654531617179110517549393493321203744),(687,14351864145614343323654),(688,13651153631026661179442),(689,8744783628215493673102),(690,14315123789751604543522),(691,2312442300355490579888528234397714),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(695,3449143),(696,3514655),(697,3547451),(698,986406528176349339),(700,3481873),(703,65894058065260926329946143),(705,3449113),(706,3514649),(707,3547417),(708,188022327369750),(709,129204361584779),(712,270360),(713,12654759199330011447313),(714,3547423),(715,113809185431598),(716,29319845736435318991872029),(717,94905288935630121780789279),(718,14499591248083033849922),(719,71032804604059206840443037),(720,1445724207648178236),(721,10884029392041627942946),(722,12618090910408166268998),(724,309521584070535900715876286496),(726,427413762655321143917864083924467887513646),(727,3383599),(728,12214255649),(729,15436537953),(730,3186995),(732,26296202859679909463449626),(733,102266796662953),(734,1589839395724034140),(736,10588683330128273858582),(738,3547447),(739,3383611),(740,3416379),(745,1130563),(751,3547457),(752,3187043),(753,36573585072016539659739153),(754,3187015),(755,542278793642921171429886263318),(757,14942313105852063088706),(758,15052993570294320398402),(759,16443408573),(761,103367400765086945107173401),(762,19647110820264355939172366),(763,3383631),(764,3481935),(766,3187027),(768,240186967199484584104573526038),(770,66195625441946408410243187),(772,1711502556964552764),(773,3514711),(775,29319845682366284872990737),(776,13825269824),(778,3514715),(779,68916852337807882366197899),(780,1044962122311065775),(781,10604331038),(785,1040450275608510671),(786,15436169318),(788,1062978720179241074),(789,10470113308),(792,1130610),(793,1666447868389384290),(794,842273197286178931),(795,15704604778),(798,53497365842395795596451862),(799,32947139672586426409041964),(800,86867928883230),(801,3579064710499651502097),(802,118211393175753),(803,29319845736440270149992480),(804,8523364149784963571871),(805,4219253764885110406635521900691482),(806,3416435),(807,3449203),(810,986406529451376754),(811,1026919683100868776),(814,64681995983901793487945753),(815,1017933926604423282),(818,2454431560583041301546289728946210),(819,8633918497494601515146),(821,284755831075917288663650066470),(822,10551929453568162258970),(826,12765561280205473407007),(827,15436726392),(831,36574286205931623916429337),(832,27808651550416138681237526),(838,708154901664426648692720926751),(843,15436021807),(845,842273746773524594),(848,571996610391591634844800704626),(850,1130520),(851,8671010171515966210162),(857,11843327642267988451354),(863,1058472920455127154),(867,927820696397815889),(868,13023964301730452537376),(874,15385102504420222361626),(875,8412557566959812821131),(877,571993588077137183757495582822),(880,124259646742642),(881,1062978720179503218),(884,777500097263769101223275757627),(895,4685796232327512740683547532599351),(898,9003029041347177382002),(901,262474119626695491017844785186),(902,16443408569),(904,12214943798),(906,12483379258),(908,1130560),(910,71032804635591001771557038),(912,13825556558),(913,549957784193497929607120731413282958934050),(914,14315123807345938333762),(916,14630862938),(918,1130592),(919,16624574865262352122691598),(921,70730683825120790760251596),(923,16926990841650492131713038),(924,1058472920589443186),(925,8296213655892576140887563882840074),(927,1130616),(929,98967590600828),(930,1040428282691272873),(931,986402129592967232),(932,8338914727845095194738),(934,309521584070576447408052830240),(935,15705358510),(936,986402128519151755),(937,113811198828682),(938,1777869),(939,122406174417886809864421391),(940,981863890114289680),(941,6899902034917492613235),(942,837770147146154099),(943,986391134678147211),(944,1058448728514576522),(949,6899902034917157068915),(956,124257230536818),(962,117660227149882),(969,1017916332539568242),(974,124256894992498),(978,8670902055984361103424),(981,71032952232058840738758770),(990,1099002568590942322),(1003,8043744286519219970071),(1004,69823878766430177478303894),(1005,8670996659618042208395),(1006,98418103279782),(1007,12987543773460409483296),(1010,1098993770350174322),(1011,117656066662489),(1017,1017928976990388338),(1024,986406527370879090),(1032,8412701704137785655410),(1036,1058472919582457970),(1038,1058472919582482546),(1041,37781108803955435071840270),(1044,8080642274973436698738),(1045,8080637788417044865139),(1047,125359158403281),(1048,113813011112078),(1049,3383583),(1050,2629919),(1051,19647258430245742634549270),(1052,15435874393),(1053,11437373169657520209951),(1054,19647258389713345988214801),(1055,10551947470165694996502),(1056,126035128903319903525101618),(1057,29319698112935438443741216),(1058,8523413693231168676015),(1059,3449209),(1060,1040432681274704047),(1061,837722313356206107),(1062,68915745429563624255717533),(1063,284755528881373903497283764246),(1064,3088737),(1065,36574286124865180886564896),(1066,12986944725439260139551),(1067,2892063),(1068,3088695),(1069,8633913992245169733770),(1070,990912328974811250),(1071,113810124955694),(1072,36574286084320138245832736),(1073,67964488909673283996701188193312374818),(1074,8486434621845811880075),(1075,1058466873409683663),(1076,846779546564911218),(1077,68915708536074926610923634),(1078,8523422700980246069390),(1079,8412692695292820635790),(1080,1053908840372248633),(1082,990912328437588107),(1083,96218677100583),(1086,113257550340174),(1087,240188176272914189469111025689),(1088,86441553801713007995387935),(1089,10551947470165694996494),(1090,7674777888649368551563),(1091,86871082803233),(1092,1466506),(1093,8338910223695510675570),(1094,968374535870169230),(1095,11437526296992653131814),(1096,86871888756769),(1097,8043708259925788049435),(1098,11806479192865622130736),(1099,1058442130840871051),(1100,8412710711340798976150),(1101,100617059385513),(1102,10551974489564368805902),(1103,123617277192009961460531234),(1104,2629947),(1105,309514328670813196232205615135),(1106,19647258394216945615552526),(1107,37782916796570231252451357),(1108,932341340871843994),(1109,14362427478),(1110,309521584070535900715809177632),(1111,87420771991598),(1112,12215115830),(1113,3514721),(1114,309521583664748077784295014425),(1115,1445708812874547232),(1116,842273747041992818),(1117,309520072249192106574746091552),(1118,990912328505090187),(1119,69823878784448976383066262),(1120,3383643),(1121,68916852369334729495330955),(1122,8523229028602338467990),(1123,66196141946244982651985978),(1124,29319845686888028321480733),(1125,1130620),(1126,837756952402681914),(1127,11806461178467179749408),(1128,1040449725382910154),(1129,87420771762254),(1130,3383607),(1131,36574286156372784414244886),(1132,36574286084320138514333728),(1133,2629943),(1134,19647073926779507122053142),(1135,101167352037399),(1136,2810167),(1137,1292563883072208918),(1138,3449175),(1139,1292580927314640918),(1140,26599578080272879938953242),(1141,3383639),(1142,309521584070549423609117614102),(1143,2547999),(1144,1040449175492542602),(1145,12618117929805699014681),(1146,1040432131183337622),(1147,117659958714422),(1148,2892119),(1149,3416445),(1150,12214599737),(1151,932333094467510411),(1152,932341891634380959),(1153,37783211921949165929889821),(1154,1860035030454681622),(1155,127008023109770),(1156,71633466912552109795049504),(1157,102815008776220),(1159,68916815462319288170643570),(1160,29319845722916825407553568),(1161,12282151050),(1162,8634058125027579355278),(1163,62266394847470969388761120),(1165,932356186828955787),(1166,309514329630174494103362068497),(1167,932341340804694166),(1168,36574286156377732552253472),(1169,6936818044912748806259),(1170,3416411),(1171,2842967),(1172,1058472920119394418),(1173,113813011112134),(1174,129207784399021),(1175,990912328639307915),(1176,1044962120432017583),(1177,1040432130981970062),(1178,64685206127272410331078795),(1179,126457662914590),(1180,129207784300683),(1181,128656686170142),(1182,85766269542459),(1183,1058473471284396146),(1184,1053928081825734717),(1185,13824950319),(1186,13825851456),(1187,19647110820264355939139598),(1188,128656686366774),(1189,71031291804385585078034547),(1190,981870487116439579),(1192,1035883995898322977),(1193,932347939015483531),(1194,819740898450939932),(1195,571996609764109550677930729494),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1200,11806208971939372072977),(1201,544759813427198308464242081834),(1202,8634058125027579117706),(1203,3383667),(1204,3039553),(1206,37783211921949166198521888),(1207,3039543),(1208,113261911916591),(1209,102816753819802),(1210,37783396497499936803749944),(1211,96768432914478),(1212,119854821285981),(1213,1040449725517127703),(1214,19647221536763092773609498),(1215,13873000950870357991480),(1216,13872496542762679066649),(1217,86869271273502),(1218,1400686012351053880),(1219,6442983481),(1220,128649974456375),(1221,4464580488031405129753),(1222,1026919682966642856),(1223,1414224295198343194),(1224,986400482137440410),(1225,4362543159),(1226,87421711687744),(1227,69823399115032921807872115),(1228,106390084357094681826557981),(1229,6863008486290155315225),(1230,125358554357967),(1231,986405979695562867),(1232,309521584070553912365539541018),(1233,129207784136843),(1234,11474271174598773309472),(1235,129207784038539),(1236,94904919883651758474739738),(1237,96216797241383),(1238,1058448728581857422),(1239,819742001720664094),(1240,13651108582383788974135),(1241,15705358474),(1242,96218677321870),(1243,11585073225236054728730),(1244,29319845686869884500394006),(1245,927808051544481870),(1246,32040297801453765893636102),(1247,1058466323049865370),(1248,1396207697464320022),(1249,1491001),(1250,309514329630174497402702397472),(1251,1035946125889749142),(1252,581894387828566615445524963443),(1253,1040449725315760270),(1254,114363102093451),(1255,1015897),(1256,128658296979510),(1257,52780249374743),(1258,70730241089747271422132338),(1259,128656685604951),(1260,96768164479022),(1261,1053944579802620042),(1262,13872496542762007986201),(1264,103915862720668),(1265,932356186829086879),(1266,309521584070553915114050027549),(1268,103915862761628),(1269,932333094467453067),(1270,118208171425846),(1271,127000640020519),(1272,79170810601488),(1273,1058466322915647686),(1274,126456319918127),(1275,3579078226246335963158),(1276,932353985255563403),(1278,122407096840658888262115334),(1280,1292583126337929242),(1281,309504657042854804172140847118),(1284,16926990841650492131688462),(1285,824254950284402785),(1287,13356040329),(1288,29319698144469983294652438),(1289,29319698144468883111936022),(1290,27808651491856696322809878),(1292,134702725243050),(1293,29319698112917294823981078),(1294,29319698112917294823981070),(1296,10551803340134145040406),(1297,564565645462391544464620978314),(1298,1040449725517127830),(1299,12765709902292852490266),(1300,29319845736440270149648410),(1301,4612122915974116999197),(1302,4612122915974116933661),(1303,936862535235395729),(1305,15705358400),(1306,8412701700842472407194),(1307,14020088509750865256508),(1308,26599578134303431016497166),(1309,12214345785),(1310,15436054575),(1311,127008761045161),(1312,127008761110697),(1313,12987052816778052313120),(1314,1044962121573015718),(1319,96218408689806),(1320,2398346971400487747601),(1322,932332544376094859),(1323,37782916774043986778521632),(1324,63140865388218089759925032312006836290),(1325,1765468785135386664),(1326,2515308503280075497729613917339700),(1327,14020088505352482938909),(1328,1058466873409265803),(1329,31738066224962816346259490),(1330,113812742217870),(1331,126456051654710),(1332,927827290380312637),(1333,126457663111222),(1334,86446239720617418101612566),(1335,1058449279075721355),(1336,2398324453952106733582),(1340,136128400686889749762659555718424179056646),(1341,68173412163607),(1342,517286689366230118061172669833153459150879),(1343,968390482211700934),(1345,711647914283884559),(1346,986403780672577675),(1347,269902967976462551764787347462),(1348,846853145309220565352855535686),(1349,13825212463),(1352,118207567044691),(1353,8412701699742960402574),(1354,3039579),(1356,1589819052812550214),(1358,981871586695684126),(1359,11806353092076122865689),(1360,1540347084392824919),(1363,37783396411922745173434393),(1364,15436726319),(1365,1058466873409249419),(1366,8560329705972183711912),(1367,122105197422654854925770786),(1369,916177787583101432530488442964),(1370,129207784562893),(1371,129207784661197),(1372,11806479192865622130720),(1373,11806479192865622065184),(1375,837701420219359255),(1379,19647221500728248306376718),(1381,788217906391629969),(1382,932332544577454225),(1383,1044962122311327951),(1384,1058466323519676623),(1385,8412701696994047139994),(1386,8633913992245169840270),(1387,1040432130981806131),(1388,117269494144196338226946082),(1389,14020088512500852293692),(1390,36574286124867380446691360),(1392,93696068076206599713513494),(1393,10551929453568162258958),(1394,113808983597131),(1396,128655074705455),(1398,1058460275534053515),(1400,102816485294234),(1401,819754099772031030),(1402,13651153631026661310546),(1405,113260301500449),(1407,1040432681274695830),(1408,11745214602),(1409,7933036814229268979851),(1410,1040455772025569454),(1411,7711671320714378879023),(1413,1040455773166624934),(1414,8523413693780991590574),(1415,129206643671210),(1416,916113412467674390415538610231),(1417,7708093146764150929878369727389722),(1418,11437499272096421175334),(1420,12987489725869653237792),(1421,1040450275608436886),(1422,96718677547955175890878481),(1423,8412701699739739078795),(1424,128653464518689),(1426,111833681639768119432634418),(1427,720663362090942603),(1428,129207784546474),(1429,12617969311018801094687),(1430,10604380193),(1431,7600896314770914394139),(1434,26296202859679909463449614),(1436,986391134678106271),(1437,8412526042313250930856),(1438,1053921484755968033),(1439,96768768688283),(1440,1058449279075737739),(1441,96722736381154319414001696),(1444,98967590600768),(1445,128649974784033),(1447,99517547667599),(1449,1040455773099507878),(1452,571996609764109550677863374870),(1453,8375664084311025746090),(1454,121510666354899),(1455,842269349196808334),(1457,87421577068602),(1458,85768417255452),(1459,119853277724761),(1461,126457663143994),(1462,118209782210698),(1463,37782510941183411468107802),(1464,968374535870095503),(1465,66497856779740531735527564),(1466,927808048926826553),(1468,7600878300365559554063),(1470,1058470170803527855),(1472,810745251451093022),(1473,1053942929327112222),(1474,129758144512139),(1476,37781108803955435071840278),(1477,1053944579802652841),(1478,123314123386405015691821122),(1479,113254932684857),(1481,990912328639144093),(1482,65893393987035604224016527),(1483,10604478497),(1485,729175),(1486,2398346975798534291481),(1487,1058442681200550027),(1488,120407731724443),(1489,1753177),(1490,128649974718551),(1492,96768768655499),(1493,1058472916629209118),(1494,15704121368),(1495,70730646913613845308473515),(1497,1026919682631098536),(1498,15705161902),(1499,120406858768467),(1501,8670996655768945770638),(1504,15705161792),(1505,1425511),(1507,96768768565387),(1509,87421711687776),(1510,113811198697502),(1511,927827290380279867),(1513,8671005660219421343883),(1514,12618469225971206258775),(1515,725166961584111755),(1516,53332555817024),(1517,1058449279075877039),(1518,7600851288121161269392),(1519,927828395059970191),(1521,86867391995934),(1522,124806650757288),(1523,8412557571359201657000),(1524,65893947393870761792094364),(1526,100617059377291),(1527,1058466323049701515),(1528,68916852234211894783967389),(1529,103367622207080622914215958),(1530,1040432681274720431),(1531,114363102224523),(1532,69823878640316744065187990),(1533,711631420401696798),(1534,8523364137141049614495),(1535,11437499272096421175318),(1538,15705358383),(1540,3039519),(1544,710606902247952746125117874198),(1545,10551893412126692392977),(1546,963872585442344983),(1547,7896138809287613046923),(1548,11437373169657520111647),(1549,1294369),(1550,932341340871843990),(1551,11806208974138932191257),(1552,129207784317098),(1553,777516413555760094553181634604),(1554,8412557569709665673355),(1555,15705161775),(1557,96218677239953),(1558,1062978719373934731),(1559,12349530250),(1560,11806461196059701379097),(1562,122408351372412926619615298),(1564,15704121411),(1565,8670902060383414247575),(1566,37782289463144991374442527),(1567,8043708243427744768027),(1568,206716307021912),(1569,123315045737123898500644930),(1570,1058470171944280203),(1571,240186664156269352916145717279),(1572,20771215915288153484462613428554760226),(1573,986401578629161038),(1575,102814874558560),(1576,113643491624268673533354039),(1577,927841584031473721),(1579,111829881506892948957519927),(1580,1053962166686457949),(1582,129207314768041),(1583,932341891298746414),(1584,15435563055),(1585,113256207949902),(1586,102261091672122),(1587,981886981669904411),(1589,8322293849),(1590,85769960824925),(1591,927827291655610446),(1593,708167595791243854139286085654),(1594,1053900592759693335),(1595,932338592024764462),(1596,113260301246494),(1597,284753715345052498618726211606),(1598,15436464266),(1599,15436726336),(1602,128657491869786),(1603,1040450275608486038),(1604,1058470170803527819),(1605,1026919682631073959),(1606,126454440779806),(1607,8043618171432042995739),(1608,15435423768),(1609,15704318048),(1610,129207784521866),(1611,128657222615129),(1612,1058460275534192779),(1613,968374535937319057),(1614,126458468614234),(1615,188030850195478),(1616,15705358460),(1618,15436726368),(1619,15436726396),(1620,309521584070576447957808676896),(1621,15705161852),(1622,12987070831177367224352),(1623,128658297012282),(1624,128658296766492),(1625,128658297274458),(1626,8633724803119682150415),(1627,8486484127351483146333),(1628,12986944724889504055321),(1629,11584825526706189361181),(1631,15704342561),(1632,15705161824),(1633,1058466322847604819),(1635,16926990787607296603275286),(1637,1441251940679155744),(1638,12482723873),(1639,36574286124867380379582496),(1640,37783211944481459865616416),(1641,128656686399546),(1642,8412701699742826209419),(1643,1425487),(1644,6862837367098044964922),(1645,259998238514953939953316651042),(1647,842269899086864539),(1648,945838393240854617),(1651,1499274),(1657,103366643802269),(1658,124807120396443),(1659,12550791339),(1660,510079051633395754579089604622),(1662,15705161848),(1663,581900130816564151434351984796),(1664,10551830369978246414353),(1665,1425515),(1666,309512515282083774287235506190),(1671,12986944727088460570656),(1672,10551803340134145040398),(1674,1058448728514699406),(1675,12765709902292852555850),(1676,932343540901822630),(1677,15436537920),(1678,126456118911040),(1680,15436210240),(1681,8671005645374336917646),(1683,11843354666614263267366),(1685,1040455772025577647),(1686,127008761061542),(1688,11879653422),(1689,8412526041763293757582),(1690,93469629595694),(1691,100061397123095),(1692,1414190210337841178),(1693,27506087995559712257204238),(1694,2398324453952576544793),(1695,927789357228875799),(1696,113261912113209),(1698,102266795671609),(1701,1058459725174530187),(1702,32947139713105627036581922),(1704,2535585955985303143781221217329166),(1705,127005338452137),(1706,284752808613717738307371589654),(1707,284752808613717738307371589657),(1708,309519768837001462063827255318),(1712,1000285777286429109445917474850),(1714,1058466322848489614),(1715,299616551934913580619228512281),(1716,2398324455051618361358),(1718,26297162157928485549760526),(1719,1026919683100909743),(1720,68915671624574580175487142),(1722,119857371389982),(1723,102814740209757),(1726,927784407883046935),(1728,12618009843414642122777),(1729,981884780364947479),(1730,102258943934521),(1731,15435825199),(1732,100066161795102),(1733,96718677800160054364004384),(1734,35188063330327),(1735,981897974974750798),(1736,102265050898493),(1738,15703998511),(1739,8486322015906839584791),(1741,8276094665860160089353458796740640),(1743,86865781137438),(1745,450657930411919904025178538010),(1748,8486434619096563007647),(1750,1589803657770450986),(1751,12765556771658043711519),(1753,12618117935304398225478),(1755,309512515282083774287235506198),(1756,648586519216644111),(1757,4665493998454194643506903682244640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1742cb890709cd 0x5c40d142f9873a 0x1b7c0f9895a8347 0x229217ecd030fe2) (w 0x257423b87a109ae 0x20cc30e81490202 0x2541cb839f0222 0x1e840f986ce85ff)) (q (w 0xbe417f41f38f3e 0xfcc1e5804302ee 0xbc01681a307de 0x40444842ff804e) (w 0xf5423b43b58242 0x4040f98b070442 0x18741cb8149073e 0xed408882ff1066))) (q (q (w 0xb8c016802700f2 0x10c0bb82f9012a 0x68c1f783f30796 0x9fc10d8946804f) (w 0x221c080cc2f0426 0x55c0ac871900da 0xbe404a8043004e 0x2802013c39d02ee)) (q (w 0x1a1463981f381a6 0xd5c31242e38d1e 0x365217cc505180a 0x9c17c890706ae) (w 0x265c19c86da85ff 0x41417e43398936 0x249468187f10292 0x124528858d0572)))) (q (q (q (w 0x4160fc839f1a02 0x9d408282b705c5 0xac01a82ff0672 0x241c1aa8357006e) (w 0x2cb419f83b705f2 0x5dc20780270736 0x7cc41f4105812a 0x9d664987fc83e7)) (q (w 0xdc49982e38b66 0x41403c8b0106ae 0x4040364105804e 0xc40ab81590e32) (w 0x25459681050086 0x165a036c02702ee 0x9c4838a6505f2 0x934036402780da))) (q (q (w 0x32d2013c0b5004e 0x18da036c0791a06 0x104c05a41019a06 0x1f9c4164027804e) (w 0x20c6c8877e820b 0x9e01380b28107 0x27e2000c0010de1 0x2c404441778826)) (q (w 0x62c5d7424d804e 0x1ac4808217037a 0x5c458f83d285fb 0x11e447c840485ff) (w 0x9de13f82768673 0x3e403f81470c55 0x258405e821b000a 0x187423a82e1153e))))) (q (q (q (q (w 0x183447585df0b0e 0xc0c5078395080a 0x1e40b383b7012a 0x50c12684270ea6) (w 0x1a9438c888904ee 0xbe203fc02702ae 0x1e40ae807f0976 0x1fe01381570ea6)) (q (w 0xc0c00285930809 0x1fc1cc839700c2 0x1d4c03c83b7012a 0x9dc0a1824d084e) (w 0x55c35287191112 0x177c4b0407f804e 0xebc23c80050c4e 0x50c13b807f073e))) (q (q (w 0x1c644448079084e 0x9c3a981570d4a 0x2e8c23c4005849a 0x101203fc145073e) (w 0x1fc1cd83031746 0x17542ee88eb1166 0x2dca13bc067076e 0x2d7408d802b07e6)) (q (w 0x5544e6839907a6 0x2e6c20343b580ce 0x1fc30e88eb076e 0x9dc16f82b9076a) (w 0x1fe03881450442 0xebc0a089f11421 0x1d6213bc3b7073e 0x187423a895d159a)))) (q (q (q (w 0x4845cd840511d6 0x27341cd811b0606 0xedc04a827702aa 0x9c0028067049a) (w 0x9de49885b282ab 0x9dc1818ba30671 0xbdc49a839f0a2e 0x30ec60b82fd05fe)) (q (w 0x2540a2807f00f2 0x73c033824d076e 0x55401380b1000a 0x1e7c5ec887e80ff) (w 0x9de1db833f06aa 0xe741cf83030671 0x1ab421382770732 0x554038807f0282))) (q (q (w 0xedc04a800500ce 0xbf2002c24d004e 0xb8403c821b1876 0xa5430685df12c2) (w 0x1a445cd8803080a 0xedc04a8399075e 0x1e841c088d3049a 0x1439681cf0d6e)) (q (w 0x256a03fc0270162 0xd5c1e982f7126a 0x1cb4058839106aa 0x5020aac027000a) (w 0x5541cc807f075e 0x9c00288d30606 0x177c55c407f8702 0x101c14a860d02ab)))))) (q (q (q (q (q (w 0x4844028b9b1006 0x73c3c4807f13f2 0x143d086b70e5a 0xedc04a80b1049a) (w 0xffc05b4005804e 0x1bfc582407f800a 0xaa41e6847f04ea 0x224209872d06ae)) (q (w 0x9c3b787a100fe 0x1bfc586407f800a 0x2da0e7c005004e 0x41c5b2424d800a) (w 0x11dc15c8b6708b6 0x175430e82dd08f2 0xbe40bd8d34820f 0xdc08388d504de))) (q (q (w 0xf2c1b080350056 0xeac1c983f307de 0xae0b8839f133a 0xac18e82f900f1) (w 0x104c04a847f039e 0x26ca015c027049a 0xf344ce82a903d2 0x5c412684130056)) (q (w 0x22cc0d2402b80fe 0xb844b08c76820f 0xebc34181070bba 0x19c01b839b073e) (w 0x1401384130e22 0x1fc002802b016e 0x28ca015c0051386 0x270c3d6843312ae)))) (q (q (q (w 0x1c6415483cd08fe 0x1ab403f80950826 0x2dc002802b0eca 0x1d4c63e402b800a) (w 0xac1ab824d120e 0x14582402b804e 0x1420980b680ff 0xe74033815c820f)) (q (w 0xac08389e300fe 0x278c03c84e7004e 0x1fe013802b020e 0x9c01581071235) (w 0x1d4c5e1402b80fe 0xfc41e9407f804e 0x69659c810787b2 0x402083c15d020d))) (q (q (w 0x22240d281070e3a 0x1fc3128b0d02b2 0x140ae80270ea6 0x5dc05b407f82e2) (w 0x1fc0158121000a 0x5c41804005804e 0xae0b88898804f 0x21ba03fc1711445)) (q (w 0x5c4353410782e2 0xe0b8800282ef 0x11aa0d2c171105d 0x5c446141cf82e2) (w 0x9360b8886c83d3 0x2a4a13bc1711469 0x5c432b42f982e2 0xbfe0b888be85fb))))) (q (q (q (q (w 0x2672180c1710819 0x5c459d436182e2 0xe4e0b88be68723 0x2fe21d5c1710839) (w 0x5c440843b582e2 0xf660b88bb287ab 0x21aa1f9c17115a5 0x5c41d8440582e2)) (q (w 0x10360b88d328763 0x3092207c171121d 0x5c45f8441d82e2 0x11ae0b8884c8873) (w 0x2632237c1710b3d 0x5c43ed449382e2 0x6160b88184892b 0x35c224bc1711915))) (q (q (w 0x5c42b1449982e2 0x12ce0b88cd48957 0x2eea25dc1711add 0x5c419d44cd82e2) (w 0x135e0b886d68677 0xcc2273c1710e39 0x5c40d7433182e2 0x13ce0b88616835f)) (q (w 0x1f620d8c1710361 0x9743bc417182e2 0x150e05085428ac7 0xdac05e8a79017d) (w 0x340c2828bfa8b27 0xbac57a459780f2 0x109c357459f85d2 0x188c0028c868b6f)))) (q (q (q (w 0x17a627f87b08ba3 0x340c25d8cf70e89 0x6f42e946178486 0x17443d946238976) (w 0xbf43118d028c57 0x185e2f482430c2e 0x17a415b84ad0ba5 0x185e30b8d0319ee)) (q (w 0x154420f84250c55 0x14d42cf89670cb2 0x1efc3db87c1050e 0x1aba311c5e90f32) (w 0x188c30b46578142 0x182c32b85888c2f 0xbac11b85270ca2 0x2e843da462385d2))) (q (q (w 0xb9c0618ad50886 0x2dc48f469585d2 0x162430389250d2a 0x132c134806b0cae) (w 0xffc2f486171a06 0xd1414d883a8caf 0xa6e3578285183e 0x171414d43458f32)) (q (w 0x162430685df0b2a 0x1e6432b86f3015a 0x1efa14dc6170f02 0x163c53188470aa6) (w 0x227434482330446 0x10c0318d6914e2 0x340c24d82ed0e36 0x1abc14285d1083e))))))) (q (q (q (q (q (q (w 0x185c3c0829b0f66 0x1b42119c7990bd2 0x52406180c5007e 0xfe41cf83af1436) (w 0xdcc1cd81e907ea 0x1edc1198301020e 0x4242e8841f062a 0xb9c04d81f30f6a)) (q (w 0x1ecc357812b05d2 0x17a430b87810536 0x5ec46e403f8f32 0x35c25c86af020f) (w 0x86c1168517012a 0x1bcc3248171063a 0xa6c3d98315007e 0xfe2f487991a06))) (q (q (w 0x2f6a0a4c12d0d5d 0x2e74357423388d6 0x28fc130429b857e 0x120c2958929037e) (w 0x2ae43c0426187a2 0x345c3da42ed9686 0x23044b3859f04c2 0x1f0414382ed0baa)) (q (w 0xba417387990f7e 0x1aba130c03f0f76 0xc064b386591302 0x1efa130c2610f6d) (w 0x1e043e087991b16 0x177c344822d135a 0x35b430680430096 0x9843d980ad0b12)))) (q (q (q (w 0xba417287b70292 0xd120a4c03f0f76 0x18342ef85950b8a 0x17443d980ad0b12) (w 0x120c55a833a868b 0xfd656881a286e7 0x1ecc3da831506a6 0xdcc11b862303b6)) (q (w 0x1eec17482eb068a 0x5243d881f9007e 0x7246a982328293 0xfc3dd81490f02) (w 0x35b413087b283b7 0xba417289ad0086 0xa6a119c03f0f76 0x49c1198781018a))) (q (q (w 0x49e3cc81db0da2 0xa1c2cf896905d9 0x143c3df87c10c52 0x4bc01f87bb0392) (w 0x49c3cc822d0d12 0x49c0a48780824f 0xba417589b0824f 0x110c4938c9e825f)) (q (w 0x1ed43d980d3015a 0xb9c1b984e70ba2 0x120c14c812705d2 0x1ec20a4c03f0f76) (w 0x1d2c0a481db8a0e 0xb9c6d74149824e 0x2b4315423385d2 0x81c1a481130662))))) (q (q (q (q (w 0x165411b82a70366 0x141c3d886530ae6 0x8cc3da81270e96 0x52409786510c2a) (w 0x68a089c03f0f76 0x1b441f781cf0622 0x30c06289bf089e 0x8cc3da83530226)) (q (w 0x194430a85070f62 0xfc3dd8149025e 0x1eda089c1270e96 0x73c6b686d10252) (w 0x68c46883110f66 0x113c02183ef06c2 0xb941a984cd137e 0x4be01f87bb05d2))) (q (q (w 0x1ef401383fb0011 0x2624186bf156e 0xd4c2e8831507e9 0x98607685d28293) (w 0x1d2c28387b1025e 0x44e0898781024e 0x1a043e084590f6d 0xba417382e5015a)) (q (w 0x191a097c1130f6a 0x1edc60d829b88b2 0x107c17482e70f82 0x42409787b30ba2) (w 0x1d2c0ed81130f6a 0x137c2964113824e 0x154425e8533127e 0x23ac2e2865918a2)))) (q (q (q (w 0xa1c21284030c1a 0xb943cc87bf0f6e 0xfc3dd848305d2 0xdcc2e841278f66) (w 0xe43a585070f62 0x1eec08986f3024e 0x1ec357412f807e 0x1edc3e082c108b2)) (q (w 0x1d243da87990f7e 0x9a401f87bb0906 0x49e093812f0f02 0x141c3a5843705d9) (w 0x10943d985d10f62 0x177c32c8551083e 0x167c29a865312ce 0x1efc3db87c1050e))) (q (q (w 0x44c37981270f32 0xc0201fc03f0f76 0x345a089c59f0a6a 0x1aba093c2e905ce) (w 0x4be3db87bf0866 0x73a180c1430d5d 0xf441a988670c8a 0x116410686468663)) (q (w 0x140c3d883310f6a 0xb9c0978a2b0da2 0x1f043db879905d2 0x4bc27e87ba825f) (w 0x48460e412f8f72 0x9bc17686f3012a 0x128c3a587b11832 0x13f43dd85050a06)))))) (q (q (q (q (q (w 0x177c2e2865918a2 0x1094201860d11d6 0xa1c089812f0f66 0x1e643df87b70f82) (w 0xfc3dc82e905ca 0xac04a89b8807f 0x13ac061898e8057 0x139a089c35304ee)) (q (w 0xb946d9412f8906 0x120c586427785d2 0xd261aa82f8868b 0x100a1facd030f75) (w 0xe7c01543f98b6e 0x2734379802b88a6 0x19540fb80c30aea 0x6341aa892f0966))) (q (q (w 0xfc3b387990362 0x1eea0d8c3d10f6e 0x140c27f87b91032 0xd6461c41f7806a) (w 0x1ec440081f70caa 0xf520d8c5d30362 0x2b520fbc0b10aea 0x12a43df811f1416)) (q (w 0x1d9c3db87991a06 0x69a1fdc7bb007e 0xd6c67341a781d6 0x1d9c0d38d0307f6) (w 0x1a220d3c7bb007e 0xfd401b83a5078e 0x50c3d8844f0672 0x1abc43a80e9084e)))) (q (q (q (w 0xb940d380950ba6 0x1ecc3db879905d2 0x298467341a78362 0xfc3b381a70673) (w 0xc061808798834f 0xfee13b88f90a25 0x114c18084378f7e 0x6c43d987b7034e)) (q (w 0x1e641a787c0834f 0xc0613b83fb084a 0x11ae01f80410ecd 0x4cc180827f035e) (w 0x69c37981b10f66 0xfc3b387990f6e 0x1ec445e85d28953 0xe7c254874b0a0e))) (q (q (w 0x114c475861d10aa 0x1ecc21283fb04ee 0x69c37981330362 0x69e3df87b70f32) (w 0x6c617482e70455 0x5140d884590f81 0x1e641d887b70d12 0x6c61cf81a70f6a)) (q (w 0x14543bc82410721 0x6bc30c81bf1482 0x141c3dd874b0906 0x1ec401f876709fe) (w 0x49c4938276837f 0x69c3da87c10f6e 0x6fc2e887b30f7e 0xdd401485d2837f))))) (q (q (q (q (w 0x1ce427a8b290362 0x69c241833b06e6 0x98c1da4029837e 0x5cc47a81d103a6) (w 0x74c0e841b18482 0xfdc38685ef035e 0x9040d884110a5e 0x2e2c14b41b182e6)) (q (w 0x1a6c20887e483a3 0x340c0c581af03a2 0xfc3b381b10a8e 0xa43dd81bf034e) (w 0x6fe5ad87928363 0x175446081270f6d 0x8a40df8781112a 0x6bc109827f0436))) (q (q (w 0xfc3b387990316 0x340c3e081a70f6a 0xa601487bb0362 0x1edc014846b0f7d) (w 0x69e06d85d28053 0x6c63e0841f0535 0x1ee40a485d10f6a 0x1d2c68185050f76)) (q (w 0x6fe17482e700d6 0x1f0413f81550f01 0xe3c5fe80390bf6 0x141c1d287b90e96) (w 0x1a240df87b10a06 0x4640218121028e 0xb9405881a7111a 0xfc3b3879905ce)))) (q (q (q (w 0xa42cf87c082ab 0x100c303864d0f7e 0xba417286af084e 0x5563db81550f66) (w 0x9320d3c1471595 0x141c3d881bf837e 0x1d9c05888f50e96 0x119c21b41d1807e)) (q (w 0x1ecc3cc813d0f82 0x554368813d03a2 0x1efa0e8c7b70f32 0x5543db80c11416) (w 0x1eec61d806b023a 0x1d9c282874b09fa 0x30628187b1007e 0x30606081d10f71))) (q (q (w 0xba417283f90f65 0x1d9c05881be83a3 0x9fc17641bf807e 0x1d2c57f81d38f82) (w 0x1ec427f85070f76 0x1e640e880b1037e 0x1e020dfc03f0ece 0x3ac6b285450226)) (q (w 0x247c06184430f6a 0x1ec43a58c3b00d6 0x13f428185050f76 0x18540df87b9090e) (w 0x19442ef85730c16 0x30411885270ca6 0xb9c0aa86d1027a 0x1d9c3cc82e905d6)))))))) (q (q (q (q (q (q (q (w 0x1ae3db8029007e 0x1efa060c2bf1975 0xfc3b387b70082 0x239412681d08227) (w 0x34ec04a86130086 0xba417381f30466 0x1e6403586f30266 0x1a2209ec1130f6e)) (q (w 0x10c0248545075e 0xfca0aac06b0de6 0x1b4406181bf83ce 0x16540aa8d11021e) (w 0xd4c0a481d10c1a 0x1bcc099813d0f6a 0x44c3db879900d6 0x1fc226413d8f02))) (q (q (w 0x4f40ed407f869a 0x17440d288d0827b 0xa4227899f02ab 0x141c3d8826106a6) (w 0x174209ec13d0226 0x4cc17482e70362 0x1edc3cc806b0de6 0x7420d8c7b50226)) (q (w 0x6c43e08127124e 0x4f43da85070f62 0x49e0fc83f50f6e 0x9fc32680f717e9) (w 0x1ecc0e883010c0e 0x13fc3d88b0b0f7e 0xba417584cb08fe 0x1ac37981330052)))) (q (q (q (w 0x1d2c0c587b70f32 0xfc3b38113024e 0xc546a5815c81ef 0x1a2209ec18b1616) (w 0x212404a822d1826 0x1ac379813315fe 0x1edc01f87670f32 0x1bcc09981d30226)) (q (w 0x1d2c3db879900d6 0x6c607b87bb024e 0x7440d8813d0f61 0x19442ef85950c16) (w 0xbac11885270ca6 0x1d2c3db802905d2 0xfc3b38113024e 0x442014c0f70f76))) (q (q (w 0x177c2ca82e109aa 0x86c02189468363 0x174c0e58ba91266 0x23d45fa809504fe) (w 0x1ac37981330052 0x1d9c0c587b70f32 0x44c093874b007e 0x2b5a014c0f70f76)) (q (w 0x31140ab403f812a 0xbdc1e9817680d7 0x144068810e81ef 0x154429c8a628227) (w 0xf2c01341278aa6 0x2d7c578840c83a3 0x19520e9c1c91a2a 0x51c64d41db86a6))))) (q (q (q (q (w 0x7460e883aa828f 0x9c460c801b049d 0x16542e2866d15c6 0x266c35541f38052) (w 0x189c2ef89c505c2 0x16f4656422b995a 0x115452e423388b2 0x1e72120c02908ae)) (q (w 0x4fc4b0424f8906 0x9c19d8b1a827f 0x9841e6841684c3 0x13d437142618676) (w 0x9845948159006e 0x2dbc3cf42618906 0x25412642638f42 0x251a13bc089049b))) (q (q (w 0xd0214dc1110b82 0x30c0e942bf88ce 0xb96571866d0086 0xb9e13688ef0219) (w 0x248a174c3331489 0x95a175c2d50386 0x14ba12bc029008e 0x163411888fb0c12)) (q (w 0xb1c0568a211712 0xbb642b8512858f 0x130a17bccf300f1 0x261441d43018c76) (w 0x13340e089f28667 0x4fe142813e8383 0xd0622c88b71571 0xd36467883515c5)))) (q (q (q (w 0x9021bac5310b19 0x154423a8cad04a2 0x20cc18f88470c3a 0x23a450d85b90b1e) (w 0x9021c8c0ad0cda 0x11d46568251064a 0x211c30e85510aa6 0x286c173858f1066)) (q (w 0xa42b443b1821a 0xfd6014856a87a7 0xbca1fbc0290e75 0xa42f542f38052) (w 0xfee014872487f3 0x1672208c0290bd9 0xa42af44378052 0x11ae01485408887))) (q (q (w 0x8a254c02913f9 0xa411d40238052 0x135601486648477 0x30d226fc0290c7d) (w 0xa462144e78052 0x1506014875689eb 0x652285c0290a15 0xa406c41958052)) (q (w 0x151e0148a5881b3 0x352046c0290119 0xa41ef40d58052 0x157e0148b8c87bf) (w 0x11a2b4c0291b35 0xa462440478052 0xa4601482908ad7 0x164a234c02908d1)))))) (q (q (q (q (q (w 0x39c26b40298052 0x1626118826c89af 0x187405e80f908e9 0x48c2c788330b06) (w 0x4cc142809b173a 0x48e07a8c8e81f3 0x183a063c109018d 0x4a42cc41318262)) (q (w 0x160e30288688253 0x3ea0b9c17305d5 0x22c51240fb84d2 0x14228408b8ba2) (w 0xbae1aa80e90ea2 0xd5401683610731 0x2b1a2ccc3cf0b27 0x1e4436f86990442))) (q (q (w 0x167603c85971a06 0x1dfc36781b70249 0x167434387a90de2 0x206418884b30106) (w 0x6341758381065e 0xf3c0d1836117ee 0x1a403c804308a2 0x1a72092c35505f2)) (q (w 0x6de11086910082 0x3014410890909d1 0xcbc0db89f50a0a 0xd8403c8bf70702) (w 0x1a409281751a36 0xf3c175818d05f2 0xd54227845308a2 0xb41aa8830824b)))) (q (q (q (w 0xde44e64175824a 0xcbc2cc82eb01de 0x6de09280e30702 0x1b840d48b0f0a89) (w 0xb401981b7004e 0x38c077817506aa 0xe0419781250b32 0x20f43d440ef85d6)) (q (w 0x63428087030d32 0x3bc40c893300f2 0x38c0168b970106 0xbac09280c30066) (w 0x3be1aa8381065e 0x18645d485170731 0x1e42092c18b00d2 0x3bc23f81251a06))) (q (q (w 0x494681417586aa 0x325c23c41b786aa 0xe7c58e85dd1166 0xe644e58b3d0ffe) (w 0x31d404443798f52 0x12ce3d482c114a2 0xc5451283cb0551 0x1c0c52880950966)) (q (w 0x1ea4160837900ce 0x1e40c681b7104e 0xd54077847f024a 0x340c34c417582ea) (w 0x11fc092818d02ea 0x7a2092c35501de 0xc542e882a907da 0x5d4415812482eb))))) (q (q (q (q (w 0x136c4cf412581de 0x6de077835507fe 0x7a609280690e9d 0x112c5c180c50055) (w 0x86c5e38ba9111a 0x1e413a84671192 0x28cc6028ca11962 0xf2c279813b195e)) (q (w 0x6341cc839f06c2 0x4940db80890c8a 0x13e20dbc1e906aa 0x27844f4816d0992) (w 0xbc0e882b3056e 0x191417c8005039e 0x20ac0768a85089e 0x3bc1aa8125036e))) (q (q (w 0x1a4441e86fa824b 0x20f4384416d8f42 0x19e20dbc7af0d3e 0x1b3a0e8c685114e) (w 0x1b120f4c77f114e 0x7a441e86ef114e 0x13b40b681b703a2 0x20c448839f00f2)) (q (w 0x38c4e68c170912 0x5d4415899f0186 0x49424a82eb090e 0x3be0778355031a) (w 0x49605688e70cd9 0xbe20b6c46712d9 0x5d61aa8069095a 0x1ea43c88d8b1049)))) (q (q (q (w 0x208a0dbc8270eee 0x1c0c36f823700da 0x340c41387770f22 0x19c02e8b2c83a3) (w 0x1254602405d8692 0x19542278155090e 0x5560ba807906aa 0x2ba20f4c1750e9d)) (q (w 0x7a41d683031ada 0xd24021817500f2 0x554077808900ba 0x165c1aa8451076e) (w 0x267c1a4806702ea 0x144a0f4c35502aa 0xc0c3bd88f71532 0x2241b081a30382))) (q (q (w 0x114c1f781e90b2e 0x267c22883b7089e 0xd24033805d02aa 0x68e1aa80ef02ea) (w 0x68c3b783610381 0xedc1f781e90b2e 0x224228844f133e 0xd24033805d02aa)) (q (w 0x1760ba80ef06aa 0x1a440c080490e5d 0x63444885970056 0x7941d58231012a) (w 0xdec081885d07a2 0x15145e984870956 0x3bc1aa849509d2 0xcc061817500f2))))))) (q (q (q (q (q (q (w 0x174074802d01c6 0x12611c82708057 0x5d403c802b1809 0x3a40718b968057) (w 0x229c37d415580ba 0x1c0c27484ed0e12 0xcc0ba80790a02 0xd540aa8399073e)) (q (w 0x1bbc07186c5005a 0x60602e80ed01d2 0x1b7a0d1c59300b9 0x14043bb8827058e) (w 0x70428087908383 0x68c1e7844908a6 0x3b4071817500f2 0x3bc01689cb0112))) (q (q (w 0xd5440c818102aa 0x68e015805d0066 0x38c0ba818d03a1 0x68c0aa80e901da) (w 0x2e220bac0ef00ba 0x1b643c48805046e 0xedc43384531372 0x38c06180ad024a)) (q (w 0xe7c1ce830301da 0x68c0c081550732 0xd540ba89cb0112 0xae015805d005a) (w 0x1d8c3b788a70ef9 0x13a4276802b0d96 0xe641cf815502ea 0xcc071802d01da)))) (q (q (q (w 0xae1aa80ef00ba 0xac0ae802d992a 0x38e02883f480bb 0xfea077c3d10899) (w 0x9b429b82390886 0x5561db8d3a824b 0x15420bac85b00f1 0x20a0c0c28715c2)) (q (w 0x32820c6c0e701b6 0xcc03289330b16 0x63409c869e8347 0x3cc10d822d0f5e) (w 0x3a40618117178e 0x36c37280e70f2e 0x232209cc1a30efa 0xe7c3d7880512ba))) (q (q (w 0x32ac5e389cd0436 0x1b94073879701d2 0x210a06dc13901b6 0x4e603886c7028a) (w 0x5160c58063149d 0x8615080210545 0x11d20c6c6b305bd 0x23ac4598407176e)) (q (w 0xf7a0d1c5d50bba 0x11e4193800708ae 0x22cc05f80bd08ea 0xb9c00d85c30b0a) (w 0x26c096873704da 0x1c06880288037 0x43444e847508f2 0x16142b888b3017e))))) (q (q (q (q (w 0x28a2003c09b025a 0x8f406884570a3e 0x15f42da844305e6 0x2141f580930af6) (w 0x2fc05e832d0016 0x232005c251025a 0x3422b8325024a 0x227423a847901a2)) (q (w 0x161c4198627021a 0x9bc128800b0b02 0x19842e189810aa6 0x4b404d801b000e) (w 0xd4c02e40078866 0x85412c811a8017 0x16c0a0812100be 0x306c0a08137045a))) (q (q (w 0xa61e087188037 0x340c0a18945197e 0x1fca00dc1410036 0x6c2c8405d8906) (w 0x1c2409987ae8037 0x2365f281ec810b 0x30b2049c24307d1 0x127c29141258396)) (q (w 0x4de04d82e6825b 0x363c6538503196d 0x4de14581368383 0xa9a0e8c8c515fd) (w 0x4da0f2c88f1356 0x22844674137846e 0x142c14841e9936e 0x15c445981131486)))) (q (q (q (w 0x44e22c8741102e 0x1e546328d670d55 0xe1c285811083db 0x22cc687847707f6) (w 0x298c2a742158ae2 0x8542ee866105c2 0x8e62f283fa842b 0x8f63cf80d30efd)) (q (w 0x946137817b0971 0x976132825d0a5d 0x2ab212ac41304a9 0x1c2c29142658906) (w 0x22243ce417d82fa 0x2a542b0429182ba 0x6b424942a9887e 0x20120d6c2170432))) (q (q (w 0x107c2e84085810a 0xbae6158078858f 0xbe639081590a0e 0x1e20c7c18f00f1) (w 0x8b403c432d878e 0x2f2c0a189948693 0x306c09a85910282 0xde64448b3886ab)) (q (w 0x5743a98b0d18f9 0x51e0a3834b05f2 0x11c41cd83031aa9 0xc7c23c42f9873e) (w 0x119427a855f0812 0x2b8c006827086f7 0xe66056883311aa 0x14ba1d5c8b31971)))))) (q (q (q (q (q (w 0x171413643ad8b12 0xf1e29a88268783 0xf2e2ec88470aa2 0xedc32c82310a31) (w 0x3945c985510562 0x31644a081b70a6a 0xf2c46782b9104e 0x1ea45a5845304d2)) (q (w 0xac611b8270836f 0x1e21e5c22900f1 0x2d7c03c41bb8376 0x22046048b1087bf) (w 0x600087a087d3 0x2ffc1c283ab0b85 0x1b2465643ab9aae 0x1f546c78aa687d7))) (q (q (w 0xc9c12043ed8f06 0x32b462089dd04b6 0x196405e80bf08ea 0x183447585870c3a) (w 0x2f60508d811426 0x1e212dc2e500f1 0x12942d241d383a6 0x11641de85350046)) (q (w 0x32b430e896711d6 0x4441c3847885cb 0x101a1f7cc11099e 0x211c2b788e50302) (w 0x1e42bf89448303 0x104e1db8a38880f 0x112654485fd07f5 0x1fa2225cb7d00f1)))) (q (q (q (w 0xb642d644899096 0x59415e81e08927 0x44405583d30886 0x189c2ef859502a6) (w 0x190c23c80cb019e 0x1dc41958683074a 0x1dfa24ac7690e1e 0x2b43c2878307de)) (q (w 0x154c42c8b14893f 0x2b415844a5897a 0x334416087168563 0x12ae212853505ca) (w 0x1dda259c0ad18f5 0x11146cb80ad09fa 0x64611481908993 0x22020d6c1ad15fd))) (q (q (w 0xe42176c45905da 0x4c04744db850e 0x2cac1378479063e 0x33c46a88b30812) (w 0x17542ee834f08ca 0xb046c581ab106e 0x12543bd4013850e 0x2243b2876311ee)) (q (w 0x1c1c501869c863f 0x1c7c00944958f2a 0x334c05683ef0f92 0x275c5e08cfd1292) (w 0x2b40ce41c5838a 0x4e2128012833b 0x6b21f7c5a302f1 0x1de20d6c18b03a2))))) (q (q (q (q (w 0x56e241826102b6 0x6bc69583b9062e 0x26da18bc4830316 0x1eb43bd882d0582) (w 0xe2e04a838a89e7 0x4ae3cf812b0d69 0x31e063838b14d9 0x4c427cc0950eb9)) (q (w 0x1c52098c18b0d0a 0x1164098822d173e 0x4c63c487910f2e 0x146640182cb0705) (w 0x147e1c08b191009 0x17246db83bf0b35 0x84a1dfc83f0b1a 0x8b429bcb9f02b2))) (q (q (w 0x18741df851f0a8b 0x62c05c883f1066 0x13fc28380790262 0x141c03c818b09f2) (w 0x330462c838289f3 0x4c406984f90a3f 0x141c03c84ff0702 0x10c421682148263)) (q (w 0x2b7416482cd01a2 0x14d422c896d0706 0x1e543b18d450f2e 0x1e243c587130efe) (w 0x65c1f740d18936 0x17742e182e1162a 0xb9c15e82bb0226 0x1df411b828703d2)))) (q (q (q (w 0xe0c22c8741102e 0x7a2089c0d30a0e 0x20143b782158582 0xe0a089c0d30226) (w 0x1e843d784f988b2 0x34c28c81130adf 0x306c24d813101a2 0xe2c1df40d18212)) (q (w 0x32ac089c0d30582 0x1e404b831719a6 0x1e2424f80888263 0xefe00386aa8717) (w 0x35143cb84590252 0x1e2c38987950ec6 0x141c06881310f12 0x13e43be41298702))) (q (q (w 0x26c1d8449f8ede 0x13e640b8c6b0d86 0x5ec13082550fe5 0x120c1d88cc70fce) (w 0x2221d8c817100a 0x15ee04a80ad04c2 0x34c2bd8db70761 0xe0428f43b1850e)) (q (w 0xec42b7451f89fe 0x34c28c849f0a3e 0x141c06881310252 0xc5c4ed40d18702) (w 0x62c0d78ba90426 0x306c0684129845a 0xa542d440d18212 0x4c63fa86b516ce))))))))) (q (q (q (q (q (q (q (q (w 0x23ec23480f5018d 0x175c21a842f1066 0xa5455c88d90baa 0x14d416086b50262) (w 0x1fd43c387eb0fee 0x8ec27a8468818f 0xca41f188fb0246 0x25b42eb80a903d2)) (q (w 0x3564160892111b2 0xa1c3fb85351b16 0x1fac39380c70eda 0x172063c7f50f0e) (w 0x9bc130817b04aa 0x175400988d50112 0x1db446782870af6 0x1fa43fb83170582))) (q (q (w 0x32143fa812b018e 0x1c9c3f587870f3e 0xe04283807901a2 0x1da46c587d4818f) (w 0x3463cd87830fa6 0x1b60218a6500d9 0xe7c4728bd5072d 0x34ec50e858f067e)) (q (w 0x4ae1de80d31106 0x368a12acabf12ad 0x23dc2128237050e 0x10be325839a852b) (w 0x7840a982bd1ac1 0x1142ef844307a6 0xebc0c986830c4e 0x4ac021842f073e)))) (q (q (q (w 0x1dc438780a50156 0xa542598c7b0ede 0x1161de80d30212 0xb0408981e90ed1) (w 0x224c3e987d5080e 0x54e084879b0f06 0x1e2422c8d8515b9 0x7863ca85d1083e)) (q (w 0x1aac6c28c1511d9 0x14d408481e10112 0x54c3bf87970f2a 0x44c03c41e1818e) (w 0x1eb44168295987a 0xebc6dc8a1c880f 0x2214465442f873e 0x4f403c8c3d085e))) (q (q (w 0x107c18a80d30212 0xa54402413d8ba2 0xa4343413d827a 0x2e43d087af123a) (w 0xa62e8841f027a 0x27435682950d85 0xa606980290112 0x2763d48295104d)) (q (w 0x22410b80430255 0x2c2c28a8805020a 0x2e40c581130c32 0x11fc04e85011a06) (w 0x54c0f084070052 0x10c13b4029818e 0x15c4441883f1102 0x34c3bd84f30b9e))))) (q (q (q (q (w 0x1b0c10a86ac8257 0x4f62e88017026e 0x1143b283e90f5d 0x34c095813d0112) (w 0x31c0a9802903c2 0x1160ab8b0a8053 0x1ddc3ff842511d1 0xa543ea412b904a)) (q (w 0x2e74358413d8f36 0x1f54160813d0ed2 0x4243cd87831126 0x2074046413d818e) (w 0x18c424183571116 0x290455a833b0ba2 0x2454499408d8906 0x340c38a806980d2))) (q (q (w 0x4f40468791062a 0x1f7447a41538052 0x6c417080950436 0x32b20d8c18b0bbe) (w 0x189c0f0c7890f0a 0x1e5c0d7827f0362 0x1dfc3c881531a06 0x54e014813d011a)) (q (w 0x1a6695806902b9 0xcfc021815514fd 0x23441cd82f505f6 0x25620aac3150e66) (w 0xf3451280951436 0x34c0aa839f06c2 0x1a403c85d1083e 0xa409e808d062a)))) (q (q (q (w 0x58c52d415582a6 0x115c1d48241086e 0x154c23a819308aa 0x20b408288050aa2) (w 0x1a7c3138663102e 0x25c13f81130362 0x126c0fc8145035e 0x340c04e41138112)) (q (w 0x2340a981550226 0xefa04ec029027a 0x1c4c3c5841f1456 0x1e5c3b18d450f12) (w 0x1cca089c77f0f2a 0x20120a9c5d10eaa 0x289404a8a1b1b6e 0xe7c1b083cd1386))) (q (q (w 0x17441b9841f02a6 0x25ec4dc415581a6 0x54c22c83b7073e 0x174420f87a104c6) (w 0x44c0aa87af01a6 0x4f401485d106e6 0x67c2b34113813a 0xb34170883b18a2)) (q (w 0x14fc2ef85c5108e 0x189c31081ab019a 0x78422c8391199e 0x1e2c04487890f0a) (w 0x1d8c6a287950e26 0x274014877f0f2e 0x20b41d8877c819b 0x120c185863082a7)))))) (q (q (q (q (q (w 0x201426d877c82ab 0x23f20b1c817020a 0xb2c0b18d05144e 0x220c2c689250cea) (w 0xe6c1cb8043067e 0x58c416421781a6 0xb2c1ba888082c7 0x187a120c0d30ef6)) (q (w 0x1dbc22c8cad0a62 0x36da131c0d311ee 0x9041318287015a 0xc0c09581630582) (w 0x1e82095c0d3042e 0x1d943d787ad05da 0x224095c12b042f 0x44c0aa80cd013a))) (q (q (w 0x1dda120c029027a 0x152447e426384c6 0xb0413180ad1b6e 0x286a131c0d302c6) (w 0x1eb43d080ad084a 0x9041cf82630eca 0x22406680d302aa 0x27409e80290226)) (q (w 0x85c61e815282ab 0xe7c1318d9482a7 0x22406681530256 0xa40aa80790226) (w 0x1fa2014c09d027a 0x1fdc3c382c10262 0x1a618a8068813b 0x17f405283c90021)))) (q (q (q (w 0x118c1fd82570bca 0x64c28983a70752 0x1fac39387e907ae 0x20cc03480890fea) (w 0xb7430686270baa 0x6bc347827f0362 0x1fdc160849b028a 0x1f1404e808d0f0e)) (q (w 0x27404687f11a06 0xa43cf80c70f8a 0x107c0bd84a4813b 0x2962e88b0b159e) (w 0x35642d482c70fad 0x31c3e287f70582 0x2743b682870f0e 0x336014879f0fea))) (q (q (w 0xe6c1bb820f0a35 0x12e41cf873311a2 0x1fa425e8d0308f2 0x107c1b985530fe2) (w 0x1fa2089c5d1062a 0x44c04487d70026 0x17642ee88471166 0xa1c06687f71b16)) (q (w 0x1e7c3fa809d0eda 0x1c9c3f587c50f0e 0x4e0f580c70052 0x18c116807d095d) (w 0x17443c24029875e 0x17440444063883e 0x27620f842500fb 0x157a063c1ad00f1))))) (q (q (q (q (w 0x62c3ae40cd8ada 0xe8423284768227 0x8b40c585368257 0x18746328478827b) (w 0xe9404a81111066 0x1e0c34281130096 0x141c03c818b0a8a 0x11e20a2c7830f12)) (q (w 0x304c419861d139e 0x1f54402869f0d8e 0x8ec27a4153812a 0x19f4349810d1486) (w 0x12c41988b308ee 0x17542ee838700aa 0x5561608abb114a 0x229409280431601))) (q (q (w 0xb045ee821b0a1e 0x62c089809502a6 0x3c1e941258212 0xa7c23e820b0c5a) (w 0x11341db85250a42 0x23ec56d845302a7 0x33c06585af12ce 0x29442ea85d70186)) (q (w 0x1f541608b1d107a 0x1f4c345822110fa 0x1e4283804d0e3e 0x132c24d8109024a) (w 0xa82026c1450026 0x20cc2e38111007e 0x13201fc2dd0baa 0x32c0a9404d827a)))) (q (q (q (w 0x43c45280c3019e 0x259c2d788330996 0x2aca092c2df0baa 0x180c1bd813d88fa) (w 0xa94085823b0c5e 0x118c0928053040e 0x23ec459855b08a6 0x17742e388eb12ce)) (q (w 0x10ec16f85d50bae 0x3532029c2c10996 0x17542ac855b0556 0x4962c6883311f6) (w 0x54e1608c310d61 0x15642ad82351a99 0x175c2e388fb0542 0x8740fe81530baa))) (q (q (w 0x1f541608053043e 0x1c7c3e987c710fa 0x13403c85070f92 0x4c265849b028a) (w 0xe3c19f88c6809b 0x17dc459830308ee 0x2542ea85dd0836 0x153a0a2c94705c2)) (q (w 0x15ac531847710a2 0x54e42984310592 0x6b626184e70c71 0x8940a9892112da) (w 0x107c21881450446 0x1e5c29a88530716 0x1c4c3c580130936 0x12c6a287630f2a))))))) (q (q (q (q (q (q (w 0x1a143c48783074a 0x2a41e94145809a 0x15dc0ee803a8363 0x142c15080730256) (w 0x33c2e385791166 0x22942ea85db0bba 0x2b1c1608abb092a 0xd1c4168237074a)) (q (w 0x42439e877b0d3a 0x1cc1b884768077 0x8ec2bc88b30822 0x176c2ee8431085a) (w 0x251c17081390152 0x1a7c36382870bea 0x1ce3be8741102e 0x17fc1fb862d0279))) (q (q (w 0xbcc20883f902be 0x33c231848f09be 0x2b6c2ac812b1486 0x259c47d88b3021e) (w 0x17542eb85dd1066 0x1cc16085351576 0x854085815480e7 0xec039832b1506)) (q (w 0x32c0d8403b8212 0x14242e3802100e7 0x8dc10a8d590582 0x1da46a087d50baa) (w 0xec38f87d301a2 0xee009843b0936 0x15942b8850b008d 0x88c24982810b9e)))) (q (q (q (w 0xf4c2d54155844a 0x6c6054815f8372 0x32c0aa8d591146 0x8dc1118495019e) (w 0x1dec34e8347105a 0x55608488130e7a 0x169c391896f02f1 0xf4c00c88ca8373)) (q (w 0x282405180a90372 0x8dc1438223044a 0x1df43a088170d3e 0x2aac38840198936) (w 0x77620d8313039e 0xc7c47b828f0b51 0x344404a86cb03ba 0x88c11281251826))) (q (q (w 0x4c38780170d06 0x514160804d0996 0x139c0dc42078a6a 0x67c194815103b2) (w 0x228c2d4896d091a 0x81c11b82871242 0x126c00c82c10a6a 0x1340a2803b02aa)) (q (w 0x42c6ac40198996 0xcac5418287042a 0xec0aa81090032 0x66265804d028a) (w 0x356428480cf00e5 0x1da46a087d5042a 0xec0aa80190e3e 0x51402684cb0936))))) (q (q (q (q (w 0xca447d84688033 0x248401dc5d707c6 0x362c41185a912da 0x12c1608535046e) (w 0x1a44402876f11fa 0x12e3fc88030f8e 0x14a039c5070fa5 0x1a2c43e87d50442)) (q (w 0x6428387c90e3e 0x10ec24d81450096 0x4f200cc04d0026 0xfe41fd862d0bfa) (w 0x15440958a43085a 0xffc4b388471166 0xe2c2ea85d90bba 0x4c21d849b05c2))) (q (q (w 0x14d43c487830f16 0x67c0d6404b8f2a 0x16a44b689210862 0x13d423b40538a6a) (w 0x65c55f88d68217 0x1e2c0388227033e 0x1e5c16682c90e26 0x14d402580530a0e)) (q (w 0x1d8c6a287890f2e 0x126c3c587830f2a 0x12e00c804d0996 0x1541d18307071d) (w 0x11f431683d309ce 0x113c1db833f0a4e 0x5162658453089a 0xf940ef83a309bd)))) (q (q (q (w 0x24442ad8a5708ee 0x22cc150812b028a 0x171c2fb896711f6 0x177406180cf0196) (w 0x2aec0c685d50bae 0x55616082370996 0x19a40f181450ab9 0x171c11385f90c9e)) (q (w 0x124c14085cd0b96 0xb0411b84cb0336 0x51606580cf0186 0x228c6ac81d90361) (w 0x132c06780cb028a 0xf120a2c155046e 0x18bc301846308fa 0xe1c05183f508ee))) (q (q (w 0x434336805100aa 0x15c4459864f021e 0x51427985cf0b96 0x1cf440984cb0876) (w 0x141c3bd8237105a 0x17fc09e41458fa6 0x139c17984250c5a 0x4ac5218463088e)) (q (w 0x23ec42388b315b6 0x175c2ec85dd12ce 0x4f629a87710baa 0x1541c3823b0215) (w 0x23dc22385128217 0x44404a81dd0112 0x290c06286cb0216 0x15cc4598847054a)))))) (q (q (q (q (q (w 0x19cc338866f0b2a 0x89c0f181d90ab2 0xaac55d8ab90336 0x1df41608535027a) (w 0x126c3b8870f002e 0xfca09ec4cb0876 0x26a203fcaab00fe 0x1fc06185f50422)) (q (w 0x22437282e9039e 0x20ec060817b012a 0x23542e3888f17fe 0xa1c11b82e10baa) (w 0x290c635812680ff 0x170c46a88b30cb2 0xaec1138197162a 0xa1c038849b057a))) (q (q (w 0x6e2060c8170e82 0x3c0cb81d907a6 0x171c4478bff0542 0x30446785d511aa) (w 0x132c24d80cf0196 0x205c3a08287046e 0x26a4028815e8183 0x16fc2b885c9021e)) (q (w 0x89c0cb8b150b86 0xaf415d80a30152 0x1fc06081e905ce 0x1c42658741102e) (w 0xa1c11b8079045a 0x1fe1fa84f480a3 0x5440548431091a 0x24844b680cf0196)))) (q (q (q (w 0x8544518d590b52 0x144060c2c10a6a 0x141c09e8237050e 0x64038804b028a) (w 0x14624d8013009a 0x15842188465011d 0x16a44b680cf0152 0xb0410a8d5912ce)) (q (w 0x21f43ea85d5046e 0x1c7c06887691a82 0x126c0a280510f92 0x13400c804b00e2) (w 0x31401d40198026 0x362c2d4892112da 0x23f41608535042a 0x1fe440188050ede))) (q (q (w 0x10ec026804b0032 0xc5c66b40198026 0xec1c587628077 0x12e00c80130012) (w 0x197c055841302ed 0x13624180c3032a 0x19b201dc0190075 0x177441988b30216)) (q (w 0xc1455d88a50baa 0x11ac43140518582 0x4ac0cd82810abe 0x23ec2ea861d05ba) (w 0x1c6210858d1066 0x2ae30188eb07b9 0x32c085823b0c3a 0x4443368055071a))))) (q (q (q (q (w 0xb04028860100e2 0x204c39e877b105a 0x10943004051860a 0x22401d819d00a2) (w 0x64009843b0012 0x8ec055403b8096 0x175402a838d0196 0x6746c5834d106e)) (q (w 0x1e418b876f11fa 0x201404482c10a0e 0x64009843b0012 0xec401872b0096) (w 0xdac11c80108077 0x64c28983b7064a 0x211c459852b0aa6 0x1774299853d11d6))) (q (q (w 0x2ae446c85d50bb2 0x4621282c10936 0x42025c31700f1 0x243ea8089171e) (w 0x1f4c3c187c90026 0x6600c803b0f8e 0x6600c800b0025 0x109465481ab0ef9)) (q (w 0x20140568d588077 0x1c6056818080a3 0x4244a180b90001 0x13447440ab8032) (w 0x118c1c2838707f6 0x133c28981930256 0x25c3b2819d060a 0x1ebc04484251286)))) (q (q (q (w 0x1c5c00980ab0012 0x1e843d6877f0f46 0x4c00580190f36 0x6601587188013) (w 0x22026c3cf00b9 0x216a004c1091836 0x137a055c933006e 0x4ac521846303c6)) (q (w 0x22cc55d8adb0ab2 0x196c33085df11f6 0x49e29a82c10cc6 0x13fc09388710a9d) (w 0x14d423f8619097a 0x2fd41188840824f 0x22b42a6827f0cb6 0x14d409387cf18c6))) (q (q (w 0x186425e8cab0582 0x1e46698cfd08fe 0x1cd403f4127984e 0x304655407f9016) (w 0x49c4a48237050e 0x2467e8cc119a6 0x15a2060c1091836 0x4ac5218411085a)) (q (w 0x240608bc0824f 0x11601580448183 0x174400b82870149 0x4f601587148257) (w 0x30ba0a2c02b0e7d 0x232a0a8c02b04fe 0x4f40a888ad0056 0x11fc0228089084a)))))))) (q (q (q (q (q (w 0x134401f4151828a 0xb0429a804312ea 0x12f4402885b04fe 0x256c30c818b185e) (w 0x4f40a281510ffe 0xac201fc47f0056 0x23541cc83d306a2 0xb7c0c685d5019e)) (q (w 0x13bc0664151846e 0x189c23b855d06da 0x12bc34e40cd8ce6 0x57e10d81d70446) (w 0x18741bd80cd08e9 0x163c419859511ca 0x15b42b28227008e 0x209439e881302be))) (q (q (w 0xa0c41682c1015a 0x542023c77b0502 0xa0c023818d0196 0x20b4160877b0e7a) (w 0x224056882d1ab2 0x1dec2808d03008a 0x126c3ca8803104a 0x24060803f08fe)) (q (w 0xc5412a40478026 0x306419b837a819b 0xb840668089015a 0xd3c2ef85c51166) (w 0x154456e86630cc2 0x35143cb85350b52 0x1c4c3c480630ec6 0x30401f847f0f16)))) (q (q (q (w 0x33602380130012 0x10c28982f90325 0x2b40388b350c42 0xfc51d4071846e) (w 0x54600480c10026 0x109445680710ef9 0x1c4028876e80e3 0x334095808902a2)) (q (w 0x30401f847f008e 0x42460d80130012 0x1ea428080b8807f 0x1eb44e180a4808f) (w 0x270c19940518eca 0x22421287af0a6a 0x11c3b2823700a2 0x1eb43bf80c108fe))) (q (q (w 0xfe01f87a10012 0x572023c00919f9 0x51402340518056 0x2466940478026) (w 0xc1148ba880e3 0x62c5c5825d0522 0x246138079035e 0x29601f801307a2)) (q (w 0x1ba205cc12900f1 0x12f422989311542 0x23ac45984fb0a26 0x17742ef85330b8e) (w 0xb0455c88d90baa 0x1e40d7827f1956 0x240098425184e 0x2940448071007e))))) (q (q (q (q (w 0x306c0048cc1008e 0x2a408840a58212 0x336085823b0183 0x43c05480a301c5) (w 0x1cd409380cd106e 0xa1c27f8a431016 0x22cc2ea88330582 0x25f2066cd8b0bba)) (q (w 0x2cbc6378a5f09a2 0x9ba071c1090da6 0x254400803110ee 0x312c32a83d513aa) (w 0x23ec06687cf01c6 0x362c2ea85d711aa 0x33608182871956 0x33404481c51955))) (q (q (w 0x24009810900e2 0x2ed40528047007e 0x1c60048cc10012 0x1c459084ff15f5) (w 0xa42038c0090212 0xac0d780510ac6 0xac004810100a3 0x296038803f0026)) (q (w 0x2892066c02b0e21 0x38e08483d10166 0xac41b82c11195 0x2ae44654101815a) (w 0x4f408080c30346 0x2b421282870056 0x1c406680e30112 0x4c01f8047014a)))) (q (q (w 0x25429983ac819b 0xf4420f8a250aa2 0x10a42a940e38ba2 0xf740c1830d0332) (w 0xf4c2f886030b4e 0x3406780cb0476 0x2b41a6866d1832 0x23ac42380e30112)) (q (w 0x17542ec883311aa 0x140440282c11b16 0x1e24395876f11fa 0x10ec24d80cd0ffe) (w 0x29403883810012 0x36009803f008e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058445978594336832),(1,98967590600843),(2,14161666199),(3,164713282907300581937537245383196120678425),(4,129208119935007),(5,15772377295),(6,1040433772866306079),(8,21468381204529357244437259084054586359679738642464),(9,127008224264223),(10,69823841746828046554751146),(11,14564114486),(12,14698537024),(13,794657),(16,1414163272303001611),(17,156547503123621811077211596800599508926496),(19,14228750536),(20,70729798219253672662245521),(21,14698537099),(22,1058470171944542410),(28,118210050777247),(29,3691698164114307475834812584394784),(30,1058448728380383377),(32,126456119107681),(34,1040455773435125967),(36,11437499269896189689875),(37,71032915225965307928395822),(38,71032915284526946693070962),(39,37783211921946417352228890),(40,8523382164183942815858),(41,1393961290683475173367363515274674768311623712),(44,716157013214765195),(45,1277980),(46,8671010161618616500338),(49,1040445325859037242),(52,70730683825120790692946095),(53,1058470171944280231),(54,8634008580482264195087),(56,1040444776103026719),(57,13825409071),(59,7637740264971633303691),(60,1425454),(61,4464548965583463874585),(62,127008090218582),(63,4746393364304425531284703336808454),(64,170158797597620390137328398109107162447898),(65,12483526717),(66,10604216353),(68,1753174),(69,8523377664983972364403),(70,8671010166018072305778),(71,2028471242300489109506482273075206),(72,932347938948333688),(73,1017928977057489010),(75,127005874454574),(78,1040445321497026649),(82,1040433780785422367),(85,579425761341856577561457639566),(92,69823066979073348911120430),(94,164715609056293214608402239853931062886425),(96,10551785325735635435527),(99,1040432129304018990),(100,940939013525403961419945697309),(104,11806844050964147191840),(106,14942272559708702466054),(107,9664208929),(108,34712057819312087065533747433459632737751801389090),(109,788217356367257724),(113,62480003920862672815812206777862651959),(119,990912328974418034),(121,71032915280008501645238386),(123,8671010166018542215282),(124,240186966387719739778397323289),(125,69823398970913880206139424),(126,581898013425370781073156456587),(127,995399433578709153),(129,986406528108871734),(130,14362312793),(131,50475051293364720217825302),(137,8523233532201562980467),(138,69823362131476081516896302),(139,8671005642625087955083),(145,981886975428763675),(146,390664928867130291536367067595805743661088),(150,111829918476949987696984103),(151,71032915284523648158122098),(152,539779640303476792617165357088),(154,1277985),(155,299616248301339463385859964953),(156,510068776465049429567603081233),(157,10470162465),(158,120410416300090),(159,11806208971389616201745),(160,1179681),(162,14698537080),(163,118208171581585),(164,1058472920723677391),(166,1130531),(169,766338323979404698059998567592840815534500389121257914400),(170,1440709695088790139687676128870689772489472016629585149983),(171,1368202),(172,1400970),(173,8671010164367395594354),(174,1859722),(177,35560540592837951690526592687690473498),(178,14905419600110310195234),(179,1384586),(180,1417354),(181,1482890),(182,309520072249075010235386822685),(184,8523364149784896331926),(185,8670811987840976789619),(186,8633913987295756763182),(188,767611684168065468537604784168),(190,276895188119542529707702894009510433681369394770706466),(192,1042382087327481035551121268758),(194,70729023460508926341406892),(195,12986944725439192760337),(199,113810863169582),(200,1035930730847658157),(201,12987052816778589241376),(206,8080493622094966546455),(208,777500097263769103972054827067),(209,794823699591872109683300106262),(210,14832836817),(211,788217356501598353),(212,15705358563),(213,299610809352780439751368302624),(215,1040432681274695794),(219,4746383463504526401794694638403639),(221,102815948431406),(222,932341891634405515),(223,8523382164185217736858),(224,1035947774887862365),(232,1040432131384664214),(233,1058448727105191982),(234,1053944578930204810),(237,8670956121173276180594),(240,106393368170289171337265184),(242,52178486814857015110190098567072727066),(243,127007486197961),(244,299616248522722925113529073690),(245,270367),(246,56219330693605102522392608),(247,102816082419832),(248,6369444191570174390306302847287351),(249,71946777681972486200700469567958466566),(251,986406528176349298),(253,6369444173129812637842476311650351),(255,36573843362474465589395478),(262,6510092321),(266,309521584070432314625576140826),(275,247603725700719154157431570448),(277,3772978834236021518457662347804704),(279,126457662898204),(281,37783211994024354503131168),(286,981886977643372571),(289,102816485367922),(290,102816619585650),(291,102266796671155),(292,106393220434204796455190560),(293,11585253399457786454071),(294,1040449725315268631),(295,1058472918106128498),(296,767592950577837568706499502102),(297,37783211944482009621430304),(300,94018915770523),(301,708172733762614003680923615263),(303,1062978719843835950),(304,1058472920454709362),(306,71032952232041246404968562),(313,37783211994004011390222378),(314,15705358432),(326,11806208973589042167833),(328,12080726130),(333,160949132097927575430135726094),(334,8633913962000344662043),(340,309521584070553929409513275418),(341,11806479223652350337056),(342,85768417288256),(351,309521584070576445756839034909),(357,14630715485),(360,842260002139545633),(369,15705358519),(370,170161290366645055612344402610657182367776),(373,93469159858222),(375,15436726296),(376,932332544376094766),(379,103366643654702),(380,281777395940179522902717084389051325669398),(382,98968060395688),(383,8523382168583801094294),(384,1837526379173314600),(388,579421832443488121039536513038),(389,1058470171138973835),(391,1032479775902164654429017956383),(396,8486484176836486152307),(397,579425459663930110100766834826),(398,936862535235526815),(406,93468220284974),(407,102816619053134),(408,8670956121173276205170),(410,1058470171944542346),(412,1058466873409462431),(414,126456051449903),(416,309514329630138468605683499040),(417,32342344752912628957028366),(418,71032915266509249380204658),(420,11879456814),(421,87421711687819),(423,849264650346164774728439889952),(426,33),(429,788217356501565579),(430,71032730812578761746538634),(431,70730241085243671794761843),(433,117659959279639),(435,96722736381093845670412320),(444,986391134141145226),(446,127558181560496),(447,1044962122311065646),(449,29319845736435318991872026),(452,15705358542),(457,842273747646120104),(469,156546007458148055864755836975851614969878),(473,71946777714159531832689697108019986472),(474,8523238036351483216022),(476,127008761258150),(479,253190187591095611907319254956259865255964),(480,1950089428668399638),(483,1053908841110855786),(485,11879686190),(488,120410953375858),(489,1823976541990764550),(492,98967590625448),(495,842268248410013742),(496,57491484122092335728539755907505143818),(501,309514329630174497402702463008),(502,539804123670869737564929531929),(503,421967084667289578646179748031015021772834),(504,124259109585010),(505,986399382491603098),(506,1841990940500246534),(508,1824012830304206920),(509,1747451636638908488),(510,36574286156377732552261664),(514,6936818041063652671602),(517,15237528551280588808230),(518,810744151738220686),(519,8043744285425212391538),(522,963220717485135060304172531784),(526,842272098110136459),(540,8080516178031825715357),(546,128658296782878),(548,56826809262115181792102282274938617926),(549,1058470170803527726),(566,262473513392659557448776220682),(567,8670956116774760177821),(569,124807925784691),(574,194620672491619),(575,15705333875),(576,986384536400289931),(577,129208120270962),(578,1017933376915914866),(579,15436898419),(580,981886979790856219),(587,98967590600871),(588,6899906540717217235110),(596,14942272545964605792262),(597,20771641890459601515178759533948788768),(598,113811198795915),(599,70729798219254223424815249),(603,1040455769877454919),(605,98968060436655),(612,8634112154476527411223),(614,1058466322848104590),(617,15705358456),(618,299613227610234533879222730786),(619,102816082550923),(620,1035927981598785678),(622,788221754682327190),(623,4021867635813772754988),(624,1058472370967634059),(633,11585374999400195514394),(636,20605488388507886647882317719226540058),(637,15939040835254534996024),(648,129206509232267),(649,12987052816778924843040),(654,8671010163818981802098),(660,124808731189362),(662,134155586650226),(663,134154512908402),(672,14942074387581001416719),(673,11437526309087280939033),(675,7707625169460216035147098670899272),(676,309514329630138465305336471574),(677,1058448728715903022),(682,3579439765654531617179110517549393493321203744),(688,13651153631026661179442),(689,124257230561394),(692,1010265462141132823407404638240),(694,15089887040847405711394),(697,3547451),(698,986406528176349339),(700,3481873),(705,8080520683831348682891),(706,3514649),(709,129204361584779),(712,270360),(714,3547423),(715,95668115750942),(717,94905288935630121780789279),(720,1445724207648178236),(728,12214255649),(729,15436537953),(733,102266796662953),(738,3547447),(739,3383611),(740,3416379),(744,127008090284239),(751,3547457),(752,3187043),(753,36573585072016539659739153),(755,542278793642921171429886263318),(761,103367400765086945107173401),(762,19647110820264355939172366),(772,1711502556964552764),(776,13825269824),(778,3514715),(781,10604331038),(786,15436169318),(788,1062978720179241074),(792,1130610),(793,1666447868389384290),(794,842273197286178931),(795,15704604778),(798,53497365842395795596451862),(800,86867928883230),(802,118211393175753),(804,8523364149784963571871),(814,64681995983901793487945753),(815,1017933926604423282),(819,8633918497494601515146),(821,284755831075917288663650066470),(826,12765561280205473407007),(827,15436726392),(831,36574286205931623916429337),(838,708154901664426648692720926751),(843,15436021807),(848,571996610391591634844800704626),(850,1130520),(867,927820696397815889),(874,15385102504420222361626),(884,777500097263769101223275757627),(895,4685796232327512740683547532599351),(898,9003029041347177382002),(908,1130560),(912,13825556558),(916,14630862938),(918,1130592),(927,1130616),(929,98967590600828),(931,986402129592967232),(932,8338914727845095194738),(934,309521584070576447408052830240),(937,113811198828682),(940,981863890114289680),(941,6899902034917492613235),(942,837770147146154099),(943,986391134678147211),(944,1058448728514576522),(949,6899902034917157068915),(962,117660227149882),(969,1017916332539568242),(978,8670902055984361103424),(981,71032952232058840738758770),(1007,12987543773460409483296),(1036,1058472919582457970),(1044,8080642274973436698738),(1049,3383583),(1051,19647258430245742634549270),(1052,15435874393),(1056,126035128903319903525101618),(1058,8523413693231168676015),(1059,3449209),(1063,284755528881373903497283764246),(1065,36574286124865180886564896),(1070,990912328974811250),(1071,113810124955694),(1072,36574286084320138245832736),(1074,8486434621845811880075),(1080,1053908840372248633),(1086,113257550340174),(1090,7674777888649368551563),(1092,1466506),(1093,8338910223695510675570),(1094,968374535870169230),(1095,11437526296992653131814),(1098,11806479192865622130736),(1099,1058442130840871051),(1101,100617059385513),(1103,123617277192009961460531234),(1104,2629947),(1108,932341340871843994),(1109,14362427478),(1110,309521584070535900715809177632),(1111,87420771991598),(1112,12215115830),(1113,3514721),(1114,309521583664748077784295014425),(1116,842273747041992818),(1117,309520072249192106574746091552),(1120,3383643),(1125,1130620),(1126,837756952402681914),(1127,11806461178467179749408),(1130,3383607),(1132,36574286084320138514333728),(1133,2629943),(1134,19647073926779507122053142),(1135,101167352037399),(1136,2810167),(1137,1292563883072208918),(1138,3449175),(1141,3383639),(1144,1040449175492542602),(1145,12618117929805699014681),(1147,117659958714422),(1149,3416445),(1150,12214599737),(1151,932333094467510411),(1153,37783211921949165929889821),(1154,1860035030454681622),(1155,127008023109770),(1157,102815008776220),(1161,12282151050),(1162,8634058125027579355278),(1163,62266394847470969388761120),(1168,36574286156377732552253472),(1170,3416411),(1173,113813011112134),(1174,129207784399021),(1177,1040432130981970062),(1178,64685206127272410331078795),(1179,126457662914590),(1180,129207784300683),(1181,128656686170142),(1182,85766269542459),(1183,1058473471284396146),(1185,13824950319),(1188,128656686366774),(1189,71031291804385585078034547),(1190,981870487116439579),(1192,1035883995898322977),(1193,932347939015483531),(1194,819740898450939932),(1196,15704260655),(1197,15704899680),(1198,14631010397),(1199,129206173802669),(1201,544759813427198308464242081834),(1202,8634058125027579117706),(1203,3383667),(1206,37783211921949166198521888),(1208,113261911916591),(1209,102816753819802),(1211,96768432914478),(1212,119854821285981),(1215,13873000950870357991480),(1217,86869271273502),(1218,1400686012351053880),(1219,6442983481),(1220,128649974456375),(1221,4464580488031405129753),(1224,986400482137440410),(1225,4362543159),(1226,87421711687744),(1228,106390084357094681826557981),(1231,986405979695562867),(1232,309521584070553912365539541018),(1233,129207784136843),(1234,11474271174598773309472),(1235,129207784038539),(1239,819742001720664094),(1241,15705358474),(1242,96218677321870),(1243,11585073225236054728730),(1245,927808051544481870),(1246,32040297801453765893636102),(1247,1058466323049865370),(1248,1396207697464320022),(1249,1491001),(1250,309514329630174497402702397472),(1251,1035946125889749142),(1252,581894387828566615445524963443),(1253,1040449725315760270),(1254,114363102093451),(1256,128658296979510),(1257,52780249374743),(1259,128656685604951),(1260,96768164479022),(1266,309521584070553915114050027549),(1269,932333094467453067),(1270,118208171425846),(1271,127000640020519),(1274,126456319918127),(1275,3579078226246335963158),(1290,27808651491856696322809878),(1292,134702725243050),(1299,12765709902292852490266),(1301,4612122915974116999197),(1302,4612122915974116933661),(1303,936862535235395729),(1305,15705358400),(1307,14020088509750865256508),(1308,26599578134303431016497166),(1310,15436054575),(1312,127008761110697),(1322,932332544376094859),(1323,37782916774043986778521632),(1328,1058466873409265803),(1329,31738066224962816346259490),(1331,126456051654710),(1332,927827290380312637),(1333,126457663111222),(1335,1058449279075721355),(1336,2398324453952106733582),(1341,68173412163607),(1342,517286689366230118061172669833153459150879),(1347,269902967976462551764787347462),(1349,13825212463),(1352,118207567044691),(1358,981871586695684126),(1364,15436726319),(1366,8560329705972183711912),(1367,122105197422654854925770786),(1370,129207784562893),(1371,129207784661197),(1372,11806479192865622130720),(1373,11806479192865622065184),(1381,788217906391629969),(1382,932332544577454225),(1383,1044962122311327951),(1386,8633913992245169840270),(1388,117269494144196338226946082),(1389,14020088512500852293692),(1390,36574286124867380446691360),(1393,10551929453568162258958),(1394,113808983597131),(1396,128655074705455),(1398,1058460275534053515),(1400,102816485294234),(1401,819754099772031030),(1408,11745214602),(1409,7933036814229268979851),(1410,1040455772025569454),(1413,1040455773166624934),(1414,8523413693780991590574),(1415,129206643671210),(1417,7708093146764150929878369727389722),(1418,11437499272096421175334),(1420,12987489725869653237792),(1422,96718677547955175890878481),(1426,111833681639768119432634418),(1427,720663362090942603),(1430,10604380193),(1439,96768768688283),(1440,1058449279075737739),(1444,98967590600768),(1445,128649974784033),(1447,99517547667599),(1449,1040455773099507878),(1452,571996609764109550677863374870),(1453,8375664084311025746090),(1457,87421577068602),(1461,126457663143994),(1462,118209782210698),(1464,968374535870095503),(1466,927808048926826553),(1468,7600878300365559554063),(1472,810745251451093022),(1474,129758144512139),(1477,1053944579802652841),(1482,65893393987035604224016527),(1483,10604478497),(1488,120407731724443),(1489,1753177),(1490,128649974718551),(1492,96768768655499),(1493,1058472916629209118),(1494,15704121368),(1504,15705161792),(1510,113811198697502),(1511,927827290380279867),(1513,8671005660219421343883),(1515,725166961584111755),(1519,927828395059970191),(1521,86867391995934),(1524,65893947393870761792094364),(1526,100617059377291),(1527,1058466323049701515),(1529,103367622207080622914215958),(1530,1040432681274720431),(1534,8523364137141049614495),(1535,11437499272096421175318),(1538,15705358383),(1548,11437373169657520111647),(1549,1294369),(1552,129207784317098),(1553,777516413555760094553181634604),(1555,15705161775),(1559,12349530250),(1565,8670902060383414247575),(1566,37782289463144991374442527),(1567,8043708243427744768027),(1571,240186664156269352916145717279),(1575,102814874558560),(1576,113643491624268673533354039),(1577,927841584031473721),(1579,111829881506892948957519927),(1580,1053962166686457949),(1582,129207314768041),(1583,932341891298746414),(1584,15435563055),(1585,113256207949902),(1586,102261091672122),(1587,981886981669904411),(1589,8322293849),(1590,85769960824925),(1591,927827291655610446),(1596,113260301246494),(1599,15436726336),(1602,128657491869786),(1604,1058470170803527819),(1606,126454440779806),(1608,15435423768),(1612,1058460275534192779),(1614,126458468614234),(1616,15705358460),(1618,15436726368),(1619,15436726396),(1620,309521584070576447957808676896),(1621,15705161852),(1622,12987070831177367224352),(1623,128658297012282),(1624,128658296766492),(1625,128658297274458),(1631,15704342561),(1632,15705161824),(1633,1058466322847604819),(1637,1441251940679155744),(1638,12482723873),(1639,36574286124867380379582496),(1640,37783211944481459865616416),(1641,128656686399546),(1644,6862837367098044964922),(1645,259998238514953939953316651042),(1647,842269899086864539),(1648,945838393240854617),(1651,1499274),(1658,124807120396443),(1659,12550791339),(1660,510079051633395754579089604622),(1662,15705161848),(1663,581900130816564151434351984796),(1665,1425515),(1676,932343540901822630),(1678,126456118911040),(1680,15436210240),(1681,8671005645374336917646),(1683,11843354666614263267366),(1686,127008761061542),(1688,11879653422),(1690,93469629595694),(1691,100061397123095),(1692,1414190210337841178),(1694,2398324453952576544793),(1695,927789357228875799),(1696,113261912113209),(1698,102266795671609),(1701,1058459725174530187),(1704,2535585955985303143781221217329166),(1705,127005338452137),(1708,309519768837001462063827255318),(1718,26297162157928485549760526),(1722,119857371389982),(1723,102814740209757),(1726,927784407883046935),(1728,12618009843414642122777),(1729,981884780364947479),(1731,15435825199),(1732,100066161795102),(1733,96718677800160054364004384),(1734,35188063330327),(1735,981897974974750798),(1738,15703998511),(1743,86865781137438),(1748,8486434619096563007647),(1750,1589803657770450986),(1757,4665493998454194643506903682244640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5c090802912b5 0x340998109165a 0x360048071014a 0xfe00680091781) (w 0xfc015800d0e31 0x171c0f2400d8026 0x245410c401391aa 0x299c068403f80f2)) (q (w 0x19cc14385df0082 0x19dc29a8adb12da 0x11e5b58ca70582 0x14a038c0411949) (w 0x1cc43ba8155050e 0x14e1608503100e 0x8dc25188d5111d 0x1f343b489170baa))) (q (q (w 0x704038805301a2 0x329429a82c1008e 0x345b58ca70cee 0x23ec53e859a80a7) (w 0x17542eb85c71182 0xd941f040a58582 0x11dc51b801f0646 0x22cc3348675195a)) (q (w 0x13cc2e785c70c2a 0x25e40698d510b66 0xb041c0800d0fea 0x132c0058795105a) (w 0x2243c282e4803f 0x25467040cd8e26 0x153c1db84a304de 0x17144608847087a)))) (q (q (q (w 0xda4313861d0c42 0x155c2a384df08ee 0x116456e8431085a 0x13541d382268203) (w 0x211c23b854f0982 0x404338866f1166 0x116456e842d0a0a 0x22cc2a384768203)) (q (w 0xb842eb85dd11f6 0xb3421684310202 0x35144b68add0592 0x1e2c22c80410ec6) (w 0x4063c785350e26 0x1e5c080813d0f0d 0x14c00f84cb001a 0x1df409b86c28203))) (q (q (w 0x7c0068c670082 0x4c2085c10100a6 0xa4c23641278956 0x1dc400e81d90556) (w 0x85402780a512da 0x34c22c8d511176 0x102a052c2c10a6a 0x362c49085d50946)) (q (w 0x14d43f7876d050e 0x30f405241298582 0x3408580410252 0x404029801f0996) (w 0xb61a9802c803f 0x14c0068487003e 0x165410d868c803f 0x13c33981b30102))))) (q (q (q (q (w 0x1e4160853515b6 0x29600f89868103 0x153c69c84bf09bd 0x171c47d88470ab2) (w 0x2ae42ea85d70bb2 0x20422f845d014a 0x14d426587e90912 0x1e2440282c11006)) (q (w 0x3400f87fd0a0a 0x342438053005a 0xb60068ca1003f 0x14e006801f09a5) (w 0xca4054884100fd 0x25b42eb80cf0196 0x85449088ad1ab2 0x274411b82871b16))) (q (q (w 0xb0402985350082 0x3400f8caf005a 0x7e006801f04ea 0x1eba016c5a105b9) (w 0x118c26a4053803e 0xc0c6b6808880ff 0x347449586450eca 0x1b3c1db804307e6)) (q (w 0x3144df84cd06a6 0x31fc3bf80c3047a 0x20600f800d1466 0x155c054801d150d) (w 0x43408782a7144e 0x16542b986150cd2 0x1164329865112ce 0x94144846c803b)))) (q (q (q (w 0xa9c513854f004b 0x163c2e48925108e 0x6cc26c40a58b1a 0x155c3398573054e) (w 0x9451340a988b2 0x15cc4608b15054e 0xb0c313861d0b8a 0x116411b89a1058a)) (q (w 0xdb419184de804b 0x2a4012847708ea 0x1274052810f0086 0xeec00e8523094e) (w 0xaa416182c50786 0x1043b282371342 0x1dfc3d1871708b2 0x1e428184fd0a6a))) (q (q (w 0x155a00ec7a70a0a 0xa9c22985c70cd2 0x1043b2823712c6 0x13ac27181b309da) (w 0x20400e879f06a6 0x14c29a877f090e 0x7c5198c7f0f5a 0x7600f87a1001a)) (q (w 0x1aac63280f9000d 0x7e3ca87130f16 0x96248848f0ab1 0xefa029c0410f11) (w 0x14c3b187130f16 0x1e1c09187950f12 0x32b2040cb6b027a 0x249430e843f1522)))))) (q (q (q (q (q (w 0x29622c858d1066 0x2043b1801f0f11 0x343ca80531a8a 0x14e0058786803f) (w 0x345b58caf003e 0xa1c5338d40803f 0x2a602088048103 0x1fdc63384f91009)) (q (w 0x20b4054877d050e 0x68a054c00d003a 0x2c65040c58186 0x2a600680a9194e) (w 0x10418785d701a1 0xe0c33b801d0582 0x70400f8c9d01a6 0x3465280a9001a))) (q (q (w 0x33e2828dba8197 0x18c2069c0410e59 0x33c07cc0790a22 0x3400f80a90212) (w 0x175a065c01d0196 0x1044e88d8b061e 0x32c2698cb304ea 0x2a4160801d001a)) (q (w 0x10c08740cb803e 0x4060a28676819f 0x3bc29784530c11 0x20dc13680c30462) (w 0x2544e3410b87a2 0xb041e881030216 0x175c47d85d511aa 0x31441b41039572)))) (q (q (q (w 0x2240ce8425018b 0x1c40408ab90206 0x32c08082c1194a 0x3400e801f0152) (w 0x40e01586308103 0x206065800b0101 0x22421284c90189 0x27443a48d8b050e)) (q (w 0x2040d482750082 0xb0400681090202 0x74065801f0152 0x285200fc7af003b) (w 0x363422c854915ca 0x31fc02087651a42 0x7c3d0879f0efe 0x7e00e800d0f5a))) (q (q (w 0x3400e801918fd 0x302006c1eb003e 0x11c42a3401980aa 0x7e4148078803b) (w 0x15651c8cc308e9 0x148c3fb85350fe9 0x176002805c8103 0x2a66818b4b12b5)) (q (w 0x120c0268ab7004d 0x30641c8cac809b 0x315a062c17b0a85 0x1e5a065c0af137a) (w 0x1d4a080c78703c2 0xce4548da90066 0x1d4a060c0c10fdd 0x10941724109822e))))) (q (q (q (q (w 0x1cfc394814d0217 0x3a41ac899e8247 0x8dc62b80808253 0x107c2e888388103) (w 0x4c614583aa8257 0x4ce36185f30fed 0x20b43ea80a10261 0x4ac5d141318d86)) (q (w 0x2c54096854e826f 0x1e2096c2370a6a 0x72403c413d8396 0x5361098078828b) (w 0x1e20a8c1c700f1 0x19403c41558316 0x17e02f807880cb 0x1e20afc95300f1))) (q (q (w 0x225c03c4177926a 0x62e4da80788307 0x1e20c6c1f91559 0x2c0c03c419589b2) (w 0x6665808078832f 0x2c120cdc76b00f1 0x7e4586419d83f2 0x68e5c08078833f)) (q (w 0x1e20d6cb3f00f1 0x2e2c03c41b186ba 0x7065d480788373 0x1e20e2cbcd00f1) (w 0xc7403c41c7895a 0x72e5a780788393 0x1e20e7c93300f1 0x2d6c03c41d997fa)))) (q (q (q (w 0x77e44d807883bb 0x1e20f0c58b00f1 0x1d8403c41e397da 0x7ae49c807883cb) (w 0x1e2103ccdf00f1 0x7e4333420b880a 0x8465658078841f 0x1e2109c40d00f1)) (q (w 0x107403c421799fe 0x89e45480788433 0x1e2114c30b00f1 0x1d7c03c422d9aa6) (w 0x1de03b8078846b 0x1e20c2c18500f1 0x126403c423997ea 0x8f60fc88848477))) (q (q (w 0x1e2120cc3b00f1 0x346403c42558e8e 0x9763d2807884af 0x1a82131c4bb00f1) (w 0x211403c426d83f2 0xa26432807884ef 0x1e2147c4d700f1 0x272403c4015802a)) (q (w 0x7be0f780788527 0x1e2048c09100f1 0x33dc03c41af835e 0xa7e26e8078852b) (w 0x1e20f8c1f100f1 0x1bfc03c417182e2 0x6460c88078854f 0x1e2154c4af00f1))))))) (q (q (q (q (q (q (w 0x352c03c41bd837a 0x3ee07d80788563 0x1e208bc11700f1 0xe403c42c78ea6) (w 0xb9e3ad80788073 0x1e2174c35b00f1 0x7e42cb42ed95aa 0xbd6324807885e7)) (q (w 0x1e217dc1f90689 0x348c03c406b80d6 0x69e0d38078860b 0x1e206dc0db00f1) (w 0x7e413241d183a2 0x4be0fc812e84cb 0x1e2054c1f90151 0x44c03c40ab8156))) (q (q (w 0x1b60fc806c8227 0x1e2084c10900f1 0x1a403c40338066 0x146028807880d3) (w 0x1e2014c02900f1 0x4c03c41f98902 0x19e0338bd28027 0x206203cc02b058d)) (q (w 0xbe1ac8129005e 0xc1e23d8c570905 0x1f620f842700f9 0xc2e47989ef0a85) (w 0x36e11380db058d 0x592186c67f0d45 0x13b413940d581aa 0xd4c27584e30366)))) (q (q (q (w 0x35d403d86a282cb 0xb0438386fb0016 0x3437886ef0e12 0xbc2139c00d126e) (w 0x2ffc00980950186 0x9a428281088027 0xc3e63f87a704e6 0x24f40d5800b12b9)) (q (w 0x217c06f84cc8627 0x9a40848272862f 0x59451b87ee863b 0x121c11b8535025a) (w 0x30c2298b1282cb 0xcc40ed885d0dba 0x30604480c106a6 0x109400583eb0fdd))) (q (q (w 0x22cc28281650182 0x171c4b388fb108e 0x175c2ec85dd11aa 0x27d46c582c10baa) (w 0xc3c143831d147a 0x23a0b2cca70183 0x11942188731001e 0x4b458a80210ac2)) (q (w 0x11c10a88ad1ab2 0x171c46a8287046e 0x176442385d512ce 0x362c2eb88fb004a) (w 0x45c0b286310582 0xc3c0608b6b04d2 0x11e0608aa904e6 0x17541f388eb0891))))) (q (q (q (q (w 0xa1c46781ab11b2 0x141408b872c8183 0x9cc13480470ffa 0x48412e8610808f) (w 0x9cc3d385050f4e 0x4b6023820d008e 0x59617582590421 0x1e8409080d7026a)) (q (w 0x11c09687fd0a0a 0xb1c33b404784e6 0x9a41398047022e 0x11e023881f0a0a) (w 0x35e248848b0a45 0xbc2096cd3717fd 0x175404a85c70496 0x76e1608ab91ab2))) (q (q (w 0x183414280a10781 0x213a099c1330d86 0x1840a0420d884e 0x84612a86f080c3) (w 0xb6a125c0b705d1 0x6cc10d82a11142 0x60a12acd3513b2 0xd601a813d0526)) (q (w 0x26bc04e88ad0e11 0x1bc437782690e0e 0x22b212cc0470012 0x26bc12ec7090c82) (w 0x1bec37882690e0e 0x308a139c6fb0036 0x169c2d5817902c2 0x9cc377416187a6)))) (q (q (q (w 0x1e0a0bcc0470012 0x11641d287870016 0x1a1463281ed10a6 0x35143ca8789028e) (w 0x69c66c41ed84d2 0x1e1c00580df0f06 0x1e14667885308b2 0x1e543c481ed0112)) (q (w 0x1b320d3c2691a8a 0x14d40d3808302da 0x1e543bf8d450f2e 0x4b20b6c2690f12) (w 0x10942a886630b8a 0x3ec3d780890a6a 0x1eb413489c304d2 0x5e40b680470f42))) (q (q (w 0x7e409e80fc825b 0x3f606f88cb115e 0x10cc04a82e90d49 0xa1c07e88ad1ab2) (w 0x8942e283ee81fb 0x2c6409c86270446 0x31ac34f88170e82 0xc5415888ca8273)) (q (w 0x4e429c8852827b 0x126c635813d0d8e 0x22cc58c4139850e 0x4e46c581db0bba) (w 0x3f6143823701fa 0xdbc010808f0ac1 0x10d404f85c712ce 0x35642ea802d12da)))))) (q (q (q (q (q (w 0x14d41608215115a 0x1cac3fc88051b16 0x8dc0a380fd0d6e 0xc5c099409f850e) (w 0x8dc21288ad0262 0x155445640fd850e 0x22407e88051b16 0x27e1438237013e)) (q (w 0x53c007808702c1 0x171c58a8bff0042 0x233c0f485d511aa 0x132c143809f0106) (w 0x5b411b80470936 0x1b02041c12d02f2 0xe942b480750176 0x95434e83f50086))) (q (q (w 0x3c10d8349010e 0x7c401084f302f6 0x171c2bc88b3162a 0x17542ed85dd11aa) (w 0x76c55c8d590fa6 0x204c39e823704d2 0x200c4c9882d0582 0x5e40b6812d0106)) (q (w 0x4840b28140801f 0x3e0bc800f026a 0xc1c628817b096d 0x259c423888f0806) (w 0x17542ec88d511d6 0x11f4100866a80eb 0xb8415d8ad90bc2 0x132c1de8075119e)))) (q (q (q (w 0x1d614382370936 0x17142b981fb1129 0x5f2041c2c10bbe 0x189c30e85c512ce) (w 0x334465682c3058a 0x5243d7879f0a6a 0x1e8c38b849b0996 0x37c0df4087846e)) (q (w 0x1e7c367809f86a6 0x2243d784ab057e 0x141c4a1809d010e 0x1dfc00784cb0f42) (w 0x11c00486f10f5a 0x2b7422c8052810f 0x1e0c03187970a6a 0x14e3ca8d450f12))) (q (q (w 0x2437d82590de9 0x81444740bb808e 0xb0446a85c70542 0x9a406887d50baa) (w 0x326446540d18a0e 0x28ba07ec5e3073e 0x1b0c07e869f075e 0xc5420f88ad100a)) (q (w 0x1fda07ec2870ba2 0x4141898075013e 0x2244028741102e 0x1004329856080eb) (w 0x1d44568d590106 0xa1c06880fd0112 0x141c05d8237008e 0x7f46d64075801e))))) (q (q (q (q (w 0x107c3fa89c5195a 0x141c3e985d10292 0x84065409f8582 0x175405386530b8e) (w 0x8dc55c8d590106 0x13c452b40838582 0x17841fc856d15b2 0x11da053c62d0c5e)) (q (w 0x19a455d80bb81b2 0x19444b385df1166 0x29c23e80810ca6 0x108c04182830502) (w 0x1fd416580230842 0x20b404f80890016 0x1cf440988030fa6 0x9a4029823700ea))) (q (q (w 0x21c023849b0996 0x9c2007c00f0a0e 0x1e82029c0af02fe 0xd5400740758036) (w 0x120c1368260801f 0x120c0f586308103 0x5bc123824e8107 0x120c02684c5031a)) (q (w 0x16ec0c6404d8106 0x14cc25e852d010f 0x10942418ccf0aa6 0x9c188819c813f) (w 0x211c4e1809e814f 0x109422c8cad0c42 0x2243d087af0f3e 0x32e02680830102)))) (q (q (q (w 0x11643108847013d 0x1e243cb87870202 0x13404180810112 0x314425e8086813f) (w 0xfc413480810112 0x21e00780470906 0x1714170820104d5 0x8c404386630bbe)) (q (w 0x3c041848307e2 0x29a043c287008e 0x333c6c780a7956a 0x120c04387050a66) (w 0x141c02680810112 0x11c00782690106 0x8141354087850e 0x8c446a85c70542))) (q (q (w 0xb046c583f10baa 0x21c3e38805014e 0x141c0658287013e 0x11c00780830906) (w 0x3264318408784d2 0xb7a04fc341073e 0x175430e86690176 0xa8c0da80d48177)) (q (w 0x23542e380530542 0x2ec2118cac80a7 0xa0c14080530c3a 0xf6c1f88231013e) (w 0xb0428387d3014e 0x1cf44098803105a 0x1fd416587950f5a 0x224241804d010e)))))))) (q (q (q (q (q (q (q (w 0x245d580830102 0x1361348047001e 0x14e0bd84bd127d 0x1cb2040c8e104dd) (w 0x141c3e3805d13d6 0x2eac04181210036 0x11c007804d0012 0x1164106400984d2)) (q (w 0x260a007c6ad1a6e 0x17c0a0401b801a 0x1361158786808f 0x46c04a89c105d9) (w 0x4840048047023a 0x217c17682f080bb 0x21e188802680bf 0x25da04fc2a702e1))) (q (q (w 0x5d40ea817b0c7a 0xaf453140a78012 0x8dc46a80128197 0x3602009c85f050e) (w 0x1e2435580a10102 0x111414381da8103 0x28cc650800d09a6 0x241c48caf180a)) (q (w 0x28cc27e895081a3 0x240688cbf04ea 0x1764c9805c81a3 0x119425084bf0181) (w 0x2240d58c51084a 0x3440d4843b0e92 0x942ec884704ea 0x4846c585d711f6)))) (q (q (q (w 0x301400684450066 0xb0426982690712 0x246508a33195e 0x2240cb89b281ab) (w 0x31641a08513073e 0xa1c40d80d51966 0x362c2ee88b304ea 0x3422280330242)) (q (w 0x32841348389180a 0x242698caf1466 0x36618181c881ab 0xe7c23283250182) (w 0x1f7c0d58c51084a 0x6a421d87490112 0x1764423827501a2 0x23ec01285dd1166))) (q (q (w 0xcc0908d8b0bae 0xe24602800d088a 0x32bc16084d304d2 0x13f40048ca11466) (w 0x4dc656402581aa 0x35427e80251966 0x9d46c585dd1166 0x134c22280330242)) (q (w 0x28cc6508269001a 0x241c48caf180a 0xce44f8300804b 0x3ec3cf800f0111) (w 0x1bc43d085010422 0x9a43d48bc10f5e 0x3e00680250012 0xd3c1cf80d911e5))))) (q (q (q (q (w 0x2b7442980890d56 0x1404031809f0a6a 0x1e546a287890dde 0x9a43c88cd30f2e) (w 0x2423f800d004a 0x28417c40d1801e 0x18740c985130d86 0x217c14380130112)) (q (w 0x32ac4168709013e 0x12d2009c47f100a 0xa840bd829d12fe 0x171c4238b15136e) (w 0x2ae42ea85d911aa 0x2423f800d004a 0x33f206ac2c1046e 0x3546c48287013e))) (q (q (w 0x11fc006802504d2 0x10a4047409f8012 0x22b42b0802d06de 0x53c14e853515b6) (w 0x26dc150802101ae 0x171c4b388fb162a 0x17542eb80af11aa 0x340048ab91ab2)) (q (w 0x2244c982c1046e 0x940048013013e 0x4e068800f001a 0x20944c4809d1159) (w 0x14046138959104e 0x2400780d10026 0x36c042400f804a 0x2405481211956)))) (q (q (q (w 0x2e5c014893a8027 0x860548121165a 0x46c2df80c30da9 0xb04010805d008e) (w 0x2a466680750026 0x24134800f0242 0x3140ba400f801a 0x324367824b0d5a)) (q (w 0x17142b988c111f6 0x32b4313861d0c3e 0x217c07d879f0112 0x1bc43d0809d0422) (w 0x1ea45e087af0f5a 0x9400482690efe 0x3bc0264029801a 0x7240d288cd0436))) (q (q (w 0x9a418a85d105ea 0x246698797004a 0x17541558a62809b 0x262c46e88d50642) (w 0x5ec0eb85430102 0x92c0508175014e 0x1b34355804d0112 0x1bbc031885f1456)) (q (w 0x1e5c3ca8d450f12 0x24134871319a6 0x3c00680250936 0x41c69a404d8052) (w 0xdc04a821b0d86 0xb1c0b882f51396 0xc9c065403790be 0x2fc0c988cf051a)))))) (q (q (q (q (q (w 0x23542c288b30baa 0x150c4c588dd0b86 0x17a031c0a1050e 0x1b0c031817b016e) (w 0x1c2404e80370112 0x1d044028cab105a 0x9424d800904d2 0xde0268029001a)) (q (w 0x30418181c50735 0x2241cf836b064a 0x154c071847908ea 0x235442388b30df2) (w 0x17542ec85dd07d6 0x1bec49d8ab9013a 0x9a46c487070dfa 0x3c00680250012))) (q (q (w 0xa402680370582 0x145c4d2825080c7 0x107c10d89c3073e 0x174417a80950392) (w 0x2061348171062a 0x33f42198bad18c5 0x14cc22981a0810b 0xfac46c8475190a)) (q (w 0x17742e388b3010a 0x33f41438d8b0baa 0x20616080811982 0x1ad402f8ba105e1) (w 0xc0c2048d81012a 0x22cc23c839f0392 0xfac2ea85dd11d6 0x2244e18ba31572)))) (q (q (q (w 0xa402680370102 0x9a40048025001e 0xc2c2a9408f80c6 0x23ac4238ba30d6e) (w 0x2ae42ea85d911aa 0x22404788fd1006 0x13401b80630102 0x24012800f0052)) (q (w 0xe1420a408f84d2 0xedc192840307f6 0x22cc27d86e90326 0x321424885330b8e) (w 0x114c1a7846308ca 0x23642ea85dd0bbe 0xa1c6c581ab07d6 0x23c6608cfd13ae))) (q (q (w 0xb0403180810112 0x24014804d006e 0xa6012800f0936 0x2741f581030fe1) (w 0x1e4441388251312 0x140461389590f52 0x9400780090052 0x2c9c196813a801f)) (q (w 0xbb415281570366 0x16fc08d85c90186 0x1d4160805d008e 0x2a40098021199a) (w 0x24134800f0242 0x10437d4009801a 0x3400486ed0e0e 0x4e00488b0801f))))) (q (q (q (q (w 0x612010c241018d 0x1f43544025837a 0xfa014c4590046 0x259201bc1750056) (w 0x217c010403f8636 0x2400686ec8043 0x2f5a023c0091162 0x2c408e888d00ee)) (q (w 0x3343cb404d90be 0x1763ca87890f0e 0x9041788035058d 0x11c1718047001e) (w 0xc1e58024806b 0x134445400383c6 0x6a403c81990006 0xd4007885f01f2))) (q (q (w 0x2d40894003808e 0x9602380030292 0x1c241608d7512d9 0x6c0128d9f006b) (w 0xc00680970dde 0xc0238021008e 0xb0413f83fc8043 0xac384801b185e)) (q (w 0x11fc1bf84bd012e 0x1c1c00180470042 0xd2012c00d0dde 0x25c617827f0036) (w 0x343778003008e 0x145c0bb401b804a 0x217c00d40258382 0x2c2c1dc802502ea)))) (q (q (q (w 0x554010847f06fe 0x1bea00dc0470006 0x1c2437c8be3195a 0x1c2455c85dd1166) (w 0x6bc13f80970dde 0x3e402880690112 0xc023801b001a 0xb8448285d48043)) (q (w 0x25410d83031746 0x217c02f89d9006e 0x14403480890042 0x9fc0aa809701f2) (w 0x11c001801b035e 0xd2c36c400386aa 0xa00dc1410e5a 0x86009800d191a))) (q (q (w 0x9640f80410ff9 0x8601080030a0a 0xd639680410e7d 0x2a7201bc00b0df1) (w 0x1c241608ca90016 0x845d586fb013a 0x3437886ef0e0e 0x13628087028083)) (q (w 0x306c00680030082 0x14600488b10083 0x22402fc0b10115 0x1ebc005879f05ca) (w 0x10426583810e2e 0x339a031c021013a 0x17c01040698056 0x1b0a02fc0690082))))))) (q (q (q (q (q (q (w 0xe7c1d787590bc6 0x326467340758006 0x1d043fb802300ea 0x104265849b0702) (w 0x27402f808900d2 0x1d602880630042 0x22403a82c1024d 0x1a4265805f00ba)) (q (w 0x18e02880630702 0xb0429a865d0d6d 0x18c3d08075900a 0x1a4265805f00ba) (w 0x8a02ec38100a2 0x1cf44018979026e 0x22402e80638fea 0x126c1c0806900be))) (q (q (w 0x17601080510996 0x84001812f0119 0xa02ec05100ba 0x22b202fc05d1b2a) (w 0x14043c8882710e2 0x174001809d00be 0x1404412405f8042 0x174001805f00ef)) (q (w 0x17e02e800312b2 0xeca028c06900a1 0x189c10e821f03fa 0x11d416089c507d6) (w 0x1e443f88c59104e 0x2746ca80091016 0x17400185010006 0x1dc028805f0042)))) (q (q (q (w 0xe02e800312b2 0x48409a88ff19cd 0x2402080030b62 0x574444852c8007) (w 0x2c42ba829e8043 0x2c43ae81550632 0x19448940418006 0xc4a14051818e)) (q (w 0x166074805880bb 0x6a02fc34b19cd 0x97437d401b8286 0x1bbc38380030172) (w 0x3437686f11b3e 0x1bd400785070012 0x1c22007c003001a 0x1a637886ef1572))) (q (q (w 0x22cc37d8641030d 0x1bc46cf80690bba 0x3c33d80030dea 0x29aa006cc1b001a) (w 0x1972007c0030012 0x200a034c2c10a6a 0x1d63c487a100ea 0x19dc653806905dd)) (q (w 0x1040018c7f16d6 0x2aa2007c00d001e 0x339a007c00f0006 0x1060aa800d0306) (w 0x2c40ec81d1052d 0x10423f8a4104ee 0x3c00680030026 0xc2838782801f))))) (q (q (q (q (w 0x1f5463182be8027 0x3c00980030a0e 0x2c402c8b6c8027 0x1d400980728083) (w 0x3c001805b0082 0x4e006804700be 0x26001800912e1 0x23ec56d84530671)) (q (w 0x1a2c1608b1d0bae 0x141c3c187d30faa 0x34001805d184e 0x2600780130012) (w 0x2f3c02781fd1175 0x1f543e28c3f1b1e 0x174283878310fa 0x17c004800f0006))) (q (q (w 0xc545800d008e 0x88445d4013801e 0x1f543e2868b0582 0x250c283878310fa) (w 0x4c004800f0006 0x26001800f1516 0x3e3cf8bf30d59 0x4e00689950281)) (q (w 0x6c2c840418012 0x24006801b81ea 0x4d400440418082 0x1c433b40098082) (w 0x13e00180470083 0x1eb43d089990f5d 0x2c41748ce680b3 0x179c660405f801a)))) (q (q (q (w 0xa5c04a81cb0156 0x55402580510372 0x2e8c0448003035e 0x13c02381f701be) (w 0x2a2a028c00d0012 0xd6408f80950bce 0x2240018631005e 0x11c0fb80df1746)) (q (w 0x1440068009009e 0xbe0288003184e 0x2e4673814b03f1 0x14600680090006) (w 0x1a64d183591321 0x1a46178563052d 0xbc2418a41156e 0x309c023804f0012))) (q (q (w 0x13c01780510006 0xfac669402f808e 0x2e8c6428cc11956 0x17c04b804b04fe) (w 0x240278003035e 0x1f1a028c047005e 0x141c3e986b107da 0xbc028805d0006)) (q (w 0x334c04283ea80a3 0x9fc6428cc11956 0xc0d780970096 0xbc023804f0012) (w 0x103a02ec05d0097 0x2e1444684f71116 0x120c0798a41134e 0x17e0068009185e)))))) (q (q (q (q (q (w 0x9fc0ad80110111 0x1f243ea87c700be 0x141c61387830fa6 0xbc028804b00ba) (w 0x11c02780090006 0x3400d80128007 0xe00181350006 0x18d400140098532)) (q (w 0x4611f8002801b 0xa009c2430005 0x70c001401b85a6 0x11e0e68002805f) (w 0xa025c1450005 0x394001404f81da 0x176075800280a3 0xa02fc0e70005))) (q (q (w 0x374001406981c2 0x1ce157800280e3 0xa03ac2b30005 0xadc0014077856a) (w 0x1f6122800280f3 0xa040c1bb0005 0xb54001408582a2 0x2360af80028117)) (q (w 0xa047ca190005 0x66c001409794de 0x27e0048b62813b 0xa050c1b10005) (w 0x25cc00140a787be 0x2ae3c980028153 0xa057c3930005 0x2fa400140b597de)))) (q (q (q (w 0x2e62708002816f 0xa05fc3b50005 0xf400140c183ba 0x3166278002807b) (w 0xa063c1e50005 0x242c00140c985a2 0x33617b80028197 0xa068ccf50005)) (q (w 0x82c00140d5840e 0x366107800281af 0xa06dcc890005 0x85c00140dd9172) (w 0x3862a5800281bf 0xa071c2190005 0x11bc00140e58872 0x3a612f800281cf))) (q (q (w 0xa075c3670005 0x2d0400140ed9296 0x3ce197800281df 0xa07ac2350005) (w 0x35dc00140f98476 0x3f6225800281f7 0xa080c92d0005 0xa240014103972a)) (q (w 0x44e1478002820f 0xa00ac0150005 0x7bc001411d95e2 0x2460488002823f) (w 0xa093c5830005 0x644001412d852a 0xe601c8002825f 0xa098c2e70005))))) (q (q (q (q (w 0xc140014115822a 0x4e60e980028267 0xa09dc00903e5 0x5cc001413d84b6) (w 0x24e04980028283 0x1a001c3790005 0x62c10940078012 0x29e08e80a70013)) (q (w 0x14d423382871205 0x134c6508cb11466 0x50e028827513a2 0x3a4006850f0359) (w 0xb5a074c12d090e 0x3d4028814582d6 0x31a028c07300f2 0x4c13181ad0172))) (q (q (w 0x4b409780e900a2 0x10c14385f480a3 0x240d18b4915e6 0x32004cd310436) (w 0x3a6028812d0286 0xe220a1c0f51365 0x4c17e8167020e 0x4bc02880e90286)) (q (w 0x50e1a482a880a3 0x1aa028cc1b00a1 0x38406e80f9090e 0x514039406b8096) (w 0x13c0d683cb015e 0x12c0ef80e500d6 0x1e2028c05105c6 0x268c050406b9112)))) (q (q (q (w 0x2bc04e80a0815f 0x39606880f0813b 0x29605280cf0265 0x44406180430271) (w 0x119403f40cf821a 0x23ec42385570a9e 0x175c2ec82cd0592 0x14d414380eb005a)) (q (w 0x1c9c3f787f70f3e 0xe5409c402d8eda 0x11041db80c30832 0x33a03fc33f087a) (w 0x3ac2ea883314f6 0x1fa086c7af050e 0x165446080cf012a 0x109433986690112))) (q (q (w 0x11641198557083e 0x4343be407f8a6a 0x13ac276802d00fe 0x12c048848709ca) (w 0x20cc6c180ce805b 0x1e7c14380eb0baa 0x24c148407f8eda 0x29400280e50127)) (q (w 0x30c048810d014b 0x396025810700d6 0x187465681630f5d 0x224212813d1066) (w 0x41c03580c301ca 0x12c048802d00fe 0x30c05240e580a2 0x296025810700d6))))))))) (q (q (q (q (q (q (q (w 0x165408780430329 0x29404485130c4e 0x1fc072877d08b2 0x41c016806b0186) (w 0x186c025809100a2 0x274c067402d820e 0x1e8407585d51066 0xb437d876f11fa)) (q (w 0xb40c78b2c805b 0x121c04e402d8096 0x1fe0f580a080d7 0x14a40ae81e101c1) (w 0x22cc06780950492 0x3ac2ea85dd1066 0x1fc22c8c7f050e 0x329c0358c9d0cee))) (q (q (w 0x144016893714d6 0x31a04ec02d194a 0x2cb419680a101a2 0x12c016809d172e) (w 0x13f409b402d80a2 0x27626984330d7a 0x177c46782b90199 0x32b451586271962)) (q (w 0x28cc04e82871966 0xb402884d31942 0xb413a802d13a2 0xb40978143165a) (w 0x34a016c02d0712 0x1fc243802d0452 0x14424385b31006 0x7843184051805a)))) (q (q (q (w 0xb4025805101ba 0x5aa016c02d05c6 0x12c006405180d2 0x89c1af407f80ba) (w 0x4c403f80e90242 0x1fe016803900ba 0x12c0358c2118bd 0x41c01f406b890e)) (q (w 0xe2401fc03910be 0x1ae016807f00d6 0x24a03fc117018d 0x6a401582f1000a) (w 0xb4035805d00fe 0xb402e807f0712 0x24e084802c80d7 0x19dc11784251459))) (q (q (w 0x24c6528ca718fe 0x1fc03881ad0436 0xb401c80890096 0xb4035803f00ff) (w 0x9d201fc07f0712 0x217c2d9809f0272 0x384032888880d7 0x1ac02040658272)) (q (w 0x3502016c03f005a 0x171460c813b0032 0x3c3d64019815a 0xab42128ca8801f) (w 0x32a201fc7af0f42 0x1b2c47b876f08ce 0x20da020c77b0efa 0xfc01d8287129a))))) (q (q (q (q (w 0x32aa01dc0ad12ba 0x33f44a48bc113ca 0x3201fc05b12ba 0xec020406b825a) (w 0x11844b6403b8112 0x1be438489830d8a 0x7fa020c6f11b12 0x12f44e183631746)) (q (w 0x264404483b706fa 0x7e00f8451089e 0x1dba03fcd27119d 0x1ddc3b4876d0686) (w 0x7c49d830900fe 0x5ec444808d0062 0x5343148b9700b6 0x10c08f81f50116))) (q (q (w 0xae417e82630462 0x1d408e8079014e 0xb4035812d045a 0x275c1438a2a803f) (w 0x33f45e08cab1982 0x57407e40319292 0xe72035c353009e 0x40c05b825708e6)) (q (w 0x241a03fc0df00e6 0x22045c02d03c2 0x50403480d502d6 0xec020408d8186) (w 0x22c046807f0572 0x4b400f809100d6 0x10603781988077 0x7c02781ad0692)))) (q (q (q (w 0x1be01d806b825a 0x2bc06881e101e1 0xee00f803b00de 0x6b40b581690011) (w 0x6b2027c0c3009e 0x3c2037c01f025a 0xf2c0048051038e 0x30c048804f00de)) (q (w 0x1ac004c12d003e 0xfc0348040809f 0x24027806f0692 0x312004c01f0076) (w 0xd240d6403b8192 0x4b400f8009165a 0x120c61081ac8013 0x71c318403f805a))) (q (q (w 0x3212027c01f0012 0xb7c2ea88c1087e 0x10407a80fb1782 0x1cc29782b9076e) (w 0x2f7c1098013011e 0x1bc10d83490796 0xb401f822d0186 0x13c00f812d0012)) (q (w 0x2401d8b968013 0x5ac1ec4009803e 0x204042847f1482 0x7e01680090096) (w 0xf2c11c80c11a59 0x55400f814d01f2 0x5200fc02d0012 0x1f40d780ab025a)))))) (q (q (q (q (q (w 0x260168009003e 0x5a2002c00505e1 0x3200ac00900be 0x5401c81150102) (w 0x2401c802d022a 0x240718290803f 0x14018403b803e 0x16c00982670a5e)) (q (w 0x2240b780d70036 0x7c041803b0072 0x18c2002c009005a 0x2400f800500be) (w 0x217c23f8b52800b 0x20400a81cf00ca 0x5540048039022a 0x23c200ac02d000a))) (q (q (w 0x5407983810226 0x2401c800502aa 0x29c435d4005805a 0x26c47181108013) (w 0x15441948032802b 0x175432c88cf0a9e 0x34f435d401b850e 0x7c1048008803f)) (q (w 0x263d38701000a 0x80c35d82850029 0x1c0400480050402 0x28c02440098f4e) (w 0x142828008802b 0x2660d8005067a 0x332a00dc5350035 0x824101826f11b6)))) (q (q (q (w 0x25c4002401f9326 0xc64a18004805b 0x33e4419821f0035 0x35f438f87c90222) (w 0x141c3ea8c530fa6 0x2424d80050062 0x18ca00dc00518f2 0x107c316841708fa)) (q (w 0x9bc2a88541012a 0x23544b38847002a 0x350417085d50bb2 0x1c7c265849b0f36) (w 0x261200ac0570fa6 0xce2a1842b0516 0x80c00a80890d62 0x15c43e87d30412))) (q (q (w 0x31e4002801b0012 0x560028c27000a 0x6e002801f0001 0xa1404d89f7000d) (w 0x1ebc3fb8805105a 0x107c3a088170d86 0x1adc3a686c0800f 0x264c14d809b1b06)) (q (w 0x174420f80070002 0x2400a80050292 0x4140c0882c8003 0x16436740078f5e) (w 0x108c21080ba803f 0x204c02a8c6d059e 0xa1c47e89550e7a 0x39c003801f0536))))) (q (q (q (q (w 0x2b4002835303ce 0x2b8c419861d0b1e 0x264c14d40078112 0x163c4728007001e) (w 0x404480ad15c6 0x60048015000a 0x54004824d0035 0x42c3d640078086)) (q (w 0x3e38b879f0f42 0x1c04480ad0035 0x262414d40018002 0x311a003c5010f52) (w 0x80c4ac87a91312 0x2b400385010412 0x1423f819f0112 0x600480150002))) (q (q (w 0x2b72003c00b0029 0x107c4c187071b12 0x242e886fb1aea 0x560038001002a) (w 0x1bdc4c1830d0e0d 0x400386f9002a 0x60028001009a 0xa43b64007805a)) (q (w 0x1c3c24d876f0016 0x174404483810efa 0x1c57484cb002e 0x600280090002) (w 0x1e15c809714d1 0x2a40c4802f092d 0x2613c827d00f2 0x8c42b083b705fd)))) (q (q (q (w 0x141c00240158012 0x9ec2588100802f 0x107c13f841b017e 0x14ec164825312da) (w 0x10c4216801c8037 0x211c16c855102a6 0x16342c7812511f6 0x741018110803b)) (q (w 0x154200fc21d043e 0x1764423802998c6 0x2dd43e9879b05c2 0xb63e989bb0f36) (w 0x1f2424d8005003e 0x1f4c4dd879b0e3e 0x7e26580170faa 0x31ba014c0290fa5))) (q (q (w 0xb6405f8adb007a 0x1964334802904fe 0x1f4c4dd801512ce 0x14110868b0faa) (w 0x26435840158f36 0x1f1400d8aaf0952 0x34fc04480151b1e 0x1f5438f87c90186)) (q (w 0x563cd8005012a 0x7400a8203021d 0x126c002821d043e 0x26ec3cd871f0f92) (w 0xb426587d50fa6 0x309c0008017003e 0x2aa400b87c7000a 0x31e40024015800a))))))) (q (q (q (q (q (q (w 0x222406c4015802a 0x36a00bc0050056 0x121c01a801b86ae 0x11c587823c803b) (w 0xc54483801f86ae 0x400e8015000a 0x32b44ac401d802a 0x107c2a686611166)) (q (w 0x174429a87f1097a 0x20944138045159e 0x5400e847f180a 0x18a00ec0050a02) (w 0x1428085050702 0x5400e800b0112 0x3e00787ae8053 0x22446581230e59))) (q (q (w 0x44413f88de805f 0x194c2ef859505ba 0x10c11882b9164a 0x2734576807900ea) (w 0x13a423d84b10a1a 0xd5c023801b003e 0x2c014800f005e 0x1428083810112)) (q (w 0x9400a8001003a 0x600080050a0a 0x2562005c02b0c6d 0x209c00587f10216) (w 0x441287350fc2 0xe040028501003a 0x367c56e4001802a 0x17440a4841f1aea)))) (q (q (q (w 0xda005c6fb0e0e 0x1bec00586f70216 0xe0438387091306 0x132c00086f10dce) (w 0x40028c8d002a 0x306c0028001009a 0x2e0ac800c8003 0x360ac888900ed)) (q (w 0x2a007c0710269 0x3fa005c00101da 0x49c1ac8a6112be 0x4640048ce70022) (w 0x2e401a40098162 0x467381290012 0x32641ab8b0e8013 0x460008ce7008e))) (q (q (w 0xb200ac0ed0e41 0x22345b8868b0442 0x560008005002a 0x400a805f0e41) (w 0x21841008032802b 0x1da4629887d0d62 0x1f4c00a87c3084a 0x760028507184e)) (q (w 0x243ea810b0f89 0x1f4c38f8501003a 0x309c3e380150f86 0x2600285071286) (w 0x1f14369845b0045 0x1094004805d00e2 0x1f1c3e980150f86 0x44a18c270e3e))))) (q (q (q (q (w 0x1428385010a0a 0x11fc0cf8c048013 0x5600480050016 0x10940db83c7199d) (w 0x25643bb8989104a 0x140400a80890016 0x29544f6400b800a 0x2200ac2690162)) (q (w 0x8a008c00b0022 0x1f843f88c59174a 0x444ac80170e6a 0x1414000800b002a) (w 0x2400285070a02 0x2c2c09188aa8017 0x5a40ab86250e86 0x27c0ae816702d6))) (q (q (w 0x2c000805d00be 0x141428085070012 0x46a000c355000a 0x26007812100c2) (w 0x982005cc270009 0x2de4088400f8166 0x102430685950032 0x14740ce817b0606)) (q (w 0x400284831756 0xd8c60d8ba30112 0x145548001001e 0x4628380f2801f) (w 0x309c0008005001e 0x14c2a9400f800a 0x23ac2e2865904de 0x2d641818d810c1a)))) (q (q (q (w 0xa00ac4270906 0xe1e880b502b2 0x363c03d80070c61 0x1428386b10fa6) (w 0x1454580010006 0xc40078005184e 0x18c462e80da800f 0x2adc01384c504ca)) (q (w 0x120c002805d0cbe 0x3dc3d540178002 0x121400982fd098e 0x42418101002e) (w 0x1400780071552 0x400840078016 0x12003c007000a 0x82446e400b9b2a))) (q (q (w 0x2a007c29b0406 0xe04079800505f6 0x1e82005c0070002 0x22428087a9002a) (w 0x1eb44e180050016 0xe0407987650136 0x1bc43568001000e 0x21a005c00518c2)) (q (w 0x14444819d07e2 0x2ad4000838101e6 0x1b404d829a8023 0xbec18a86bd0eee) (w 0x1404000838101e6 0x3c3bb4013800a 0x4200ac5010d7a 0x54008c4830036)))))) (q (q (q (q (w 0x270c002801306c6 0x2c003838101e6 0x400282f30002 0x1aec04d800e8027) (w 0x270c00285050eea 0xe0407980130016 0x12005c001000e 0x306c005800105e6)) (q (w 0x3e00080108017 0x8423a802b18b1 0x21842ee85331166 0x2b3434c8221027e) (w 0x256451586df00e2 0x1af44128827026e 0x270c00785010f52 0x3cc002849b1162))) (q (q (w 0x2c00080070702 0x460028c61001f 0x12009c15d0669 0x141409540158d2e) (w 0x3bc0064017800a 0x28ac03d80cb0572 0x141441087ef08b2 0xe0008003000a)) (q (w 0xa006cd870009 0x3400a89c3002e 0x3cc00780110016 0x324400080070702) (w 0x332a001c00f000a 0xc8429f85df19b6 0x32b405e8ccf0c4e 0x20843f78459116a)))) (q (q (w 0x10ac00080050e62 0x22400285050ffa 0x2c00180670026 0x3c4e18011002a) (w 0x4003838101e6 0x22c400780051922 0x1c1c080f30016 0x140078c050002)) (q (w 0x3800b0012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h67 h73 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539022 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4138 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u55 Z1136 55),Z2174,Z3704⟩,⟨(R u1 Z408 1),Z1395,Z2513,Z3900⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2821 55) 63),Z3975⟩,⟨Z935,Z1958,Z3432,Z4051⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4157 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,Z2224,Z3760⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u55 Z2600 55),(R Z3918 u76 76)⟩,⟨Z777,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3994⟩,⟨(R u18 Z984 18),Z2013,Z3496,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R Z299 u66 66),Z1265,(R (R Z2300 u47 47) u61 61),Z3817⟩,⟨Z591,Z1504,Z2656,(R (R Z3938 u76 76) u124 124)⟩,⟨Z795,Z1860,Z2989,(R Z4015 u126 126)⟩,⟨Z1057,Z2080,Z3575,(R Z4101 u126 126)⟩⟩,⟨⟨Z335,(R u82 Z1323 82),Z2339,Z3863⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),Z2745,Z3958⟩,⟨(R u18 Z890 18),(R Z1903 u97 97),Z3318,(R Z4033 u126 126)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3620,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u55 Z1148 55),(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨(R u1 Z420 1),Z1403,(R Z2539 u97 97),Z3904⟩,⟨Z724,Z1754,(R (R u55 Z2829 55) u56 56),(R Z3980 u126 126)⟩,⟨Z952,(R u55 Z1970 55),Z3445,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4165 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u120 Z1212 120),Z2231,Z3765⟩,⟨Z529,Z1481,(R Z2618 u59 59),(R Z3923 u76 76)⟩,⟨Z781,(R u34 Z1813 34),Z2958,Z3998⟩,⟨(R u82 Z999 82),Z2029,Z3521,(R Z4074 u96 96)⟩⟩,⟨⟨Z308,(R Z1285 u73 73),(R (R Z2323 u111 111) u125 125),Z3830⟩,⟨Z628,Z1513,(R Z2697 u124 124),Z3943⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1881,Z3085,(R Z4019 u96 96)⟩,⟨Z1064,Z2089,Z3591,Z4106⟩⟩,⟨⟨Z342,Z1341,Z2351,Z3873⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3325,Z4038⟩,⟨(R u82 Z1103 82),(R u34 Z2135 34),Z3637,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),Z2205,Z3735⟩,⟨(R u1 Z426 1),Z1411,(R u34 (R u18 Z2561 18) 34),(R Z3909 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),Z1778,(R u120 Z2901 120),Z3984⟩,⟨(R Z967 u67 67),Z1985,Z3464,Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2240,Z3784⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),Z2636,(R Z3928 u76 76)⟩,⟨Z786,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨(R u82 Z1011 82),(R u120 Z2053 120),Z3543,Z4079⟩⟩,⟨⟨Z315,(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3840⟩,⟨Z633,Z1520,(R u55 Z2704 55),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R (R Z3094 u59 59) u64 64),Z4024⟩,⟨Z1071,Z2102,Z3596,Z4111⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),Z2446,Z3878⟩,⟨(R Z666 u73 73),(R u34 Z1723 34),Z2773,(R Z3966 u96 96)⟩,⟨(R u82 Z909 82),(R u34 Z1923 34),Z3337,Z4042⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3651,Z4128⟩⟩⟩,⟨⟨⟨⟨Z194,(R Z4152 u126 126),Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),(R Z2220 u123 123),Z3745⟩,⟨Z517,Z1447,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R u128 (R u120 Z2905 120) 128),(R Z3988 u96 96)⟩,⟨(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),Z3489,(R Z4065 u96 96)⟩⟩,⟨⟨Z244,Z1251,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3799⟩,⟨(R (R Z564 u67 67) u73 73),Z1500,(R (R Z2645 u119 119) u123 123),(R Z3933 u76 76)⟩,⟨Z791,(R u98 Z1837 98),Z2969,Z4011⟩,⟨Z1046,Z2067,Z3560,Z4091⟩⟩,⟨⟨Z328,(R u18 Z1306 18),Z2332,Z3858⟩,⟨Z643,Z1617,(R u55 Z2716 55),(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,(R (R Z3199 u61 61) u64 64),Z4028⟩,⟨(R u18 Z1077 18),(R (R Z2116 u73 73) u97 97),Z3616,(R Z4115 u112 112)⟩⟩,⟨⟨Z401,(R (R Z1390 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z690,(R u98 Z1737 98),(R u120 Z2795 120),Z3971⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),Z3395,Z4047⟩,⟨Z1129,(R u98 Z2158 98),Z3684,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4139 u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u55 Z1139 55),(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨(R u1 Z411 1),Z1399,Z2525,Z3901⟩,⟨Z720,Z1746,(R u63 (R u55 Z2823 55) 63),Z3976⟩,⟨Z940,(R u55 Z1961 55),Z3434,Z4053⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,Z2228,Z3762⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R u55 Z2601 55),(R Z3919 u76 76)⟩,⟨Z778,(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R u18 Z985 18),Z2016,Z3498,(R Z4071 u96 96)⟩⟩,⟨⟨Z300,Z1268,(R (R Z2302 u47 47) u61 61),Z3821⟩,⟨Z618,Z1507,(R Z2670 u56 56),(R (R Z3939 u76 76) u126 126)⟩,⟨Z796,Z1866,Z2990,(R Z4016 u126 126)⟩,⟨Z1058,Z2083,Z3578,Z4103⟩⟩,⟨⟨Z336,(R u82 Z1325 82),Z2341,Z3864⟩,⟨Z653,(R Z1632 u64 64),(R (R Z2747 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u18 Z891 18),Z1905,Z3319,Z4034⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3632,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1150 u31 31),(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨(R u1 Z421 1),Z1404,(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z735,Z1763,(R u128 (R u120 Z2896 120) 128),Z3981⟩,⟨Z961,(R u55 Z1974 55),Z3460,Z4057⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4166 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u120 Z1215 120),Z2233,Z3769⟩,⟨Z530,Z1490,Z2623,(R Z3924 u76 76)⟩,⟨Z783,(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u82 Z1000 82),(R u120 Z2040 120),Z3524,(R Z4076 u96 96)⟩⟩,⟨⟨Z309,(R Z1286 u73 73),(R Z2324 u111 111),Z3833⟩,⟨Z630,Z1514,Z2700,Z3944⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1882,Z3087,Z4020⟩,⟨Z1065,Z2091,Z3593,Z4107⟩⟩,⟨⟨Z346,(R (R Z1363 u31 31) u59 59),Z2362,Z3874⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z3327,Z4039⟩,⟨(R u82 Z1107 82),(R u34 Z2137 34),Z3639,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4149 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),Z2211,Z3737⟩,⟨(R Z484 u2 2),Z1412,(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨(R (R Z750 u31 31) u47 47),Z1780,(R u128 (R u120 Z2902 120) 128),Z3985⟩,⟨(R Z969 u67 67),Z1988,Z3465,Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1236,Z2242,Z3793⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨Z787,(R u98 Z1828 98),Z2965,Z4006⟩,⟨Z1023,(R u120 Z2056 120),Z3546,Z4081⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2329,Z3841⟩,⟨Z634,Z1532,Z2710,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨Z1072,(R (R Z2112 u73 73) u97 97),Z3613,(R Z4112 u124 124)⟩⟩,⟨⟨Z377,Z1370,(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨(R Z669 u73 73),(R u34 (R Z1729 u2 2) 34),(R Z2776 u56 56),Z3967⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3339,Z4043⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3661,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨Z518,Z1453,Z2594,Z3915⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),(R u120 (R Z2908 u119 119) 120),Z3989⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3491,(R Z4067 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),Z1259,Z2276,Z3800⟩,⟨Z574,Z1501,(R (R Z2646 u119 119) u123 123),(R Z3934 u76 76)⟩,⟨Z792,(R u98 Z1839 98),Z2972,Z4012⟩,⟨Z1051,Z2070,Z3561,Z4093⟩⟩,⟨⟨Z329,(R u18 Z1308 18),Z2333,Z3859⟩,⟨Z646,(R (R Z1628 u31 31) u64 64),Z2732,Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1899 u97 97),(R (R Z3200 u61 61) u64 64),Z4029⟩,⟨(R u18 Z1081 18),Z2117,Z3617,Z4116⟩⟩,⟨⟨Z402,(R (R Z1392 u95 95) u123 123),Z2488,Z3897⟩,⟨Z711,(R u98 Z1739 98),(R Z2804 u126 126),(R Z3972 u112 112)⟩,⟨Z917,(R u98 Z1943 98),Z3412,(R Z4048 u124 124)⟩,⟨Z1130,(R u98 Z2160 98),Z3688,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R Z4140 u112 112) u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,(R u55 Z1142 55),(R Z2192 u47 47),Z3716⟩,⟨(R u1 Z414 1),Z1400,(R Z2537 u97 97),Z3902⟩,⟨Z721,Z1751,(R u63 (R u55 Z2824 55) 63),Z3978⟩,⟨Z948,(R u55 Z1964 55),Z3437,Z4054⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4160 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1199,Z2229,Z3763⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R u55 Z2606 55),(R Z3921 u76 76)⟩,⟨Z779,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨(R u82 Z997 82),Z2020,Z3500,(R Z4072 u96 96)⟩⟩,⟨⟨Z302,Z1274,Z2307,Z3823⟩,⟨Z621,Z1509,(R u120 Z2679 120),Z3940⟩,⟨Z797,Z1875,Z3001,Z4017⟩,⟨Z1059,Z2086,Z3579,Z4104⟩⟩,⟨⟨Z340,(R u82 Z1329 82),Z2343,Z3866⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z3321,(R Z4035 u96 96)⟩,⟨(R u18 Z1093 18),(R u34 Z2131 34),Z3633,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,Z2198,Z3724⟩,⟨(R u1 Z423 1),Z1406,(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R (R Z747 u31 31) u47 47),Z1769,(R u128 (R u120 Z2899 120) 128),Z3982⟩,⟨(R Z964 u67 67),(R u55 Z1977 55),Z3462,Z4058⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4167 u124 124) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u120 Z1218 120),Z2235,Z3773⟩,⟨Z531,(R Z1494 u95 95),Z2624,(R (R Z3925 u76 76) u96 96)⟩,⟨Z784,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨(R u82 Z1007 82),(R u120 Z2043 120),Z3525,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z310,Z1288,(R (R Z2325 u111 111) u125 125),Z3835⟩,⟨Z631,Z1515,(R u55 Z2701 55),Z3945⟩,⟨Z830,Z1886,(R (R Z3092 u59 59) u64 64),Z4022⟩,⟨Z1069,Z2093,Z3594,Z4108⟩⟩,⟨⟨(R Z347 u67 67),(R (R Z1364 u31 31) u59 59),Z2364,Z3875⟩,⟨Z664,(R u34 Z1714 34),Z2753,Z3964⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3328,Z4040⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3641,Z4126⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4150 u124 124),Z158,Z158⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3739⟩,⟨Z512,Z1413,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z751,Z1789,(R u128 (R u120 Z2903 120) 128),Z3986⟩,⟨Z970,Z1997,Z3467,(R Z4063 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1242,Z2243,Z3794⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z1498 u125 125),(R (R Z2642 u119 119) u123 123),(R Z3930 u76 76)⟩,⟨Z789,(R u98 Z1829 98),Z2966,Z4007⟩,⟨Z1025,(R Z2059 u112 112),Z3553,Z4083⟩⟩,⟨⟨Z318,(R u18 Z1303 18),Z2330,Z3848⟩,⟨Z637,Z1534,(R u55 Z2712 55),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,Z3196,Z4026⟩,⟨Z1074,(R (R Z2114 u73 73) u97 97),Z3614,(R Z4113 u126 126)⟩⟩,⟨⟨Z378,Z1381,(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z671,(R u98 Z1735 98),(R u120 Z2782 120),Z3969⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3341,Z4044⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3670,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4155,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1184,(R (R Z2222 u111 111) u123 123),Z3758⟩,⟨Z519,Z1455,(R u55 Z2595 55),(R Z3916 u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,Z2912,Z3991⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),Z3493,(R Z4068 u96 96)⟩⟩,⟨⟨Z287,Z1260,(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z588,Z1502,Z2647,(R Z3935 u76 76)⟩,⟨Z793,(R u98 Z1841 98),Z2977,(R Z4013 u124 124)⟩,⟨Z1052,Z2076,Z3572,Z4097⟩⟩,⟨⟨Z330,(R u82 Z1316 82),Z2335,Z3860⟩,⟨Z647,(R (R Z1629 u31 31) u64 64),Z2733,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1900 u97 97),(R (R Z3201 u61 61) u64 64),Z4031⟩,⟨(R u18 Z1082 18),(R u34 Z2119 34),Z3618,Z4117⟩⟩,⟨⟨Z403,(R (R Z1393 u95 95) u123 123),Z2511,Z3898⟩,⟨Z712,(R u98 Z1740 98),(R u63 (R u55 Z2817 55) 63),Z3973⟩,⟨Z922,(R u98 Z1948 98),Z3417,(R Z4049 u126 126)⟩,⟨(R u55 Z1133 55),(R u98 Z2163 98),Z3697,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u55 Z1145 55),(R (R Z2193 u47 47) u59 59),Z3718⟩,⟨(R u1 Z417 1),Z1401,(R Z2538 u97 97),(R Z3903 u96 96)⟩,⟨Z722,Z1753,(R u63 (R u55 Z2826 55) 63),(R Z3979 u124 124)⟩,⟨Z950,(R u55 Z1968 55),Z3439,Z4055⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4161 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1205 u56 56),Z2230,Z3764⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),(R Z3922 u76 76)⟩,⟨Z780,(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u82 Z998 82),Z2026,Z3505,(R Z4073 u96 96)⟩⟩,⟨⟨Z305,(R Z1282 u73 73),Z2311,Z3824⟩,⟨Z622,Z1510,(R u120 Z2680 120),Z3942⟩,⟨Z805,Z1880,(R (R Z3017 u124 124) u126 126),Z4018⟩,⟨Z1063,Z2088,Z3589,(R Z4105 u112 112)⟩⟩,⟨⟨Z341,(R u82 Z1332 82),Z2345,Z3868⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z3961⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z3324,Z4036⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3635,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,Z2200,Z3733⟩,⟨(R u1 Z424 1),Z1407,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨(R (R Z748 u31 31) u47 47),Z1777,(R u128 (R u120 Z2900 120) 128),Z3983⟩,⟨(R Z966 u67 67),(R Z1980 u47 47),Z3463,Z4059⟩⟩,⟨⟨(R u65 Z232 65),(R u120 Z1224 120),Z2239,Z3774⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),Z2630,(R Z3926 u76 76)⟩,⟨Z785,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4004⟩,⟨(R u82 Z1009 82),(R u120 Z2047 120),Z3536,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z314,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3837⟩,⟨Z632,Z1516,(R u55 Z2703 55),(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R (R Z3093 u59 59) u64 64),Z4023⟩,⟨Z1070,Z2096,Z3595,Z4109⟩⟩,⟨⟨(R Z348 u67 67),(R (R Z1366 u31 31) u59 59),(R (R Z2381 u112 112) u126 126),Z3876⟩,⟨(R Z665 u73 73),(R u34 Z1719 34),Z2762,Z3965⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3333,(R Z4041 u112 112)⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3642,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R Z4151 u126 126),(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3741⟩,⟨Z513,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z755,(R (R Z1794 u67 67) u97 97),(R u120 Z2904 120),(R Z3987 u96 96)⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z3488,(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R (R Z2270 u112 112) u124 124),Z3795⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),(R (R Z3931 u76 76) u112 112)⟩,⟨Z790,(R u98 Z1836 98),Z2968,Z4008⟩,⟨Z1038,Z2064,Z3559,(R Z4085 u112 112)⟩⟩,⟨⟨Z320,(R u18 Z1305 18),Z2331,Z3854⟩,⟨Z638,(R (R Z1552 u96 96) u126 126),(R u55 Z2713 55),Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R (R Z3198 u61 61) u64 64),Z4027⟩,⟨Z1076,(R (R Z2115 u73 73) u97 97),Z3615,Z4114⟩⟩,⟨⟨Z399,(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),(R Z3895 u76 76)⟩,⟨Z674,(R u98 Z1736 98),(R u120 Z2783 120),Z3970⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3372,Z4045⟩,⟨Z1126,(R u98 Z2157 98),Z3680,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z4156 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1187,Z2223,Z3759⟩,⟨Z520,Z1464,Z2598,(R Z3917 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),Z2922,Z3993⟩,⟨(R u18 Z983 18),Z2011,Z3495,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1262,(R (R Z2299 u47 47) u61 61),Z3816⟩,⟨Z590,Z1503,Z2655,(R Z3937 u76 76)⟩,⟨Z794,Z1852,Z2978,(R Z4014 u124 124)⟩,⟨Z1053,Z2077,Z3574,(R Z4099 u124 124)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2337,Z3861⟩,⟨Z648,(R (R Z1630 u31 31) u64 64),Z2736,Z3956⟩,⟨(R u18 Z886 18),(R Z1901 u97 97),Z3317,(R Z4032 u124 124)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3619,Z4118⟩⟩,⟨⟨Z404,Z1394,Z2512,Z3899⟩,⟨Z713,(R u98 Z1742 98),(R u63 (R u55 Z2820 55) 63),Z3974⟩,⟨Z934,Z1955,Z3420,(R Z4050 u96 96)⟩,⟨Z1135,Z2170,Z3703,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
