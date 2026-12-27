import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2505101 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138551351017536) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622125) (lf 118211661586583) (lf 3195173)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 123709890863261) (lf 3539297)) (node (lf 8117414155484147122316) (lf 1499295) (lf 129758144512202) (lf 14630469656)) (node (lf 88859811084653856798556166) (lf 6241755149) (lf 139104933028053) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 15435874382) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 66526426767385) (lf 3506487)) (node (lf 47830836387863) (lf 136902151184565) (lf 15101305049) (lf 3506547)) (node (lf 53328528793629) (lf 581699) (lf 9298226494919463764140) (lf 10469621788)) (node (lf 12416524455) (lf 16174882961) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 13624369291) (lf 123159932829786) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 121510733439131) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 1941733) (lf 3506557)) (node (lf 53330676293649) (lf 43435608825863) (lf 7584161841) (lf 105563719991326)) (node (lf 3288703019) (lf 133604958691475) (lf 139104060407996) (lf 15369420854))) (node (node (node (lf 43432789794823) (lf 138553498501216) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796951) (lf 68725987057749) (lf 3424599)) (node (lf 102814874558603) (lf 139100906021021) (lf 132506789404873) (lf 126453501706256)) (node (lf 368681) (lf 1777865) (lf 133605831098546) (lf 12215148598)) (node (lf 26941189349415) (lf 14832804051) (lf 3457297) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 118211594469526) (lf 3162407)) (node (node (lf 10134659219) (lf 133057014022256) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 9298167940976811344076) (lf 3211625)) (node (lf 17044242358287) (lf 35738222010417) (lf 129207784521898) (lf 15704342552)) (node (lf 127005875364007) (lf 1810637) (lf 9298276040563618513076) (lf 16643981347))) (node (node (node (lf 22541666230281) (lf 16643981390) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 136904298930391) (lf 3440955)) (node (lf 30238650327047) (lf 32439015923739) (lf 1859683) (lf 3252619)) (node (lf 35736342749201) (lf 630857) (lf 925775) (lf 15369207836)) (node (lf 15637881001) (lf 131955087179920) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825639475) (lf 990912328639266970) (lf 3293509)) (node (lf 50029859676187) (lf 68723839311931) (lf 6913024039) (lf 85771570872336)) (node (lf 123708011454621) (lf 127007083520135) (lf 1990771) (lf 119857371365406)) (node (lf 7315365933) (lf 133605361344659) (lf 3195139) (lf 133053121708086))) (node (node (node (lf 96217938911367) (lf 15705350250) (lf 96217938911367) (lf 96217938911367)) (lf 1396146674501730326) (lf 123709890978005) (lf 3359067)) (node (lf 120407194820747) (lf 139100905971869) (lf 136905372803273) (lf 136349106503696)) (node (lf 1417379) (lf 50033081294923) (lf 68727329415253) (lf 639011)) (node (lf 3154468903) (lf 16443449557) (lf 3211543) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 91882494649641645491191848) (lf 53332287348809) (lf 3359023)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 9298154428528259072156) (lf 3309933)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 139104396091627) (lf 16912449560)) (node (lf 1384489) (lf 5302214671) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 2885804043) (lf 14362124374) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 1008925627905638600) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3506553)) (node (lf 35736342732825) (lf 1745097) (lf 876591) (lf 133051376877596)) (node (lf 129204361732267) (lf 63227757748243) (lf 1711436585662906428) (lf 102266795671606))) (node (node (node (lf 43431850270731) (lf 138553095848026) (lf 43431850270731) (lf 43431850270731)) (lf 12685058227) (lf 120410617757850) (lf 3440975)) (node (lf 32437673615379) (lf 68723570860061) (lf 127558852821190) (lf 100065222246416)) (node (lf 352291) (lf 1646665) (lf 1666395641519685682) (lf 128653464518686)) (node (lf 15906218155) (lf 1744981) (lf 3326211) (lf 12482797626))) (node (node (node (lf 10035244966473436872712) (lf 16643981413) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 101717107957911) (lf 139103053766869) (lf 3539291)) (node (lf 6862900449933387776138) (lf 1581243) (lf 9150634525732254580904) (lf 1335320)) (node (lf 1876137) (lf 120410282221707) (lf 112434676543674628493180980) (lf 14630469667)) (node (lf 97318524510375) (lf 9003002018649834406036) (lf 3391773) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 14630469710) (lf 4764852231) (lf 4764852231)) (lf 132504104607919) (lf 66526426882073) (lf 3326259)) (node (lf 1237015) (lf 66524279021593) (lf 1585320401323098144) (lf 3482023)) (node (lf 1318945) (lf 12953526433) (lf 139104127639725) (lf 100066027552796)) (node (lf 3825606697) (lf 15101173905) (lf 1693419987324829752) (lf 11677581358))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 1558296054712647706) (lf 3473729)) (node (lf 118209782210711) (lf 103916399648923) (lf 893029) (lf 3375485)) (node (lf 53330676293661) (lf 1876181) (lf 13503521123394619293742) (lf 10940039198)) (node (lf 129204361715851) (lf 120410953392339) (lf 139104127525053) (lf 117659958689846))) (node (node (node (lf 43432789811215) (lf 128657893703776) (lf 43432789811215) (lf 43432789811215)) (lf 16443187381) (lf 68725987057755) (lf 3293523)) (node (lf 50031738707979) (lf 68723839311917) (lf 1908841) (lf 9664315408)) (node (lf 1400995) (lf 7047028745) (lf 133605898215603) (lf 138549069316126)) (node (lf 15906349229) (lf 6241853525) (lf 3547567) (lf 123157785346106))) (node (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 12282388631) (lf 139103053766813) (lf 3408225)) (node (lf 103914654638235) (lf 1532087) (lf 130307900334283) (lf 12885426200)) (node (lf 1026919682631073954) (lf 128656552321162) (lf 136905641320629) (lf 15435874339)) (node (lf 11745452199) (lf 1540279456911376406) (lf 3473695) (lf 128655746220096))))) (node (node (node (node (node (lf 1138823) (lf 639043) (lf 1138823) (lf 1138823)) (lf 35737416622121) (lf 118761685926086) (lf 3227941)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 35737953558581) (lf 139103322218653) (lf 3162467)) (node (lf 8117414157133615890572) (lf 1433759) (lf 129758144512170) (lf 15033171992)) (node (lf 127005338443943) (lf 1679563) (lf 139104933028021) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 15704342606) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 123709622509781) (lf 3522871)) (node (lf 47832447000599) (lf 136902151184553) (lf 15101304993) (lf 3539315)) (node (lf 18144022437905) (lf 614467) (lf 9298240007367613317292) (lf 117658213859356)) (node (lf 15637749927) (lf 16175079569) (lf 136905573990584) (lf 15369355310))) (node (node (node (lf 13624500363) (lf 14630559834) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 121510733373595) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 2007269) (lf 3539325)) (node (lf 123705863954589) (lf 56630687948871) (lf 16175177961) (lf 10603749406)) (node (lf 3020251149) (lf 133605361377491) (lf 1139544861982818492) (lf 126456051843126))) (node (node (node (lf 43433863667727) (lf 15435874405) (lf 43433863667727) (lf 43433863667727)) (lf 11437233557518980268054) (lf 68725987057741) (lf 3473751)) (node (lf 120407060603019) (lf 139101174472885) (lf 132506789404841) (lf 128652524994576)) (node (lf 434221) (lf 1908937) (lf 2007157) (lf 12482723875)) (node (lf 3288719403) (lf 16443416787) (lf 3522833) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 827459) (lf 1335435) (lf 1335435)) (lf 35737416605713) (lf 1777753) (lf 3309863)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 8265136760400524181660) (lf 3309929)) (node (lf 1288047087694594070) (lf 35738222010401) (lf 1941613) (lf 16107044888)) (node (lf 127005338427527) (lf 1941709) (lf 9150688575524852891828) (lf 16644333688))) (node (node (node (lf 40133852274697) (lf 16912449614) (lf 40133852274697) (lf 40133852274697)) (lf 63225610018867) (lf 136903762043081) (lf 3473723)) (node (lf 47830836371463) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 53328528793617) (lf 696397) (lf 925743) (lf 126454307012636)) (node (lf 1400875) (lf 1728595) (lf 68727329235005) (lf 133052584837166))) (node (node (node (lf 918828891648401546) (lf 131956025983066) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852171315) (lf 120960977617050) (lf 3342661)) (node (lf 32437539397651) (lf 33539064504349) (lf 6912794663) (lf 86871082516496)) (node (lf 123708011454609) (lf 127008023044231) (lf 64329148424243) (lf 123155906297886)) (node (lf 7315234829) (lf 981902380739747986) (lf 3227907) (lf 136351656640566))) (node (node (node (lf 711647915559436422) (lf 16107044965) (lf 711647915559436422) (lf 711647915559436422)) (lf 1396146124410372118) (lf 123709890977997) (lf 3391835)) (node (lf 120409073901723) (lf 139100905906333) (lf 136905372803241) (lf 138548129792016)) (node (lf 1482915) (lf 58829979639883) (lf 68727597867093) (lf 1335374)) (node (lf 3154468879) (lf 14564368533) (lf 3375385) (lf 12885450816)))) (node (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (lf 91882494582086001678942224) (lf 66526963769431) (lf 3211569)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 9298167940976408625308) (lf 3342701)) (node (lf 10805829787) (lf 1441187618913386528) (lf 132507057873101) (lf 86871887822876)) (node (lf 3288670247) (lf 5302181903) (lf 1693419988130267224) (lf 102266258800686))) (node (node (node (lf 5033287691) (lf 15369683030) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 1117015867454554312) (lf 3375425)) (node (lf 118208171532435) (lf 12685107379) (lf 1089999767986790562) (lf 3539321)) (node (lf 53328528777241) (lf 1876169) (lf 843855) (lf 136349911810076)) (node (lf 129205167038635) (lf 63228026183699) (lf 1711436585126035516) (lf 105565330604086))) (node (node (node (lf 17043571204103) (lf 15033213024) (lf 17043571204103) (lf 17043571204103)) (lf 12148170901) (lf 1810525) (lf 3457359)) (node (lf 32437673615371) (lf 35738221977629) (lf 127558852821158) (lf 102264245534736)) (node (lf 417827) (lf 7047028807) (lf 1666395090623021106) (lf 131951999451166)) (node (lf 12685025453) (lf 5973385299) (lf 3350935) (lf 12482887738))) (node (node (node (lf 10805715085) (lf 16644874360) (lf 10805715085) (lf 10805715085)) (lf 12416639143) (lf 121510733455517) (lf 3244381)) (node (lf 8043618172539877081226) (lf 1581239) (lf 9150666052578913616040) (lf 11677319192)) (node (lf 1482925) (lf 129206375243915) (lf 112434676557187076642734132) (lf 14631067738)) (node (lf 11879702699) (lf 1761367) (lf 3359007) (lf 123158187999296)))) (node (node (node (node (lf 2617434119) (lf 15033172046) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 66526963769429) (lf 3359031)) (node (lf 17044108140563) (lf 136901614297269) (lf 193520556802080) (lf 3359091)) (node (lf 18144022470681) (lf 12953460897) (lf 130307900154029) (lf 102265050841116)) (node (lf 7046832169) (lf 16174915729) (lf 136905641238745) (lf 117659421818926))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 133603213615283) (lf 1558296054712582170) (lf 3506497)) (node (lf 118209782145159) (lf 12550824107) (lf 958565) (lf 3391869)) (node (lf 35736342700049) (lf 125358554317000) (lf 1974385) (lf 95668115193886)) (node (lf 129205167022219) (lf 133605092925651) (lf 139104597410012) (lf 119858981978166))) (node (node (node (lf 43433863553039) (lf 131956428636256) (lf 43433863553039) (lf 43433863553039)) (lf 12685058197) (lf 53332555816989) (lf 3342675)) (node (lf 120407194837147) (lf 68723839311901) (lf 66528037642343) (lf 117657408552976)) (node (lf 1466531) (lf 1646791) (lf 134156727894226) (lf 11677319203)) (node (lf 15906218125) (lf 7852466261) (lf 3383707) (lf 12483076154))) (node (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 100617327796375) (lf 139103322218709) (lf 3440993)) (node (lf 103914386186389) (lf 1532079) (lf 130307900334251) (lf 548888)) (node (lf 1368103) (lf 1679437) (lf 139104664576213) (lf 15436374118)) (node (lf 11745452175) (lf 1540278906820018198) (lf 3490079) (lf 131954281152576))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 118761685926038) (lf 3309861)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 66524279136309) (lf 139103053717661) (lf 3309923)) (node (lf 1302559) (lf 864793395251757214) (lf 129758144315562) (lf 1875992)) (node (lf 127005875314855) (lf 14832738507) (lf 136905641074869) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 16107044942) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 136903762043093) (lf 3359035)) (node (lf 30238650327059) (lf 864792845495992488) (lf 15101272225) (lf 3309941)) (node (lf 35736342749209) (lf 680003) (lf 925803) (lf 119857237147676)) (node (lf 12416589993) (lf 131956429390024) (lf 136904768684216) (lf 126455514972206))) (node (node (node (lf 15944059559947) (lf 15369715802) (lf 15944059559947) (lf 15944059559947)) (lf 6863008549520194945170) (lf 120410684874907) (lf 3227973)) (node (lf 1269787) (lf 35738222026797) (lf 1892455) (lf 3383707)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 16175177905) (lf 10603839518)) (node (lf 7315234859) (lf 120410953375891) (lf 3162371) (lf 128655075131446))) (node (node (node (lf 81605370723237347941498886) (lf 15436914790) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1396146674501828646) (lf 68725987057693) (lf 3490135)) (node (lf 120409073885339) (lf 139101174472877) (lf 136904835915977) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 68727597867123) (lf 12483584058)) (node (lf 3288719399) (lf 14295916693) (lf 3178773) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 35737416572945) (lf 53332287348821) (lf 3244331)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 9298167940976811344028) (lf 3342697)) (node (lf 1288047087694594062) (lf 11806208974138999439392) (lf 68726792233005) (lf 16241279000)) (node (lf 127005875298439) (lf 15906611405) (lf 9298262528114529304756) (lf 16912449571))) (node (node (node (lf 1138699) (lf 119861129461846) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 136904298930389) (lf 3506491)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 133606435250403) (lf 3424633)) (node (lf 53330676293663) (lf 11953940565911115726914) (lf 876647) (lf 128653330300956)) (node (lf 58827831894059) (lf 63228026200147) (lf 1711436585663037532) (lf 136351119769646))) (node (node (node (lf 1171471) (lf 133055537627226) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 120960977551514) (lf 3211591)) (node (lf 32437539397643) (lf 33539064438813) (lf 128108608643271) (lf 9663963152)) (node (lf 864779649745649808) (lf 117661167575174) (lf 1666395641519816786) (lf 15369224222)) (node (lf 11879686315) (lf 1089988771796639890) (lf 3260675) (lf 138550679928886))) (node (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 12416639155) (lf 139103322218715) (lf 3440987)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 132506789159081) (lf 10469212184)) (node (lf 1417385) (lf 50033081278475) (lf 68727597867061) (lf 14362001443)) (node (lf 3154436111) (lf 16443482325) (lf 3424537) (lf 12885540928)))) (node (node (node (node (lf 1543626759) (lf 16912449603) (lf 1543626759) (lf 1543626759)) (lf 132503030849709) (lf 53332287348761) (lf 3162419)) (node (lf 14161436819) (lf 66524816023593) (lf 1843297) (lf 3285391)) (node (lf 10805829783) (lf 1441187618644951072) (lf 132507057873069) (lf 10940022812)) (node (lf 3825541159) (lf 1504245711217672206) (lf 1693419988130267192) (lf 105564793733166))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 1794139) (lf 3408193)) (node (lf 118209782145171) (lf 12685107371) (lf 827491) (lf 3187075)) (node (lf 35736342732817) (lf 1745101) (lf 843823) (lf 138548935098396)) (node (lf 129204227498123) (lf 102157552558725185994768402) (lf 139104664527069) (lf 12214362166))) (node (node (node (lf 43431850270727) (lf 15369764960) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 53332555817045) (lf 3162451)) (node (lf 50029859659787) (lf 68723839311925) (lf 127558852591782) (lf 105562780467216)) (node (lf 811043) (lf 4899528713) (lf 134706483716307) (lf 133051511095326)) (node (lf 15906250925) (lf 6241820755) (lf 3449251) (lf 117660227125306))) (node (node (node (lf 11879456909) (lf 16912449637) (lf 11879456909) (lf 11879456909)) (lf 12416639127) (lf 139103053766861) (lf 3318163)) (node (lf 1286173) (lf 1581231) (lf 1925227) (lf 12214255640)) (node (lf 1876141) (lf 129207314768011) (lf 139104933028083) (lf 15033172003)) (node (lf 11879702695) (lf 1540279456911474758) (lf 3408159) (lf 15369502784)))) (node (node (node (node (lf 4765048839) (lf 827470) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 66526963769417) (lf 3408183)) (node (lf 17044108140551) (lf 136902151184567) (lf 193520556769312) (lf 3391859)) (node (lf 18144022470673) (lf 106115557171377) (lf 139104396091597) (lf 105563585773596)) (node (lf 7046897705) (lf 16175079625) (lf 136905641238713) (lf 119858445107246))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 133602810945683) (lf 1558295504352788506) (lf 3522881)) (node (lf 819742003734659206) (lf 12550824091) (lf 1876195) (lf 3416479)) (node (lf 53328528744465) (lf 1630279) (lf 7584194665) (lf 100066161770526)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 139104597409980) (lf 123157516910646))) (node (node (node (lf 43432789794827) (lf 133055940280416) (lf 43432789794827) (lf 43432789794827)) (lf 16443220149) (lf 68725718605901) (lf 3359063)) (node (lf 102814874558611) (lf 139100906021045) (lf 108807456308923179341512744) (lf 123154966773776)) (node (lf 1859747) (lf 14564270279) (lf 134156727894194) (lf 11678277678)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 3178765) (lf 15369453626))) (node (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 12282290327) (lf 123709890928797) (lf 3490145)) (node (lf 103914654638229) (lf 1532063) (lf 130307900137643) (lf 639000)) (node (lf 56628540153895) (lf 7315497035) (lf 139104664576181) (lf 15704342563)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3522847) (lf 133053792796736))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 118761685827734) (lf 3326245)) (node (node (lf 5570453523) (lf 138554169589866) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 139103053652125) (lf 3342691)) (node (lf 18144022421519) (lf 1581121) (lf 1062978719843958954) (lf 15435874328)) (node (lf 127004935774343) (lf 15906480331) (lf 139104664330421) (lf 16241680498))) (node (node (node (lf 13745036271623) (lf 16241279054) (lf 13745036271623) (lf 13745036271623)) (lf 7084346957107568115856) (lf 123709622509769) (lf 3391803)) (node (lf 47830836371475) (lf 1531963) (lf 123709823844512) (lf 3342709)) (node (lf 53328528793625) (lf 811075) (lf 925799) (lf 123155772080156)) (node (lf 15637815465) (lf 123158994157712) (lf 1121530463204868280) (lf 128654538260526))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 120960977617098) (lf 3260741)) (node (lf 32437673631771) (lf 35738222026781) (lf 7047274535) (lf 9663873040)) (node (lf 123705863938193) (lf 127008023060679) (lf 132506990739632) (lf 117658348077086)) (node (lf 7315267629) (lf 133605092909203) (lf 3187075) (lf 131953610063926))) (node (node (node (lf 87420906365063) (lf 15704342629) (lf 87420906365063) (lf 87420906365063)) (lf 1396146674501828630) (lf 105180088500219139439820828) (lf 3539287)) (node (lf 120407194820755) (lf 139101174472861) (lf 136904835915945) (lf 133050571571216)) (node (lf 1384611) (lf 1663051) (lf 66528306159669) (lf 12886237248)) (node (lf 3288719375) (lf 14832836821) (lf 3277077) (lf 136351925076026)))) (node (node (node (node (lf 89070240874630) (lf 15704342595) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446929) (lf 66526426882133) (lf 3309867)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 9298167940976811278492) (lf 3244397)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 110016382146554406048989228) (lf 16643981336)) (node (lf 6715398561535624495238) (lf 5302214727) (lf 9298276040562678857908) (lf 16912769148))) (node (node (node (lf 1812045835) (lf 123159664394326) (lf 1812045835) (lf 1812045835)) (lf 32439284424723) (lf 136904298930377) (lf 3522875)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 1053968771944571042) (lf 3449251)) (node (lf 18143888220177) (lf 1679561) (lf 876623) (lf 131951865233436)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 1711436585663037500) (lf 138550143057966))) (node (node (node (lf 17043571204107) (lf 136354072559706) (lf 17043571204107) (lf 17043571204107)) (lf 12416622771) (lf 990912328639266970) (lf 3359055)) (node (lf 50031738724379) (lf 68723570860077) (lf 128108608643239) (lf 95667175669776)) (node (lf 319523) (lf 126457260597382) (lf 1666395641519816754) (lf 126454441230366)) (node (lf 12684992683) (lf 1089990970819895442) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 10035244966473436872716) (lf 16242221170) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 101717107957927) (lf 123709890977949) (lf 3490139)) (node (lf 120409073868939) (lf 9298023808194401697964) (lf 8855486620552901755048) (lf 10603446296)) (node (lf 1482921) (lf 129207314784459) (lf 112434528969722038816768052) (lf 14362632278)) (node (lf 11142049619144025096206) (lf 16443416725) (lf 3522841) (lf 117660629778496)))) (node (node (node (node (lf 2617368583) (lf 14362001486) (lf 2617368583) (lf 2617368583)) (lf 132503030849705) (lf 66526426882121) (lf 3277107)) (node (lf 10182981059645553156114) (lf 66524816023577) (lf 193520556802136) (lf 3309935)) (node (lf 720663361889681550) (lf 12953559201) (lf 139104127639757) (lf 95667980976156)) (node (lf 7046766631) (lf 16175079629) (lf 1693419988130136120) (lf 11677491246))) (node (node (node (lf 9597722763) (lf 128657222615126) (lf 9597722763) (lf 9597722763)) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3440961)) (node (lf 118208171532423) (lf 103916399648939) (lf 860261) (lf 3219847)) (node (lf 53328528777233) (lf 1876173) (lf 647215) (lf 10603487262)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 139104664527037) (lf 12214452278))) (node (node (node (lf 25840603766799) (lf 126458870415456) (lf 25840603766799) (lf 25840603766799)) (lf 12685090997) (lf 53332555817037) (lf 3277139)) (node (lf 50031738740763) (lf 35738221912093) (lf 127008761233574) (lf 9664225296)) (node (lf 1368227) (lf 7047159881) (lf 134706483585203) (lf 136350046027806)) (node (lf 12684992653) (lf 7852433491) (lf 3514795) (lf 119859250413626))) (node (node (node (lf 11879587985) (lf 128658296356966) (lf 11879587985) (lf 11879587985)) (lf 12282388647) (lf 121510733389981) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 1581215) (lf 7315742763) (lf 12482723864)) (node (lf 1876149) (lf 119860459298954) (lf 136905641320661) (lf 15033720928)) (node (lf 11879702671) (lf 1540279456911474710) (lf 3440927) (lf 126456722931776)))) (node (node (node (node (lf 13355835527) (lf 1876046) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 66526963769369) (lf 3424567)) (node (lf 30238650343447) (lf 136901614297257) (lf 1585320401323098144) (lf 3424627)) (node (lf 35736342749213) (lf 869298094524989600) (lf 139104396091565) (lf 10469531676)) (node (lf 11879653543) (lf 15101141137) (lf 136905574121688) (lf 123156980039726))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 121510733439179) (lf 3547567)) (node (lf 31338296188951) (lf 102816351084699) (lf 1908965) (lf 3441021)) (node (lf 53330676293657) (lf 47834058006599) (lf 7584194609) (lf 102265185058846)) (node (lf 1417261) (lf 120410819158163) (lf 139104597278908) (lf 12214640694))) (node (node (node (lf 25840603750407) (lf 136354475212896) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 68725718605853) (lf 3408215)) (node (lf 120407060603027) (lf 139100906021037) (lf 136905372803303) (lf 9664503824)) (node (lf 368675) (lf 15638012103) (lf 134156727763122) (lf 12214255651)) (node (lf 1433647) (lf 14564368595) (lf 3244303) (lf 126456320278586))) (node (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 828762948696850582) (lf 139103322218701) (lf 3514795)) (node (lf 8117414157133615939732) (lf 1499311) (lf 129207851638955) (lf 14362001432)) (node (lf 56628540137479) (lf 7315628109) (lf 134706483601589) (lf 15704809578)) (node (lf 1450033) (lf 119311441649815) (lf 3178789) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5244ac3c30805 0x1b52104c209041e 0x81e10486cf040e 0x82629385291041) (w 0x1e9244bc3610675 0x1ea244cc8790a56 0x226644c85270a6a 0x18cc2f9c6c50be5)) (q (w 0x1c2a44ec10b1137 0x227e445885b083e 0x18f2450c0d70215 0x228e18a863d8bb2) (w 0x17ec18a85d70c75 0x229e35786ac914b 0x22ae2ca88a98c6e 0x1342456c3610865))) (q (q (w 0x1b1430848af895a 0x1ab4357867a8c23 0x165c459c49d1163 0x22de096849c916b) (w 0x1aaa45cc5f30ced 0x1b1431248bb8d8a 0x22fe0a0849c917b 0x1bfa45dc8bb0c35)) (q (w 0x68c27948c1883e 0x231620f87089187 0x17f2463c383112d 0x106438145fd8bb2) (w 0x212c22d872e9193 0x233605688a09197 0xb1c39748cf825a 0x1494296887891a3)))) (q (q (q (w 0x235606b810c91a7 0x235e0ad8243001d 0x99230ac6b50c29 0xb2418748d98516) (w 0xd6c1b08406861f 0x49c04f810e91b7 0x237e127824491bb 0x23860e781d10b79)) (q (w 0xaac471c8bd0c65 0x239609682c90622 0x129c473c3df118d 0x1912474c44d0896) (w 0x119c19686730d52 0x23b60c484d291d7 0x43a477c5750abd 0x19e2478c3131136))) (q (q (w 0x167a479c6bb0d7a 0xbd439d48f589d2 0x176c35c48f785ee 0x19f633f867c91f3) (w 0x23f624d88fb8c76 0x1a6432948ff8626 0x17562ea861e8ca7 0x18d230fc8b90935)) (q (w 0x3a480c6bb0d7a 0x19a2481c0df01c6 0x241e33b89058d8a 0x189a484c5d70c59) (w 0x242e2fa86278d7a 0x1f5a484c9090cdd 0x3a481c7651206 0x39406e80e10ee6))))) (q (q (q (q (w 0x241435c40e19206 0x1e3e3c7800e8ee7 0x3a3b3c767001d 0x1d9400747778eee) (w 0x11fc23d833a8ecb 0x243647d83129207 0x130426182ed0b79 0x186a487c17502ee)) (q (w 0x22ec134461b8d8a 0x244e45485969223 0x9a448ac61b0c65 0x246611482ac922f) (w 0x9a448dc5d70c41 0x130c2dd491d8bf6 0x1abc330491f8982 0xfe4490c5f70cc3))) (q (q (w 0x2496362865c9247 0x17542fb49278d56 0x1d863b0800e9253 0x1fbc3dc828b1079) (w 0x24b623a833a9257 0x1ef43dc84130f95 0x24c64928676925f 0x17ea499c6bd0d75)) (q (w 0xa2c42f45d78bae 0x5e22fdc7bd0fe6 0xcb23b7c8330ede 0x130c2de49358c82) (w 0x14a43a249378982 0x14a43f649398ea6 0x181a49ec7fb1277 0x112a2e9c1650ba6)))) (q (q (q (w 0x15d42d14607811e 0x25061e28404927f 0x3a0dbc1b70a09 0x15d42ae49438122) (w 0x251e2568502928b 0x240a327c6c50c9d 0x1af43354949873a 0x25362ba859e9297)) (q (w 0x253e41c84df1069 0x25460c184e309a9 0x254e3d284df0f51 0x1d124aac923021d) (w 0x1d424abc74f0a66 0x1cd24acc7450a5e 0x1eba4adc2c9058e 0x1fb24aec71705b6))) (q (q (w 0x25863ca895f8a6e 0x3a4b1c8a5021d 0x14cc41a49658eba 0x1dac0074967902e) (w 0x12f4261855a8ed7 0x151c1b184f092d3 0x1d3c063872a89e3 0x130c2d0496b8fbe)) (q (w 0x14c43d4496d897e 0x14943d3496f9102 0x12ca4b7c96f0a56 0x1eb24b8c0410a0a) (w 0x21624b9c79b0826 0x14124bac79f0a62 0xaba4bbc1cf03b2 0xc524bcc2d1035a)))))) (q (q (q (q (q (w 0x1abc34f497b840a 0x25f6362869a8d3f 0xde24bfc50b0a8d 0x26062258451070a) (w 0xc424c1c1a5044d 0x261e2d889859202 0xcea480c9010b61 0x1af430e49898772)) (q (w 0x23e434d498b8d3a 0x127e458849e8d37 0x1712290c4c10a41 0x42ff88f98d6a) (w 0x107c2cb498d82ca 0x26462b28756931f 0x1fe234ec6bd0d39 0x1d624c9c8850516))) (q (q (w 0xa2437f49919322 0x171c2e28000932b 0x171e2b285508b8b 0x265e144828b0e1d) (w 0xc444ccc8e3055d 0x1e4414587949337 0x267e14487b0933b 0x263a2ecc5d90c5d)) (q (w 0x12f4258462f851e 0x22f435c44b182ba 0xfc0208508931f 0x151c1b183a69343) (w 0x269614583149347 0x1bf24d3c5110a05 0xb042df49a9851e 0x14442dd49ab8ac6)))) (q (q (q (w 0x26be1458740935b 0x24b24d8c2310aa5 0xfa42c5492d88e2 0x26d648a82669367) (w 0x26de2e0825d0b75 0x17024dcc2310559 0x1ad432a49bb87da 0x26f62b2882a8cab)) (q (w 0x81c3d482050dc9 0x26fe14787fe840f 0x1024202835d069d 0x270e1e184509383) (w 0xcea4e2c46b0899 0x11ac22349c788d6 0x272e168871c9393 0x1022488c9110b29))) (q (q (w 0xcea4e6c021004a 0x273e46d840507ce 0x112a4e8c35d0809 0xfa419d49d3870a) (w 0x108c213833a93ab 0x27660e982ec93af 0x101c1c1835b0675 0xcec1f3844a93b7)) (q (w 0x10be217833a93bb 0xcea4efc35d0675 0x9642c649e187c2 0x271a4f1c59f0b4a) (w 0x10642cb49e588d2 0x27a608a84a693cf 0x3a4f5c24f0549 0x1ae42d946f18de2))))) (q (q (q (q (w 0x23e432045db8bb6 0x3a320c32d0002 0xe7419d416782ce 0x167c26189e291f3) (w 0x27be1c484a693db 0x16ea4f8c361094d 0xa2437949f387d2 0x12f425749f58f22)) (q (w 0x27de1ae834c895f 0x123a4fcc90d0931 0x1012246c48d066a 0xfb42ad448f8786) (w 0x27f61de844b13f7 0x16fa4ffc46f0895 0x6a42d14a0188da 0x274420441a98b3e))) (q (q (w 0xad615a85bc93a3 0x1262501c92107ed 0x1142502c10b1172 0x28408549d393a6) (w 0x282611f8560940f 0x432505c6bd0be9 0xb2409482ad1216 0xa414c80c2941b)) (q (w 0xda41b686408053 0xd8c1ad84d48533 0x283e256855a86db 0x1012508c90b055d) (w 0x1041bc4a138852 0x43a50ac44b088e 0xc4250bc2671252 0x244c1884a1985b6)))) (q (q (q (w 0x129c0a383a89437 0x19a250ec3350662 0xfc22edc4370bb6 0x151a1ffc40107fe) (w 0x24c424e4a1f8442 0x282c3354a2187f2 0x10be216842e8cd7 0x10ea47cc39711f1)) (q (w 0x1272505c36b0192 0x28960868a239172 0x31c0854a2780b2 0x28420a89229453) (w 0xee41bb4a2b940e 0x4743764a2d8676 0x116421d4a2f8d8e 0x10e448384989463))) (q (q (w 0x28d628b85009467 0x15dc0bc851509e5 0x49c3794a378afe 0x246e48d86649473) (w 0x24a41334a3b84ce 0x43a51ec10b1253 0x42a51fc3f71242 0x248c0854a419446)) (q (w 0x138c2694923815a 0x1c5a522c1851487 0x16bc22f82c10202 0xb8438b4a478b5a) (w 0x292e05086f29493 0x1bca51cca390e75 0x192c1964a4d883e 0x2fe05f86f28c97))))))) (q (q (q (q (q (q (w 0x293e3ca813f0de5 0x290a528c4190de5 0x290e0bc8523030e 0x28dc268802509a5) (w 0x15fc2bd8a4302da 0x294e19a84ad0ab6 0x167a52ac8f70f29 0xb243c94a578a86)) (q (w 0x1bca52dc79514b3 0x1e9252ec791051e 0x10543794a5f8a66 0x199633f866494c3) (w 0x1e62531c1bb11ad 0x6f2532c7a50a66 0x100a533c2450012 0xbf439d434f869e))) (q (q (w 0x1a0431e8a1894d3 0x188e31f862294d7 0x8e20180230809 0x1cec47b82fd14b5) (w 0x29b616882ac94b7 0x148c0bc8a450489 0x29be25681d114c6 0x28dc269827b031d)) (q (w 0x9ac3c84a71895a 0x138c269827902f6 0x1874538816d0a46 0x10452386bb0d7a) (w 0x3c53785090072 0x142c2028099011a 0x1d743d18a53066a 0xfbc1f4857f0ac6)))) (q (q (q (w 0x1ebc2b0822907da 0x2994256855b0af6 0x29be1a684d08d77 0x28de256816d146e) (w 0x29ba538c62304d5 0x28dc291817909c6 0x294c19a879d0d76 0x15ec2bf875d0f46)) (q (w 0x1aee53284ad0ab6 0x27f422380411285 0x156c2b083ed0d76 0x1d7453284ad14a6) (w 0x8c1a746bb8f46 0x126c45c810c869f 0xcec28988989287 0x299a51bc7a30d76))) (q (q (w 0x134c012818514c6 0x5e42c784e709a2 0x156c2b0850904aa 0x145c28d8a37095a) (w 0x1d7435d833b070e 0x241c24d46bb8f46 0x28de056810a920f 0x176a529c2970de5)) (q (w 0x19d435245db86ce 0x299e19685710c92 0x19ec537c66107ed 0x134c0d085a494e7) (w 0x6f42844a7589ce 0x29e6136855c94ef 0x29ee273818509a5 0x29f62bc82390ab9))))) (q (q (q (q (w 0x29fe1bb80030699 0x125a540c5290f31 0x19a4541c6c50cee 0x1916322832c8cd3) (w 0x2a1626980250699 0x5b42798a8789a2 0xfd4541865c9513 0x2a0654087a88cbb)) (q (w 0x230e26888c309ad 0x29da541c4df0b3d 0x63c26b4a7786ee 0x8ec53b8003069a) (w 0x2a1c27181790472 0xeec1f1855d095a 0x1454289833b077a 0x1aec3d1875d1502))) (q (q (w 0x296a35dca65095a 0xaac1588a7781ae 0x2a362ba85ba9517 0x2722547c1410d9d) (w 0x68c27749c986de 0x2a462b185b089df 0x111a324c6490659 0x9542c74a9386de)) (q (w 0x164a54ac55b0ac2 0x114c2b184971162 0x295254bc5c10b7a 0xd3a52ac127027e) (w 0x29243c94a998852 0xd3a524c0d70192 0x8943674a9b884a 0x2a76096812b0f2a)))) (q (q (q (w 0x1e4a527c8f7149d 0x8a40d582bb1516 0x2a7e33f866e9517 0x1e4a550c0ef08a1) (w 0x2b41334a6994d2 0x3240678a689547 0x2a9652a86f294d3 0x1262553c4710b75)) (q (w 0x10c1bb4a6b94d6 0x1e52554c5030a02 0x11ec2dd4a5394a6 0x16ec3d74aab8af6) (w 0x1e42556c45308b2 0x13642a34aaf815a 0x2a22559c1ff1563 0xafc00781bd0046))) (q (q (w 0x10c1bb844b0122 0xcd41f483ed0aee 0x6f2544c5610ab6 0x1e5255ac2b7039e) (w 0x1cec1798059141a 0x44c12287930d9e 0x31404882bf0746 0x1e641bb844b094e)) (q (w 0x1ebc11480430eba 0xfa42bd83ed1512 0x9543d1875d066a 0xcea544c55b0ac2) (w 0x1e8c5448ab78706 0x29944a384ad0a02 0xac43c94a898d76 0x6ac4fe80c5057e)))))) (q (q (q (q (q (w 0x13642c942bf8452 0x2ae63d68a8712e6 0x1ab43578629057d 0x24400780231572) (w 0x15842b1875d13fa 0xddc2ad857707d2 0xafe3cf83350086 0x19bc2d88a771461)) (q (w 0x18b4362867f0d72 0xaec54587930c4a 0xafc4a3462588b2 0x299435d84ad0a02) (w 0x18943d742bf9512 0xdbc1c2879d0b82 0x2a243cf82bf0676 0xd9c2ad85630f46))) (q (q (w 0x15842808043156a 0x1aec5328947095a 0x16408642bf8eba 0x12be0ae84ae8c4b) (w 0x162a0c7c157031d 0x130c2c6458b8986 0x12ce0ae84b28b1b 0x16220dec1590379)) (q (w 0x56c12245898986 0x163e261858e848b 0x148a279c4bf09e5 0x56c46f45238982) (w 0x81e18382068cdf 0x6ba33fc4c31365 0x12dc26e41af82a2 0x15c625d857089bb)))) (q (q (q (w 0x15ba2b9c4bb0ae5 0x54c11b456f8976 0x8d60a98234846f 0xeda287c4b90a1d) (w 0xc941da43b7864a 0x6060a78180876b 0x12aa1a2c3210689 0x11f450e44ab82aa)) (q (w 0x1b160ae89708d5b 0x290a14cc3230531 0x173c000475d800e 0x17462e880008b9f) (w 0x22e4c5c90001 0x173400045cb8b96 0x17362ff81648003 0x5922ffc60102c9))) (q (q (w 0x18140b246018c06 0x180e321832c82cb 0x14e2196c6470659 0x1af42f845398d2e) (w 0x17b635785ec8be3 0x178a2f0c6990bc1 0x18fc2f745e38c7e 0x181635a86828bdf)) (q (w 0x1722304c6b50c11 0x1adc2ff45c98d6e 0x180e35b86028bff 0x18022e5c6a90b95) (w 0x1aa432246018d52 0x634a80008c7f 0x1962196c6950659 0x19d42e746438cea))))) (q (q (q (q (w 0x191633a86488b9f 0x174230cc6310c31 0x55c00745d18c62 0x5ae0b5800e82af) (w 0x3a0aec15d001d 0x56c007415982b2 0x5a60b4800e82b7 0x3a318c739001d)) (q (w 0x1e1c00746478ef6 0x19663c1800e8c93 0x3a33ac715001d 0x1dfc00746838f16) (w 0x1e0038178801f 0x5e2005c00b02f1 0xc9c255400d801a 0x12f42594179896a))) (q (q (w 0x12ce01f86c48957 0x28aa34ac12b144d 0x13043ae4697824e 0x105c20786448d33) (w 0x105e10e81bc881f 0x10c19d83bd06ed 0x1abe0c682448d53 0xafc4a383830d51)) (q (w 0x1aec25685010f46 0x189c15646a994ca 0x1ade0678a6c8d6b 0x1e9a35ec2710cdd) (w 0x1c0ad46c58a5a 0xb1c18847158016 0xf2c04a855c8e73 0x1dee31e83128ebb)))) (q (q (q (w 0x28c39d83010f21 0xab23bfc3f70142 0x249c1fb47838592 0x1ad42fa47878b2e) (w 0x1e2e1f089fa8d6b 0x237e2ae83e30ac1 0x1e62493c2f30f21 0x14bc3d349718a5e)) (q (w 0x1aa63cc86a91367 0x17424b8c9710f4d 0x27ee08780ab014e 0x10ea50ec2d90ba5) (w 0x117c06785b30ee6 0x15dc5414a2785a2 0xb2414b83109457 0x282e22f8a0a9487))) (q (q (w 0x2962532c5d10d0d 0x1c4b24a5985f2 0x157a536c00b001a 0x2a261148a778756) (w 0x1bcc38b80c9140d 0x29ba545c1190292 0x2aba537c5f70832 0x1e4a557c8f705e6)) (q (w 0xc4438b82c901ca 0x36c39d4ab59432 0x2ad409881250e2e 0x2af63798abb852e) (w 0x102255fc5630ab5 0x10b45154ac18696 0x2b1649985b09587 0xc42563c3b30531)))))))) (q (q (q (q (q (q (q (w 0x1dcc21c4ac98c7a 0x2b364808a189597 0x16b4254850b1551 0x241434f86b90a9a) (w 0x17d2336c4390cda 0x1e4c08582d1158a 0x2b1647b82f1023a 0x294c4ae81351599)) (q (w 0x101404c8ac50f2a 0x1e9c33683af0f36 0x1e7438b8a690a5e 0x19b63cc87af0aca) (w 0x1b3a3c3c0a30f0d 0x2a0422983a30cda 0x11ec1f083e70f5a 0x1e8c19d846908fa))) (q (q (w 0x1b12336c6a90f56 0x1e942348a571552 0xfb43548a830962 0x2a043d1833b07ce) (w 0x19ac21c466d8cda 0x33c56585b08d8b 0x226c1884a6985a2 0x2b2e1188a3c958b)) (q (w 0x1e4452e8793013e 0x23dc17982f10de6 0xb842df4a5d8232 0x2b3e0e88522959b) (w 0x19b42534ad18a12 0x2a2c0508a6e95a7 0x1bcc0a2873b075e 0x28ee1188a3a94df)))) (q (q (q (w 0x1e443c983f7051e 0x102c17982f1155e 0x1e1e14787869517 0x2b565548543150d) (w 0x28fa56bc6450d15 0x2b6620c80a10246 0x1e6c1d78a8b0de5 0x1eac3d1833b0846)) (q (w 0x29643c84a8b8d52 0xa5c2b287871436 0x2b6e28889b294b3 0x2b7e3d78add8b76) (w 0x1b3c09d8ae194b2 0x2a2c3ca83a30f32 0xfa43cd86f3075e 0xcec569840b0846))) (q (q (w 0x1eac3d6866d0f46 0x2aa2545ca810d52 0xe3c1fa4ae38a22 0xc444d5859695cb) (w 0x199c492863d0d56 0xa5c52c87af0efe 0x29bc3ca8a510de6 0x1a423bfc119075e)) (q (w 0x7244d5c50f0c8a 0x10ec2d885ad06d2 0x17d44a589331416 0x32422f8059021a) (w 0x5240a287170e76 0x282e08c87970f42 0xe5426e836915ad 0x17e445386530b2a))))) (q (q (q (q (w 0x258c087820d0bee 0x13144f4873b00b2 0x10141a7833d0132 0xf443cb87a10806) (w 0x1e6429d87a30676 0xda633683a30d9e 0x15945058795052e 0xeac37981190a76)) (q (w 0x1dfc3cd83a30d9e 0x1eac336879907a2 0x282e3d1833b0d52 0x1c5c39d80c914b9) (w 0x532528c149028a 0xfc42df89e901fa 0x46420283690ac6 0x1bcc5288795052e))) (q (q (w 0x19b43bf879b0746 0x1e8c19d86a90f56 0xeac50587af01fb 0x282e02c810e86d3) (w 0x17ac4f485f30e76 0x1e6420280990186 0x10842f5c3a30d9e 0x1bcc14b83690056)) (q (w 0x29443ca81190756 0x1dfc3cd83a30d9e 0xda635487ab0cda 0x29662ff868909b9) (w 0x1654105820d05aa 0x18cc35583150622 0x354532817894df 0x4342a6809d0136)))) (q (q (q (w 0x29bc2f9897d021e 0xa5c02c85330a5e 0x117c480409b8aca 0x50c38b895d1432) (w 0x16a42b2809b0e76 0x4643ad87970f42 0xf8c56e409b852e 0x14ec04d87af01fa)) (q (w 0x29443ca83690de6 0x1e8c19d83a30d9e 0x1aa43d5866d0f32 0xbe404f87908137) (w 0x1643c985fd021e 0x165c52d82c90d66 0x2b7c14b85651436 0xac21085eb07c6))) (q (q (w 0x1e5437982970136 0x1e6c1d186cf14a2 0x1e8c19d87990efe 0x46435487ab0cda) (w 0x1eb45408a8b094a 0x8c04589648137 0x111c2258041080a 0x152c2cb409d8772)) (q (w 0x3e40a640fd84ce 0x1ebc28885c106d3 0x4342f98633157a 0x1e64089873b00b2) (w 0xe8c36784a70232 0x29743ca80c50cda 0x1eac2258a15018a 0x17ae33684a70d52)))))) (q (q (q (q (q (w 0x1bcc39d805915b1 0x1064570477f828a 0xf8c3bf87950de6 0x1e8c19d85eb0756) (w 0x4643cc86a90f56 0x19b41d186cf094e 0x17ac04e879a8bd7 0x19b43d1833b1502)) (q (w 0x17ae04d879d0f5a 0x1e4a3bfc123140d 0x99c39d823101d6 0x1acc2fe86230efe) (w 0x1e4414780a30b2e 0x3141d186cf05e6 0xa5c4898aba9203 0x1ebc2b289010f2a))) (q (q (w 0x2a042258a15135a 0xf7c1f4879b0de6 0x1e742f5840b0846 0x19b43d1833b0136) (w 0x26e35487ab0f5a 0x2b4a2f5c45f14d1 0x1e8c19d809b085a 0x244e29487a89203)) (q (w 0x1a8c2fe8a4b021d 0x2b542b184a90a9a 0xebc29987a51506 0x1eac48081190f36) (w 0x1b3c3cc80590d52 0x10b43ce8a810746 0x257604d87a30676 0x151c499850b148d)))) (q (q (q (w 0x7fc2fa816d0096 0xa940a6800901ba 0x1e544b1810f060a 0xc6404c8275017a) (w 0x169420280230502 0x158c1f183ef0b0a 0x14cc3d28a8309be 0x46439d805912ba)) (q (w 0xe8c36787991202 0x10b4336879d1502 0x12e04d87a30676 0x8c431988bd0d6d) (w 0x1e4c3c889f50622 0xc0452d87170f2a 0x4140a1814505fa 0x1aa43d5804b0232))) (q (q (w 0x29b2025c79d1202 0x16ec2df851904ae 0x1e8c2c081a90b46 0x37402587ae81bb) (w 0xcec04d842d0cda 0x112a025c9710f46 0x226c3124275818a 0x44c3ca873b156a)) (q (w 0x112c1408319018a 0x2a0c26f83e30b4a 0xe8c36785330f4a 0x46406e87af1502) (w 0x12c04d842d1202 0x1e643d1833b0cda 0x16ea025c7991366 0x137c543409b8b02))))) (q (q (q (q (w 0xc661d5840481bb 0x19b614085630b45 0x10e2480c3b90809 0x17024aec0c908be) (w 0x9742c54a4784ba 0x1402525c5bb0b82 0x2a3c1894a51870a 0x29762a381ff0736)) (q (w 0x1402532c4ad14bd 0x29be5548a698706 0x1e644b886bb14ca 0x89452949718f56) (w 0x1b3c33e88be9517 0x22fe52e839b0c76 0x22fa52ec7a314d9 0xbac3ca8a5d09c6))) (q (q (w 0x17042be82c105ce 0x1c5c229851d155a 0x4e44fc48bf88b6 0x151c11183a694db) (w 0x14cc3d28a8f89c6 0x161c19a82eb14ba 0x2ab452585c10e2e 0x2b6c2a4845308b6)) (q (w 0x1972556c79f0f32 0xe3e3348437071e 0x1e6c1d78a81155a 0x297232ec7990f3e) (w 0x161c19a82eb151e 0x26b452585c1151f 0x14bc3d287a70a22 0x1c5c29487a90a66)))) (q (q (q (w 0x1e643cf845308b6 0x67426e4aad8a92 0x1e4c1188790956b 0x1cec15a8abb8602) (w 0x154c2b185bd1492 0x12a433b897d0a9a 0xd9c2808505092e 0x14bc3d384370872)) (q (w 0x2b4e50f8a5c957b 0x17042c381d314a6 0x151c3d689ad1496 0x2a2c1d34ad58a22) (w 0x13642a38ad50712 0x14443d685930b2e 0x1e4452982669517 0x101418088f70132))) (q (q (w 0x152c2de8a490e76 0x188c4538a8b0ac6 0x1eb42a486810cf6 0x1e4a524c3ab0a22) (w 0x14140d582b1056a 0x2a2c1b385630a96 0x29242ec88a70876 0x2af424b86810cf6)) (q (w 0x14bc3d385110cd2 0x197455685290f52 0x15243d787990f3e 0x19761d7838e856b) (w 0xad63ce82b512e1 0x19a624284870675 0x1e5417389718b82 0x1e8c090812d0e2e))))))) (q (q (q (q (q (q (w 0x1e7c52682b49493 0xcd421942b58f5a 0x2a2e56d87ae94a7 0x10cc4f9c3e713e5) (w 0x2972545c7af1516 0x2af61118aad843e 0xad45408a8b0f31 0x2a064f98a4a856b)) (q (w 0x1e52545c13f0621 0x23c1e74ad5955e 0x143a56bc4070806 0x2b6e2d685b10392) (w 0x134256ec68f0a1d 0x2b861a38adf89c2 0xc52573ca4d0f59 0xbe44ce85951566))) (q (q (w 0x26763ca82c90f26 0x2ace198834715ad 0x10d415a85330f4a 0xad44f988ac856b) (w 0x1ebc2888549092a 0x14bc3d385290f52 0xad6573865d0f36 0x1a4c26e832915b5)) (q (w 0x67412685d30d1a 0x16c42c985970392 0x19ec49988a70b5a 0xca62b284970cf2) (w 0x1eb43ad87a1056a 0x2b9c29785330a52 0x1a4e0bc854e856b 0x16ec2e08331151d)))) (q (q (q (w 0x1e943d385111496 0x1ebc38b85330a5e 0xad4229845908b6 0x12542a485290f52) (w 0x22b61a384d0856b 0x151a547c4ad15c1 0x2a3c35d4ae986c6 0x2bae4d987ab14be)) (q (w 0x14cc3d284ad14d1 0x1e8c15f83bb0676 0x1ea415a87ab15d6 0x2a3c52f4aeb8a52) (w 0x14a43d487ab15d6 0x2a52575c9b3056a 0xcc452f8aed895a 0x1eac3d185110d76))) (q (q (w 0xeac29487a9056a 0x2b9c575879b071e 0x29945544aef9366 0x1eac21a82bf065e) (w 0x2bbc4d9838f0756 0x2b9c15a8aeb0f36 0x29962568500871f 0x1352575c3bb0ab5)) (q (w 0x15ec5754aef830a 0x1e9c2568ae295d7 0x10d43d288bf0a5e 0x2b9c29487a90f56) (w 0xe3c22c87af056a 0x2a9424e42b58a66 0x22fe1a384d4871f 0x2a9611c857d0ab9))))) (q (q (q (q (w 0xcd42a38abd074d 0x164c26c8a4b0662 0x17042dd856304ba 0x19f41c74abd8f5a) (w 0x1cec06d8116871f 0x13844574107820e 0x2a7452d4ae78d76 0xc2e1858795063e)) (q (w 0x26408c804d020d 0x2bc61ad88ae820f 0xdbc52e833b09c6 0x29940e7825d0af6) (w 0x14442e085bb128e 0xdd42264af38f46 0x259457bc0e315eb 0xcc41a48a950792))) (q (q (w 0x12b43d186bb15ce 0x2be629787a715e6 0x1e8c19d83bd057d 0xf241a4896495f7) (w 0xcc42708a95115e 0x2994021836f15f6 0x119438b8af9128e 0x1e8c2568af30f5e)) (q (w 0x2be629787a708a6 0x2af41c7c38f0d61 0x114c24a87af0a22 0x2ad42cb4afd92e6) (w 0x249c3ca4ab58b26 0x1cec3c9812d0462 0xeac22580db01ca 0x19f42a7854d093a)))) (q (q (q (w 0x2ad435586b112fa 0x1914344868502f2 0x249e3cb87a10c06 0x1594231853b08a6) (w 0x2bfe29784650e2e 0x2ae407284f9089d 0x2abc3ca82c90f26 0x19ec49988a70b5e)) (q (w 0x2c06285879b0cf2 0x127422580db1471 0xfe41d589731602 0x28e64b9879b07ea) (w 0xb0408c82810615 0x1aac2d7849d0b2e 0x198449289330cf6 0xd4419f8a390cbe))) (q (q (w 0x1e6c229850b15fe 0x1eb43d5856512e6 0x2be457e84650e2e 0x1e9429787a70f3a) (w 0xe52185c2b50a66 0x249a083c3f9020e 0x1c5c2b2852f0a76 0x1e6c557899c924f)) (q (w 0x2b524cec7ad0aca 0x151c0ff899d0626 0x18f4453859309b2 0x1e6c24e86810cf6) (w 0x26763d6856512e6 0x194445380bf0b2d 0x26742238367020e 0xcfc1fa83f90756)))))) (q (q (q (q (q (w 0x25cc3cd8453124e 0x1eb43d5856508c6 0x2be457e84650e2e 0x1e9429787a70f3a) (w 0x2fe18582b50a66 0x41e30186891569 0x140c0e682fd0379 0xeac1ba854d0952)) (q (w 0x1cec06d844b089a 0x13642a3849d153a 0x1a7433d86ab0b26 0x2fc32f8661124a) (w 0x11942b287170616 0x1eb457c87ab15fa 0x14cc3d2897308a6 0xad43ce852f0f4e))) (q (q (w 0x14445798a4a817f 0x2fc1e884610f5e 0x14cc3d2852f0f4e 0x2fe22982b50f3a) (w 0xc2e2a684a909a1 0xed205fc0bf1225 0x21e2a7854d010e 0x159408386ab12fa)) (q (w 0xafa083c9350caa 0x5e21e8c3c3151e 0x41e32281070d0a 0x1946289836f0a01) (w 0x25941a589cd09a9 0x111c225837501be 0x1a541cd86ce924f 0x113406280db0e76)))) (q (q (q (w 0x249c1dc833b06de 0xd441c7859309b2 0x118c2b28717020e 0x1e5c3d087a308ca) (w 0xf443d583f308a6 0x14a43d4852f0f4e 0x41e3ce85330f4a 0x26b452583e90139)) (q (w 0x1184083409d8a22 0x1e9c1e8809d0f5e 0x14a429787a50f52 0xad43ce87ad0a66) (w 0x10ca05fc0bf08a6 0x2743d3410786ba 0x276294852f0f52 0x2fe3d68a4d017d))) (q (q (w 0xca629785330651 0x2af4358867d092d 0x1e9c19487af0a22 0x1eb43ad87a10a5e) (w 0x14a42a487a9092a 0xb8c569438f817e 0xb040e989f90f2a 0x1442e8496583fe)) (q (w 0x11c1d8806f00aa 0x67434685d30616 0x162c2cb8ab5048e 0x259454b85bd0ac6) (w 0x4dc2f1897d114e 0x1b3c34086770cf6 0x1c5c0ff83a1092e 0xd44270835b15d2))))) (q (q (q (q (w 0x1444238892d08f2 0xca43d287a70f5e 0x1e843d185330a5e 0x1e743d6875b0f2e) (w 0x14a43d4879b056a 0x1461c78549017e 0x9340ce835114b1 0x164c2cb8ab90392)) (q (w 0x1d6c3d085ad0b62 0x2bea123c7a50f5a 0x2b9c2708a6506de 0xeac55f430b915e) (w 0x24cc45383f5048e 0x19dc33c867b124a 0x1e6c57987af092e 0x1e9c185833d095a))) (q (q (w 0x1eac29987a50a5e 0x2fc29487a900a2 0x1aea123c2b50f3a 0xca621f8a6506b6) (w 0x91c194835b057d 0x14bc3d287a70616 0x1eac29487a90a66 0x14615a879d00a2)) (q (w 0x5e456d832b010d 0x180432186050d1e 0x67412681650b9a 0x16b42c985970392) (w 0x25f449988a70b62 0x125c33b86790cf6 0xfcc3ad87a10aca 0x14bc3d383d10f56)))) (q (q (q (w 0x1e743d485330f4a 0x91e010818e833b 0x13540cf88db04fa 0x24b4574834709c2) (w 0x6743d7809d0a22 0x14bc3d287a707a2 0x1e743d687a30a66 0xd1c201409d8f52)) (q (w 0x2fc294809c833b 0x1262028c2b500a2 0x2fe2d8809d91e6 0xafa126cac90d01) (w 0xad63d18aed0662 0x1463d68a4d00a1 0xc2e26b835f09a5 0x29b2194ca730931))) (q (q (w 0xe14554432b858e 0x101a1a8c4ad14ca 0xcbc529438f8696 0x190e1ad840287a3) (w 0x190a346c61f0215 0x15542de468f86c2 0x24c1e646bb9552 0xdbc4e487ad889a)) (q (w 0x23e24b2c33508d6 0x23e43d449738f46 0x25cc3cf499d8a52 0x12a4b9c33100a2) (w 0x1443cf89cd872e 0x157c062891880a3 0x2841fc4a398896 0xddc00483ca949b))))))))) (q (q (q (q (q (q (q (q (w 0x244c4b9805094a7 0x23e421184a680a3 0x27361ce89cc92e7 0x29b6198835b15ad) (w 0xc624e6c9cd1225 0xeac2a843198132 0x2a5e28e8a4a94e7 0x2404983790899)) (q (w 0x9321bcca15079a 0x296c180849d13ea 0x1bcc20a88f70f2a 0x293c3cf87af0e76) (w 0x7fc4bf4aaf8f3e 0x18f449983130b66 0x25fe24d86810cf2 0x137c47b879514b6))) (q (q (w 0x244c55cc05114be 0x11dc239833a957b 0x14241c68ace88e7 0x10ac19d44778a02) (w 0x11344f1836f157f 0x1e8c49380db0772 0x11944bf492789be 0x1ebc26f89270e2e)) (q (w 0x180430681ae924f 0x296c4938a5e9593 0x1ebc39d88f70f2a 0x2dc1c7492780a2) (w 0x293c493891294b7 0x25fe26f897e924f 0x249c2298abd0f5d 0x293c3cf8aaf0f36)))) (q (q (q (w 0x231c2d249278f3e 0x297406d81a5089a 0x16042c181d305da 0x26b426f85c10a8e) (w 0x244c17e87a30a22 0x297c028873b11ee 0x7fc47f4a4f8f3a 0xb1c489851115d2)) (q (w 0x1e5417e81390f26 0x11e438b873b11ee 0x249c5278453125a 0x23fe3ce879f0f46) (w 0x23ce24d88f30b65 0x16ea493c025031d 0xbf455d4a4f8a3a 0x134c49384d0955f))) (q (q (w 0x2aee205849c924f 0x2af61a3842b080d 0x278a47fc8ff1365 0x2b3e26f8a8307c6) (w 0x1e8c225844d11ce 0x1694139892691cf 0xcea139c4d314ea 0xff4212844706de)) (q (w 0x9413989f706ba 0xe9a569c4d109a6 0x2ab62a381a5155a 0xcd42c2844709f2) (w 0x278c2d28acf0662 0x1e8c26f8ad31506 0x2b5614085a0959f 0x231c3ca83e9062a))))) (q (q (q (q (w 0x13e42a381ff044a 0x2a7424e88fb0f46 0x2a7620584f90a8e 0x24c1ef8abf0799) (w 0x1b3c1cd8a9d088e 0x2b4c567840b0d2a 0x1ea426f88e7018a 0x1e8c29985290f4a)) (q (w 0xcea1e6c79f00a2 0x23fa473c42b084a 0x6f21e6c79d079a 0x1404284851b007e) (w 0x22b627288ac8a37 0x2a1a54ec0bb071d 0x28da55fc4d106ba 0x278a567c3ab04ea))) (q (q (w 0x137c5418ad387da 0xf9c1c4889695af 0x1e8c56dcad7112f 0x13a44f14ae780a2) (w 0x27841a74af38662 0x2b9e5738a5e95f3 0xb242d8866d0621 0xf3457389128cdb)) (q (w 0x74c0d28a5c879b 0x17042a385830b4a 0x2b9e28889ad09be 0x17023d6c7ad088d) (w 0x244a57dc51912ee 0xcea57ec05115ce 0x1dec3ca4aff8a2e 0x297424e8a1f0d02)))) (q (q (q (w 0x292416081ff03a6 0xd842e085470b06 0x102c28889ad09be 0x14457e89130ef7) (w 0xf3447f879f14be 0x297410e87949493 0x2ba40ff81a5062a 0x16d44898afd8502)) (q (w 0x13942cf85a50b06 0x2c0602887a3125a 0x297a581c7a3112d 0x1a0431e8b031602) (w 0x11e438b81210936 0x1e741e68a4908a6 0xc421e6c8ff0f3e 0x37c22547178592))) (q (q (w 0x23fe16483128f3b 0x92403082331319 0x1764188810d055a 0x1682119c63d0bfa) (w 0x26ca124c5830536 0xdbc51a43cd879a 0x160c16e85be946b 0x49c0508a209493)) (q (w 0xcc41b189e29603 0xf364e683cc9607 0x11643d58a610cb9 0x29863cf83cd0f5e) (w 0x1b04582c67d0935 0xcd4556850b0b5a 0x278c2d285630b0a 0x2acc26f8a8314aa)))))) (q (q (q (q (q (w 0x14a43d287a90de6 0x1ebc3cf87a30a66 0x1ebc22c8a610f36 0x1441e684350f3e) (w 0x278e17585c08b5b 0x23ec57e4a618a32 0x1b3c3ca81410936 0x2ab452e83a1043a)) (q (w 0x16942c181a50712 0x137c541854708a6 0x1443cf851115ce 0x16922d6c5ad1226) (w 0x14442758547034a 0x16b62d68a5e91f7 0x12a489c1cd044d 0x254a025c331066a))) (q (q (w 0x14024a9c5330a52 0x254c0284aad899a 0x16b4025899c95cf 0x2ae2025c9b30f46) (w 0x4f429487a900b2 0x16b61e684590de6 0x9c1aa802f0c81 0x16b4038839500de)) (q (w 0x28c421b83ad0766 0xdec3ad87970f42 0x1bcc09e87a311ce 0x1443d5865d0f36) (w 0x241432786810bc6 0xf3422c84970cee 0x2b1a017c04b0816 0x231c2804355875a)))) (q (q (q (w 0x20c14c437b8f46 0xd542a685530ad2 0x20c254837a8107 0x9c01583550872) (w 0x25f4017839100e2 0x19dc09e85e3120a 0x7fc24b86cf0d02 0x1e9c28985470736)) (q (w 0x137c3ad87a10a5e 0x1e8c47385290f52 0x19743cd86f3084a 0x1eac1e684590816) (w 0x27e2015c04b00a2 0x225c3bd402f8592 0x1443d185290f52 0x20e01587af0096))) (q (q (w 0x14a40ff85470f51 0x1274340863d062a 0x145c37989f514aa 0x12c20587a311ce) (w 0x364320435580a2 0x10f403e80af067e 0x199454f83f707ea 0x115c22a85530d42)) (q (w 0x2afc1d7865d0952 0x1e443c983550f36 0xc0455782fd0f2a 0x1e84041873b11ee) (w 0x1eac1e6875b0f2e 0xac3d7804b0816 0x2b9203ec9b315ce 0x12a42a986a10cca))))) (q (q (q (q (w 0xd543cd8abf075e 0x23dc1808aaf0f2a 0xdac3d380830e76 0x102c3d583cd00fa) (w 0x2b9c01587af0096 0xae4e68a5f0f3e 0xd7455f83fd057d 0x249a025c8af095a)) (q (w 0xf242b0407d94ea 0x2be25682728107 0x25fa06cc92d1519 0x7642df42738592) (w 0xd5604f810a857f 0xdee1c68387088d 0x239a1d6c4751519 0x297a1e6c3c306f6))) (q (q (w 0x1444d989530096 0xf341d6404b8056 0xeac1a743ad91ce 0x1e9405787a6879b) (w 0x12c299852f12a6 0x16f2015c0510056 0x1474546404b8a3e 0x1d742ad40518676)) (q (w 0x15a625688ac886f 0x184a2d6c1d10379 0xcea109c2130bfe 0x14642de45e38b02) (w 0x1d6e1b1859e8d9f 0x26e496809b0675 0x292a3aec4730899 0x26b23bdc33b0a2e)))) (q (q (q (w 0x150418a4793925a 0x15942d845418b32 0x1e86198848a8f3f 0x15ba3d1c0ad021d) (w 0x1012352c6450d4a 0x10123d2c3c7016a 0x137c05747a7878e 0xd844f9833a815f)) (q (w 0x228c34047a98a22 0x228e2718a1e8f5f 0x164a4a9c38513c1 0x19dc24e45939166) (w 0x267633e849c9167 0x1e724d9c18d09a9 0xf7c1e7479d8792 0x27860cf84d4939b))) (q (q (w 0x2a5a4fac6650d41 0xebc1fb49f9866a 0xfd61d783f4943f 0x28fa518c5651435) (w 0xaba52ac0a1075e 0x240c3bd49099212 0xae015879894bf 0x167a54bc5830b45)) (q (w 0x2ae62dd8aaf912e 0x285a563c05914a9 0x15f42df4ae5813e 0x2bf615185a495cf) (w 0x2c1e2d083e90b19 0x230a584c0cf0871 0x23c0ab48c3895a 0x14bc3db4b0b8042))))))) (q (q (q (q (q (q (w 0x11640174b0d8f8a 0x1ebe3d7849c805f 0x1bd2535c46514d5 0x1f2a587c7cb0832) (w 0x12b42844b11852e 0x2c5616885b29627 0x2c5e06880d30ba1 0x2c6614982d50621)) (q (w 0x2c6e164899911fd 0x2c76240847d0675 0xc42195c45b0655 0x1d82148c2c30522) (w 0x2c7e3e0800d0016 0x1352590c47b0b81 0x1c58f4b2383ea 0x2c9629987b6963f))) (q (q (w 0x1cf43d8812911fd 0x156a593c30305f6 0xcec594c3e907be 0x1e42595c4ad0ca2) (w 0xc0c39e4b2d8a6e 0x11340628695165f 0x2cc629b87910816 0x1eec59780d70d29)) (q (w 0x1f0444b840b1662 0xe5c3de839b0da2 0x6dc3d885290f8e 0x14dc3c8838b0706) (w 0x22bc32e87c89663 0x102c21284df0f72 0x14a43e385330f86 0x1f041b08b310676)))) (q (q (q (w 0x1f24164879e8cbb 0xbec50787b30f62 0x24cc32e87cb05ea 0x102c22c84970cf2) (w 0x14dc3c885330f86 0x1f1c4d687cd07be 0x2cc419d83e90a52 0x125e3e0889706c2)) (q (w 0x1cf43e48129158d 0xbd41818a0f0f66 0x14dc3c885330f86 0xe8c3dc86f50da2) (w 0x704119465d93ae 0x434157819900ba 0x17f42ec88ff0622 0x22dc16486810c7a))) (q (q (w 0x1ecc39e87b1025a 0x31417a830305f6 0x1efc3af87b50896 0x1bd2119c5370f22) (w 0x8cc3de4ac78142 0x2cac3e483df0816 0x26b43e685330f86 0xcec1f485290f8e)) (q (w 0x1f0444b83611662 0xa5c17a87b28467 0x1dfc2fb88a70b2e 0x3142b283030e7a) (w 0x1f2c3dc86f50da2 0x10b44eb83a30896 0x26b43e487cd0466 0x1f0c44b840b1656))))) (q (q (q (q (w 0x1e4429487c70a66 0xcec1ef83e90a6e 0x8ce3e083611662 0x14a43e3840b0cb9) (w 0xd8419d83df07d2 0x125c3de465d8f82 0x2cc411987bb0cba 0x125e2568b288467)) (q (w 0x19761d78a031141 0x8ce58682330f6d 0x14123bfc3df0795 0x19dc45b4a038716) (w 0x2cc612885be9657 0x2cce39e82f70f65 0x1f2c37a8a430f65 0x24c649888b69487))) (q (q (w 0x275c3dc8a4d0de9 0x8cc19e840b0f82 0x1bd414b8596949b 0x2cde27b85ae966b) (w 0x111a4e3c3e7138d 0x16fa59cc44d0126 0x2844aa4b3b85d2 0x2cf621688f892ab)) (q (w 0x23fc16085c10f99 0x1274340863d0626 0x1b443d987b10282 0xe6c0ff8219036e) (w 0x144c2a388970706 0x1ef429b87910816 0x14cc3e184df167a 0x14bc3e285290f8e)))) (q (q (q (w 0x2cba59fc7c10f6e 0x1bd43dc87bd1602 0x1f0459e8b3f11ce 0x1f1c119833d0816) (w 0x1edc29b87910a52 0x1a0431e8b269603 0x1ecc3688141093a 0x2c9e0ff82190436)) (q (w 0x125c3e485651669 0x1f0c29787c50816 0xcec58087cb0a66 0x22c43db87c106c2) (w 0x26b43e6840b116e 0x1f0419d83e707d2 0x14bc3e285290f8e 0x134a45bc3610f6e))) (q (q (w 0x22dc3d94b2f8306 0x1e4418182f50e7a 0x28c245bc7b70a6e 0x29943bd4b358592) (w 0x1dee3e08b270f9a 0xe0c3bd8aad0a8d 0x144c11987c1112e 0x1e4458088b7066a)) (q (w 0x1f0c29487c70a6e 0x1edc29787c50a66 0x151a3bdc40b06c2 0x140428284cd03e6) (w 0x2ab63298394916f 0x2934368866300b2 0xc0c39e83830746 0x14dc3c88233067a)))))) (q (q (q (q (q (w 0x14a43e3877b0f7a 0x1e4445b83670f6e 0x1f0c29487c70a6e 0x1edc29787c50a66) (w 0xa5c59a42338466 0x1cf43d987b1024a 0x1f2418182f505f6 0xcec3e684970dea)) (q (w 0x1f2c11985130a22 0x1f0c3e387911602 0x14cc29485370f8a 0x1f041b087b70a5e) (w 0x1f0458f42338816 0x74c0ea85c08cc7 0x29942568ad08ef7 0x29361b2833a916f))) (q (q (w 0x2b462568497157e 0x2c063b088d70105 0x2c7e11d85790ab9 0x112a593c0c90219) (w 0x2b4c2cf4b3f925a 0x15344c5826895a7 0x167c2d285630502 0x100c58584069683)) (q (w 0x5b410a84f09687 0x2d1e1c183a6968b 0xc525a4c9990625 0x2340ad4917922e) (w 0x2d3612a82449697 0x15825a7c5610ab6 0x9542b04b518786 0x15825a9c3c30ab6)))) (q (q (q (w 0x2d4e1e18b53048a 0x245a4eec9d313b9 0x68c0c749178512 0xc4a5aac4d109ae) (w 0x27725abc2c7026a 0x2d525acc40513a2 0x16b42804b5b868e 0xd9426a45ad8a12)) (q (w 0x2d7e1a3833a96bb 0x16fc2de838d0915 0x2d8e4b6887296c3 0x26325b2c23104c9) (w 0x101a5b3c327096a 0xaaa5b4c36506be 0xd1c4ee41e183c2 0x101a4eec409080a))) (q (q (w 0x81447f4b6b868e 0x2dbe26f84d296db 0x11602280471319 0xaec28185190e29) (w 0x167c337824f097e 0x10da023c5a30352 0x16fc260843f11ce 0xaec15985030a12)) (q (w 0x26362ba855b0aba 0x19bc0bb8a4d0b41 0x11c4c68a4d848a 0x15d42ae855b012a) (w 0x141c15b8244808f 0x16ec2de838504a2 0xb7c2de42b78a2e 0x93c25f87150a32))))) (q (q (q (q (w 0x168c0d4859f0cde 0x141c59480468a0f 0x15742ad8095056e 0x130446340478aea) (w 0x293415d85030a12 0x2ca42ae855b012a 0x140c1c38508856f 0x263629487d28a0f)) (q (w 0xade15b838b14d1 0x16e02d80630d95 0x16c3a280570db1 0x293605683f680b7) (w 0x1c824e2c36f1389 0x29a63e98745018e 0x1f8c3a980c70e5d 0x2dce04f896296e3))) (q (q (w 0x2d525bac5150a05 0x2dde1bb8003069a 0x93c33782f10549 0x25415b81a90b46) (w 0x285a127c55d0ab6 0x1c32442b7815a 0x1d92324c86f0016 0x343ee800b000e)) (q (w 0x11041f083ce8ecb 0x1c0058630879f 0x11063a6800d0e9a 0x1c005800d0ecd) (w 0xe2c29047f58fea 0x127c2cb45218a8e 0x2de6185834c893f 0x134a5bdc4ad09ad)))) (q (q (q (w 0xf841e54b7d895a 0x26ee4dd858a96ff 0x140a15fc2bf0b75 0x2e0e0d88b818a32) (w 0x151a2c4c9bb0b11 0x26f441349bb8a22 0x129c4f78490937b 0x2e1e2ba85bc970b)) (q (w 0x124253bc56314ed 0x2f25c4c32f0662 0xcea05ec4050046 0x11025c5c399073e) (w 0x24b42454b8d83a2 0xfb433483891206 0x2e460d88b74971f 0x16842d1836509dd))) (q (q (w 0x2e4e295873a89df 0x107c3774b9585fe 0x2e6619a83a6972f 0x13425cdc1a50a8d) (w 0x13b62768b9d86b6 0x2e7e10f82230881 0xc7a5d0c33111f1 0x26b218fc1a1033e)) (q (w 0x1702523c511148e 0x151a5c7c5bd171e 0x14dc39d4ba389be 0x2ba43a28215174b) (w 0x14dc3a24ba78a3e 0x140788b3e9753 0x7f401e806b06ee 0x73c5ba8977099e)))))))) (q (q (q (q (q (q (q (w 0x74c2a382eb05be 0x2d141f18397171e 0x240c2dd88f90b02 0x147c5d4873b174e) (w 0x1bba5d5c9590e9a 0x2bec4ac4bad8512 0x2eac1d38b470712 0x104c2c94bab974e)) (q (w 0x10ec1b38976975f 0x126c33b890512b2 0x2ec609c845b019e 0x164a5d9c04101e1) (w 0x1d5c2a384d9172e 0x26c23885bb0ac6 0xcec09c8bb10e92 0x2eac1d1839b0e96))) (q (q (w 0xb9439f87130e82 0x2e3c16f82eb03a6 0x2e9e28f874d174e 0xb762c182dd0b79) (w 0x2aba5d5c52d0ea1 0x292416e874d0a86 0x16d45cd42dd8b06 0x225c27581a90b4a)) (q (w 0x4fc3774a498e9a 0x2ec64ce863a955f 0x1d04377813f0622 0x16fc14082a30582) (w 0x2ed620584eb0b42 0x132c0bd84d30e9d 0x186c492826907f2 0xa24051813f1166)))) (q (q (q (w 0x12ac47387470dde 0x102c3a685110a3a 0x2eb418848b38e7a 0xb8438981391762) (w 0x1cf445985c10582 0x15d427582f90816 0x1d02459ca49176a 0x1d2a459c8b305e2)) (q (w 0x22ce3a688b3167a 0x68425584d312ad 0x6a42d285751493 0x110427588b311f6) (w 0x29242d242dd85ba 0x6a42ba84eb11f6 0x29262c1859e9167 0xc425d6c9030b7d))) (q (q (w 0x1c4c1638bb591fa 0x4fc2df84530cd2 0x1d043778bad0e96 0x1d3414082570542) (w 0x16f25d6c4e90b06 0x2eb42d14bb78a22 0x22cc22085831492 0x2eaa16ec2dd0e7e)) (q (w 0x137c3a7859b135a 0x22ce16e874d112e 0x292616e874d112d 0x1d2c0a0890d0939) (w 0x2e3c4f982c111f2 0x1d041b0840b0e9a 0x2e7c11085450d96 0x2b54188454583fe))))) (q (q (q (q (w 0x4fc24e86810c7a 0x1d0415185a095ab 0x16042df82c115aa 0x10bc19d86ef0e96) (w 0x1d342a285470a3a 0xb7422083610816 0x16ea16eca491166 0x95c2d045458b06)) (q (w 0x292416e85830b7e 0xdac21d42dd9166 0x29261d0833a9167 0x9b42d188e70efd) (w 0xe1c127855d012a 0x29e4127438789f2 0x11d42dd477f895a 0x2b565ca875294f3))) (q (q (w 0x2e5638981330ddd 0x2e7e1b2835d115d 0x60c12280090b59 0x298c2208bab830a) (w 0x12b42ad85610af2 0x2ee653a8440975b 0x1d4a5ddc4e709a5 0x2eac2694bbd8a56)) (q (w 0x744531844109c6 0x12b45328509116e 0x76408087129757 0x142c2918a2703b6) (w 0x138c49c41db8eb2 0x11040de818309a6 0x2a525dfc043095a 0xd441bb85c1066a)))) (q (q (q (w 0x249c1af834d13ba 0x2efc0b681cf0362 0x8f41208091011a 0x12b43a68005012a) (w 0x6f25dfc04309fa 0xdda5e0c16d05fe 0x2f160218bc38706 0x2f0422081b11749)) (q (w 0xef42ad857f048a 0xd245e2836f0676 0x12b43a68bbf0c62 0x2efe15d80430e8a) (w 0x2f061a680050795 0x2f161a583c70c61 0x2f1e19d836f1781 0xd2455483c90c61))) (q (q (w 0x237c5e28bc7065e 0x13f40218bbf0ac2 0x18c25dfc4ad0e9a 0x294e52983c906ea) (w 0x2a545e4c5111271 0xcc41a3834914a6 0x2efc28385030e9a 0x27741a64bcb895a)) (q (w 0x2f360028091011a 0x2a1c0b68b7509e5 0x2f34318834b0d32 0xef42ad857f0af6) (w 0xcec46f850306ea 0x1d345df85071796 0x8fc4934bcd895a 0x13cc0ed873f05f6)))))) (q (q (q (q (q (w 0x1e2c281844116ea 0x1d34283833b11be 0x60c5d24bcf895a 0x5b429184e309a6) (w 0x156c2bf83ef179e 0x1041a683bb15d6 0x2f343a483770006 0x140c2838bcb0676)) (q (w 0x12b43a68367177e 0x15fc5d54bbf8e8a 0x237c1dd8aeb0ab6 0x2e925d5c4ad066a) (w 0x2efc28487450372 0x2bfc54a4ba5895a 0x1d341a58bc51756 0x2bfe5df8a65095a))) (q (q (w 0xcec5e085171529 0x150c45b4bab895a 0x2eac5e4833514ca 0x1d345d28aff150e) (w 0x2eae5df8a65095a 0x156c2bf857b0d31 0x24e25e0c335077a 0xd345e0833b0ca2)) (q (w 0x142453281d10e9a 0x2f065d584ad177e 0x2f044e1803f15fd 0x12b45df85091756) (w 0x2442da844e807f 0xf242ad8561152a 0x2bfe20c87869387 0x15841d58bab8dde)))) (q (q (q (w 0x60c39e85ad0486 0x7442be8441030a 0x158c256850914ca 0x62417c85ac830b) (w 0x1bbc20c87870e7a 0x158c0c28a950756 0x2e9431889c3086e 0xd1c1a4830b0e8e)) (q (w 0x2efc532803f0662 0xfe256874d0eae 0x299428481d11771 0xcbc1ae834914a6) (w 0xfc2bc8577095a 0x29942738b8c830b 0xcec5e38a870a0e 0x12b43a68bc5030a))) (q (q (w 0x61601f85790aee 0x139c26980251759 0x12b453281d10882 0x9043184787807e) (w 0x270e2698927004a 0xcec28383830f0d 0xfc2bc85770e9a 0x2e4449c4787895a)) (q (w 0x2ee4256816d1386 0x15843c3835d09ca 0xfc2568579030a 0x157411c824e830b) (w 0x2f1a4e1c4ad0f0f 0xbfc2d185ad092e 0x157404a824504da 0x93a136c4ad0ab6))))) (q (q (q (q (w 0xd244e1826d047e 0x15745e280950c62 0x12b43a681850ab6 0xe1c2ad4185807e) (w 0x140c28483750e9a 0x12b401f8185036a 0xc2c13785a484db 0x15dc19d835d09ca)) (q (w 0x11040da850704da 0x6143a6823914f6 0x1f2136c4ad007e 0xcec1ae84e505f6) (w 0x15e41228a630a0e 0xc256874d0aee 0x9b401f81850012 0xfc256826d049e))) (q (q (w 0xcec1a38a5280fb 0xc3a685090a0e 0x1f446f8561030a 0xd8453a426d895a) (w 0x110449c85130676 0x9b402181b514ca 0x1f42ae88df0af2 0x12b43a6803f030a)) (q (w 0x144c270833a807f 0x13cc19788b680fb 0x15e40c2c57d00fa 0x110411c855d11be) (w 0x6e40da8a6516aa 0x68c3a680030086 0xfc45784ad09ae 0x2540c5863084db)))) (q (q (q (w 0x2c7c2ad855d037a 0x62c0de426f8af2 0x157404a823b0c62 0x15fc0c243878ab6) (w 0x13f4220826f070e 0x135c0d1874d03a2 0x9b401f88af095a 0x62417c81bc830b)) (q (w 0x294e5d4873a9387 0x18c41e38bab0e8d 0x270c39e8a530316 0x15fc2be8a950756) (w 0x9bc1c387570ac6 0x12b426b874d02e6 0x2d52137c26d007e 0x163c00284df15aa))) (q (q (w 0x11040d883e30796 0x135c45781a304de 0x18c21c3c4ad007e 0x270e04a86af8d5e) (w 0xcec1b78b43070d 0x237c2c784e50b36 0x9b43a689c30aba 0x16a40d9818514ca)) (q (w 0x135c0d1826f0882 0x61601f88af095a 0x1abc002824116a9 0x114c2e0438789ae) (w 0x1d645d38bbc8d5f 0x1cec1c38561030a 0x9bc22081b10366 0x12b426b81a304da))))))) (q (q (q (q (q (w 0x140a0c2c03f115e 0x9b625681851792 0x5cc0c482fb0489 0x163c2ae8b9304df) (w 0x135c0d184f30662 0x5cc3a9803f115e 0x140c13685070a46 0x93a39dc4ad030a)) (q (w 0x22bc272833b0aee 0x12b40c28507007e 0x1040ed49c38e9a 0x270c11f873f070e) (w 0x9bc1de83e50e92 0x15dc3c588df0ab6 0x5cc39d84e50676 0x135c457874d0a46))) (q (q (w 0xd9c2838503007e 0x9b425681850a12 0xe4020810083b7 0x1c4c5bb818b0c62) (w 0xeec1de8749144e 0x944129855b0e7e 0x237c2bf82390476 0x2dd403e84410f16)) (q (w 0x9b43ac81db09c2 0x22bc26b81a30e9a 0x14241b38507007e 0x12b40c285030a16) (w 0x110411e88de8073 0x68c3a68b7500fa 0x140c01f88af09ae 0x10601c84ad030a)))) (q (q (q (w 0x76e19885771185 0x76c54a84e50675 0x8f42ad84410a32 0x135c0d1874d012a) (w 0x141c281803f115e 0x10401c84ad030a 0x110428c858e8073 0x5cc2be852283b7)) (q (w 0x237c19d84e503b6 0x141c02080390aba 0x135c0d181850a06 0x1d34256803f115e) (w 0xfe13e84068073 0x10633482eb0b85 0x6163f384190ded 0x23220edc36309e5))) (q (q (w 0x105442f423b8826 0x20ba11dc23b0e1e 0x8ee11d883d1182 0x8fe37e8415102d) (w 0x1122128c69b0b5d 0xd3a129c46b06e2 0x16a136c40306be 0x9e45a6426f8746)) (q (w 0xeec202855b011a 0x1d5213ec8df1652 0x28c377435f8072 0xd5608d8354870f) (w 0x23a21f2c5170b81 0x2b1c3dc45c388de 0x161e2c3833a8c63 0x2e3c2df838b13a9))))) (q (q (q (q (w 0x271a34dc361112e 0x24c1e7473b884e 0x1d362bd8aa6879f 0x12ca38ac00d0e29) (w 0xd8453644b3897a 0x23261998af29183 0x1f20aac15516cd 0x25a454a407d8982)) (q (w 0x1a9625d86a49387 0x102277c96d09dd 0x5d45a2404182ea 0x172c2ef806492db) (w 0x177e3ee876480cb 0x163e46f858f0ab9 0x1d96001800501e1 0x261a4e3c09f0ded))) (q (q (w 0x114c22549d585b6 0x22bc2568a84944f 0x29b62608aa894c7 0x151a542c4bd066e) (w 0x13ca54ac4bf0982 0x1e7a553c4d30616 0x10c0de4ac78ee6 0x1c256ac5030a02)) (q (w 0x9742d0405580aa 0x2bce09e86ee80e3 0x148a58fc2d10f3d 0x16fa5a2c5030a0e) (w 0x343414b4d85da 0x1a0e43980070016 0x1012439cb7909ad 0x1dcc2d84b6787c6)))) (q (q (q (w 0x1624025477392ba 0x12044eb4b778a3e 0x2c006815c96f3 0x55a5c6c4bd000e) (w 0xf8c2c64b93801a 0x22342b28888974b 0x1ccc22f884e9757 0x2ee62b287ca975b)) (q (w 0x156a5decb0f0f71 0xf0c0114bbf8786 0x2a861ba8aa09783 0x168a5e2c5890b79) (w 0x289a5e3c58107ce 0x29dc2d84a278756 0xe43a84a778872 0x8c41334bc98eaa))) (w 0x946128854e9797 0xa7e14d829f1719 0x1c14005800d0de1 0x5e6c705000e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(17,118761685926023),(20,693282995252667918627511648273),(21,1425454),(23,309514329630174497402702397472),(28,1094503917570736158),(31,972895730301067431),(32,9335151509361906786461),(34,16616688715103144019930474951534026758),(35,9335174031210683580598),(37,1139544862318100653),(40,626472924476876542457211945160),(42,82209870535548805429919751),(45,86871082655759),(50,1582191371073917348503010435743750),(56,1121523863249158325),(62,8892398125847945208020),(65,1094498968963268755),(67,916177787583101432530488442964),(77,76473745632148873740386504),(78,1715924790516842528),(87,75264598474127207284015278),(94,7969961829223346978962),(95,37783211944482009621430304),(108,76473745663678469782593736),(110,9187564043226314358984),(112,707150362641645626),(126,7626953570371634206016490371997718),(131,1117015867454554311),(170,29922832695026112912244742),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,194620672491619),(192,10847144907794660253702),(194,1116994968142667834),(199,819750800968704134),(206,1040450275608510665),(212,136905573990569),(215,10994736874783114616842),(219,1062978718233223343),(222,837765199746654346),(237,136355549880488),(240,94902890714777104454901799),(259,1080959577744744497),(260,1884273),(265,2271877479334687806636249575604240),(281,14564114486),(282,11289920813158069854226),(283,11289920815357093109778),(285,136354475982937),(287,117654254461006),(290,837769598330101906),(291,819750800968704151),(292,1139547610493149365),(294,1589806406616678432),(295,9187577560622870315190),(296,37783212025555599678210098),(297,8302021236950171861131),(310,1049465171511795922),(311,1085491215857999887),(313,5050916748228279694518374927654944),(314,120960977616923),(318,1094498968695120058),(328,11806208973589042167833),(332,2028466290842674116885172300431366),(335,1121521114201645228),(346,623996742166823858300951838766),(347,26296202859679909463449614),(351,139104597278893),(366,9335174030106943537182),(389,127008761258150),(391,11806479192865622130736),(396,118761684885527),(399,869298093518282912),(404,29319845722928921511723030),(405,29319808829428677921341469),(406,14794739153262386675778),(418,12027736546106405347334),(423,1035946675981140168),(424,8966180598543021744346),(426,10551785325185745502233),(431,1058472916629209118),(436,7084400993155331350672),(438,15503794342),(444,73148646153823890047664332),(445,130306826453197),(451,711616573571579927),(455,1040450275608019079),(470,76473745663674071132086487),(474,12470404365078758055954),(475,12470512453668838203410),(486,1035946675981058131),(487,133055739748507),(488,136354476007629),(498,1139539913106628796),(506,12618090910408166268998),(511,73752592532275843088703636),(519,122408203798455938494070850),(523,72844901912760708811284618),(535,1121521666642092236),(539,9003105606939157643476),(544,810742502202261534),(569,1026942225773822109),(571,9298240006267967611082),(582,1135030266232520860),(583,1094495120471548054),(587,1094503917571219669),(591,36574286124867380446691360),(597,16242262243),(599,15705358563),(600,16242229475),(601,1090000867430719627),(622,13282160193960348811304),(630,1085494518957547689),(631,9187577558973266985127),(632,74962293209726508034556072),(633,1117024664621220008),(643,129207784546474),(647,13429734148749316948012),(653,71032730754029767500349595),(656,9298244509318241452204),(657,1135039063399170220),(668,14905473672996545216558),(672,931027628072796158036596424736),(674,1139547610761887925),(692,9187573052624927908041),(695,13724918087124272185396),(696,13724936101522781667380),(697,13724936103172250435636),(707,9335156008563756302517),(708,9150688575525389566132),(709,1117027414004367540),(710,1135041812513849524),(711,9298276039463032750258),(713,4464634540575601393696),(726,8670987639222433071242),(737,8412728727934975844506),(738,14351864145614343323654),(739,13651153631026661179442),(740,14499438098204019736582),(741,14647012050793696149510),(742,14315123789751604543522),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449143),(747,3514655),(748,3547451),(749,61357597517900201402712124),(751,837768498281513018),(752,3481873),(753,9335174032309725266120),(757,4612208486017445355549),(758,3449113),(759,3547417),(760,3416349),(761,3383583),(765,9150593972441799458873),(766,3547423),(767,14499591230488700059682),(768,14647165183078376472610),(769,14499591248083033849922),(770,3187043),(771,990912324880752787),(772,3186983),(776,3383599),(778,3186995),(780,3350835),(781,3383607),(783,157786428899360),(785,3547447),(786,10551893412126692425745),(787,3416379),(791,13872496542762679066649),(792,963870379439546391),(798,3547457),(799,14647165200672710262850),(800,2028448957264014187361744988487686),(801,118761685926089),(802,14942313105852063088706),(803,1035908187906162790),(804,8929034874177625145458),(805,15052993570294320398402),(807,3383631),(808,1085496717980950733),(809,3481935),(810,3187027),(812,1080944184179867760),(814,284753715345052498618726211606),(816,3449175),(817,819754099772031030),(818,3514711),(820,1139536064882999453),(821,2842911),(822,7708108006276379231926934898696224),(823,837771247731761298),(826,702641815480746012),(830,3514721),(831,1117027414004408500),(833,1116991675178483832),(838,3579082699059637731350),(839,14430126281),(841,111838699131638170830815282),(842,3579064710499651502097),(843,3579060201952221806617),(844,623993417178057513059625566343),(845,139103523512508),(846,3416435),(847,3449203),(850,297140974714950986839901093940),(852,133604085973038),(854,1080987620124303517),(855,139104060145757),(858,1292566082363998234),(859,11585118278274758623261),(861,626471110829865676385589756092),(862,837771247530205330),(866,1292583676697788442),(871,1139544861915447469),(888,80273610948632),(906,1026919683100868776),(907,11806479192865622130720),(924,11806208973589243494429),(925,8412728729038447386839),(934,1139544312226996437),(941,136905573990601),(942,8412701696994047139994),(944,819735405792378934),(946,837756402579759239),(947,864771402066083904),(949,80273610948686),(951,963869287847886934),(953,309520072064724675183499272221),(955,1008886590141939808),(957,139102986313901),(959,9187577560622870356153),(961,11585118263981107462170),(963,9187577560622870315189),(965,133605831188693),(967,1134987379708313724),(969,76473561187229983676522696),(974,1094495670428213395),(975,14020088512500852293692),(976,8265136760399987286172),(977,10551929453568162258958),(978,1094493471136735379),(979,1094493471136465043),(980,9335137998015148269772),(982,8929215044004330766538),(983,3579064702804748009504),(1018,864790096045736000),(1081,1040455773099180166),(1098,1094495120471548102),(1099,15302631641),(1100,16108011694),(1101,2629919),(1102,1445673074652561430),(1103,1117024664016519257),(1104,10551947470165694996502),(1105,1085497268072095913),(1106,1292568830941724704),(1107,3449209),(1108,3088705),(1109,1445722008624889912),(1110,1121523315976626377),(1111,1094503917638443206),(1112,3088737),(1113,12765628834750780792858),(1114,4464634536726706454560),(1115,76171292834334579537576138),(1116,2892063),(1117,3088695),(1118,3383611),(1119,1044962121573015718),(1120,133055538454729),(1121,614091710584585833374241325254),(1122,1053908840372510809),(1123,125358889926859),(1124,9298280542513911234761),(1125,8855419025868775497821),(1126,86441553801713007995387935),(1127,708131022280062442320593084447),(1128,8855139778499468304443),(1129,16108011627),(1130,10551947470165694996494),(1131,1094477525801844870),(1132,11437526296992653131814),(1133,14430052502),(1134,10551974489564368805902),(1135,133605831123122),(1136,139104596893867),(1137,2629947),(1138,309514328670813196232205615135),(1139,1121521666105204940),(1140,8412728728488691105946),(1141,2028478672963555933725056765018140),(1142,1044962122311065775),(1143,1139547611231568050),(1144,19647258394216945615552526),(1145,4612172460519632371744),(1146,1121530463808848073),(1147,12952387614),(1148,132506453811412),(1149,9335174030111171870889),(1150,176478126571552),(1151,11806479192865622065184),(1152,986407080080089238),(1153,1139536065151606984),(1154,3383643),(1155,190771777732640),(1156,1562782060006162458),(1157,2580767),(1158,1589806406616612896),(1159,1139536612692541596),(1160,36574286156372784414244886),(1161,7084346957107501006992),(1162,2629943),(1163,19647073926779507122053142),(1164,1414228693312036890),(1165,2810167),(1166,1292563883072208918),(1167,16980418780),(1168,2810143),(1169,26599578080272879938953242),(1170,3383639),(1171,8560329705972183711912),(1172,1292563883072307222),(1173,9150548936445525671993),(1174,1139536064883155144),(1175,9150593984536427307062),(1176,1544788004408139807),(1177,3416445),(1178,14315123807345938333762),(1179,16980418748),(1180,16107421726),(1181,12885827648),(1182,16107700288),(1183,1139547611231617208),(1184,986407080079573139),(1185,3579082699059637731342),(1186,1139547611231699122),(1187,1094504467595583658),(1188,1139543212178546909),(1189,3416411),(1190,1139547611231748312),(1191,9187528005075795230806),(1192,1085494517078286505),(1193,1026942225236975816),(1194,26599578080260235488075790),(1195,15436333086),(1196,15704768542),(1197,1134992872366907451),(1198,12765709898993713274909),(1199,12885426223),(1200,12886327360),(1201,19647110820264355939139598),(1202,8929282601297611768013),(1203,15436791894),(1204,16309330130),(1205,8486340030308973068315),(1206,9150670557827942441133),(1207,16108044462),(1208,9335115476166841434269),(1209,8892357587952868188320),(1210,128657894260832),(1211,129206173802669),(1212,94905289007684416478355482),(1213,11806208971939372072977),(1214,3383667),(1215,5050916748228279694518374927663136),(1216,1053962723422060682),(1217,7084382987553988771984),(1218,1715907196183052320),(1219,37783211921949166198521888),(1220,8412701704141611303112),(1221,3039543),(1222,12483174458),(1223,3121467),(1224,9298275992726473170974),(1225,9150639008432972570679),(1226,963817603619823671),(1227,136343804387383),(1228,1445688469694529562),(1229,19647258443769736394440730),(1230,235851754438688),(1231,6863008486290155315225),(1232,129207784136843),(1233,8892393616199057277072),(1234,11806461178466844147744),(1235,1139543212648317098),(1236,66525688438839),(1237,2271899778577775247328590166507564),(1238,1139544862318485724),(1239,7084261359569871495198),(1240,13651108582383788974135),(1241,1044962120432017543),(1242,1445686270402904086),(1243,139104060407989),(1244,11585073225236054728730),(1245,1139543212648366256),(1246,1135040155125456974),(1247,9150449786876590481433),(1248,1035946125889290374),(1249,9298276039463033012434),(1250,1058469622188712090),(1251,837701420219359255),(1252,1058469622188753101),(1253,7084252354570109820987),(1254,1089990971155439762),(1255,8412710711340798935190),(1256,118211594494102),(1257,120410617782426),(1258,37783211921949165929889821),(1259,1026944424662982860),(1260,7084401006900703273116),(1261,8412688193342796292246),(1262,69823878784448976383066262),(1263,1026940026280837319),(1264,1044962120431968425),(1265,1139540462862180509),(1266,1026944424931451080),(1267,13872496542762007986201),(1268,1013430876934234263),(1269,864792845495984296),(1270,9298280542513307254996),(1271,123709555318944),(1272,123709823721632),(1273,139104060383445),(1274,3039575),(1275,119311374540934),(1276,9335169527061703000269),(1277,8296213655892576140887563882840074),(1278,1094498968963555482),(1279,1013430326775750810),(1280,1139544861244612796),(1281,129206375235754),(1282,29319845722898681519357974),(1283,10551929440923711389721),(1284,1094498968359362743),(1285,10551893412126692392977),(1286,309504657042854804172140847118),(1287,1099011915513651410),(1288,1292566082363932698),(1289,1121520016703504534),(1290,1053963273782313164),(1291,16926990841650492131688462),(1292,11806479192865420607517),(1293,36574286084320138514333728),(1294,1012672734756945604285477224482),(1295,12618090910408166268950),(1296,3579064714900315308054),(1297,157786428866592),(1298,3579064684661128249358),(1299,120406858768467),(1300,10551803340134145040406),(1301,9187573055923462799573),(1302,68916704768357243251392650),(1303,702640708921843736),(1304,309521584070535900715876286496),(1305,29319845736440270149648410),(1306,1139539913509396685),(1307,10551929453568162258970),(1308,777500098112323837167787278395),(1309,12654984380961251581974),(1310,16926990841650492131721238),(1311,26599578134303431016497166),(1312,3579064684661128249366),(1313,792356585627828931104357138464),(1314,1085494518957400233),(1315,1139543212648267957),(1316,1085492868750606481),(1317,9335169527061367455956),(1318,12617969311018801094687),(1319,1139544862318362829),(1320,1062978719844114637),(1321,11678236702),(1322,284753715345052483775252078606),(1323,1121530463809020120),(1324,2271889873848535090615370251567138),(1325,1040450275608092807),(1326,810743601982406702),(1327,626472622208501129055070486728),(1328,1139539913106366621),(1329,8966176093294126874824),(1330,1094504467595583690),(1331,2515308503280075497729613917339700),(1332,837756402579128347),(1333,37782510927659966457446429),(1334,1058471821681836236),(1335,129758144512218),(1336,1950088878576943126),(1337,1666447868389384242),(1338,1121523315976634537),(1339,7708172377343631389729685710012442),(1340,1139544861982810317),(1341,1121523315976364201),(1342,1121529913046130869),(1343,8043744298621432561863),(1344,9335169527061367455961),(1345,1121530463808970968),(1346,15772459226),(1347,1044962122311319752),(1348,134156726722611),(1349,11806353092076122865689),(1350,1139547611231781084),(1351,8966203116541158547657),(1352,1711502556964552764),(1353,1058466873409683661),(1354,16175112368),(1355,1139547609419415733),(1356,9187514500331140169928),(1357,9187514494833447813320),(1358,1040450275608289415),(1359,3514715),(1360,1058466323049701515),(1361,11437373169657520209951),(1362,1139544311555612853),(1363,9150666051479267508390),(1364,1062978719844090060),(1365,1139544312227045589),(1366,1914073277308387342),(1367,711622071800832030),(1368,132506990280809),(1369,8929264583050610270409),(1370,931039717331005828323848421448),(1371,125358554308808),(1372,9335174031760506552548),(1373,193528609906720),(1374,1121523315238314134),(1375,1044962122311344342),(1376,1040449725516660871),(1377,9187573055923462873301),(1378,1292568831210225696),(1379,12802603403636021887036),(1380,2150183021712667094620374800023562),(1381,284744042757759830836367278102),(1382,1139544860908806301),(1383,708168201471382084932696539167),(1384,73450914551760238665187532),(1385,76171514204269013838307544),(1386,8707921672960638042284),(1387,623997044361412295409798979800),(1388,36573216146123571549315086),(1389,76171514204273961842016477),(1390,14610325769466728251436),(1391,1085494518957547718),(1392,1085494518957662409),(1393,9335137998015014060236),(1394,16926990841650492131713038),(1395,1139544311153000629),(1396,132506990485680),(1397,1139544311555875029),(1398,623996742166823858302160109778),(1399,1044962120432017577),(1400,1094503917638443209),(1401,711622069653323793),(1402,1058466873409224843),(1403,1058466873409249419),(1404,69521647338553068435898568),(1405,1139539913106604205),(1406,1121523865061171369),(1407,4464634531228745654297),(1408,601707171482019217629267410998),(1409,9298280542513038819529),(1410,235851754471456),(1411,76171514204269013099806900),(1412,12765561280206010277917),(1413,116009685147786),(1414,15704965174),(1415,1116992769119412278),(1416,9150404751430072582169),(1417,1094503917571096746),(1418,14020088505352482938909),(1419,123615100291544634567647238),(1420,11806479223652350337056),(1421,37781330205425513064038426),(1422,1026944424931295389),(1423,114852565094406981989916701),(1424,1139540463198052540),(1425,1044962120431968431),(1426,12214657078),(1427,10551947455322220896270),(1428,133605831155925),(1429,1855536378696704031),(1430,100067235717174),(1431,1044962122311000233),(1432,1139544860908757171),(1433,100059853537310),(1434,309521584070535900715809177632),(1435,14020088509751536091179),(1436,120960977551507),(1437,1139544860908757149),(1438,1121528813669064921),(1439,9335079442422691332250),(1440,5050894460773731803735194545209366),(1441,972895730300936330),(1442,9298240006267967209642),(1443,123158927048848),(1444,19647258443765338347929626),(1445,98416425255046),(1446,626471412470831097305934168220),(1447,8966135548799832473746),(1448,1094498968963571890),(1449,73450582456316567458594962),(1450,8523413684433464967302),(1451,11806208973588706598929),(1452,8412701704141543784598),(1453,69823804979450584575099014),(1454,1040450824424702118),(1455,8523422700980582056135),(1456,76473561110659443088392348),(1457,15369437304),(1458,11437499272096421175334),(1459,1103500670391722134),(1460,128107534688406),(1461,1040450275608436886),(1462,96718677547955175890878481),(1463,1121528813870399654),(1464,8855274911783164182555),(1465,160949132097932079029763121166),(1466,1085496717980573866),(1467,76473708765689468830515373),(1468,8412728729038313152669),(1469,1094503917571063974),(1470,1094503917638443174),(1471,995415378779332754),(1472,1139539913509019818),(1473,1139539913509036205),(1474,76170628652458287555674268),(1475,1139547611231781052),(1476,1135028616763613340),(1477,125359426797713),(1478,124806650757288),(1479,1139540463399272636),(1480,1085496717980590253),(1481,68915413320611904489603206),(1482,711654509541335070),(1483,711635268088307742),(1484,123159598137488),(1485,1085497268139139241),(1486,127558852821193),(1487,1094503917571219657),(1488,132506453811401),(1489,1121528814205984944),(1490,1135041812513841332),(1491,1139543208487010334),(1492,10603585566),(1493,9298249016208954138736),(1494,9150566931049000927325),(1495,4464634540575601385504),(1496,176478126538784),(1497,7490215850328657715346),(1498,3579082717203525992480),(1499,1139544862318485692),(1500,9150404784419448447030),(1501,1121523315976249510),(1502,1117010367546597430),(1503,1099011914909573335),(1504,1094495120471548039),(1505,14631395466),(1506,9335169527061367193780),(1507,1139547609755197624),(1508,1040418382992457758),(1509,11437499272096421175318),(1510,98967590600728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505101,get4 s2505101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340058007001d 0x1c0ac400f90d2 0x1c3b54bcf801a 0x2f4640f800d0016) (w 0x16de2d085b70a8d 0x16445b1869b0b49 0xcec28e8b8e97a7 0x2f1c19d4bd58b02)) (q (w 0x2f542de85bf0a3a 0x16445b18bd309d2 0x14d42988876978f 0x2f56063872497a7) (w 0x249a5ebc10d11aa 0xbd452e4bd989be 0x269c007853114bb 0x2c0038b8d02b2))) (q (q (w 0xb942c88b63001a 0x1cb25b1cbc705c6 0xaac15681ad018e 0x2f6e5eb85f50c4e) (w 0x2f525eec5750b41 0x13ac2db4bd581ae 0x8865e38b630442 0x29722dbc903094d)) (q (w 0x88415182a10a3e 0x144428f800f0a62 0x2d8e11082a30542 0x21925e3c5350c8d) (w 0x2f1c0038bdf8a6a 0x2f1e11082a30542 0xa8c5e38bdf0015 0x151a5e3c2210542)))) (q (q (q (w 0x2f1c00684bf063a 0x88415082a316c6 0x2f1c00684c30b7a 0x88415182a116c6) (w 0x2e3414e81df17b2 0x297411082a10546 0xa7611082a30542 0x8842a3859d0095)) (q (w 0x2d8c14e82e5043a 0x2b404f86fe8443 0x340038776853b 0x4cc36342a18016) (w 0x35c3894133826e 0xa743184137819e 0x48c09386dc863b 0xa8642a82a08b3b))) (q (q (w 0x2c00680070c8d 0x34324463190ca 0x19261e18b588c8f 0x1dde1ad83611129) (w 0xd5252ec0ad04d1 0x2d2c2024b63818e 0x6ce0d98b80978f 0xc425c0c1250e05)) (q (w 0x6ba5efc289024a 0x2f8615582ad006a 0x258a5f1c35709b9 0x1a9a5f2c20500ae) (w 0x92c11a856f0c32 0x130c25f859e8adf 0x14dc29888228c33 0x2fa6004824497cf))))) (q (q (q (q (w 0x1dce16d845f0ee5 0x2b2a5f5c9090875 0x20e25f6c7b9063a 0x4325f7c8370a4a) (w 0x143a5f8c0d700ae 0x1184322450f8d22 0x2a2e14b8a8a8d23 0x192a50ec2d51439)) (q (w 0x14225f9c46308c2 0x107424e4bf586ea 0x1a46231869097ef 0x6025fcc1930301) (w 0x2d9400d8be102c2 0x22f430d8bcb0462 0x2ff600d818097f7 0x174a5ffc31d0e8d))) (q (q (w 0x22aa142c28d050a 0x49437f428d8ac6 0x30060b782449157 0x6c2e686090301) (w 0x30160d889469807 0x249a603c1730b1d 0x2c143164c09833e 0x18cc5ef86fe9817)) (q (w 0x1712607c8bd181b 0x149c41a4c1181a6 0x137c2d04c13895a 0x303e60782aa982b) (w 0x305e3dc87ef0592 0x303e41d8231181d 0x20dc2ae84ad12cd 0x9a400b810e9833)))) (q (q (q (w 0x22f41578b170152 0x18cc5f985f30c36 0x286c1888987083a 0x20c4402883d1256) (w 0x4b416487b90eda 0x60c5dd4c1b8fde 0x259c60ec4ad1777 0x158c60d85790ede)) (q (w 0x20dc0d881ab1832 0x18063008adc9837 0x306c41d8231182d 0x2a9a56ec1ab0f72) (w 0x259c25681f911f2 0x15e42bf88371066 0x30742c74c1782de 0x305c3b78967095a))) (q (q (w 0x20bc60c81b10b52 0x303c41b874715ba 0x1d1c3f782c90f72 0x14bc40b4add8356) (w 0x2b763ea8add181f 0x237c19d807d15e1 0x259c4a384ad0a26 0x301c5a24c179066)) (q (w 0x16a460b88391826 0x205c2948838980f 0x93c2bc876f0a2a 0x259c4a384ad183a) (w 0x154a603c837180e 0x183c5fd43b5876a 0x29401a85cf0c16 0x2f2c15582ad0036)))))) (q (q (q (q (q (w 0x8c430d88bd04ca 0xb243b68805181a 0x2fee4b384c51076 0x3036289836f0a09) (w 0x1ee43f7899517f5 0x303c0ef8c070e8e 0x1ba4cac7d515ba 0x237c1e54045808a)) (q (w 0xc0c4ca4add8ac2 0x2fee56188f8932b 0x29de499894b14ed 0xabc603c90b0221) (w 0x265617a8994981f 0xc7414489b517bd 0x8a4609c7b90dfe 0x1f543f782c9132a))) (q (q (w 0x2a42e249958e8e 0x30660d581fc982f 0x98c155804d02f6 0x17cc30d88bd021e) (w 0x7fc18942638c66 0x265618189949837 0x31c2328c0b0559 0x16440b4c0b85a2)) (q (w 0x308622c868c983f 0x20d24cac2f51329 0x1494293883716fa 0x85c0d3819f1072) (w 0xba4175876e9847 0x309e27189ba984b 0x147c2e08ae90cd1 0x20d428c8c049853)))) (q (q (q (w 0x20e42928527106e 0xc2a602c8331852 0x30ae41a8183095a 0x3092616cae91259) (w 0x20f2617c83f1846 0x16fc2b185750c5e 0x22844168479185e 0x18cc31b85f3114e)) (q (w 0xa2441f882f062a 0x14b441b4c2f83fe 0x20d429388391376 0x3062618c1830346) (w 0x4341578c19809a 0x20d2619c8bd0be6 0xcec41b852d06da 0x30d6419851d0a22))) (q (q (w 0x20dc61583e50675 0x30d441c85250a4e 0x15ec2be876f1862 0x30ae41985bf0b82) (w 0x308c6128ae70edd 0x20fc61784830ef6 0x259a3bdc7b90e8e 0x173c3058181098a)) (q (w 0x237413480d3002e 0x8bc2f9861b1866 0x304c0c88c310c66 0x20141608c2517be) (w 0x20fc0ef87d50eda 0x1bfc144831d132a 0x301461540178f72 0x51c60f86da8323))))) (q (q (q (q (w 0x43c062882d11d2 0x18cc2f98c331142 0x5c5ef8c31105e 0x20cc0c882c1184a) (w 0x265441f87b90faa 0xc743bd831d0dfe 0x1f544ca86ff0e8e 0xeac477823a802f)) (q (w 0x252c33b84390932 0x35c45085f50be6 0x11e4241882d105e 0x1f5418e801708a6) (w 0x265441f87470fde 0x1a6e34d84a6802f 0x1b6e06385f306a9 0xb1c36d863317bd))) (q (q (w 0x1fbc3a387230dfe 0x5e3dc87d5002e 0x20fa2b9c3d70ae5 0x173236dc2c10b7e) (w 0x65c60146098c12 0x165446c8bcb098e 0x1db4418883d1256 0xb143dc883b0462)) (q (w 0x20da3b6c7ef0586 0x253c3b7852514c2 0x132441a84d3034e 0x432264c4a902f6) (w 0x55406982b10062 0xa1c0aac0a50152 0x160c2648b6504d6 0x1b6c2b1854f0eda)))) (q (q (q (w 0x186c45e897d114e 0x20fc31986370be6 0xb143dc883b0462 0x9aa36dc7ef0586) (w 0x25f42a784c902aa 0x8c42f9861b117a 0x2aec2d241559076 0x2fba264c82f034e)) (q (w 0x1dba3b6c21514c2 0x55433b876d0992 0xa1c2df85630b06 0x1b6c18a82811256) (w 0x7fc41f81df0f72 0x1fbc16182c50582 0x8c400b883a82ab 0x5e3dc87d50452))) (q (q (w 0xc740ff89b50619 0x1ee437f82890e8e 0xa241318bde861b 0xc3437f87b9063a) (w 0x1ad45b142638e8e 0x158c539430d818e 0x1a744168a010896 0x2fb430e80c501ae)) (q (w 0x1dec41d81551796 0xa243a3831d107e 0x1c8c16087b90dfe 0x5563f78263058e) (w 0x1c8c1608191107d 0x5543f78263058e 0x5563ea8995002e 0x15441d5827517d9))))))) (q (q (q (q (q (q (w 0x228441685bf0ac6 0x188430e85d70d3a 0xb040aa883b1796 0x1bfc18e828904c6) (w 0x265441f87b90faa 0x55600b87470fde 0x20b441780d70d19 0x64622984790906)) (q (w 0x64439182c70619 0x5c0aa86ff063a 0x265441f87b90faa 0x1d1c45587470fde) (w 0x10b425340178fde 0x158c4d6415591f2 0x98e2ba85be8323 0x26e200bc303002d))) (q (q (w 0x10b6319830d917a 0x132634085d91371 0x205a00bc2f5002d 0x5c346c79b0a6e) (w 0x1ad60688c10802f 0x2e8a36dc0a5182d 0x15cc2a946ff8a16 0x181435381790a9e)) (q (w 0x11a2b9c5cd0ba6 0x159c2a74047895a 0x1816342816502f2 0x16fa391c92d0b7d) (w 0x35c53b476d8af6 0xbfc00b476f88b2 0x24643b7477b8d1a 0x754282476f81ae)))) (q (q (q (w 0xe6c52441d5839a 0x96412b85bc8f37 0x205e328809a8f73 0x16542cc83db0ae1) (w 0x15c61d0897087b7 0x20a417c06311a9 0x10bc25340838482 0x20ce23e88f89063)) (q (w 0x20de441852f104d 0x213a41ec28b0e31 0x1e8a441c89308b2 0x29dc2fa491980b2) (w 0x253e44d810c9257 0x259e190832507f5 0x28da4b8c20d0629 0x16c2494c0ad1252))) (q (q (w 0x15c478499588b2 0x256401c8956936b 0x155c2ac824e9493 0x7640e98ba28ab3) (w 0xcfc2088a2094e7 0x26d610289b4867f 0x209253bc5371035 0x257255dc52f0a4a)) (q (w 0x14d44104ae7875e 0x14cc4324bed8a6e 0x28160648a0497df 0x10c2601c4e709a9) (w 0x168c2d083e706ca 0x265c58886f486cb 0x265c4df86f89623 0xfcc18e8386932f))))) (q (q (q (q (w 0x1bf42978708870f 0x2f3e0058bce937f 0x216a502c45b1409 0x21bc3234c058a22) (w 0x14ac28888248c8f 0x2092608c53717ce 0x1b42609c5370a56 0x141260bc6e90516)) (q (w 0x88c6134c1f86ea 0x14d46098bd11042 0x212a611c53717ce 0xac2612c72f0192) (w 0xc4a615c26b03d2 0x189c31982af03c6 0x1c82617c5f50be6 0x2c6a618c819019e))) (q (q (w 0x30bc46a81e703d6 0x169258dc2c901ae 0x2b43dd4c3389be 0x28745f94c35905a) (w 0x30de12a8714943b 0x30e644c84ad12dd 0x1daa0eec2c103b9 0x2c2071c0e301be)) (q (w 0x104c2cc40b18bd2 0x20f439945e98516 0x1edc1458828907b 0x1c00686749877) (w 0x3432c4c3d8016 0x1c82006c00b000e 0xebc2a94c3f8272 0x11644244c418462)))) (q (q (q (w 0x2543374c43910e 0x16c2337c55b0aba 0xeac2274c458d86 0x311e090871c889f) (w 0x2dda624c1cd179d 0x2fc436c4c4b85ca 0xb8c5c64bf18e8a 0x18c39f42e385ca)) (q (w 0x17546154c4d8fa6 0x30ae2fa85f70c4e 0x313e385813f0ff5 0x314609681270df1) (w 0x1bb2557c12d155d 0x2e565ca81270242 0x32451c5111145 0x107c414400d90da))) (q (q (w 0xa6c54b4c538dfa 0x1bb409e86c88537 0x107c44941338266 0x11944154c558e22) (w 0x4ac5794c578e42 0x1b2c09386c695e7 0x10543834af395e6 0x316e38a894498b3)) (q (w 0x2b52625c1731895 0x18c5344c5d8a22 0x214262fc10f0216 0x1222630c7e901ae) (w 0x2fc440c4c638712 0x1c5c94bf18fa6 0x35c40c4b938016 0x43c0858063189a)))))) (q (q (q (q (q (w 0x1b3e17286ce989b 0x41e20281070811 0x162a277c57509dd 0x1f5a2c5c67f16ce) (w 0x1ca461e4b678192 0xdbc23b87ac8e53 0x105441c4c3d866a 0x97c1c34c658e16)) (q (w 0x2e861998ba0870f 0x23e2625c2211895 0x2a542784c67866e 0x2c0e1998b0289e3) (w 0x26aa5bbc17316ed 0x12e430049ab8972 0x26d609489b48c03 0x302a5f2c12917c9))) (q (q (w 0x5d43cd4c0b8242 0x30a60ba8c2898d3 0x2812581c3611605 0x4e45354a058242) (w 0x30a61758c2894d7 0x2e6261ec6511879 0x7445e74b998662 0x16fc4fc858683a3)) (q (w 0xaaa635c177125a 0x33c39a4c6d838a 0x1f5c22f871a98df 0x31ce23488f898e3) (w 0x2c9a63ac1230d91 0x214439a8057023a 0x1bba08ec7590dd6 0x46c3974a2f945e)))) (q (q (q (w 0x46c63a4c778ea6 0x33c4234c75945e 0x104c3ec4c798e56 0x14cc41247d58faa) (w 0x21fa104c20910f2 0x206a43cc8870a5a 0x20aa63dc8570a66 0x14cc3704c7d8a66)) (q (w 0x104c41f4c7f80b2 0x14b43ef483f90c2 0x31dc3854c818fc2 0x320e08d872698ef) (w 0x2c22642c459108d 0x22f448282ad1512 0x32261dd834e990f 0xab2645c3c3088d))) (q (q (w 0x323e1688c8d818e 0x2d7a0cec19d0675 0x2c7a4f7c40713de 0x14bc4104b1f88be) (w 0x31f663e887e9923 0x2e3426087150ab9 0x1b2a367c6cf0b7a 0x31d45178713025e)) (q (w 0x1f8c29387de8e2b 0x20e4209885a945f 0x149c43e4c759116 0x1f563ea87e69927) (w 0x325609b8bd50e91 0x222a095c12b0939 0x5645a24c939926 0x250605a8940992f))))) (q (q (q (q (w 0x32666288aaf0e81 0x1bda09ec13d0da9 0x157a64dc7cf027e 0xbfc44c4c9d87da) (w 0x116404e8994993f 0xeac2298328813b 0x1be2194c451089a 0x10143bd413d827a)) (q (w 0x1d02228c40b0826 0x22c3784995988e 0x2fd60dc8bf4988f 0x1502650c3bb0abd) (w 0x1a0433d863d114e 0x4b43894541893a 0x1d1209cc9950272 0x112a4cac7ed025a))) (q (q (w 0x4b43a74ca388f2 0x11e4399474f8fee 0x329e5e9802a994b 0x329a14ac29512e1) (w 0x73c5bb497185fe 0x279a653cc5d134e 0xbfc0154ca9852e 0x32b628a896c9957)) (q (w 0x32be4d381cf18b9 0x30b205fc565017d 0x14cc3e945b98b72 0x14cc37e4c2d8fbe) (w 0x2cc612a8b309963 0x32aa43bcc9110ed 0xb4405f4c918a6a 0x14b42998822817f)))) (q (q (q (w 0xc0c015487790ee 0x32d612b82ec9967 0x24604880930ac1 0x24e0a0813f0d8d) (w 0x1dba65bc78b0911 0x2d3265cc6270592 0x49437e4b4d857e 0x32862bd8ca09977)) (q (w 0x32f612083c70ac1 0xdc650a8371088d 0x32fe1a3803f09a9 0xdd42234cc189c2) (w 0xe2c5404cc3942a 0x16ba540c42913ae 0x22c05e4985930a 0x2b02662c44b080a))) (q (q (w 0xe1c5ff4ac18132 0x22ee45d8bca870f 0x1e2c4e1895308ed 0x331e09a86c697ff) (w 0x297c4eb83c31391 0x28524e4c423123e 0x1bf2664c335077a 0x4ec3644ccb8832)) (q (w 0x2cc3d346c98262 0x331e66386ec8f4f 0x261a0b4c169192d 0x333616d8c978aca) (w 0x2bd20b4c15d02d1 0x2d7c44a4af581d2 0x6a44f5855c912b 0x137c55f49eb8b46)))))))) (q (q (q (q (q (q (q (w 0x28ac1dd8a98957f 0xa942d24b5f8852 0x2a0c53a84df0b0a 0x33464f28cc8999f) (w 0x334e1a784ad169d 0x331a66ac2450b1d 0x265c3d946c98d92 0x31be6378850998f)) (q (w 0x335e3fc852f0fd9 0x336655d85291101 0x1baa66dc0d70871 0x19ac66d4cdd80b2) (w 0x14bc4344cdf9142 0x11f447c8869903e 0x338e5cc8c6299c3 0x1d2a672c52f1091))) (q (q (w 0x167657987030b3a 0x1fe24cac9951035 0x1b62579c859025a 0x339e40d87ed0282) (w 0x1c2a674caf30ea1 0x18f447f4ceb824e 0xdac09b8bea99db 0x1be408d874086d7)) (q (w 0x4943764beb8e3a 0x1fe409f870899df 0x33ce5f3802a99e3 0x2d7c47c4cf58606) (w 0xe343c5849096bf 0x2e12248c351095a 0x12441a783e10946 0x335267bcb89170b)))) (q (q (q (w 0x20cc0bb84bd0c32 0x1e9c67a830119ee 0x158c6434cd5854e 0xb4438b89870c66) (w 0x33e614b86fc99ef 0xf343b94cfb9052 0x168c2d2856309be 0x47c67b828119f6)) (q (w 0x2641378c0e879b 0x2a7c58483ab080a 0xac4bc81ad0c5a 0xb441e687ed05ea) (w 0x1d143908c311046 0x33da1e6c82b1032 0x22143e2811f0516 0xbfc29787510e5a))) (q (q (w 0x6b41b54773826e 0x20bc114892a86d7 0x1cb4031811f17b6 0xb2409b836b0ea2) (w 0x1dcc30c8b5e86d7 0x2e241e6836b0056 0x339466b8cd508a6 0x114c66a8b89079a)) (q (w 0x1dce17a8cf286d7 0xe8c375436b86d6 0x1cd43ac811f0c4a 0x221c45986710bfa) (w 0xe8c08e482f88a6 0x20bc40082f50056 0x31bc45986710bfa 0xf341b5888710a2))))) (q (q (q (q (w 0x2e145c48cd508a6 0x27c44e411d9712 0x12f4536436b97be 0x20be29987f6879b) (w 0x20ca44ec533108d 0xaa495c481079a 0x14cc43f49798a6e 0x4744958ce090ff)) (q (w 0xcbc1988488823b 0x29b62bc8a829257 0x24c381813b0db9 0x1e9e3d38cd28127) (w 0x12241c6835117d9 0xac18087a707c2 0x47449582a70606 0xc0c4bc47a799ea))) (q (q (w 0x338a5afc82b1613 0x14bc40c4b85823a 0x18d438b48499092 0x206c61d8cb917b7) (w 0xe241f08488981f 0x16c411485630abe 0x24142ec86b9055a 0x2bcc06b88b30ce2)) (q (w 0x31a429048b388a6 0x2f6a290c4df1456 0x1f144428cb90516 0xbfc607852f10b2) (w 0x26525edcbe70056 0xb245248bdb1166 0x86c290884919ae 0x2e145f388770056)))) (q (q (q (w 0x32da290c7a7023a 0x22ce1a884ad071a 0x126a30fc61f0c49 0x2e162298cb90cf2) (w 0x2e12417c82f0fd9 0x227440c4b85825a 0x31ec4178b8517b7 0x1e9c29088b312ae)) (q (w 0x242466d4521823a 0x14bc57947a781ae 0xbd40154909932a 0x303e1798244970b) (w 0x22cc637cbed1709 0x148608e85210ee6 0x32de415852f110d 0x47465b88b310fd))) (q (q (w 0x67208ec5211056 0x494363419d92d2 0x208a43fc1290a43 0x47455dcabb19b2) (w 0x11dc1d585da9973 0x12b4285878b1386 0x176e229820906a2 0x1fea669c7ed0592)) (q (w 0x334c2ed85290592 0x8222edccb9023a 0x5b41234cd39166 0x2ffc18582f513de) (w 0xd4425683cd0a46 0x12440a4848108fa 0x32e408e82f30412 0x47465c8cd30bb6)))))) (q (q (q (q (q (w 0x212c2948818848f 0x91e123811d0bb7 0x124445984c11639 0x91c65c83510ad2) (w 0x1dba123c11d0412 0x13342ad45698c4e 0x27be201876f8b3e 0x2ffe44685291055)) (q (w 0x223208ec11d048e 0x47c67742478a52 0x303e1e38c0e9973 0xaa669c4a10239) (w 0x334c6314cd583e6 0x216208ec11d07ce 0x266a631c81b0a5e 0xb1c0988297035a))) (q (q (w 0x30c439086fd1046 0x1eda0d6c7ed1052 0xb1c015836b05fe 0x1c8437e8745035a) (w 0x25220d6c7ed1862 0x4741538483121e 0x26540d6499b9576 0x122c1f68c86835b)) (q (w 0xa2c188839b0c66 0xb1c30f87c50dc6 0x1cb44428af305fe 0x2924297802b10b2) (w 0x4dc0d68cd717ce 0x33d44cd884908a6 0x1c9c08f874a835b 0x2aea09cc1390fe6)))) (q (q (q (w 0x2342b041ad835a 0x19a230fc405169e 0x126c04c885511b6 0x19dc48484530216) (w 0x336c33889050bfa 0x29240ce80d70756 0x33d44cd845310ee 0x4740d68485090e)) (q (w 0x2e043a541ad9092 0x42a338cc990fe6 0xc045ad46e3923a 0xe3457583030676) (w 0xd442568a5b0982 0x24265f6802a91b7 0x6b446d891d8606 0x26466f499b823a))) (q (q (w 0x6741a383ab080e 0x23e410440398072 0x11ec487833b0072 0x474153845308fe) (w 0x14a46028350833b 0x4740ce881b18f6 0xcea0cec99b035a 0x13041c68aeb0072)) (q (w 0x4742298351095a 0x2d6e2888ae88073 0x31ea1edc6a707b5 0x47424181ad11b6) (w 0x1a9c01c8c7a8d4f 0x6b408e819d0906 0xe34575848a833b 0x216a353c351095a))))) (q (q (q (q (w 0x206c5478b818a52 0x236c1ce8208980b 0x30c608e88451206 0x2643dd828b0dc5) (w 0xc2c203817b007e 0x227442784ad068e 0x120c618874917aa 0x20643f888411206)) (q (w 0x6b408e819d108a 0x21161c4848a833b 0x30c61a7889d87c2 0xcbc3d04cd3892a) (w 0x6b43538cd30f43 0x334e0ce8495023a 0x1a0404c8a710f75 0x8a4203817b007e))) (q (q (w 0x15741a3830b0936 0xe426085b50cd2 0x4742298351095a 0x29c65f7881e8073) (w 0x1aec55482e91719 0x1a3c5ad8cad042e 0x2fb4104802b0a22 0x32b614985cc97df)) (q (w 0x29c45f7cbef0cd1 0x266c01c811d090e 0xe60d6819d19a6 0x1e820cec9031861) (w 0xd440ce899b873a 0x2bc2538c511121e 0x1a9c260890306c6 0xa9c538820906a2)))) (q (q (q (w 0x31ea538c1ad023a 0x120c42a8669180a 0x21560d6811d14e2 0x88c578c0930279) (w 0x1aec17482eb171a 0xf3419d868f16b6 0x121c24a85111552 0x236c64c4c05890a)) (q (w 0x21545388c050412 0xe608e81ad0072 0x12bc2ae827113d5 0x24fc48184e516d2) (w 0x6b62ba859f0c32 0x6b42ba889d13dd 0x2112138c11d0072 0x6b413884af15d6))) (q (q (w 0x1af20d6c11d0072 0x12bc136855d078e 0x6b433484e516d2 0x167c30c893f054e) (w 0x6b608e80390aea 0x28a2138c5750efd 0x240a35ec2c7158a 0x15d42cf861906c6)) (q (w 0x95c4bb82ec90ab 0x21543d08b6112a6 0x24fc30c8575054e 0x4f43f9485587c2) (w 0x13a4104413d8126 0x9c413688550cd2 0x167c30c893f035a 0xe608e80390aea))))))) (q (q (q (q (q (q (w 0x12f44b48c0f0ab9 0xe20d6c90302ee 0xe740ce42718ee6 0x14441a8847f079a) (w 0x1e84542819c90ab 0x676288835110aa 0x11fc0d684c30675 0x845aa41ad88f6)) (q (w 0x12b41a3830b080e 0xac0ce8c1290ab 0x47401c827105ea 0x1aec347833a833b) (w 0x1b3a347c511079a 0x1aee0bb81710986 0x1a3c367cc130055 0x674243848505ce))) (q (q (w 0x9c408e803905ea 0x67609b82ac8073 0x1fb2138c4271205 0x1e84219468f987e) (w 0x243c138889d87ce 0x236e153811d0072 0x21a601c8869112d 0x21a4487c3cd0f51)) (q (w 0xe408e88db090e 0x234646887fa92a7 0x25a642d85291035 0x8224f5c9531575) (w 0x27ac21989ef973e 0x120c4a9803907ce 0xc52219c11d11b6 0x1dcc21948db9622)))) (q (q (q (w 0x227421381ac92a7 0xa9c08e80390866 0x1aec4f78668835b 0x6b424382e7121e) (w 0x10cc01c811d12a6 0x10a41f38844835b 0x10e2219c039035a 0x176409b819d1512)) (q (w 0x67633b89050d02 0x19a235dc0cf190d 0x21a42198487079a 0x47401c81ad0856) (w 0x47629787e08073 0x2f9c35441ad8fa6 0xe45c481ad05f6 0x1bbc09887128867))) (q (q (w 0x2be2354cbeb1972 0x1244542838913ae 0x10ce5c4848d0866 0x6b2246c3e11939) (w 0x21a617d84918072 0x227610f82230bbd 0x1f62434c86919e5 0x60c601490f9936)) (q (w 0xd2c0c584d68307 0x27ae3ee883292a7 0xe443488b31859 0x27ae01c843313d6) (w 0x27ac4f7c5290fc5 0x6da4f5c0390fa6 0x27aa1c6c38d070a 0x21544844a7185f6))))) (q (q (q (q (w 0xf3417c8b79163a 0x120453889eb10d2 0x27c38543cd8866 0xf841f3834e8867) (w 0x27ac1c6890887cf 0x24ac45983e70912 0x1b8a1c6c869079a 0xc2c203817b0132)) (q (w 0x23e21e6c4ad068e 0x174c1ed44818fba 0xb5c16988a702fa 0x27c1b585f70dc6) (w 0x1bdc08f828b06aa 0x1f7c24087e309b6 0x1cfc064811f079a 0x1d8c2d485490606))) (q (q (w 0x1f9c14587db0fae 0x1c6c3d887d312f2 0x15d43ad417d8f9e 0x9c4481847b02fa) (w 0x1f4c08e84830fba 0x1f4a08ec039071a 0xac01c817d8a6e 0x47608e82f505a7)) (q (w 0x1a9c1c483e70915 0x124408e838d0f42 0x1f4c54789ee823b 0xe3401c87dd0cd2) (w 0x121c3ee8bee85af 0x47401c82d7071a 0x2e7c42a411d8922 0x4740238c2c85af)))) (q (q (q (w 0xe61c680390922 0x47601c82fb19e5 0x258a1aac52f1109 0xcea1e6c059041e) (w 0x11fc26082fb05ae 0x12b4353835115d6 0x1f1a1a8c039071a 0xbec48443db8a52)) (q (w 0xd4608e83510072 0x2fb21f3c68f1035 0x47417d802b05ae 0xe417089370cd2) (w 0x2e3a01cc38d06a2 0xb5e49b811d8a22 0xb4a170cb8d18b5 0xe417c803905fe))) (q (q (w 0xb4e4de88288073 0x1ada1a8c3551051 0x2aca1aacb1f131e 0x250a1c6cb1d16f2) (w 0x19dc24d44818722 0x1204483843a890f 0x122617b87548903 0xa8c58384eb15f9)) (q (w 0xa8e110816f09d6 0x1cf2028c91f00a1 0x23e21c3c31d070e 0x24841fd4491897a) (w 0x11b4248843689b7 0x240a347c57508f6 0x10a430c859f09d2 0x2aa2347c5750d1e)))))) (q (q (q (q (q (w 0xaa2a1c3970a86 0x9645d246a783fa 0x10f235bca831866 0x11bc1c643198632) (w 0x1d6e12c82a4871b 0x1c5a3eec2f70ff9 0x2d5a42ac8d51136 0x191a434c0c7129e)) (q (w 0x432323c33b0b0a 0x86c37348b3818e 0x248609f870c920f 0x2161ea80850c81) (w 0x2e8a1eac5811505 0x24843ee46418a2a 0x248629587aa8fbb 0x1f743aa81270e19))) (q (q (w 0x1d603a81028fbb 0x209a081c2f51241 0x40c44449218a52 0x40e3ee885d0746) (w 0x40c37381230911 0x120c34d41038e1a 0xe8c29588888913 0x4ec37387dd10ba)) (q (w 0x32cc08187fd0e1a 0x1ff438681250eaa 0x2b3c52641038206 0x1f7604f870c8d37) (w 0x279a495c1230df1 0x31c49449438aca 0x19941fa498f8462 0x26f61d7843c87eb)))) (q (q (q (w 0x160c2d182570b7d 0x27d64fa83fa93d7 0xaa16ec2dd0ead 0x19ac21e4a71842e) (w 0x19ae59e8a82887b 0x1f8a1c2c38506ed 0xe1c0874a858462 0x1be405187b29513)) (q (w 0x7240e282ae95f3 0x7265888cc6838b 0x129a57ec47f13f1 0x1eca583c483028e) (w 0x8c41354b119956 0x120c0a184a696af 0x2a0c136859e96c3 0x16de1ce85b684db))) (q (q (w 0x23e25bcc00906ed 0x144440b4b898986 0x278e28f89e2902f 0x253453a88fb0955) (w 0x10f446a4ba589d6 0xf545c4443d81ae 0x1abc24d4b899506 0x1e644bd863b0cfa)) (q (w 0x1b6440d8ce7042a 0x31a45398b891746 0xf543f68bd10a3e 0xa045418583174a) (w 0xebc21c46af9866 0x5ac1df83f092f7 0x1ce4393425b84b6 0x169a1dfc7f30fb2))))) (q (q (q (q (w 0x21625cdc4eb1736 0x24c3f94beb8a5a 0x24b2099c1330127 0x2fbe2cf85bb09d2) (w 0x21dc5f68b910f31 0x1f4c0ce849a9807 0x206c16f83e70606 0x1a3c5c680411032)) (q (w 0x13a45f782c108a6 0x15d45c38a8d0f72 0x12c447d893f129a 0x1e6443b8511103e) (w 0x169a0cec6af17da 0x2f4440b87b909d2 0x207c4d68b9b070a 0x26ea1c2c5110a02))) (q (q (w 0x160c5e884eb042e 0x300c4d381b9070a 0x21dc5f68799033a 0x49448b419d8d5e) (w 0x4941b54385813e 0x13a65ce8a8686d7 0xfda2d3cc3b0fd9 0x822357c4190142)) (q (w 0x281a3cccabb095a 0xbec01547b9824a 0x22ac17e874691f7 0x22ae178877a8e8f) (w 0x1dec45587470fdd 0x1fbe22c84988e8f 0x167a038c25700e1 0x1d6c2d248ab899a)))) (q (q (q (w 0x66c52c475b8b3e 0x1a3417d8016922f 0x155c15e844a802f 0x1034208864a857b) (w 0x155e2b285ea8823 0xc44105820d1959 0x109c4e445eb8626 0x111c5d9844a884f)) (q (w 0x272608f87388d1b 0x196252cc1250e15 0x1f3a05dc0b50176 0x1e8a543c7e70516) (w 0x2e6e3e487550206 0x2e7642580d70fc5 0x18025d9cc510fe5 0x2cdc155460186fe))) (q (q (w 0x13c259bc6271266 0x323a278c16d0a3e 0x8c45b18bef9216 0x28ee51d83f896c7) (w 0x301620c8c038146 0x1c5a607c7a90339 0xc62618cbcb122a 0xeda18cc8a101ae)) (q (w 0xede1fc83fb07a6 0xf4e17a852b0055 0x1c3261dcbdf0e19 0xdbc3ae4c3f8512) (w 0x35c41b8731109a 0xa241b58a6b018a 0x10ac473885d0e1a 0x1d54205886f0852))))))))) (q (q (q (q (q (q (q (q (w 0xb2417f87c91612 0x14dc3d582f50ffa 0x21761c983f88e1b 0x2b42f989251736) (w 0x30ea535c7550f92 0x1c3441d8a6b0c66 0xbfc3fe87c90592 0x1d5429b87ab05ea)) (q (w 0x209a386c40b1612 0xc0c3d5c02b0a6e 0x17040e7850294d7 0x30ee61f83149613) (w 0xaa628c2c302c9 0x141c32345318a62 0x168c25884eb1722 0x1c344648c330b4a))) (q (q (w 0x21bc140828b111e 0x191e44882ff0f92 0x18cc2f987dd021d 0x40c44886470e2e) (w 0xbfc3e48a6b0eaa 0x26b262dc1fb009a 0x11c4188888f051a 0xb0461f8ba306ee)) (q (w 0x474258803d0676 0x269c28284d90706 0x316c2888b5b1376 0x40c43781f703f6) (w 0x7de17f87c9104e 0x3144dd8625120d 0xf8c2ca8b3f09b2 0x21bc49689ad0ac6)))) (q (q (q (w 0x17cc53587550206 0x7ee31b88a70c66 0x213446683191075 0x30fc1ea888f03f6) (w 0x29ac3aa810313e6 0x269c25882ff0f92 0x17cc288850506ce 0x21bc55b8633120a)) (q (w 0x2c8a0fdc5110a0a 0xa361ad8b5b09c2 0x40c4dd81ff1875 0x223c0ff89a48633) (w 0xc6426784df03fa 0x269c258828d03f6 0x7ee17f87c90206 0x2e8c258881714dd))) (q (q (w 0xa365ad851110de 0x35c2b187931099 0x22f445382af0b2a 0xa2c18886330c6e) (w 0x474160828d111e 0x7cc5ad89bb09b2 0x40c43781fb0356 0x1f244138a6b0eaa)) (q (w 0xfea0fdc1f705fe 0x20ec19e828d815a 0xdbc1d58a2d09ae 0x11cc3ae844b09fe) (w 0x31c43d884d0e62 0xabc29980c501ae 0x1d5443788bd124a 0xc660d5882714d6))))) (q (q (q (q (w 0x16bc2d881c70c01 0x223c38685a30ac6 0xa040cc82830516 0x18cc35c88ff0e2e) (w 0x11c616481030f0a 0x1f240dc81f90631 0x30344c4431985fe 0x314426883b16b2)) (q (w 0x189446a8b9b0132 0x40c43780591416 0x9a227fca6b0eaa 0x86c0fe817b0fba) (w 0xc6432384ff0dce 0xbfc3e48a6b0eaa 0x7ec44882c903ee 0x7de413861b0be6))) (q (q (w 0xe8437387dd1415 0x224423885f303ee 0x40c17f87c903f6 0x209c4448a6b0eaa) (w 0x20dc413897909ea 0x1222081c7e51242 0x25e20fbc2e70292 0x1ff441381fb85ea)) (q (w 0x253c18941038206 0x17f404c810a8633 0x1226045860688e3 0x2dca27fc6ad0749) (w 0x2d6c08e46078512 0xa240928ae48c8f 0x1c3601e8bc28dcf 0x169203ac07700e9)))) (q (q (q (w 0x1de2d0858113be 0x136e05684db0f45 0x2eca2d0c69f0a9d 0x51c4184731824a) (w 0x280a3aacb1d0732 0x319442d47858706 0x1f261528c148f27 0x10c23eec17517f5)) (q (w 0x30cc1f4836111f2 0x8421f4ca95182a 0xfe2108c5ff0c26 0x10e2218c4150146) (w 0x2fbc5144439953e 0x1f9665d87448c27 0xc443ff89e70df1 0x17dc2f988a70c66))) (q (q (w 0xcc42c087228ffb 0x209e2098498902f 0x20c619883b9167d 0x319a0e8c4c103a1) (w 0x8840ce4837866a 0x20ee23a89f8833b 0x181a40bc339102d 0x2a5444b4607824a)) (q (w 0xce619c8830909b 0x2e3a418c61915a5 0x41462f486f926e 0x22260828c4c90f7) (w 0x2b22447ca351879 0x47c434490782a2 0x245e25b891690d3 0x303a490c28f1809)))))) (q (q (q (q (q (w 0x14742e049378442 0x96e12e825a929f 0x13fa042c3250109 0x4a41e6425d8662) (w 0x109e2148426879b 0x2a0212ec33504b9 0x81418c44a18942 0xcf41fd405780ae)) (q (w 0x13fe209849e8633 0x100a4c4c9af0e79 0x52425349a58aaa 0x277e0678726935f) (w 0xe5c1ef87a91429 0x2d9a48fc91f11f2 0x33743ac49f397aa 0x1134070871a9407))) (q (q (w 0x38621a845308ca 0x1c0a3b7c5770edd 0x1202535cb951906 0xbd45794a818192) (w 0x35c17d87e0956f 0xac29788490902 0x30a43964ac98a6e 0x2adc5648c4308b6)) (q (w 0x2aec29b802b042a 0x2ade631852f1092 0x1bf2564c5231551 0x144c5374ad3813e) (w 0x206406b87d28a27 0x2fa40de4af38e8a 0xf1c1218560837b 0xee01d80f29647)))) (q (q (q (w 0x1ae002800900d5 0x222a079ca870f61 0x2a1e3e387fb0516 0x222a5b3c51315c5) (w 0x2b4c3db4b738a52 0x98c0ec8a8c971f 0x2e6e145871683b3 0x1fa25d9c4591055)) (q (w 0x256e4ad871b05b6 0x4022bec57d1675 0x206201bc0370076 0x14cc43e403b9766) (w 0xacc2df4b3b9052 0x100c1ad833b0af6 0x14040e885089767 0x3a4073876683a3))) (q (q (w 0xb2411888908a13 0x1692448c2af0562 0x25dc5c34be9885e 0x29d40e84bef8a32) (w 0x15e43c34bfb895a 0x22c0ae85608af3 0xdd4202844b1696 0x22e64583c30046)) (q (w 0x241a3c3c57903a1 0xab415580350382 0x2e605c86ee920f 0x253e334894f0675) (w 0x1d52475c37f11d5 0xe8c12e4755873e 0xe644eb825d9716 0x2d2e2958caa8733))))) (q (q (q (q (w 0x2bfa1aac23106a9 0xfb447c4c05875e 0x30ee17d8c80981f 0x11ec43b849115c5) (w 0x11ee104846d08fe 0x5b41b185e303b5 0x4dc38d449182ea 0x178e5ea87d70192)) (q (w 0x6a2362c6c50215 0xb1c3f64bd58aea 0x14bc0074c3d8e42 0x30fe10b8c26801f) (w 0x1fc44278ca90e01 0x1e8c38c482d905a 0x47c3974b27964e 0x102c3f74c4d8ea6))) (q (q (w 0x317e41b89d698b7 0x20a23f2c7e50fd9 0x17cc5954c6796e6 0x23262a488c89657) (w 0x2e8a584c5191611 0x21a43ec4c698716 0x320e393874b0fe6 0x2f5430c825705c1)) (q (w 0x24212bc263127e 0x26644e442e1895a 0x2d0c1854619858e 0x26662568347173e) (w 0xeec46f8b29178d 0x1216242876c9393 0x168a3b6c6510a25 0x24a43a5466f8cde)))) (q (q (q (w 0x20ec3d44b438f7a 0x2f5617d87ce978f 0x2f52643c6810939 0x321c04f86231796) (w 0x7243d987ff083e 0x2f5637c84950e62 0x1254398841f0939 0x23740f682688e63)) (q (w 0x1cc434085fd0c46 0x1be404f8bd50056 0x1cc60e487b30ffe 0x1fea46ecb2114bd) (w 0x76412b4b218a52 0x14445288ae284af 0x2e8c0cf8bd894a3 0x24ac36a419f96de))) (q (q (w 0x2e7c19d487f90fe 0xe24223492b892e 0x1ddc1e183a7168e 0x2f560508962973f) (w 0x326638b889b1141 0xc5418881ff03b9 0x326e294872083bb 0x2d3a29fc53f11e5)) (q (w 0x2b82479cb550802 0x2a0c19d835b134a 0x2a5463488e71456 0x2e4c5c68b6e934b) (w 0x302660484d29457 0x10a447c839d1911 0xcc42128c88993b 0xd3e321834e9913))))))) (q (q (q (q (q (q (w 0x100a321c8ab0805 0x1dbe473833b0ede 0x22ae20184cd0c3d 0x157c266808d0811) (w 0x13345914ca98ab6 0x32a42cd84031156 0x316662c88569157 0x1ad2013c02700a9)) (q (w 0x14e087810b00a6 0x1562298a471105 0x40a35acc7312e5 0x31cc0aa410385f6) (w 0xb7c28f85c09953 0x40e08187aa995b 0x22ca3d5c28f04d1 0x26b2485cc8f1216))) (q (q (w 0xb043234c8f8b72 0x32ee02c88549973 0x13a20d3c1a713c1 0xbfc3ca49e189be) (w 0x48c505479585e6 0xbbe53982ee998f 0x1c2a669c0cf0e39 0x23e466cc6fd0a52)) (q (w 0xbec37b4cdb8e0a 0x336e2118cda99bb 0xb4437c82f10ded 0xf0c51c42db85b6) (w 0x170251cc1030ac6 0xbfc0e442b98572 0x32c6658870699c3 0x1bba648cc910e0d)))) (q (q (q (w 0x286450586f9028a 0x51608c863d0bfa 0x275250cc5370de5 0x159417a86f919c2) (w 0x1c3c081845f0232 0x275637e8a190e22 0xbec37b8ce11975 0x1be437785370056)) (q (w 0x275437689af0286 0x336c37e81190946 0x275638883a30d8e 0x1e5405c81351451) (w 0xd5436186f50bfa 0xac66e8099163e 0xf8437684050a6e 0x1c3c4ea897308fa))) (q (q (w 0x1c1447c8cdb0dfa 0x1c4408183a30d8e 0x51416d8c448173 0x23ec37b413588be) (w 0x1be43778cbb17ca 0x4d437689af0286 0x1c441d186c70dfa 0x26466d84a70232)) (q (w 0x1adc14085631426 0x2e46198a8315ae 0x2e666d8cb10e0a 0x8c66184890de1) (w 0x1c044f283b9080a 0x1c1447c8cdb0172 0x2f205cc397073a 0x28243c589e91646))))) (q (q (q (q (w 0x10144df84ad04fa 0x32c447c80b90776 0xe205cccdb0e0a 0x9e412240bd88da) (w 0x2cc42028bb3011a 0x23e41cb8ca10776 0x1c1405c80bd817a 0x4542c5413599b6)) (q (w 0x14bc3848a47135a 0x298461f8bcc822b 0x14bc0158709148e 0xf5408a814d0a6e) (w 0x10d4559890311f2 0x4d438280b90b6e 0x1b466d8cb10dfa 0x10140118c46822b))) (q (q (w 0xe5c1dc83391986 0x336c382846d11f2 0xc5c46e41458172 0x16dc29787090a22) (w 0x2acc47c83d50dfa 0x1c1409a8cb1028a 0x1c0408a8cdb0172 0x33640a283a30d8e)) (q (w 0x12b43288ad08173 0x1bcc29b86fc822b 0x40a0a2c303026b 0xb6e19e827996f6) (w 0xd5622a84571269 0x5163818145155d 0x78611881e116c9 0x40a09ac2f50269)))) (q (q (q (w 0x24ac04546c796a2 0x15a62b481028ddb 0x1bc636880590f6d 0x1bce37480591051) (w 0x1d14382ca251035 0x16dc138897291bb 0x16dc236891e84e3 0x1d4617b8750923f)) (q (w 0x30da4eac09f0171 0x11b422544c38986 0x15862b0810293d3 0x40a437cae910dd) (w 0x8b41564a0999a2 0x23bc08142cb8596 0x286601c8a8c91df 0x1e8a4eac9d50539))) (q (q (w 0x19dc2fe892510ba 0x1f4a42ec0ad0d02 0x14dc41588191636 0x28c0a28af894c3) (w 0x5160a286f8955f 0x1edc3e98b630e41 0x2be63a2882b0dfa 0x1bba290c5210d95)) (q (w 0x4a6290813b0252 0x1486256854314c5 0x283a365c0d70f05 0x241a2bfcaed0afe) (w 0x1e0e0cc82310506 0x2cac08783931441 0x28860508415120f 0x15e24a3c9470205)))))) (q (q (q (q (q (w 0x2e5c3ab4b2b895a 0xf0e1e1810296a3 0x40a11cc2390205 0x1574081423d847a) (w 0x156e2ad81028abb 0x40a2afc55f0205 0x15242c644ad895a 0x235e46b81028b1b)) (q (w 0x40a255c5490955 0x15d408145558aaa 0x15ee2bd81028aeb 0x40a1ddc3bb0205) (w 0xf0408143bd877a 0xf261e481028783 0x40a1e3c3c70205 0x90c08145778aee))) (q (q (w 0x90612081028487 0x12c2259c5490965 0x152433f44b18a92 0x27b62a489ec8cff) (w 0x40a4fec9fd0205 0x2a3408149c39386 0x2aae5558102951b 0x292a576caed0205)) (q (w 0x2b0c0814a4b8a92 0x2bae57581029587 0x40a547ca8f0205 0xad408148af915e) (w 0x1e2e3c58102856b 0x40a46fc8df0205 0x152456b474d8e9a 0x2be057810295af)))) (q (q (q (w 0x2aca532ca650205 0x15241bc4ab38a92 0xeb61d6810286f3 0x2c0a3d6c5490f59) (w 0x15244604b038a92 0x10de21b81029183 0x25923d2c7a50205 0x152452f49658a92)) (q (w 0x27e62a489f894bf 0x40a461c8c30205 0x125c0814b299652 0x1e763ce8102892f) (w 0x40a5a9cb530205 0x22dc081424f849e 0x2c065808102916f 0x40a418c5491061))) (q (q (w 0x15242c44ad195a2 0xf3e2a483ce8b13 0x40a3bfc77f0205 0x163c0814945928a) (w 0x298e53181028b1f 0x40a5b1cbc10205 0x15245bb4b7b977e 0x2e5e2a48baa96ef)) (q (w 0x40a5c3cb870205 0x15245e2427d84fa 0x2ece5ee81029757 0x40a5a7cb4f0205) (w 0x1ddc08140d981b2 0x192632481028eef 0x40a131c2630205 0x2a94081493f927e))))) (q (q (q (q (w 0x29f653e8102954b 0x40a56ecadd0205 0x2c4c0814047808e 0x2efe60e81029627) (w 0x40a524ca490205 0x15242c54bc19872 0x283e50781028b17 0x312a5e2c54918d5)) (q (w 0x13bc0814bcd8a92 0x223e2a4888e89df 0x40a5eeccbd0205 0x152465340838106) (w 0x20ee2a4883a983b 0x40a250c5490941 0xe408140918122 0x187e30f81028073))) (q (q (w 0x40a61bccc90205 0x1aec0814c399916 0x29b653681028d77 0x40a44ac8950205) (w 0x152416945598ab2 0xa8e2a482a285a7 0x2bf235bc5490d6d 0x25340814afd8a92)) (q (w 0x1a3e3478102929b 0x40a028c0510205 0xaf40814b7d96fa 0x1f763ee8102857b) (w 0x40a4e6c5491399 0x2fbc08141d983b2 0x22e045810297df 0x40a5fdcbfb0205)))) (q (q (q (w 0x15e4081457d8afa 0x22462a488908af3 0x40a591cb230205 0x121408147878f0e) (w 0x26664cc8102890b 0x40a56dc54915b5 0x24ac08142e185c2 0x1dbe3b781029257)) (q (w 0x40a479c8f30205 0x95c0814c45993a 0x27264e4810284af 0x40a247c48f0205) (w 0x26940814b9f973e 0x19be3378102934b 0x2f1a623cc890205 0x22ac0814bc78a92))) (q (q (w 0xe362a4838c9157 0x40a246c48d0205 0x45408140bd817a 0x15263768102822b) (w 0x40a376ca190205 0x148408147998f32 0x15fe2bf81028a43 0x1b52081cb2b0205)) (q (w 0x23443f14a19982e 0x305e1458ccc9657 0x312e55d84df10ed 0x31ae319861b1795) (w 0x14742c34c89835a 0x161e0bb85c10b7e 0x1eb24c6c98d0fc5 0x322e19a836f08ea)))))))) (q (q (q (q (q (q (q (w 0x327622383df0f59 0x15943cf88eb0b5d 0x16bc0e385d291d7 0x108c3d483a48ba7) (w 0xe0c50a833b0116 0x22e61c87770786 0xe96093813f1665 0x1c64098811b1665)) (q (w 0x4ec599411b8dea 0x2c741cf86d10246 0x46c08c87c1094e 0x1ef208dc2330dea) (w 0x46e37a811b074a 0x4ee3e0823304b9 0x23ea1d2c11b1485 0xb041884a4397ca))) (q (q (w 0x328617d87b09667 0x5c08d89550e79 0x11f447c83da92ab 0x50c3e084a70f6e) (w 0x4ec3684ca78466 0x1f0c29387c69977 0x2c9659287c28a4f 0xf5414087170f99)) (q (w 0x1f3265ec11b1866 0xe940ff83111972 0x1f0465e88db0392 0x1eea65cc7b30236) (w 0x282c46a80991202 0x1ec465c86330be6 0xe3417d89af11f2 0x1f1459282330236)))) (q (q (q (w 0x1b4429b87910a5e 0x329c39e813b0de2 0x1f043db85290f8e 0x23e465c8ca09203) (w 0x1f145928233135e 0x1f1c29b87910a5e 0x2952650c7c10a52 0x11bc56b87bb177a)) (q (w 0x17cc3198ca10906 0x240400b83871416 0x8cc08d87c10dea 0x4ec37886d1164a) (w 0x1cf43db85290f8e 0x14a43db4901994e 0x18cc60d4ca18f8e 0x32f623780389837))) (q (q (w 0x1f745368bbf0cc5 0x14dc3e187c50f22 0x1edc11985330a5e 0x1bc23c8cca11202) (w 0x46c46a87dd8276 0x29b63d88ca70e7a 0x112c06286251975 0x1cf408d80170786)) (q (w 0x32ee480846f194e 0x2a2465387dd0e79 0x29b43dd8cbb07e6 0x1edc653873d0236) (w 0x17cc31983a48fbb 0xe963d887910fba 0x240465e8233135d 0x1f1457687c28fbb))))) (q (q (q (q (w 0x14bc29983ab08fa 0x1bd41198ad9094e 0x1b4437887dd002e 0x16a41d281490276) (w 0x2404653873d0f82 0xe963db87910f96 0x14bc47c8cb90f89 0x17cc3e387c30c66)) (q (w 0x255450583cd0686 0x8cc0e48387177a 0x1ec408d83f30dea 0x4ec37886d10f6e) (w 0x7dc3d98ca70e7a 0x1f043c883a50f9a 0x83c32387c68687 0xc4446d82c103fe))) (q (q (w 0x14bc2f987c50c66 0x72404587bb11aa 0x1b443db87b10236 0x329c39e813b0de2) (w 0x240424181f70f66 0x1f043c883a50f9a 0x249a045c343002e 0xbec596413b85f6)) (q (w 0x16e2045c7b70116 0x7de0ec8b8703a6 0x13fa1d2c5371051 0xe9453b8133132e) (w 0x16f42b18777002e 0x87410a81d30056 0x147c12f8ae9043e 0x24b4236847908a6)))) (q (q (q (w 0x74c27843cd82ea 0x147c1e685c108fb 0x318c5d783508b73 0x13640998c39002e) (w 0x151c3cd88f9168e 0x158c2dc894715d2 0xafc17281d3039e 0x97c1e685c113c6)) (q (w 0x7dc28f874d02ea 0x6720fbc51f02ea 0x85444b802b0a6e 0x147c0ba892d15d2) (w 0x113e062844e879b 0x73c25889a710ed 0x7dc28f85c114e6 0x11f45bb43cd879a))) (q (q (w 0x4e22dcc1f7079a 0x1e4608c891f0606 0xafc52583e31429 0x2ba441d8175125a) (w 0xf345bb81d30a3e 0x7243fe47dd83ee 0x2e9c02680170f46 0x1e4418181fd0806)) (q (w 0xbac1608bcd04be 0x140c26784cd178e 0xf8c2b18547039e 0x323c574883b0676) (w 0x5d43ee85b90a3e 0x7dc1e68b7703a6 0x2b43fe887a809b 0xbac16f82c1174e)))))) (q (q (q (q (q (w 0x5d43ee8c8f0ac6 0xac1e68b7703a6 0x1e460fb8bcd009a 0x286c319830d0fcd) (w 0x247c11d896103ba 0x1e4459f80c50226 0xb045e6825f002e 0x158c0e781d705be)) (q (w 0x2ba441d833b07c6 0x5d43ee851f191e 0x7dc1e68b7703a6 0x14dc1f34113809a) (w 0x44c08c891f03af 0x1340158403132e 0x1334647833b07c6 0x151c3ee8503178e))) (q (q (w 0x74c0e785b915d2 0xf3441d8b7705d6 0x147c0ba81f7179a 0x1aac50f882c809b) (w 0x2f2c310861b0cca 0x5c487823b155e 0xbac3d0411384be 0x2f34026811283bb)) (q (w 0x44e08c81750b6e 0x147c5bb81dd1495 0x33d409c41dd8662 0x16dc5e6851f0082) (w 0x44c2b1811902ea 0x1340ba85b703ba 0xbac5bb40418232 0xafc0ba88968227)))) (q (q (q (w 0x1060b980410cfe 0x7760b982df1755 0x16dc0fbc1d70055 0x1c3426787a903fa) (w 0x26ec27885030f0a 0xbac0e981cf12ee 0x1340ba804116ee 0x147c0ee8119179a)) (q (w 0x339c10a89788083 0x147c437423b843a 0x21ba11dc23b061b 0xc3210ec51f043a) (w 0x15ec47c823b043e 0x10428f81750b7a 0x5d455588f88477 0xac0eb830d8a3e))) (q (q (w 0xbac17286a90606 0x7da020c0410476 0x7de09c81d78606 0x5d413882e505d6) (w 0xe42e0423b8232 0x10411d851f16ee 0x8744cb4041809a 0xb944cb423b8082)) (q (w 0x75a020c23b0082 0x75e02082eb0442 0x8ee08c894902a9 0xbac11d81d70271) (w 0x4e6020822102ea 0x87c3238ba310ed 0x88409c81750266 0x278a099c51f0082))))) (q (q (q (q (w 0x4e60ba83a10cd2 0x104110813315e2 0x88409981390126 0x5d4020823b0082) (w 0x2e8c10a8bd88083 0x294443b409382da 0xbac28f8b870962 0x63c0018bc28267)) (q (w 0x854255836d03aa 0x4cc5d180930cd2 0x1340ba816d04be 0x278c175851f170e) (w 0x4e61ad8ade8267 0xaa089c1330225 0x4ce6148be7042a 0x3124015894717d9))) (q (q (w 0x5cc0998647042a 0xbac089817502da 0xb9410e41138a3e 0x75626c85988267) (w 0x23ea0ebc2150a61 0x6ce3ef81b317a6 0x14d40158b911875 0x21da0d9c4b10366)) (q (w 0x87629a802b1722 0x21f42a384f51895 0xa1c14581ff0ae6 0x18cc39c83130506) (w 0x26e431488bd0d3e 0x1fdc3bc8863058e 0x16a410e8c790e56 0x44c020851f037e)))) (q (q (q (w 0x8c4258804d0266 0x334c3f841b38366 0x4744cd85c0837f 0x5d40498a730956) (w 0x126c3ec40938a3e 0x158c2dd84531292 0x18ec453867d0b2a 0x3cc3e783110c6e)) (q (w 0x4762a384d90fce 0x126c10ec9df1081 0x18ec45e867d1372 0x33c264423b8c66) (w 0xefc3f8871d0936 0x213a11dc23b0622 0x6fc41e828b019e 0x126c34085d91372))) (q (q (w 0x252412f823b0bf6 0xb040e9811d08a6 0x44c04981dd16ee 0x10409981b3009a) (w 0x33e12f81750a3e 0x8ee2ca88a90621 0xa1e2d388290fda 0x18943798a190b29)) (q (w 0x18a42eb88a717ae 0x2e9c64a89b90c5a 0xa1c29b802b0606 0x4742a384d90746) (w 0x7745bb82c103a6 0x6cc02681130126 0x5d428f80410266 0x33c15f856304be))))))) (q (q (q (q (q (q (w 0x18a425485a085cb 0x325455b89b915c6 0x14dc0158303174e 0xb040e9811d0462) (w 0x10409981dd16ee 0x24c4fc851f02ea 0x97c02681130366 0xb9406782bf0ac6)) (q (w 0x33c15f8563050e 0xb040e9854709b2 0x97c0d9809316ee 0x44c020804d0a3e) (w 0xa2c11d40938266 0x2134299819c819f 0x33c66b411d83b2 0x1364099804106a2))) (q (q (w 0x21bc0e789470a8e 0x6ce049851f09e2 0x12345f78b790489 0xe24337848b095e) (w 0x2e8c0ec8575112e 0x5d40b9825f0366 0x24c089804d0a3e 0xfb442241b3854e)) (q (w 0x44c02681dd8b7a 0x147c0d981d30b82 0x74c55880ce8367 0x147c65685c10fce) (w 0x75c558423b8082 0x75e3f387e1019e 0x147c0eb82df03b9 0x8ec0898041009a)))) (q (q (q (w 0x283c23e41d78366 0x122c2bd83e1176e 0x13411d81d70712 0x75e0d980930226) (w 0x1f3c16f81dd0b81 0x44c026851f03ae 0x1f7a0ebc1b30266 0x29cc16f81d3023a)) (q (w 0x6cc0eb8b8703bb 0x2ed20d9c0930a3e 0x1f3c3ec81dd01e6 0x17a40df41d785be) (w 0xd442ec88a7055a 0x75c24d86810cf6 0x8a4020813308a6 0x151c26c83e10abe))) (q (q (w 0xe400b88e1128e 0x44c1c4848b09e2 0x147c2dd804b03a6 0x24c0d98563009a) (w 0xc0c29841bf84be 0x17ec10e8b4310b2 0x251c01c8017037e 0xf842af822909e2)) (q (w 0x74c47083890916 0x114c089804d03ae 0x158c025851f0b76 0x10409980930366) (w 0xa0449f41bf84be 0x1aec3198897077e 0x75c0ba88410e4e 0xb7c28f85bb08a6))))) (q (q (q (q (w 0x1aec24341dd8096 0x77408e872b108e 0x74c0eb81bf14e6 0x158c2dd804b08a6) (w 0x13428f825f0366 0x24c09981130082 0x16f2020c093061a 0xb040ba85c1181e)) (q (w 0xfb4422851f0082 0x10416085c10b7a 0x10628f804d0226 0x17fc167850d0b65) (w 0x741a2864d0c06 0x99200ec19706a6 0x1f0a025c26717fa 0x2e543a540938a5a))) (q (q (w 0xc7c0c7411394d6 0xd745ae411d85e6 0x1f043bb892c8267 0x2440468648832f) (w 0x1f12048cb530d8e 0xae44e940938126 0x275c4e1846b06f6 0x2ca436383c30852)) (q (w 0x1b1c15e8b7a8367 0x24a0dfc7c10122 0x2d8c44a87611542 0x90c1e189d311ce) (w 0x75e3e080910d8e 0x75c07283890925 0x1f0404883c31386 0x273a072c78b092a)))) (q (q (q (w 0x126423a868108e2 0x102c0d987bd01ca 0x3ac580873d16c6 0x2441e1811b01de) (w 0x270a072c4530f82 0xf0c3c581d7032e 0x3ac06280e481d7 0x14cc3e140e5837e)) (q (w 0x1edc07284ad01d7 0x39429787c481cb 0x4e419d40e58f6e 0x12b432885110e9a) (w 0x15d41b088f481df 0xc7206cc51101b2 0xa04126413981ca 0x114c42685a30936))) (q (q (w 0x2ee43458ab4832f 0x1f2c3da87bf0d22 0x6fe10d8c688367 0x2bfa0ebc529047d) (w 0x24843f441dd8aca 0x8763e687111126 0x8ee631841306a1 0x28aa121c23f1035)) (q (w 0x8546198a8304b2 0x2e943ad424d842e 0xae6441885e854f 0x2aec10b800f17a1) (w 0xaf61458310801f 0x232216fc5250e11 0x200206ec0dd157e 0x207a172c95b1396)))))) (q (q (q (q (q (w 0xe8c11342eb8a66 0xc360ba8171152a 0xac186852b10d9 0xbac2698864861b) (w 0x207a175c4bf097a 0x3a18ec86d0a52 0xc7454a81f10a06 0x12f40bb82eb061a)) (q (w 0x207a007c4c102ea 0xe9a0f8c02b0a6e 0xcdc1998a950436 0x1502007c1f1001e) (w 0xc720f8c28b0826 0x14d4318400f801e 0x2a5410c802b124e 0x5c425e8177063a))) (q (q (w 0x3c17984bf02ea 0x5c65f58856801f 0x1f3a0bac2070625 0xfda0bbc2e512b6) (w 0x1cc43a042079262 0xb9621f8b7e8433 0xe62175c52b1965 0x3c19d430d801e)) (q (w 0xc7e00788c6863b 0x23a2199c00f1205 0x3c4964337801e 0xd1600789d68677) (w 0x28b21bdc00f13b5 0x3c47c4399801e 0xf36007842e877f 0x2a1f3c00f15d9)))) (q (q (q (w 0x3c003400b801e 0x10be0078ad6800f 0x239a04dc00f0135 0x3c3d4443f801e) (w 0x11c6007897288d7 0x225a1d6c00f0759 0x3c239447d801e 0x121e0078a5e88e7)) (q (w 0x2cf2245c00f1571 0x3c461448d801e 0x12be0078b588927 0x2cfa25ec00f0cd1) (w 0x3c4ee44bf801e 0x13260078ad08983 0x273a278c00f1715 0x3c3244503801e))) (q (q (w 0x147e00785708a1b 0x1d72295c00f179d 0x3c2504535801e 0x15c600788948943) (w 0x2c722b9c00f13c9 0x3c33545a1801e 0x16ee007879a8b73 0x16da2dec00f0e45)) (q (w 0x3c62445b7801e 0x18960078c728c07 0x2e4a324c00f126d 0x3c03b464d801e) (w 0x170e00785c280ef 0x2fa2334c00f129d 0x3c62f466b801e 0x19fe00787548cdf))))) (q (q (q (q (w 0x24aa35dc00f15b5 0x3c323470d801e 0x1c8e007876e8c8f 0x3112393c00f1455) (w 0x3c6474731801e 0x1d760078ca88eab 0x1ad23b7c00f178d 0x3c0aa46b5801e)) (q (w 0x9c6007827082ab 0x2f23bbc00f1411 0x3c2a440bd801e 0xe36007838c8a93) (w 0x15fa3c8c00f123d 0x3c419457f801e 0x45600781148f37 0x24212ec00f04b9))) (q (q (w 0x3c39d4091801e 0x3be00780ee8e77 0x93206cc00f01b1 0x28c3d5400f801e) (w 0x47c05686bc849b 0x1af61d588ee823f 0x1bea3d0c52f1005 0x2ab42fc47a9824e)) (q (w 0xe8c36b8059198e 0xc8c19086fb13aa 0x1eae1dc844a8647 0x1fac163836b0df5) (w 0xbec3e880c705ea 0x6ac3d346fb8e3e 0x201c164850708b2 0x9f404887eb063a)))) (q (q (w 0xc942568a8f05ea 0x23fa38fc2fb0fa2 0x1fac16487170f06 0x1a8c31e85d905ea) (w 0xc9c38f82310aa6 0x77c12f83251016 0xc8c40482fb0fa2 0xe9a38fc7a1101e)) (w 0x7d400787850266 0x14445d1821b03e6 0x7fc16086468f0b 0x1e9e1458315057a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,1080962878159519856),(7,9187564043225642967215),(11,14362787926),(14,284361177711570094190534982157241524557111771856691234),(17,118761685926023),(19,82209870535548805966864391),(20,693282995252667918627511648273),(21,1425454),(23,309514329630174497402702397472),(27,36558191914900458220800452084559372427),(28,121510666362994),(29,1135026959375114318),(31,972895730301067431),(32,139104395567159),(34,24846642961728461963374781705068414590916109647878),(35,9335174026812368273522),(37,767611684168065468537604784168),(38,1139543211574140983),(40,76473745654662473360932978),(41,7890565457472423925014783756255249),(42,614091105937131996633853861981),(43,19647258389713345988214801),(45,86871082655759),(50,1582191371073917348503010435743750),(53,86871284777103),(56,136904768463029),(58,8117414166479464726673),(59,9335174025161289031864),(62,8892398125847945208020),(65,1017933924591100018),(66,2028471242300489109506482273075206),(67,916177787583101432530488442964),(69,123707273224246),(72,8338914727845095194738),(73,128658296979510),(77,9335174027361318961352),(78,37783211944481459865616416),(87,75264524660127114651353202),(88,118477903405421912725274630),(92,15101255704),(93,8855405529915917942896),(94,9335137992516784808050),(95,2535600816706162261670368614023197),(103,36574286156377732552253472),(108,9335174030111171895410),(110,76171514199764864320847987),(112,542278794823679445675146977338),(113,986374640459890766),(114,986406528108871734),(117,126456051654710),(119,9335137998015349612658),(121,9150449853955188408377),(126,7626953570371634206016490371997718),(129,1121525515335147634),(131,9150593985088197378198),(137,123155906789409),(138,72846451641947976275509362),(141,12214255649),(142,7121289984850552684678),(143,26296534919090934823247901),(148,86871082803233),(149,1585320401054195729),(153,127008157278374),(154,1581080),(155,711654509138894875),(156,8080493622092751953943),(157,8560329705972519321768),(158,123158188392481),(162,123158187483160),(170,1121528813467697312),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,9298240006262598221958),(181,99515601338502),(184,128658297323616),(186,96722920790031218923503648),(187,1135012671697158205),(188,194620672491619),(190,12482723887),(192,10847144907794660253702),(193,1121523314097250473),(194,1116994968142667834),(199,819750800968704134),(200,1139543212648267893),(203,5050924178894372086485868834422816),(206,1139547611097399374),(207,75264524664630714949877934),(211,127006882013353),(212,136905573990569),(214,15704997946),(215,10994736874783114616842),(217,4192877687674215211631825992392432482469347382),(219,1062978718233223343),(222,56221766037669437796352171),(223,9187564043224904753297),(226,1414190210337841178),(228,136352328237113),(232,1058470170803470504),(234,1693481561116835896),(235,117655328268377),(236,1139547609687761010),(237,136355549880488),(238,37783396492984790827851801),(240,6369444173129812637842476311650351),(248,36574175444400187866800160),(251,123158188490785),(253,1581135),(259,29319698144469982288011286),(260,1966310),(264,2271877482961575959456478019256354),(265,2271877479334687806636249575604240),(268,74960485185573314617942080),(270,623996740063656284287564177478),(272,139104932995265),(281,14564114486),(282,11289920813158069854226),(283,11289920815357093109778),(284,100617462112370),(285,1117021365481447511),(286,99517816004722),(287,117654254461006),(288,100617327632498),(289,123159664336974),(290,837769598330101906),(291,138554572243023),(292,1139547610493149365),(294,11437526309087280939033),(295,9187577556224219463794),(296,37783212025555599678210098),(297,8302021236950171861131),(299,1139547609688113266),(301,544759813944144032382082695302),(302,123709554925713),(305,1139547609687883890),(310,9187577559522083528914),(311,1085491215857999887),(312,1139543211977138336),(313,5050916748228279694518374927654944),(314,120960977616923),(316,1058472919313989746),(318,1017931727581429874),(322,123617129618052973334986786),(323,614076294640027436117242904608),(326,12617964804669589348383),(328,11806208973589042167833),(330,11806461178465904492561),(332,2028466290842674116885172300431366),(333,1139547609419407541),(334,117651435413527),(335,1121521114201645228),(336,1008905284121591904),(337,1121528811319795827),(339,626472924403049035414726246582),(346,623996741871657927175801028654),(347,26296202859679909463449614),(348,9298276029017134923869),(350,11806461178467179749408),(351,139104597278893),(357,11585073224685896048666),(361,1135043453391888462),(363,1139543212648104124),(365,1058472917166080071),(366,9335137963375833579550),(367,15704399896),(368,1058472916428152946),(369,1139535513248047272),(370,995413179554685074),(373,1302641),(375,623997044324473749823011897524),(389,127008761258150),(390,123709487816849),(391,11806479192865622130736),(396,1540340479806816278),(398,14228750536),(399,14564360395),(401,8892343996879368282143),(404,542278793642921171429886263318),(405,29319808829428677921341469),(406,14794739153262386675778),(409,139103322218696),(411,1013430877135569050),(412,1139531116678127770),(413,139103053766856),(415,3579060206902842753046),(417,8301872602766084071478),(418,123709622509772),(423,126458334470354),(424,16644915320),(426,117269494288334069109948482),(431,1058472916629209118),(434,9187577550176570228920),(436,7084400993155331350672),(437,2398346975798534291481),(438,15503794342),(440,1053963273782313099),(444,70730278001254219290083443),(445,972895731240755350),(450,2398324453952576544793),(451,117659959279639),(454,8523409193480435769459),(455,1040450275608019079),(460,7933050323380293140618),(466,16643981359),(470,9335174018015335997554),(474,7505328435577908255056601729613842),(475,846853145309220564801958363154),(477,118211795902578),(478,120410819158130),(479,16175079636),(480,117112149532786),(481,120410953375858),(483,118211661160562),(484,120410684416114),(486,136904298930380),(487,121510196109427),(488,136354476007629),(489,1581169),(490,9335174030110903435477),(493,131953609793590),(498,1139539913106628796),(499,76171477279255118197964914),(500,9187564043225508806832),(506,15827824379233628250182),(511,73752592532275843088703636),(519,122408203798455938494070850),(520,123314123386405015691821122),(523,72844901912760708811284618),(531,76473229073770815925461207),(534,11843327642267988451354),(535,76171514199764863985320051),(536,12618009843414642122777),(537,1080925486911315991),(539,9003029041347177382002),(540,1932094823784398874),(542,27506087995559712257204238),(543,136903762043084),(544,810742502202261534),(551,990912328101421083),(552,7748470262960195641433),(565,1139543212648243404),(568,1085491220020125856),(569,121510733349021),(571,9298240006267967611082),(573,139103657795805),(574,1810649),(576,29319845736435318991872026),(578,1139527816330846322),(579,76473708734155476956676211),(580,120960977133715),(581,1139547611298889960),(582,136905372737753),(583,986407080079573106),(584,9335156015162772258989),(585,74962256311735308865028210),(587,1058472920589443186),(591,36574286124867380446691360),(592,1139534415347245171),(597,15705333875),(598,129208120270962),(599,986406529988247702),(600,15436898419),(601,1062974317032202355),(606,139103053611165),(607,1139531116342476954),(608,8523382168583801094294),(609,134702188298408),(612,8671010165468786425970),(621,26297162157928485549760526),(622,13282160193960348811304),(628,127558852821206),(630,1085494518957547689),(631,76473745650164369412382834),(632,15101231249),(633,1117024664621220008),(639,36574286124867380379582496),(641,995413729243398294),(643,129207784546474),(644,8080538682834816122944),(646,986406526230118514),(647,14905473674646081077292),(649,1085496717980942541),(653,71032730754029767500349595),(655,9335137998562219237521),(656,596758131850864843796493434994),(657,1135039063399170220),(659,131956831862838),(661,98967590625448),(664,1425515),(666,986399382491603098),(668,14905473672996545216558),(671,37783101264017565484982304),(672,36574175444400737622622240),(673,8892389117548709028058),(674,1139547610761887925),(676,71032915289033846801662066),(682,134705409843314),(683,37783396492986989851140125),(684,9187537010630480781426),(685,134155586912370),(686,134155586650226),(687,134154512908402),(688,124258908258418),(692,1032479775902164654429017956383),(695,36272091640008663909163026),(696,69823546729544850863652978),(697,123709890977992),(698,139104933027954),(699,136905641074802),(700,1121525514999603314),(701,139104664330354),(702,1139531664151781490),(703,76171477279255118063509618),(707,9335137989766931775669),(708,9150688572223633391731),(709,9150688560678224183411),(710,1135041810500321395),(711,9298276030114096889970),(713,4464634540575601393696),(718,123155906691105),(720,123709890822301),(723,1116998272918601785),(726,8670987639222433071242),(731,1139543211977146528),(732,1121530463808970977),(733,16174973073),(734,1139544860841803964),(737,1013430323420307610),(738,14351864145614343323654),(739,13651153631026661179442),(740,14499438098204019736582),(741,14647012050793696149510),(742,14315123789751604543522),(743,14942159955973048975366),(744,15089733908562725388294),(745,67964488909673283996701188193312374818),(746,3449143),(747,3514655),(748,3547451),(749,16107913306),(751,837768498281513018),(752,3481873),(753,8043618172539943247899),(756,113643491624268673533354039),(757,7870367244415686452791706793541649),(758,3449113),(759,3547417),(760,3416349),(761,3383583),(765,9150593972441799458873),(766,3547423),(767,14499591230488700059682),(768,277331515939638287204440408098),(769,98967926169768),(770,549957784193497929607120731413282958934050),(771,2398324453952106733582),(772,10884029392041627942946),(776,3383599),(777,37781108803955435071840278),(778,3186995),(780,19647221536763092773609498),(781,3383607),(783,68312278770055771986509938),(785,3547447),(786,132506252452059),(787,3416379),(791,13872496542762679066649),(792,1035926881885814886),(798,3547457),(799,14647165200672710262850),(800,9187564045425672847533),(801,75264635322574959376261330),(802,14942313105852063088706),(803,1139543212648005808),(804,9335174030111171772494),(805,15052993570294320398402),(806,98967590600871),(807,3383631),(808,1085496717980950733),(809,3481935),(810,3187027),(812,1080944184179867760),(814,284753715345052498618726211606),(816,3449175),(817,819754099772031030),(818,3514711),(820,9335137985368885264541),(821,1121523865665241272),(822,7708108006276379231926934898696224),(823,132506252419287),(824,123158188507169),(826,702641815480746012),(830,3514721),(831,136904298438801),(833,1116991675178483832),(838,66499000698567076326113426),(839,9335174030110500823154),(840,122408351372412926619615298),(841,111838699131638170830815282),(842,3579064710499651502097),(843,3579060201952221806617),(844,623993417178057513059625566343),(845,6937292252650342671580691286982687),(846,3416435),(847,3449203),(850,297140974714950986839901093940),(851,792727004046802990),(852,105563720744993),(854,1080987620124303517),(855,12618117929806504124441),(858,1085491219953016992),(859,76171514199764863649734771),(861,9298280541963484373107),(862,1139547606868705363),(866,27808651527870649867649046),(867,1017933926738837618),(868,85771571175457),(869,94905288935630121780789279),(871,1966254),(877,117570471175457090184601610),(881,16926990787607296603275286),(883,2398324455051618361358),(886,9335174027361251942514),(888,819734300642762767),(889,1116971880478400527),(893,788215701193547807),(895,1121528813869989997),(898,67703092876674571866161166),(902,1058472920589369458),(906,86871888756769),(907,11806479192865622130720),(911,40047679142006146216458617374290214943),(913,75264155635162102235725938),(915,9187564043223227007144),(916,810742502202245148),(920,9187564042676491444338),(924,11806208973589243494429),(925,1013431426891849943),(931,14362001441),(934,1139540462795399282),(935,8486367051903113371681),(936,128655813328926),(938,76473561187229983072297136),(941,9187523502581048852648),(942,1121528813467689120),(944,819735405792378934),(946,837756402579759239),(947,864771402066083904),(949,80273610948686),(950,132506923581645),(951,76473708761182572748939379),(953,1917121),(955,8634089656823047585906),(957,14362820694),(959,9187577556224555032690),(961,427413762655321143917864083924467887513646),(962,76473745654670720973406383),(963,9187537018878160076914),(965,124259646742642),(967,1134987379708313724),(968,1139543211977171104),(969,1080987070233444441),(970,12281446446),(972,16107987058),(973,132506252451997),(974,990912325082046578),(975,14020088512500852293692),(976,876611),(977,10551929453568162258958),(978,972895729294139506),(979,792358098593123057195991621664),(980,53330810511391),(981,990912328974901402),(982,8117553798412569755763),(983,3579064702804748009504),(988,10551929459065653248025),(996,616567892931486949886678958248),(1002,9150593984536695742522),(1010,105563720106017),(1015,12987070831177367224352),(1018,864790096045736000),(1035,1139547609620979900),(1043,12987052816778924843040),(1047,15436611648),(1048,9298280537015010918515),(1051,16175079629),(1053,9335169526510470668403),(1054,9150404801458388541468),(1055,9298167937122211668057),(1060,15705260122),(1066,309512515282083774287235506190),(1070,106690950599804599530684447),(1076,19647221500728248306376718),(1081,1040455773099180166),(1083,1917158),(1084,138554170458236),(1087,105562780213279),(1092,86446239720557494717898774),(1095,8670987648570161209459),(1096,777502511240898437642916806682),(1100,16108011694),(1101,2629919),(1102,8892168412026620747834),(1103,1117024664016519257),(1104,10551947470165694996502),(1105,9335137998015349399721),(1106,1292568830941724704),(1107,3449209),(1109,616564568016476080483823935602),(1110,1121523315976626377),(1111,1058473471284658290),(1112,3088737),(1113,10551803340134145040398),(1114,4464634536726706454560),(1115,76171182131349938308202610),(1116,2892063),(1117,13909362977973501091862),(1118,3383611),(1119,1044962121573015718),(1120,119861197480051),(1122,1053908840372510809),(1124,9298280541962477576307),(1125,8855419025868775497821),(1126,86441553801713007995387935),(1127,708131022280062442320593084447),(1128,8855301932278463569979),(1129,16108011627),(1130,10551947470165694996494),(1131,842271545871089778),(1132,11437526296992653131814),(1134,67705675465906176311640078),(1135,124259109585010),(1137,2629947),(1138,309514328670813196232205615135),(1141,4237311749011185027091816076414821594164592668),(1142,1044962122311065775),(1143,1139547609016713330),(1144,19647258394216945615552526),(1145,38386042735230309766337391595998986354),(1147,12952387614),(1149,1531950),(1150,176478126571552),(1151,11806479192865622065184),(1152,1013409982253522998),(1154,3383643),(1155,240186967199484584104573526038),(1156,1884334),(1157,37781108803955435071840270),(1158,1589806406616612896),(1160,36574286156372784414244886),(1161,7084346957107501006992),(1162,2629943),(1163,277330306866150144393750085666),(1164,86441406191729420733243409),(1165,2810167),(1166,1884319),(1169,26599578080272879938953242),(1170,3383639),(1171,8560329705972183711912),(1172,26296202859679909463449626),(1175,9150593984536427307062),(1177,3416445),(1178,14315123807345938333762),(1180,16107421726),(1181,12885827648),(1182,16107700288),(1184,986407080079843475),(1185,113643639274792352479641625),(1186,1139547610090455154),(1187,1062978720179241074),(1189,3416411),(1190,1139547610493419634),(1192,1085494517078286505),(1193,1040455773166362759),(1195,15436333086),(1196,15704768542),(1198,12765709898993713274909),(1199,12885426223),(1200,12886327360),(1201,19647110820264355939139598),(1202,8670983144970533838963),(1203,188022327369750),(1204,16107962464),(1205,8486340030308973068315),(1206,9150670557827942441133),(1207,16108044462),(1208,15705358519),(1210,128657894260832),(1211,129206173802669),(1212,1425487),(1213,12765664863547799822362),(1214,3383667),(1215,5050916748228279694518374927663136),(1216,1053962723422060682),(1217,7084382987553988771984),(1218,37783211994006760236449824),(1219,37783211921949166198521888),(1220,7084369466306188484638),(1221,3039543),(1222,16107651130),(1223,284752505349182113926925770781),(1224,9298275992726473170974),(1225,9150639008432972570679),(1226,1008911880251097121),(1228,8671010164368401842290),(1230,235851754438688),(1231,6863008486290155315225),(1232,129207784136843),(1233,8892393616199057277072),(1234,9187564043225575850098),(1235,1139543212648317098),(1236,66525688438839),(1237,277331515939597768003812868140),(1238,1139544862318485724),(1240,13651108582383788974135),(1241,1044962120432017543),(1242,2398346971400487747601),(1243,139104060407989),(1244,11585073225236054728730),(1245,1139543212648366256),(1246,12765664862997775466522),(1247,1916952),(1248,1035946125889290374),(1250,1058469622188712090),(1251,837701420219359255),(1252,8338896712343852466290),(1254,981904029939548275),(1256,118211594494102),(1257,120410617782426),(1258,123698749366295),(1260,7084401006900703273116),(1264,1121528813870399702),(1265,1139543211641249949),(1267,13872496542762007986201),(1268,1139534415481421978),(1269,1139547609688113333),(1270,9298280537014675341427),(1271,131953878229050),(1272,123709823721632),(1273,8043618171432042995739),(1274,1670883296013762582),(1275,119311374540934),(1277,8296213655892576140887563882840074),(1278,1017933926604423282),(1279,1013430326775750810),(1280,1139544861244612796),(1281,9297870661063897899023),(1282,3579078226246335963158),(1283,10551929440923711389721),(1285,10551893412126692392977),(1286,309504657042854804172140847118),(1287,1099007517198532722),(1288,1292566082363932698),(1289,1121520016703504534),(1290,1053963273782313164),(1291,16926990841650492131688462),(1293,36574286084320138514333728),(1294,20771215915288153484462613428554760226),(1295,12618090910408166268950),(1296,29319661214943689786515481),(1297,157786428866592),(1298,3579064684661128249358),(1299,120406858768467),(1300,10551803340134145040406),(1303,131956831895610),(1304,309521584070535900715876286496),(1305,29319845736440270149648410),(1306,1139539913509396685),(1307,10551929453568162258970),(1308,777492843671939859775008243771),(1309,284752808613717738307371589654),(1310,16926990841650492131721238),(1311,26599578134303431016497166),(1312,3579064684661128249366),(1313,6899375048331557519377),(1314,1085494518957400233),(1315,1139543212648267957),(1316,10604134430),(1317,9335169523761758765171),(1318,12617969311018801094687),(1319,1139544862318362829),(1321,11678236702),(1322,284753715345052483775252078606),(1323,1121530463809020120),(1324,1080925487582421023),(1325,1040450275608092807),(1326,11437373169657520111647),(1328,76170370253843043344187423),(1329,8671014676764995158130),(1330,1062978720179503218),(1331,2515308503280075497729613917339700),(1332,837756402579128347),(1335,129758144512218),(1336,132503030800430),(1338,1121523315976634537),(1339,15033172015),(1340,1139544861982810317),(1341,1121523315976364201),(1342,1121520564311597170),(1343,8043744298621432561863),(1344,29319845736435318991872029),(1345,1121530463808970968),(1346,8855274888140710928435),(1347,9150666030035837517881),(1348,86446092128651529427345422),(1349,11806461196059701379097),(1350,1139547610761887858),(1351,8892389116448459006066),(1352,1711502556964552764),(1353,1058466873409683661),(1355,1139547609419415733),(1356,9187514500331140169928),(1357,9187514494833447813320),(1358,1040450275608289415),(1359,3514715),(1361,11437373169657520209951),(1362,1139534962821079154),(1363,9150666051479267508390),(1364,1062978719844090060),(1365,1139540463198052466),(1369,8523377665534265466995),(1373,1966314),(1374,1121523315238314134),(1376,1040449725516537879),(1377,9187564043226247241842),(1378,1292568831210225696),(1379,12802603403636021887036),(1380,76171182131347190468673708),(1381,284744042757759830836367278102),(1382,1139544860908806301),(1383,708168201471382084932696539167),(1385,42884644724759),(1386,8707921672960638042284),(1390,8338910223695174844530),(1392,1085494518957662409),(1394,16926990841650492131713038),(1395,104576695600647841765384221),(1397,1139534964968824946),(1399,1044962120432017577),(1401,981886983951990811),(1402,1058466873409265803),(1403,1058466873409249419),(1404,76169189644259062029639758),(1405,1139539913106604205),(1406,9335169526510873321587),(1409,138555176853619),(1410,235851754471456),(1411,1139534415279661201),(1412,1139539913509404845),(1413,116009685147786),(1414,15704965174),(1415,1116992769119412278),(1416,105557411676206),(1417,1058472919582457970),(1418,14020088505352482938909),(1419,123615100291544634567647238),(1420,11806479223652350337056),(1421,37782289463144991374442527),(1423,114852565094406981922807837),(1424,131954280882240),(1425,1017931725836279922),(1426,15436529718),(1427,708156714351824009264122552334),(1429,8855301948774091194429),(1431,1044962122311000233),(1432,139102986346675),(1433,1441255788969918496),(1434,309521584070535900715809177632),(1435,126035128903319903525101618),(1436,120960977551507),(1437,16644882552),(1440,5050894460773731803735194545209366),(1442,9298240006267967209642),(1443,123158927048848),(1444,19647258443765338347929626),(1445,1499249),(1446,76473561092630749182853276),(1447,8338874179505261527154),(1448,1116979575516766238),(1450,8523413684433464967302),(1451,11437499272096353927190),(1453,1139543212648112304),(1455,16912736380),(1456,1139534415279677597),(1458,11437499272096421175334),(1459,1139543212648317146),(1460,128107534688406),(1461,1040450275608436886),(1462,96718677547955175890878481),(1463,1121528813870399654),(1464,8855274911783164182555),(1465,136355548954703),(1466,1085496717980573866),(1467,9335169526508390031475),(1468,119860459298963),(1469,1099002568590942322),(1470,1058473471284396146),(1472,131956428505167),(1473,1139539913509036205),(1474,1581102),(1475,1139547610761625714),(1476,9335174030110903509208),(1478,124806650757288),(1479,100060792872983),(1480,1085496717980590253),(1483,9298239943588489093232),(1484,15034130576),(1485,96718677800160054364004384),(1486,8855419042361449373723),(1487,1008926727483818098),(1488,16175079625),(1489,1121528814205984944),(1490,9335174030110903435433),(1492,10603585566),(1494,9150566931049000927325),(1496,176478126538784),(1497,1139547610493157490),(1499,1139544862318485692),(1501,1121523315976298665),(1503,9187537021625127215218),(1504,131956630470770),(1506,626472622171535567917967384691),(1508,1040418382992457758),(1509,11437499272096421175318),(1512,98967590600782),(1514,215421213946476432188386779150),(1516,75264524642109965081100456),(1517,15436824666),(1518,1017931725567844466),(1519,11806208974138932191257),(1520,777516413555760094553181634604),(1521,13282160193960348950568),(1522,2398328957001978265617),(1523,1916975),(1526,1884207),(1528,708167595791306957863470358560),(1529,123315045737123898500644930),(1530,1058470171944280203),(1531,1585333595798052896),(1532,10847144909444330348550),(1533,75264303281175584350568562),(1535,16913399932),(1536,837769598262911122),(1537,284752808613717738307371589657),(1538,36574286205931623916429337),(1539,1418650926796947470),(1540,8560329705972183736494),(1541,4612122900030191558685),(1542,1085496717511073962),(1544,16980484143),(1545,1966127),(1546,1121530463808970936),(1547,309521584070553915114050027549),(1548,792729752825061391),(1549,1855580357618270240),(1550,626472622171607639805522198643),(1551,1062978719373934731),(1552,37782510941152621719928854),(1553,1139509673315147823),(1554,8855419025868774957083),(1555,9335137998015349260457),(1557,86742604520875811462660118),(1558,15436562490),(1559,86742825904327641916506138),(1560,309519768837001462063827255318),(1561,1121528813870317752),(1562,8043744286519219970071),(1563,1053963273782337650),(1564,990912328974811250),(1566,864776895597092923),(1567,9335137998015349252265),(1568,111829881506892948957519927),(1569,9298212975316300472413),(1571,1121522765482598514),(1574,8855148809891133005857),(1575,1080969471202172961),(1576,1000285777286429109445917474850),(1577,136345952133198),(1578,1135043453861503065),(1579,1134992874514653262),(1580,1035951066443358295),(1581,12987485177736650776608),(1582,76473450479738993033724076),(1584,9298140900131283918875),(1585,15705309280),(1586,1080981565830078553),(1587,16644964472),(1588,1121528813870227632),(1589,11843327641718031310870),(1590,11585046203638290464813),(1591,1884353),(1592,8043618171438351753274),(1594,9150666047630171045977),(1595,1080950782457413665),(1597,15436873824),(1598,16913318012),(1599,1035907084434268175),(1600,128658297012282),(1601,4543735176413940246811616043212814),(1602,8486484127351483146333),(1603,237501021880352),(1604,97024930938033243708383254),(1605,9335110967620351402099),(1606,11584825526706189361181),(1608,15436537880),(1609,136355549855864),(1610,981871590654828571),(1611,309521584070553915114385768480),(1612,309512515282083774287235506198),(1613,10469908508),(1614,8117553800061971415155),(1615,16108011703),(1616,16107618358),(1617,1139531116342124698),(1618,9335169515515353694236),(1621,1499182),(1623,76473450479738993235148974),(1624,1884184),(1625,1302574),(1626,7084401006901038776476),(1627,16913350780),(1630,1013431426622922866),(1631,8560329700476840386743),(1632,8892371093803612315831),(1633,990912328639283339),(1634,66499000725604620498813086),(1637,66526426882126),(1639,616566985868164852638690050230),(1642,11879669806),(1643,15705047104),(1644,1966104),(1647,27808651527885493341773846),(1652,8634085138376321482785),(1653,1080925489729904671),(1654,15975443353523980730400),(1656,1053947873035296801),(1657,1917102),(1658,1917087),(1660,66525688504377),(1661,136344676868153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0425e8191019d 0x151c3238b5b09b2 0x26c44a341918a22 0x18cc4be819103e6) (w 0x1fac3c288130f4e 0x1c7c40a851105ea 0xc9419382fb0fa2 0x1bec19187a1101e)) (q (w 0xc9419389b083e7 0x27f42dd43278fa2 0x23344038327095a 0x28dc06282fb0fa2) (w 0x1642fe869d0dae 0x259c26d86670cbe 0x1ea40f98805015a 0xc9419083231012))) (q (q (w 0x7ce40187a1101e 0x1522190c5371005 0x19445bd831d07da 0x1e5a191c4ad151e) (w 0x7ce0f983258642 0x7cc3a183030649 0x7cc299880c83e7 0x14a440141f39006)) (q (w 0x2420f9c1f31022 0x1ed2192c4ad05f6 0x2ba0f9c1f305fe 0x293c21f40af822a) (w 0x19b208ac57504ae 0xb1c646432798b6 0xdbc1cc844a89b7 0xc840f987968733)))) (q (q (q (w 0x744283837683e7 0x15845a782550576 0xc45781a30ab6 0x9e40c684ad000a) (w 0x15642a1849284ab 0x22bc256833111be 0xc741cb84928643 0x95419083cb1332)) (q (w 0x9e40c68003000a 0x151e1c1831c84ab 0x93c27287870aee 0x22bc0d184ad04aa) (w 0xc7212ac279031a 0x7e413e850706c6 0x2d54457827905f6 0xf2a2a4c255095a))) (q (q (w 0xddc0048b4f0642 0xbec0fc8b130a0e 0x9542568b5504f2 0x9dc2b043218a92) (w 0x237a2a4c279095a 0xc8413c84ad04ee 0x9dc01f83ca84ef 0x12b4283870d0a92)) (q (w 0xfe004832104f2 0x1f4279832f116d 0x8e453e8aa511be 0xfc0218a6503a2) (w 0x9e445781a3095a 0xddc2d6403f8642 0x12b4279832f05f2 0xc840c488af0346))))) (q (q (q (q (w 0x1e1a03ec03f04f2 0x68c25684e50a8e 0x6242a1807c8313 0x1f64578279095a) (w 0x1f446f824102ad 0x9e412a8321007e 0xd6c18e403f895a 0xfc256850700fb)) (q (w 0x15dc3bf85a28313 0x12b40c485070e1a 0x5b42798a628347 0xeec53f42398a46) (w 0xcc401f85071626 0x1eda12ac4ad0312 0x9bc29b85a7142e 0xbf404c811906be))) (q (q (w 0xad4202847105e2 0x138c597834d169e 0x2dd42618699148a 0xfc283870d128e) (w 0x237c114878b0662 0x15fc256855b0312 0x2d3a13bc1a304aa 0x2a9c279827b0276)) (q (w 0x148c11c816d080a 0x141c386894704ee 0x12b40c488df0662 0x2c4c5bc82550346) (w 0xbb209dc4ad0a0e 0x129c18b82b30d5a 0x14642bd85bf1662 0x237c3c5813b134e)))) (q (q (q (w 0x251c283870d0312 0x15ec5a6413b895a 0xea418e8b070296 0x6262538b3106b6) (w 0x1e2c2da8039086d 0x4ec25682bb0312 0xfc28b870d0a22 0x62446f807c8313)) (q (w 0x29bc01f84ad0a2e 0x12b4537403f895a 0x148415d827c8313 0xcc419a88df116e) (w 0x62427e803f095a 0xe2c18e41a38276 0x22da11cc1a30312 0x13f401f832f077e))) (q (q (w 0x8e40d1813b0312 0x4ee272875a807f 0x62602e80d50219 0x42a08ac0390229) (w 0x229408641a3958a 0x165c2b389168473 0xf1425742558b32 0x9ee1dc831c84ef)) (q (w 0x3c62268b3901e1 0x140a13ec3c702b1 0x284408542b384f6 0x1b540918740856b) (w 0xad215dc1290df2 0x267c37b431781ae 0x1a0431e802f062a 0x1154533402f8fde)))))) (q (q (q (q (q (w 0x163a190c1f308ae 0x28d438644af895a 0x2daa261c4ad091e 0x9f2271c31d0e1a) (w 0x10c1e88405071e 0x145c53286ed0a0e 0x2bac27184c3007e 0x144c249427d895a)) (q (w 0x166c12743d1895a 0x10240c683c307a2 0x266438688af04f2 0x12b4001838f0696) (w 0xf1c4e483e68007 0x1f8a0c6c4ad0012 0x1fec3e3888b1736 0xeec20243d1911a))) (q (q (w 0x29921ddc70d09c6 0x6340ac80430716 0x12b41dd85070006 0x29ec53e800a8087) (w 0x15e45fd4493895a 0x124c5aa8b4f07fa 0xdcc0dc81b50376 0xeec28380030012)) (q (w 0x6d613e8043095a 0x7e40c7816d0379 0x22ac2b08b7d047a 0x5641e38b2317ba) (w 0x141c0018043036a 0x10e13e84ad0776 0x12720c7cc591069 0x2e644f641b58826)))) (q (q (q (w 0x2fe23280be8377 0x6f624e885d1271 0x22fa0bac1750ff5 0x3140d1427d96d2) (w 0xd2c13c43738502 0x143a001c0030042 0xdf401981cb0b9e 0x3dc2d98081002a)) (q (w 0x24cc085895d0876 0x18d42f989050be2 0xce0f9845f0c66 0x2063fd8b2b06d5) (w 0x1c2c07bc75305ea 0x3b406f80e7018a 0x3b636782ff0f8e 0x216c1478127093d))) (q (q (w 0x102c215873b1116 0x11bc42d41cb88a6 0xdf63a98c77024e 0xc740e585710411) (w 0x1c2c2af856307da 0x1434059808d0ea6 0xf24076844b13a6 0x10ee6098cb28777)) (q (w 0x1d4a232c85d1049 0x319424c84650876 0xf24076844b08a6 0x216c3e383bb1072) (w 0x24cc548855e88cb 0x28a430985f50452 0xa92249c2d1015a 0x168c0d4823d05ee))))) (q (q (q (q (w 0xc0c0ba423d8abe 0x16c4361863d05ee 0x1d4c1cf823d0ac6 0x1cbc44682d10926) (w 0x11bc4f483cd0ae6 0x112c22989d308ca 0x20e43f183c901da 0x8220bac7c70776)) (q (w 0xd6c1b18981115e 0x3b422580090ae6 0xbdc627423d8792 0x8f60ba823d10b6) (w 0x5d411e837d0e15 0x5d61e480ed0896 0xfe42cc84cb0039 0x249449988a7049a))) (q (q (w 0x21742b5856d0c46 0x1a0433b86790cf6 0xdf4147882709fe 0x2b4229886b0f02) (w 0x223438581f30ea6 0xf24076844b1946 0x216c41c888b0fc6 0x209a00ec3bb18ea)) (q (w 0x1cbc63b8a291172 0x112c229885b003a 0x222c3f183c901da 0xeec41c8753015a) (w 0x31dc249888c803b 0x114c23789e90e5e 0x112c00e87530fc6 0xeec41c83c901da)))) (q (q (q (w 0x763e381750876 0x7404182ff1781 0x158417d8bc0803b 0x2400e88d70792) (w 0x2884385401d800a 0x20e42d812d1072 0x1f8a0bac53711f5 0x2e5c445423d85f2)) (q (w 0x27c0928c30849b 0x2dc407b42a58512 0x5d60ba882485a3 0x32aa1adcc1311f5) (w 0xeee412837d8a6e 0x1b9a1fccc131955 0x51c3fd86e500b2 0x8c441285c30292))) (q (q (w 0x3dc01544658f8e 0x1c2c2328b710a6e 0x209407683bb0f8e 0x1d4c00e81750fc6) (w 0xbcc0de87c681ef 0x20c3c981270ff6 0x20e43a988250e16 0x3de07b808390b6)) (q (w 0x100c215824d0395 0xb446518473068e 0x130405d870b0f8e 0x824609802b0896) (w 0x3b400480f7078a 0x763a98175003a 0x9e0f980270089 0x72022cc6b0e71))))))) (q (q (q (q (q (q (w 0xfc44c401d8876 0x2cc02140bb92de 0x3de186883881db 0x6f615e889b0f45) (w 0x72e104803f1575 0x72a126c2f50175 0x29643a942d1803a 0x1fec164823c8777)) (q (w 0x2c6c655423d85e6 0x8c40db87e288cb 0x14bc572802b1102 0xe2c41280590a6e) (w 0x108c445828f063e 0x6de0918429068a 0x6dc253838d0411 0x1b941fc87c705a2))) (q (q (w 0x6de21d87530e16 0x114c66f81750fc5 0x48c1fc87c713aa 0x10ec3a9870b0dca) (w 0xb440db8839075e 0x20920bac01d1096 0x129c2058a5500b2 0x48c0db883902ea)) (q (w 0xb4400e884b0dca 0x5d621d87530e16 0x1d4c503835b1739 0x741788b9c836f) (w 0x20921adc43b0ea6 0xd6c08889bd0722 0x252c0db81250ff6 0x287c333865f0bfa)))) (q (q (q (w 0x10ec3a989d50816 0xb4438583f90f8e 0x5d412e801d1096 0x2b2a07bc17501ee) (w 0x1b920bac7e3173a 0xa240ba81471486 0x46438581490ff6 0xfe43e389d501ee)) (q (w 0x7421d875305a2 0xbd446889b881ef 0x3dc61282fb0fc6 0x189c00e843b0ea6) (w 0x3dc612810b0bea 0x1b3c21d8753003a 0x275421d80f718ee 0x1f1a0dbc43b0ea6))) (q (q (w 0x68a0dbc1b707f2 0xbec040425d815a 0x309405d82ff0f8e 0x743a9824d0e16) (w 0x20621d80f7036e 0x1fec3e38a8704b9 0x25142678bb28177 0x8f444640f789de)) (q (w 0x17642b782ac836f 0x274519868107ae 0x22340db84590fde 0x164417c87e311de) (w 0x97c00e884b00f2 0xbcc3fd812d0482 0x20442d843b0ea6 0x1e63d2840b078e))))) (q (q (q (q (w 0x327c24b82ff12dd 0x2d43d28079020e 0xc8203cc081078e 0x279c34b859906a6) (w 0x229c435888b052e 0x19dc3f784990bee 0x4b441c87b90be6 0xa7c07b827e813b)) (q (w 0x23bc0ec8945011e 0xbe43f18291013a 0x12643f78453111a 0x1ee42f986330cee) (w 0x1c2c03c88390f26 0xbcc12087fb025a 0x10ec3a9801d1096 0x1af203cc08110b6))) (q (q (w 0x1f8c1568a4d0452 0x95c56682c10816 0x1164446857504c6 0x189c42584531196) (w 0x23e2fb86610bea 0x19dc04787930931 0x20e442d8a370be6 0x20442d801d19d6)) (q (w 0x10ec3a980790f8e 0x49c0568a40811f 0x20e40478c750e16 0x20442d843b0ea6) (w 0x2902047c0790f8e 0x1d4c040885b0866 0x33ac03c87c70876 0x20442d843b0ea6)))) (q (q (q (w 0x308204ec081113e 0x23bc385888d024e 0x102c2028099011a 0x216c21d87531096) (w 0x7404783c70102 0xdac3fd408d813a 0x223413182c105ce 0x19dc24c87ef08a6)) (q (w 0x42c50285f30e5e 0x2343858127013e 0x212c03c87c7013a 0x216c21d8753003a) (w 0x7cc20740798102 0x2360f985ca8103 0x173a000c1f30001 0x7cc2e8408f83e6))) (q (q (w 0x2d60f989fa813b 0xcb207bc1f30c7d 0x7cc322410783e6 0x7660f98934836f) (w 0x171211ec1f30c95 0x7cc2e4424183e6 0x95e0f986a4849b 0x26aa12ec1f3162d)) (q (w 0x7cc348426383e6 0xa460f98bf284ff 0x1042168c1f30db5 0x7cc03242e783e6) (w 0x14e0f9805280cb 0xd5217dc1f31439 0x7cc475432183e6 0xcb607a89f283e7)))))) (q (q (q (q (q (w 0x109a1a9c1050bc5 0x48454043558e76 0xd6e3cd81548243 0xda1c5c1271441) (w 0x327435b40378012 0xf1e35d8391888e 0x188c18882670f65 0xf5e1fd86670c7a)) (q (w 0x112a207c05d0139 0xd2c4d944118786 0x3f614580fc884f 0x6ea0a0c1410f5d) (w 0x14dc41541bb89be 0x25ac2998a688867 0x20bc6168b490927 0xaac01a82ac892f))) (q (q (w 0xeee1dd87fa806b 0x3134216c42d0625 0x1f8c3fd8b2b16e2 0xa2404f81748983) (w 0x289c24c41758e16 0x18ec492867d07ee 0x267431044c38c66 0x27c093826709c7)) (q (w 0x13ce093899c89df 0x35422b854b1465 0x18541208107046e 0xf7404b85e50bce) (w 0x3041ac801300f6 0x4e12581270186 0x9a400985ef190d 0x1ac4310862f0b32)))) (q (q (q (w 0x49c04f84ef09e6 0x26a44144013883e 0xc0c17a867080f7 0xbdc5294097892a) (w 0x4fc4b08127012e 0x14a432c4097812e 0xbac3fd40c18ed6 0x31041d789f48187)) (q (w 0x2d3a06ac4a9095a 0x25c0a2413f895a 0x301c1584237892a 0x6e60dc8c1e8497) (w 0x1f1a175c8bb0b2d 0x12043f64359950a 0x28f21eec2c901ae 0x14cc642441f813e))) (q (q (w 0xea22bc03b18fa 0x13be2ed8459048e 0x1c0c147c28f083d 0x33b434044f38462) (w 0x8c414786fc89fb 0x143e41487b70a07 0xaf2147c231051d 0xc82289c9b911c6)) (q (w 0x19f40c48bf705a2 0x11643c688750bae 0xc5448b85948a43 0x150e582863b0d62) (w 0x114c22c8a470fd1 0xba425e85868a8f 0x1fc406b87ce8a93 0x18412680b08a97))))) (q (q (q (q (w 0x2c60c488d51142 0x1c0a09ac0970269 0x29dc01541898172 0xc3409a824d85ea) (w 0x15662008278826b 0x12b4493455b8086 0xf4c1d18c768acf 0x44e17b81350226)) (q (w 0x32f42d0846f1181 0xbdc089859d0e2a 0xf4e2388c12826b 0xac089859d026a) (w 0x44e08c82f705ea 0xc7209acc9b0e5d 0x56c2c7456b868e 0x2734204456d82ba))) (q (q (w 0xf4c0fb456f880e 0xc0c1e780db0056 0x45e0898119022e 0x4f4015873b07a5) (w 0x46408b806700d2 0x15bc2048a5b0226 0x19e00280b70696 0x2dc033804319e9)) (q (w 0x4bc38e4067923a 0x215a034c6c90daa 0xc3415d40b78e9e 0x45e08986710d52) (w 0x37c224406780ce 0x39c13b40df878a 0x1b2406140b38166 0x129c23486b509e2)))) (q (q (q (w 0x1d9a061c1130232 0xd1427882530d92 0x2cc03380c30846 0x2e2061c11313fe) (w 0x36c28486750262 0x19c08980c301d2 0x11c406040c38166 0x2cc03380e9079e)) (q (w 0x19e06183c30232 0x1b52059c4f10d91 0x1c7405c812f09e2 0x19c2e181130166) (w 0x19e08c80c30772 0x51404bc09714ed 0x306181802b0167 0x45c03380c38226))) (q (q (w 0x30c41b8c1280cf 0x1682073c3030056 0xd1425380391182 0x4bc03480b8825f) (w 0x19c07381190226 0xe8c21d40678186 0x1f92033c0c300ce 0x19c08b40698a52)) (q (w 0x30e10d802a80cf 0x1eda073c16b0ad9 0xc0c01581138a6e 0x1c240938750822f) (w 0xb9c24e412799e2 0xb0415e412f88c6 0x1a042b1863d0b7e 0x49c098c49d116a)))))))) (q (q (q (q (q (q (q (w 0x22d20a2c7730ff2 0x114c0a288870aca 0x14cc0c74145824e 0x63e272833a82d7) (w 0xad20c1c1830055 0x8643f942538382 0x8c41c98a168433 0x12b45b342779806)) (q (w 0xc0e06b8a40856b 0x127216dc17b05b5 0x3f41fb43cf90ba 0x3f645385d50cc2) (w 0xf4e0158a6112c1 0x321b0c36105ad 0x365e887270a52 0x6060c0808f0c15))) (q (q (w 0x153411883af0fad 0xc243c143f78a9e 0x59416285ea8613 0x43c055808f0482) (w 0x1a0431e85fd052a 0x1a5424e80d101a6 0x1d7c3df86f10da2 0xf3c3e941658f6e)) (q (w 0x19ec0da44098faa 0x2b41e7882901fa 0x113c1034449802e 0x32436242079482) (w 0x113e52384408193 0x1b82278c0ad16ad 0x1972284c7c31232 0x14b4442456d815a)))) (q (q (q (w 0x2b9c38c452d90fa 0x3222b7c08b0f76 0x1f2c3998bad015a 0x15bc1c9828c8193) (w 0x17f43328a9f164e 0x15942a686a30d42 0x1c62146c3af0192 0x117c63880810ada)) (q (w 0x2b1c4bd408188ba 0x12d40bc86850102 0x324146835302ee 0x22c38c4081875e) (w 0x32616485570a26 0x17d2003c00710e5 0x2e6a146c2c90ad2 0xcbc1a643539762))) (q (q (w 0x24bc0b287ca869b 0x5963bd87b30f62 0x1f9c3ab8a0d0dd1 0x117e229849a88bb) (w 0xd4458683530359 0x4e225ac23b19ae 0x104c1a94139815a 0x155e1d5856086a7)) (q (w 0x89a2b0c6090095 0x2edc28f858902de 0x89e2888b770c8e 0x147e4f189b71719) (w 0x1f2c44982c91371 0x129405e456d8ffe 0x1fc40928700817b 0x217c15c8480894b))))) (q (q (q (q (w 0x318c62184808573 0x18ec2a38b048adf 0x10461f87a70bbe 0x14bc3f085370056) (w 0xb6420e85428a8f 0x11644c3849f05aa 0x3cc2a387e90aca 0x1d8c3e787e70f62)) (q (w 0x127e29d84c50fb2 0x30fc02080550d05 0x217c1a887cb0902 0x1c6202ac5370056) (w 0x291c28f87290082 0x1444240845308b6 0x116c27987bc88b7 0x14dc0158b67187e))) (q (q (w 0x17421e445b81ae 0xc8420282d10756 0x1dec205841d0532 0x51404c80a50152) (w 0xa2c22a8a3d1252 0x219c58684810462 0x14bc22d8c630efa 0x114c4db414581ae)) (q (w 0x12042888c3f0fea 0x1ecc3f98cd70082 0x14dc0158055028a 0x5161be849f01ae) (w 0xc545b281930ac1 0xb0c290863b0c42 0xa2c2898a3d058a 0x1e3443a87cd0462)))) (q (q (q (w 0x35c29b848108b2 0xc8616485128533 0x35c14c88610f7a 0x10f622c84808533) (w 0xa6422ac7f31002 0x127c06b81450572 0x41433884c506fa 0x1b4c2f98a0a828b)) (q (w 0x128c2db42998c66 0x2bf45c6846b148e 0x116e5b38c3f0082 0x16542cb868917c5) (w 0x82c10688a70bfe 0x1b9c4b185f70456 0xc3436980591416 0x1bdc4ea8c050ef6))) (q (q (w 0x8ae3b187db0a76 0x8ac38d8c71182d 0x3cc22d87e90aca 0x1f3c3f387e10f62) (w 0x14dc015852f098a 0x1f2a115c37d028a 0x7f2186c35108b6 0x26ec1bb803d099e)) (q (w 0x198c4ec81cf12ee 0x22c2518a470b82 0x2bf4235845b0b6e 0xf62888b67187e) (w 0xf4586828f0e11 0x14dc015852f061a 0x224c152870e807b 0x7f63ff87cb039f)))))) (q (q (q (q (q (w 0xecc36185fd0161 0x1c6404080c9163e 0xa2c045875f0f9a 0x20606b852f052e) (w 0x1f3438c803310a9 0x5dc28983110ebe 0x275451e403381ae 0x204019808b0462)) (q (w 0x7f406b852f0a76 0x1ecc14786f88067 0x35c01e81fd0066 0x514262837d0456) (w 0xf61d1887e8067 0x1dea019c1450066 0x1bda040c7d90812 0x1fa422c81210026))) (q (q (w 0x1f843d880f3056a 0x1f643ed87630fce 0x14dc0198cab0a5e 0x114c46281308027) (w 0x335c58684811326 0x14bc15a805518c6 0x35c29b80331956 0x10f43e640558026)) (q (w 0x156430f408b8f7a 0x102c41f817b0086 0x21842568a410dc6 0x2b4021877a8163) (w 0x326405840c98132 0x2c614580d70192 0x1152090c52f0add 0xae404581210162)))) (q (q (q (w 0x32ac00980d700aa 0x68a009c5370066 0x15606b82c713aa 0xdac1608485077d) (w 0x35c02a872d0e12 0x275464c4055835a 0x2c344c98055196e 0x4c01f8cd7035a)) (q (w 0xcc29b852f1956 0x21fc1d186708027 0x1522009c1050026 0x30d40bd872504fa) (w 0x2f2c5b284db0132 0x2e34319861b117a 0x2d9c0208c3f0f4e 0xce3dd828b0462))) (q (q (w 0xcb412e829103e5 0x144c1ab83d91266 0x286c4c386350152 0x2e6c61882c9019e) (w 0xa2c01988510aca 0x210c3b882ff0f76 0x4fa019c84f0fae 0xc0c6817b0ab2)) (q (w 0x186c3bd82690086 0xa2c064863306a6 0xbfc16487bb057a 0xfc15a884110a2) (w 0x212442784a50066 0xac00987d70fe2 0x2e6c41540138a6e 0x1fb43e988290f6e))))) (q (q (q (q (w 0x1c8416082268067 0x79c0f5832b1692 0xac40d87ed0e0a 0x2bcc3e982ff18a6) (w 0x156009881b020a 0x154045cbe71955 0xb046178bf080ab 0x16dc25185c10746)) (q (w 0x2f9c6088afd08d6 0x2bcc02a82ff0056 0x4c08287ed0fa6 0x7d41b684bc80ab) (w 0x14440c882270b82 0x16fc2a4858a8163 0x2c42558ae1097a 0xb0461e877b0132))) (q (q (w 0x8c42898929147a 0x2bcc41487b70b4e 0x4c08287ed0fa6 0xa541628c508243) (w 0x516120808f0bd6 0x1eda02ac0550241 0xf4c16482ff0a26 0x1f4c57988291056)) (q (w 0x4c02a81050fda 0x278c2be8b8c80ab 0x206c62981308243 0x9c20c6c0391052) (w 0x19a205ec18d017a 0x5ec160848506da 0x47c37181a30e42 0x169c05e877b015a)))) (q (q (q (w 0xad45f38cab0f6e 0x4143f687d315e6 0x20aa02ac0550026 0x1bf205ec7ed08ca) (w 0x2f43db818d86d6 0x1f4c579882b0592 0x15400981050fda 0x1f9202ac0131032)) (q (w 0x15400980bd820a 0x1f1a02ac3f90027 0x143c294801302ea 0x4c02a898d01ae) (w 0x1f4a02ac0130bb6 0x2d2c41241f586fa 0x4c08283ba83fb 0x414034422780aa))) (q (q (w 0x4c49e822700aa 0x31d40bd855a80ab 0x32409f83030dc6 0xdf43e38a871576) (w 0x212c3f1882510b6 0x1540098b9d00f2 0x1e602a80130396 0x5ec13c42278a52)) (q (w 0x10c30f86e30802 0x102c55d87990192 0x169c0f885410ef6 0x2bcc414881b0f6e) (w 0x1e45a58105044e 0x4c0e5801300aa 0x7c43bd407980aa 0x4c03c893c83e3))))))) (q (q (q (q (q (q (w 0x89e29287f880f3 0x154082803f0ce1 0xb7c52c405580f2 0x1e4009812500aa) (w 0x1fec02a822680f3 0x126a009c01300f2 0xce4525405588c6 0x1d541f184be80f3)) (q (w 0x20ec3238b5b063a 0x2fdc12e8290844f 0x126c36686df0216 0x18402c85f30cfa) (w 0x23fc47886330c76 0x2e64525422b8592 0x23a120c51108f2 0x5e40f786850036))) (q (q (w 0xeac2a8854d0552 0x1e7c22981ef8896 0x344308897d1266 0x18cc31a80c501a6) (w 0xb245b68057136a 0x1c8412082d31056 0x20a436c820510d2 0xac29b805b0ed2)) (q (w 0x13d4262810505fe 0x164a02bc1f50026 0x1a3426c848908a2 0x308c0e989e31376) (w 0x291c2e0856307c6 0xe8419d831d135a 0x14dc414883b0a22 0x34c06881ee83a7)))) (q (q (q (w 0x13d408688f1018a 0x18cc4be86110be6 0x5e404341ef8626 0x1a1c32d812f010f) (w 0x17c0f582af04ba 0x16c4229846103de 0x22f44be89330cfa 0xc4c31986350c76)) (q (w 0x17e16484f5086a 0x16bc2d88b190c01 0x17d42f989330c66 0xb2454586fc825f) (w 0x16c4116860083df 0x22f449982ab0b5e 0x78c0f786330c6a 0xb2402f82030402))) (q (q (w 0x206c0e982d31056 0x14dc40e87691052 0x7d402b82ff0056 0x4c27a84c5020a) (w 0x117c52340578a76 0x13431d85df0cfa 0x3820e9c7a7187e 0xcf424d839506ce)) (q (w 0xe3c203864f0cfa 0xc5404c86330c76 0x22c42ca40e192c6 0xb5417d89170936) (w 0x1a2a0f1c8b5083a 0x261c0f7c4dd04fe 0x82c10681e3019e 0x204205841d01c2))))) (q (q (q (q (w 0x13143f48565116a 0x1f9c3b187db0026 0x1f4c02c80f30f62 0x74c4bc40e18fb2) (w 0x1ec43ec86d301c2 0x14ec00987d30fce 0x329452340e180ae 0x1ba4379868310d2)) (q (w 0x1c6447e87a683a7 0xb1c2e0845308f2 0x1dea0f1c5110582 0x126c0da845300f2) (w 0x99a03cc10d018a 0x8c414585130212 0x2a404741f58de2 0x19f40fa80788403))) (q (q (w 0x18cc31d85f30c36 0x74c28881e30626 0x320c23c8a4680f3 0x206c36e82a100b2) (w 0x41461f821500f2 0x268c0ff80e100ae 0xc14009883b0a22 0x12203cc057020a)) (q (w 0x1bc02a85dd0386 0x178433e82d10556 0x18e431d80d3117a 0x23fc22e88f10c66) (w 0x224c11888690592 0x1e243e586e90de6 0xe0424d4049820a 0x178433e823d00de)))) (q (q (q (w 0x18ec20e841b04ba 0xc540a080a90c72 0x1bac145823912c6 0x1be3e6878d10ea) (w 0x195c05a8685010d 0x41c11e81b702be 0x34c23084b904c6 0x1e7c2d7805517ee)) (q (w 0x25f4499867d021a 0x18cc31a863b0be6 0x1bc164856511fe 0xc84084822a80df) (w 0x12403786f11406 0x3441004049820a 0x14e445e803500df 0x8c41908c310592))) (q (q (w 0x1edc2d3882b0c66 0x1243b488290066 0xd60098435098a 0x17342eb82d100a5) (w 0x82c18482830c5a 0x23c3074049841a 0x2d60548053835e 0x3440248c3111ca)) (q (w 0x8c4105845d01a6 0x1f2c37486f31126 0x12608288710f12 0x182c302898b0095) (w 0x10141e2878e8283 0x34c34a840b071e 0x2a40a0808f005a 0x285c3bd8099014a)))))) (q (q (q (q (q (w 0xa2c105820d056e 0x1e3443a86eb0462 0x1d82016c4c50f9a 0xd1c1e2847315ee) (w 0x57e203838f080a 0x59449782931461 0x22cc04c871902be 0x82c106812f1416)) (q (w 0x4c3af82330da2 0xb2402b853b09ea 0x5020b2c56501c2 0xd5c0a881c104fe) (w 0x28c44c384b70336 0x8c414580cf11ca 0xb4164856502ca 0xd40248013098a))) (q (q (w 0x15c07080790a76 0x424618402d89ea 0x1bc4501828b0642 0xd40248105005a) (w 0x15c07080790a76 0x34c037402d89ea 0x20ac1908c310a72 0xb43b487b70b4e)) (q (w 0x13d426280350092 0x1e407080570a76 0xd5c49981f2805b 0x33c01ac63507b2) (w 0x2e6c4858a31130e 0x16416485650462 0x1b7443087bd0bf6 0x126429885f1036)))) (q (q (q (w 0xb4c415820500bd 0x14dc40e87690db2 0x38403c8049005a 0x15c0098435098a) (w 0x227461385de805b 0x1341d0833b148e 0x1a1432a80868093 0x2fdc20d81b703b2)) (q (w 0x229c33e859700aa 0x18dc31d83f312fa 0x131418a80810c66 0x1f643ed8013086a) (w 0x7ba02fc7e70aca 0x261c067841d0336 0x126a037c5651462 0x271c48840798522))) (q (q (w 0x14ec109819b0326 0xb543b187db00da 0x1bc29b87e905b2 0x1243f4856500be) (w 0x1f9c3d880f30fb2 0x13d426287db0fa6 0xb402b853b0026 0x38661f868280bf)) (q (w 0x1f2c29b804d0056 0x24bc2c940f39052 0x2e0c26684030f7a 0x30fc4dd866309b2) (w 0x1edc29b802b0436 0x112c06280f30a26 0x17042b183e30582 0xcec18e89ad148e))))) (q (q (q (q (w 0x20ec288876f0742 0x1841a0839481e7 0x5e4342808f04fe 0x11341d583670aa6) (w 0x42627a84530896 0x193c4be867d0936 0x18ec06280d301a2 0x8c447f842d0c66)) (q (w 0x4242d941658592 0x194c34f86b9038e 0x18ac31488bd0426 0x13d40cc83090506) (w 0x34c06282c90462 0x70405a410981a2 0x34408488e51862 0x59411884f501a6))) (q (q (w 0x11840bc83b4816b 0x27424d86870cb6 0x28dc02e8061014a 0x19f434f810d0216) (w 0x15b431686290bae 0x21c427a8435016a 0x1f2c11888930f12 0x21a05ac8290a6e)) (q (w 0x41c20986850cae 0x2fdc23081b304fe 0x229c33e879f00aa 0x18dc31d897d1266) (w 0x15943df86330c6a 0x18412e8078810f 0x24bc0d9882680f3 0x43c04c815f0ef6)))) (q (q (q (w 0x2fdc063871900f2 0x176433e88a7055e 0x1b0c36086bf0bfa 0x84c0e381c10b5e) (w 0x2c6447f87170332 0x1f341648565010e 0x13143df875f0466 0x14d2043c4f5086a)) (q (w 0x2242083caf70732 0x41c06282391832 0x1dec39a827d08e6 0x2a8c26d817b0132) (w 0x186c45e88d91796 0xa2c11883150c66 0x2fdc62a82548213 0x188430d867d0d56))) (q (q (w 0xb0c109819316ca 0x1b429d84c5058a 0x57e43a878d0516 0x64c0e0808f0281) (w 0x23645e582ab0036 0xaf4319861b117a 0x131406980d102be 0x1e34145823109ea)) (q (w 0x174029414190ea 0x175c313810d1122 0x64c5b286210c3a 0xb0c05280a90426) (w 0x5042898a3d058a 0x13d43c688750212 0xac10d806d0a76 0xa42029c28b0462))))))))) (q (q (q (q (q (q (q (q (w 0x107425b805d813a 0x34c06881510152 0x30c451880cf130e 0xb242b2832111ca) (w 0x8c41458053013b 0x3cc05a8537010e 0x15c016806d00be 0x14e26280130a76)) (q (w 0x171c20e84630109 0x28c44c380d30152 0xb241908c3112fa 0xb4c41586330462) (w 0x1da401987b70b4e 0x131405a8053103a 0x17c079806d0a76 0x14e0098057005a))) (q (q (w 0x33c4c380c70069 0x15941908b9b1462 0x21843de85fb0592 0x3cc029885310be) (w 0x10d402b802d00be 0xd64c6802d8026 0xd2c20581d509a9 0x2a8c04c877b071e)) (q (w 0x186c453818b1796 0x18cc31b86590056 0xc5423c8af71826 0x14e00e81050982) (w 0x188c46c8c1317f1 0x182c0bc85530d46 0x4412e808f0d0e 0x11e457b83ab0cb2)))) (q (q (q (w 0x34c0688b711946 0x1e0427a8105018a 0xa3c3854011803a 0x1f1c54380530022) (w 0x13145b9801306b2 0xd4016837d0a52 0x314c67c8540803b 0x7402bc829104a)) (q (w 0xb24037401d805a 0x1f1c543888d02ca 0x14a45b9878110d6 0xb400984c507f2) (w 0xb402b801d006a 0x1ec200ec02d12d2 0x4c191837d0102 0x28da016c9ef003a))) (q (q (w 0x18ec2f9867d00f2 0xcfc47f88f10c66 0x95c2e940358592 0x1540cc828305ce) (w 0x24cc31986770622 0x15e20685f50be6 0x17e32d8925076d 0x34403c825d0cee)) (q (w 0x43c51b80610726 0xb2401a890700ae 0x21c43c487cb1126 0x104c4834035867e) (w 0xdf409c803500af 0x10d407783230ef6 0xd6016801d0026 0x15c5b9406d87f2))))) (q (q (q (q (w 0x1b4048877b0272 0x742568013006a 0x34412e805e806b 0x68c31980610726) (w 0x17ec09c8b9b037a 0x14dc01582ff0f7a 0xc8c430877b0592 0x74009843501de)) (q (w 0xd442f8775005a 0x6d2016c0351702 0x1c5c01ac63b0cfa 0xc8c415877b19f6) (w 0x20a43e9801301de 0xb440d81fd00af 0x2440f8405f803a 0x15c412805f0f6e))) (q (q (w 0x12b401688291036 0x30c200ec013003a 0x2b407e402d815a 0x17e2888a4a80af) (w 0x4144af87950431 0x21740da4061803a 0x104c4af87950f66 0x4c03083230ef6)) (q (w 0x743f687f30ffe 0x7600e87ed1642 0x15cc1df83b9088d 0x1daa030c66f1982) (w 0xd144a08a9d0a6e 0x184015836f06ea 0x4c00e83f905fe 0x1bf414b8bd480c3)))) (q (q (q (w 0x9bc1d186d9040a 0xac1d28537020a 0x74030877b05fe 0xee4662406187f2) (w 0x1b631283bf0846 0x1ccc44986f31215 0x15cc237846d0742 0x13452380e08103)) (q (w 0x8c40158081039e 0x1363f387cb074a 0x15c0ee85f7159d 0x15e3f481850dee) (w 0x15c3d380490531 0x1dec3e987b1015a 0x184036804d0c4a 0x126009801d020a))) (q (q (w 0xf8c1d183690895 0x144402f89ad0b82 0xb439a40578f22 0x4ba040c719107a) (w 0x434434820b041a 0x15941d186f10da2 0x31c289875f0f9a 0x20629d81770102)) (q (w 0xadc41583930439 0x72414e82311862 0x12402b80811202 0x1b43bd804d0c4a) (w 0x414009801d09ea 0x2c2c1b6404980c2 0x112c1bd848706ea 0x1361aa8339089a)))))) (q (q (q (q (q (w 0x328202bc0491319 0x4d40bb80c70a26 0x206009846f08da 0xf6c042c28f0171) (w 0x2160428900810f 0x21c3db8c3d0a25 0x13602680c5010a 0x5dc063851307b5)) (q (w 0x30c41234085826a 0x240414589d5010f 0x16ba05ac01d010a 0xb2449980cf0a7a) (w 0xcc169882b0c6a 0x13405a88250f6e 0x4c00e80570102 0x136030804918ce))) (q (q (w 0x24a4294801100a5 0x26341ed828b0462 0x1314633804d0ef6 0x4600980610092) (w 0xc540a3820f0db1 0x186c06286330b86 0x263c5e589290e42 0x1edc2d380ad0462)) (q (w 0x1dec4c68011104a 0x740308049009a 0xa2c04340118026 0x14e0428901015a) (w 0x1edc2d3802d1055 0x1dec4c6801100a6 0x1840248c67009a 0xb941f34011803a)))) (q (q (q (w 0xb6256846908ee 0x27f41de82e1027d 0x1361df8049895a 0x28d418e836309d1) (w 0x2dc405d4053895a 0x15e08281770a52 0x18cc13c89250631 0x14a401583d10316)) (q (w 0x15c57b81691826 0xf9c1d583c9005a 0x4e4024804d00a6 0x18425680910ef6) (w 0x15e00e80130022 0x249452e82db07f5 0x169c01986330c36 0xf9c1d580570f6e))) (q (q (w 0x1dec09c804900a6 0x4425680610122 0x14e4af80118026 0x4c00e806d1641) (w 0x9da02bc011020a 0x1ffc37c81c90832 0x15c3bd87b3015a 0x1fb43e780530f2a)) (q (w 0x14dc3ca40538022 0x2c8202bc0110fda 0x1fb40298057009a 0x460088013003a) (w 0xeea00ec1050ce2 0x74082803d00d2 0x7604580118022 0x2c34631823b0891))))) (q (q (q (q (w 0xa2c64b404d8ef6 0x5dc5868351196e 0x12ac0268ae10676 0x7400984530022) (w 0x33ca029c0111576 0x13425584e111da 0x2aec00884ab15c2 0x44009805308e6)) (q (w 0x33a42978994809b 0x44082804d00a7 0x20ec13d8a14809b 0x112202bc4ab15c2) (w 0x172030c77b0826 0x32da02ec8670efa 0xa2c0308057013a 0x6b40458b0d0462))) (q (q (w 0x4c55d835118c6 0x414338804d0022 0x8f420d849c809b 0x335a02ac05517ee) (w 0x2902026c011009a 0x1860568413018e 0x482034c01106a1 0x1b623c830512a2)) (q (w 0x1b1a040c0110359 0x1e741b8815b02ba 0x1c22042c3c308f2 0x1cb406382c706d6) (w 0xd2c03640878a5e 0x632036c091010a 0x21c0828a69187a 0x1b6072810500da)))) (q (q (q (w 0x1e412e80a9021d 0x2a4052840e80f3 0x15403c81a3021a 0x14bc5fb88670efa) (w 0x18cc2f982c90516 0x1565cd863b0cfa 0x315c58a84f70c31 0x1e6082872114d2)) (q (w 0x68a042c45f0821 0x21406280e31582 0x19f402a882300f2 0x2e6c31a863b1266) (w 0xa2c0368cb70592 0x4c202ac0e50786 0x47c483872108f2 0x104c586828b015a))) (q (q (w 0x7404080550ef6 0x1a40098011009a 0x1b425a8cb680db 0x4c04080550ef6) (w 0x74034804d0022 0x4455d801118c6 0x136008810500a6 0x136026801119ad)) (q (w 0x14e02686250025 0x2b4534839307ad 0x8c41458513037a 0xb041a881ad161a) (w 0x1dec1d583e31402 0x20ec02b8a1506f2 0x740088013020a 0x1cb202ac053009a))))))) (q (q (q (q (q (q (w 0x159431a80c7166e 0x32dc11882bd0a26 0x5dc1a881ad161a 0x15600e801100aa) (w 0xde2034cc890621 0x15c5008a1507c6 0x30c465b40579076 0x1a41608057035a)) (q (w 0x15448081c913aa 0x74008804d0026 0x760088abb00a6 0x445d08777077d) (w 0x2aec009801d009a 0x4e0088cd70022 0x134009803d1575 0xbfc60e40138022))) (q (q (w 0x4c59280130962 0xbb200ec01310ee 0x16ec221876504b6 0x144411386471346) (w 0x4c616403d8ede 0x31ec0f18496809b 0x7fc10b821b03a6 0x28d412f8105007a)) (q (w 0x30740dc801d0082 0x6ac288850116ce 0x13400984b1134e 0x85c0c88b3a807b) (w 0xf423c8a470a56 0x12c460e89a716ce 0x21dc00e80410026 0x4c104401d8026)))) (q (q (q (w 0xca00ec01d007b 0xa2c31e82ff01d6 0xac3cf89870d86 0xb2459d856517da) (w 0x32aa029cc2d18fa 0xa2c037405597da 0x218c3bc87c302ca 0x236202bc2c90a66)) (q (w 0x18cc11884c70c36 0xcc41087b7050e 0x14c22b805500ae 0x2cec63d85650592) (w 0x740098c2d18fa 0x21e401ec03d0a76 0x14b200ec013003a 0x172029c013007a))) (q (q (w 0x3441ab80a9166e 0x30c44c3863501a6 0x2e6c19080cf166a 0x25c404982310516) (w 0x7416480530aca 0x5c4009803d1902 0x2cea00ec013007a 0xe7416b403d8026)) (q (w 0x29bc07c8ca280a7 0x291c02f82ed07c6 0x16dc029847b135a 0x307457e8b9108d6) (w 0x7400984b10a22 0x21da029c01318fa 0x4c10480530026 0x15e285898480a7))))) (q (q (q (q (w 0x17614b8c910391 0x3d40e280d703e5 0xe8c1ab814d04c6 0x22f449988a70b2a) (w 0xf6425c837f094e 0x18cc31a863708a6 0x1c5c4c389850816 0x1254082805d166a)) (q (w 0xb242b284f50a76 0x74009803d009a 0xf6009887700a6 0x324c14582ff0a4d) (w 0x31c233405d9132 0x3dc0e2867301ae 0x165429e835704c6 0x12e41bf88bd114e))) (q (q (w 0x26141ec86330c6e 0x17459a8717130e 0x159451782c911a6 0x1254029803d1926) (w 0x4c4178013003a 0xf60278144803b 0xd3a027caab077d 0xbb410b81910466)) (q (w 0x26b42e08b8d0aaa 0xac2888039148e 0xe643b8b6717da 0x14e14580eb0b4d) (w 0x158c31e8b33176d 0x14c0da88b50d02 0x25b401c877b0826 0x2fb463d85110056)))) (q (q (q (w 0x4c00e805510ee 0x1d7c01e86d08073 0x2b405380ab0c7a 0x290451286810976) (w 0xf620981b5116a 0x21dc027c511009d 0x82400e80130072 0x4c63e80131676)) (q (w 0x17606284c28073 0x1dec09c8413007a 0x16ec0f18311173e 0x1444027874d18f6) (w 0x2cec43b805500a6 0x7401c8013009a 0x4c63e80130412 0x15a431a80328073))) (q (q (w 0x741e982c905fe 0x1345ed80d70902 0xe42d4801308ae 0x58c4ea8234807b) (w 0x43068617035e 0x54c03f8031011a 0x5445e86cb055e 0x1c5c42a8c990c66)) (q (w 0xf463d82ff00a6 0xf4c27a8bdb01ae 0x4c43b8b3b17da 0xe416485a9003a) (w 0x114c5484001809a 0x31411484110abe 0x561e181a304ce 0x102c2398a391435)))))) (q (q (q (q (q (w 0x123c4e889c10eca 0x39400a80990a1a 0x186c16481050786 0x18d44998633117a) (w 0x1740d140158e2e 0x543bd81390826 0x31ec17f80530e2e 0xe40008b3b0592)) (q (w 0xc6009801d009a 0xf608580c50651 0xc600980311211 0x31fc1d586af0df9) (w 0x170c23781470896 0x68c08780c50926 0x1dec2f989250272 0x14c38b80150c66))) (q (q (w 0x2cec5f6802b05fe 0x13401c82c90026 0xc4082801d0002 0x4009882e8003) (w 0x2f429987068003 0x20bc0008013024a 0x16042dd40018026 0xf52009c5110916)) (q (w 0x137c2dd84e9084a 0x29d428a864c802b 0x2df43b6870d1552 0x7626f8103095a) (w 0x10fa018c5111519 0x113435b803986de 0x38a026c6bb0896 0x13e26f804d084e)))) (q (q (q (w 0x29e2029c37515f5 0x15621f859b0a2e 0xa6c0ae80531719 0xcec02a8a9d1282) (w 0x1132029c4e509ce 0xa6c5e8405f88ee 0x14c02a833b1612 0x2bba029c4e509ce)) (q (w 0x2f4414f851700ee 0xdd42268afb0966 0xe459c40558492 0x29ec0e840399282) (w 0xe43b5837500aa 0xe602984270492 0xe419d842b197d 0x41c534403980a6))) (q (q (w 0x10ac2b84053818a 0x191a02ac32f0662 0x32bc4d38c5d039a 0x1b61dc8a9a80d3) (w 0x9b2037c42b1191 0x1e61e18575075a 0x137c00984ab0029 0x137c11982a6802b)) (q (w 0x158c02b8ba280ff 0x2a0c00782c90502 0x15e11987cd1866 0x2640bd83ab1681) (w 0xd1c55e84d50806 0x3ec65a408189ca 0xee41f885190b46 0x26c2c088170672))))) (q (q (q (q (w 0x22b4042c33b063a 0x21e51a843f146a 0xfb42448cc302b9 0xee432184050046) (w 0x27b4272831c8047 0x6fc5a340238046 0x1c8c1c483051872 0x60202ac0550786)) (q (w 0x15ca045c195029e 0x170a046c4a7073e 0x52c04640918292 0x101c1dc856a811b) (w 0x22c1354093880a 0x22e1188bcb01a2 0x27608282f31511 0x2962098a230f45))) (q (q (w 0x18842eb86650d35 0x7b41d0826b08e6 0x104c39080a500b6 0x20a403080ad0462) (w 0xbcc29b8c130f6e 0x19f40954061820a 0x34c04580650c42 0x1845c2406581a2)) (q (w 0x1f541e740618ef6 0x125403087d30f62 0x94a030c77b05e6 0xec40138211059a) (w 0x14dc2948a3f0052 0xe1c37a8b0f018e 0x189c2f685e10596 0x31c2fa85f70bf2)))) (q (q (q (w 0x1bc43688719013a 0x1f2c3de808d0686 0x8cc3db87bf0ebe 0x1dec08282f3060e) (w 0x3140488a68804f 0x20a440d86fd051e 0x20a2014c1050a6e 0xa45c2408b9996)) (q (w 0x7ec3e94027804e 0x9e03080270053 0x159a030cc131709 0x194418e84e109da) (w 0x2f9c046c4ad0092 0xbcc03082f50056 0xb3c63685ae8123 0x17d414286271266))) (q (q (w 0x2e3a04ec10f142e 0x1a7434940a585e6 0x43c04e85f50d0e 0x14c085409d8462) (w 0xe8431084730bae 0x27402d81ed04d6 0xb4c41580bf0e42 0x20a43b4881d098a)) (q (w 0x29417987b70462 0x414048802700c2 0x14e0158be70a62 0xc6c1b680210239) (w 0xb8c0498647178a 0x3074451846b17a2 0x2f9c029883b0082 0x18404880270056)))))))) (q (q (q (q (q (w 0x314c17a82f30f6e 0x11c2010c1fb0fa6 0x29a4029c38d0292 0x20a440d8189051e) (w 0x8403082f30f6e 0x7ec0828091004e 0x30ac44440218052 0x41429b8af30fa6)) (q (w 0xa60f582b0804f 0x1edc4148af30a05 0xbcc01585370fa6 0x24617a8021020a) (w 0xec11485570d89 0x12b406482b5004e 0x2f9c3db881915e6 0x2e1408285371826))) (q (q (w 0x27601082f30122 0x1dca052c1cb12d1 0x274048824d007e 0x8945a340218042) (w 0x88427c8ba31606 0x153c2d584988123 0x189c34e86771372 0xf406285f50be6)) (q (w 0x206c12180910652 0x8c4110882b0952 0xf617987b7015a 0x1c8401e81490eb9) (w 0x249c3bd80ad0c26 0x20ac5f382a309be 0x8c401080610442 0x14dc3e982f30f6e)))) (q (q (q (w 0x105c606403d8056 0xee457b831d18d2 0x24460584470e42 0x1edc118882b1036) (w 0x1bc35d87d305e6 0x14c57c40918442 0x14dc5f3803d0122 0x414179802b124e)) (q (w 0x18415184df0442 0x9a01ec2f50042 0x1f4c3db823115a6 0xf45c282f30a6e) (w 0x7419180ae804f 0xbd400ec02b17ce 0x86010802700c2 0xea2013c1230ded))) (q (q (w 0x49c4ba403d93e2 0xa408840538a62 0x188430e85d70c4e 0x14dc04b86fc8053) (w 0x24617a80210056 0xb4c03d808b05d5 0x4643c8875d1052 0xbcc08d80670e8e)) (q (w 0x7a40f6824a80f7 0x8c4056802909e2 0x7ec03d8af3170a 0xbcc08d80ad020a) (w 0x18401080670e8e 0xe8c36940298122 0x1840488029004e 0x194418e40218042))))) (q (q (q (q (w 0xfa013c4ad0092 0x1843b982f5011a 0x31bc048802105e6 0xf1424484048043) (w 0xbdc5d488f68053 0x5ac12140218042 0x1ee0d8802a80c3 0xc12045c18b0055)) (q (w 0x7e4015408d83be 0x25e0ef89828123 0x146a04ec1df124d 0x77c2d640a783be) (w 0x2ae0ef8b548153 0x2f62057cb910055 0x77c56a40b583be 0x2ee5df802a8173))) (q (q (w 0xaa034c1df00d1 0x2eec01540bf97ea 0x33e4a9802a818f 0xaa068c1df1225) (w 0x2cbc01540d39706 0x38e0ef819e81c3 0x3022072c1df11e5 0x3c01540eb83be)) (q (w 0x3be192802a801f 0xaa079c1df07a5 0x77c2b340f58372 0x3e661f802a81ef) (w 0x72029c1df00a5 0x15c015401d83be 0x15e03387468057 0xdda003cb8d000d)))) (q (q (w 0x2ae05480ab069a 0x32cc010800112ad 0x14fc21640fb97da 0x416010867081fb) (w 0x1c44083c289083d 0x31b2084c75918c2 0x1c02086c263117a 0x1ae41934111854a)) (q (w 0x18b445e867d0c66 0x5c04c8a128237 0xb042c18bb6823b 0xaac53886030243) (w 0x269c04d81ab16b6 0xc72091c6510a22 0x49621f88c900da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1058472920454586482),(3,8523359631341660733606),(5,98967590600843),(6,1121523312889266344),(7,9187564043225642967086),(8,9150643533478849101855),(9,9335174030111172001937),(10,9335174030110902853747),(11,14362787926),(14,1121528813869482031),(16,1581242),(17,5111783784083626957172986143670387),(19,596758131850837812301245366386),(20,990912329042026643),(21,41875732783973080378949131845891375136),(22,343045836792535510081774765780566616981618),(23,3772978834236021518457662347804704),(24,9335174030111171903602),(25,792357796619728951528634564640),(26,1445722007349682208),(27,4462669911486872341406305186078859),(28,5132066194896352021163600342048846),(29,1135026959375114318),(30,8855450586256713711760),(31,1058472921126355058),(32,139104395567159),(33,1058472920454709362),(34,284745856257174233466464870422),(35,9335174026812368273522),(36,71032915284526946693070962),(37,767611684168065468537604784168),(38,5111783787106236708159583228739699),(39,343046002966317392799689161210119089709134),(40,76473745654662473360932978),(41,128657893220385),(42,338961285132419011977949643130739612696690),(43,704545),(45,86871082655759),(46,794823697488902752330318045206),(47,76171182131347190535766170),(48,126458871332953),(50,86062534560687482812997661401618186789606775704379398),(51,1761313),(52,9335137998015013797935),(53,86871284777103),(54,9187514497032605311176),(55,9298280541962410467443),(56,136904768463029),(58,8117414166479464726673),(59,9335174025161289031864),(60,9335174030110098120818),(61,129204227498030),(62,14228750535),(63,76473745654668519332560950),(64,616563963000163946005651013687),(65,1080987070233821296),(66,42041886268587288869232917222859997370),(67,5132066194896352052690998905012410),(69,127004801294382),(70,864793395251626031),(71,1823976541990764550),(72,11476983854),(73,8523382169133892862102),(75,7084382987553854324783),(77,9335174027361318961352),(78,8560329705972183662639),(82,131956025999456),(83,71032730754029767500193839),(84,8670987639222432776239),(85,39050758172415139412622378898407079983),(87,1085496717980573742),(88,23112760260770772661238221772779503024629979996192),(89,123158187597857),(90,75264524642109965081051183),(91,8486511185786645037089),(92,8707921672960638025775),(93,9187537021624724111406),(94,105558351028255),(95,1058470171943985198),(96,123158188515361),(97,132503030603822),(99,1121523315976249390),(100,71032915135853724371771415),(103,1040455773166034990),(104,7084346955458032042031),(105,1139539913509019694),(106,4766938253766190357717882698653718),(108,9335174030111171895410),(110,76171514199764864320847987),(111,8117553798961654112403),(112,1044962122310950958),(113,75264524664630714949877807),(114,38386042735230309766233806054984925231),(115,9298275986130812846194),(117,8560329705972183736367),(118,8671010164365583343730),(119,71032915284528045935706158),(120,66499000662538279307149450),(121,76170370280931161561890847),(122,1062978719373680686),(123,71032952232041246001872943),(124,9335137998015349202990),(125,16644882618),(126,170160293405061113285312615736215647551514),(129,1121525515335147634),(130,123157785853985),(131,19647073935783407774810137),(132,5111707018198229714324203797626912),(134,68623667182174859123574526721586061362),(136,539779640303445253675475722271),(137,12214255663),(138,9335174030110031011954),(139,12215115830),(141,6389575557072351248608943141249056),(142,9187491974084450500631),(143,26296534919090934823247901),(144,9335174030111171584061),(145,52177330900754657899830492637876863022),(146,623997044324469261068536479859),(148,86871082803233),(153,127008157278374),(155,711654509138894875),(157,75264155639660753255317672),(158,123158188392481),(159,71032915243979706371031154),(170,1121528813467697312),(171,91819019944070),(172,94018043199622),(174,124804368777350),(179,92918531571846),(180,9298240006262598221958),(186,4868318102952823195203302232162335),(187,1135012671697158205),(190,12482723887),(193,1121523314097201198),(199,9335174025712856965339),(203,5050924178894372086485868834422816),(206,1139547611097399374),(209,19647258430245742634549270),(211,127006882013353),(212,136905573990569),(214,15704997946),(221,623997044324473767417009537139),(228,136352328237113),(232,1058470170803470504),(235,117655328268377),(237,136355549880488),(240,6369444173129812637842476311650351),(251,123158188490785),(259,36558212231945481790115630299211882518),(260,1966310),(281,14564114486),(283,12885696545),(287,117654254461006),(290,837769598330101906),(295,9187577556224219463794),(296,37783212025555599678210098),(302,15089702383366206349318),(313,5050916748228279694518374927654944),(314,120960977616923),(318,1040449724912812182),(326,710615365687965782955581202463),(338,37783174906860529969782809),(339,626472924403049035414726246582),(345,8154447287109207785622),(347,26296202859679909463449614),(349,105563720646689),(351,139104597278893),(366,9335137963375833579550),(375,623997044324473749823011897524),(389,127008761258150),(391,11806479192865622130736),(395,27505276271257128777539606),(398,14228750536),(399,14564360395),(409,139103322218696),(411,1013430877135569050),(429,1121528813467205789),(431,1058472916629209118),(432,1139543212648243388),(434,9187577550176570228920),(437,2398346975798534291481),(438,15503794342),(441,55918537940606412566814742),(450,2398324453952576544793),(451,117659959279639),(453,3579060206902305873945),(456,5111783787106089084667397584535667),(466,16643981359),(475,846853145309220564801958363154),(479,16175079636),(480,117112149532786),(483,623997044324473764668096725107),(484,120410684416114),(486,136904298930380),(487,29319698144468332349489183),(494,3894532158230787802892022227140639),(498,1139539913106628796),(499,76171477279255118197964914),(500,9187564043225508806832),(506,15827824379233628250182),(507,916141522391061676920597569591),(511,73752592532275843088703636),(534,284745856294081232413839851546),(535,76171514199764863985320051),(536,12618009843414642122777),(537,16912449583),(539,9003029041347177382002),(540,1932094823784398874),(541,1966239),(542,37782510941178460310331418),(543,136903762043084),(544,810742502202261534),(551,626470506329994801637519245342),(555,1135033564565086301),(565,1139543212648243404),(569,121510733349021),(571,9298240006267967611082),(574,1810649),(576,29319845736435318991872026),(581,1139547611298889960),(582,136905372737753),(584,9335156015162772258989),(592,1139534415347245171),(597,15705333875),(598,129208120270962),(599,76171477279255116050219122),(600,15436898419),(612,8671010165468786425970),(625,170980568399904),(628,127558852821206),(631,1135039062123225181),(638,13023964301730452471840),(639,36574286124867380379582496),(643,129207784546474),(644,5801338654073886930349219314401311),(649,299616248522722925113529073690),(657,1135039063399170220),(661,98967590625448),(674,1139547610761887925),(677,8043645209524696244251),(682,134705409843314),(686,134155586650226),(692,1032479775902164654429017956383),(698,139104933027954),(699,136905641074802),(710,1135041810500321395),(731,1139543211977146528),(732,1121530463808970977),(733,16174973073),(734,1139544860841803964),(746,3449143),(748,3547451),(749,16107913306),(756,113643491624268673533354039),(761,3383583),(769,98967926169768),(771,2398324453952106733582),(777,37781108803955435071840278),(781,3383607),(785,3547447),(786,132506252452059),(792,1035926881885814886),(798,3547457),(800,9187564045425672847533),(801,75264635322574959376261330),(804,9335174030111171772494),(806,98967590600871),(808,1085496717980950733),(821,1121523865665241272),(824,123158188507169),(831,136904298438801),(839,9335174030110500823154),(851,792727004046802990),(852,105563720744993),(859,76171514199764863649734771),(861,9298280541963484373107),(869,94905288935630121780789279),(883,2398324455051618361358),(895,1121528813869989997),(907,11806479192865622130720),(915,9187564043223227007144),(920,9187564042676491444338),(924,11806208973589243494429),(941,9187523502581048852648),(942,1121528813467689120),(950,132506923581645),(957,14362820694),(963,9187537018878160076914),(979,792358098593123057195991621664),(981,990912328974901402),(982,8117553798412569755763),(996,616567892931486949886678958248),(1015,12987070831177367224352),(1047,15436611648),(1048,9298280537015010918515),(1051,16175079629),(1060,15705260122),(1083,1917158),(1095,8670987648570161209459),(1104,10551947470165694996502),(1107,3449209),(1111,1058473471284658290),(1118,3383611),(1124,9298280541962477576307),(1127,708131022280062442320593084447),(1132,11437526296992653131814),(1134,67705675465906176311640078),(1135,124259109585010),(1138,309514328670813196232205615135),(1143,1139547609016713330),(1149,1531950),(1155,240186967199484584104573526038),(1158,1589806406616612896),(1162,2629943),(1165,2810167),(1166,1884319),(1169,26599578080272879938953242),(1170,3383639),(1180,16107421726),(1181,12885827648),(1182,16107700288),(1185,113643639274792352479641625),(1187,1062978720179241074),(1190,1139547610493419634),(1195,15436333086),(1196,15704768542),(1199,12885426223),(1202,8670983144970533838963),(1204,16107962464),(1214,3383667),(1215,5050916748228279694518374927663136),(1218,37783211994006760236449824),(1219,37783211921949166198521888),(1220,7084369466306188484638),(1222,16107651130),(1224,9298275992726473170974),(1226,1008911880251097121),(1232,129207784136843),(1234,9187564043225575850098),(1235,1139543212648317098),(1243,139104060407989),(1245,1139543212648366256),(1247,1916952),(1250,1058469622188712090),(1258,123698749366295),(1264,1121528813870399702),(1269,1139547609688113333),(1270,9298280537014675341427),(1275,119311374540934),(1287,1099007517198532722),(1289,1121520016703504534),(1290,1053963273782313164),(1291,16926990841650492131688462),(1306,1139539913509396685),(1309,284752808613717738307371589654),(1316,10604134430),(1319,1139544862318362829),(1323,1121530463809020120),(1326,11437373169657520111647),(1335,129758144512218),(1336,132503030800430),(1339,15033172015),(1345,1121530463808970968),(1350,1139547610761887858),(1353,1058466873409683661),(1355,1139547609419415733),(1356,9187514500331140169928),(1361,11437373169657520209951),(1369,8523377665534265466995),(1373,1966314),(1377,9187564043226247241842),(1380,76171182131347190468673708),(1385,42884644724759),(1390,8338910223695174844530),(1401,981886983951990811),(1402,1058466873409265803),(1405,1139539913106604205),(1406,9335169526510873321587),(1409,138555176853619),(1412,1139539913509404845),(1414,15704965174),(1416,105557411676206),(1426,15436529718),(1434,309521584070535900715809177632),(1436,120960977551507),(1442,9298240006267967209642),(1448,1116979575516766238),(1453,1139543212648112304),(1455,16912736380),(1456,1139534415279677597),(1458,11437499272096421175334),(1459,1139543212648317146),(1463,1121528813870399654),(1475,1139547610761625714),(1476,9335174030110903509208),(1478,124806650757288),(1484,15034130576),(1485,96718677800160054364004384),(1487,1008926727483818098),(1489,1121528814205984944),(1490,9335174030110903435433),(1492,10603585566),(1497,1139547610493157490),(1499,1139544862318485692),(1508,1040418382992457758),(1517,15436824666),(1519,11806208974138932191257),(1520,777516413555760094553181634604),(1522,2398328957001978265617),(1523,1916975),(1526,1884207),(1535,16913399932),(1536,837769598262911122),(1537,284752808613717738307371589657),(1542,1085496717511073962),(1545,1966127),(1546,1121530463808970936),(1549,1855580357618270240),(1558,15436562490),(1560,309519768837001462063827255318),(1561,1121528813870317752),(1563,1053963273782337650),(1571,1121522765482598514),(1579,1134992874514653262),(1585,15705309280),(1588,1121528813870227632),(1597,15436873824),(1598,16913318012),(1605,9335110967620351402099),(1610,981871590654828571),(1616,16107618358),(1621,1499182),(1624,1884184),(1625,1302574),(1627,16913350780),(1639,616566985868164852638690050230),(1642,11879669806),(1643,15705047104),(1644,1966104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2505101 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x269c04d8cd516b5 0x18c2093c6510a22 0x169418e84eb0b0a 0xf3c20585a31192) (w 0x30c414086fd0a66 0x31f400b82a5015a 0x20bc4ab8127024a 0x3ec0108c2d18f6)) (q (w 0x12c4328825f015e 0x2be01086710412 0x1b2a092c021105d 0x2f6c22b8c7d0236) (w 0x8c40928c7b12ae 0x2bc5b380fb185a 0x2652057c2090962 0x8405780b70a66))) (q (q (w 0x2de1608bb6815f 0x29c430181210625 0x22f45ad863303fe 0x14444d381230136) (w 0x28c61841218ca2 0x32cc05741238512 0xc4448a8aa2815f 0xedc12e865a824f)) (q (w 0x249452e84cb02fe 0xc440d186330c36 0x16ec5cf412b815a 0x1741b5412f988e) (w 0xe1c48386fd17be 0xb24097801700c2 0x31ec12f80d918fa 0x255c6168021105e)))) (q (q (q (w 0x3ec10480af1966 0x17cc60d819680bb 0x2a345c388cf0582 0x4542888575002e) (w 0x984085406184be 0xab431a85f50e2e 0x115c164811b0ad2 0x2f6c06b806118fa)) (q (w 0x20bc616895700ba 0x2bc659802118f6 0x32cc33880fb0412 0x2d9a02ecbed0042) (w 0x295c53740618242 0x2a641df806d07c6 0x8c4030842900de 0x48c658406d8962))) (q (q (w 0x18463e806d002e 0x97c0928c2d0462 0x12c402e820901f6 0x1a3c018406197da) (w 0x32c414481268063 0x51c284406d8592 0x18cc410872b0be6 0x97c188812b023e)) (q (w 0x2bc1448cb0815f 0x1d740368153045e 0xc463e82c9086a 0x32c2036ccb31492) (w 0x1b45ed80d706d6 0x31f41648731002e 0x84659882f1492 0x174030803104be))))) (q (q (q (q (w 0x2fb461680fb0412 0xd6c48e86a88063 0x82402e80310232 0x24e2018c02101f6) (w 0x32cc01880210022 0x2c4174844080bb 0x1d043ab804101f2 0x1d645a88b3480c3)) (q (w 0x97c3ab898900c2 0x1e9a030c74b0e82 0x104c59a8759006a 0xacc3d5831c806b) (w 0x5ec0d5827d181a 0x186c45e88d90556 0x18cc04c80c5192a 0xb1c39c80450a26))) (q (q (w 0xd400b80610e26 0x1d0412f87571312 0x1d2c11b874b0462 0x120c07c844e806b) (w 0xdfc08640618082 0x261c31983d90842 0x2e6c1648b35130a 0x1bbc03087591322)) (q (w 0x8c43ab853b09ea 0x12c0b08be080c3 0x6c047860b0c1e 0x32c30d88bd11b2) (w 0x1142898633019a 0x18438982c70e72 0x1cdc3ab84c509ea 0xe8c094401b8462)))) (q (q (q (w 0x1cfc3a080350036 0x4412f87571312 0x32cc02e80210062 0x2d8201acc130037) (w 0x78418740458942 0xb2431e86230bb2 0x844af801a8097 0x158c05b82aa80bb)) (q (w 0x25f446c854f03d2 0x1e9c319861b117a 0x1a425488290462 0xd429b87d300ba) (w 0x7a446c40618036 0xb2430d88bd0556 0x84019882b0c66 0x6c118853704be))) (q (q (w 0x1743e980611052 0x6a019c01b0a6e 0x2cc00d405d82fa 0x16da030c0210066) (w 0x1aca036cafd08d6 0x1bf441589430096 0x14dc02b895f0516 0x14dc414811900da)) (q (w 0xd4019806100ba 0xd7a00dc01b0042 0xc401080111966 0x3b407240338036) (w 0xe25680030086 0xcc25680691825 0xd7a019c0310036 0xc4008801b0876)))))) (q (q (q (q (q (w 0x91425740358042 0x13841e4809d02de 0x12b4024802707ce 0x84008835f1966) (w 0x27404a8c00804f 0x158c26c8a0f0aba 0x104c25684ff0b32 0x1fbc33d88a70392)) (q (w 0x20043f8841308b2 0x32cc00180170fe6 0x9c010801106be 0x5bc1e082448087) (w 0x13642b1809d141e 0x104c14585e90b2e 0x441af8003002e 0x12b446f825f0042))) (q (q (w 0x992025c01b0062 0x18f4311831503ca 0x237c114804b0d66 0x441af8cb3095a) (w 0xa2c01080310036 0x158c01d84fe8097 0x5c256804b086e 0x32cc29b80270006)) (q (w 0x441af825f0066 0xa2c01080310036 0x32cc29b80431036 0xd4010801106be) (w 0xcc12f80310036 0x441af8cb3074a 0xd6018801b0042 0xd240c381db115d)))) (q (q (q (w 0x39c1b7831d0616 0xf240168af50152 0xfc024802707ce 0xcc6598003006a) (w 0x12b4010801106be 0xe00d825f0062 0xd7a01ac91b04d1 0xc01080110182)) (q (w 0xcda021c0310036 0xb457a80a9088a 0x12401383e70792 0xcc6598043007e) (w 0x12b4001811900ce 0x84008801b06be 0x24ea001c03104be 0x4601087fb0042))) (q (q (w 0x6e4f5818f0eb5 0x41c373801900c9 0x1da437e82311476 0x662058907131a) (w 0x1314056800d0036 0x23406980c70022 0xc0188087002e 0x9e49c825f0042)) (q (w 0x35c118810719b1 0x24e4016c5db131a 0x1bf2013c011004e 0x3454b840b120e) (w 0xce0188003015a 0x31c04380170dde 0xc018808d01a6 0x1bba021c25f0042))))) (q (q (q (q (w 0xa041448043005a 0x212013c011004e 0xc010843f0102 0xd2c0c140438062) (w 0x37c57d815d171a 0xdbc07a89b701e2 0x234021851708ea 0x97c01080030062)) (q (w 0x131400c40438952 0x97c00b80ad0062 0x139428c809a8033 0x6400d875b001a) (w 0x4401380431916 0x840018031011a 0x75c51d401984be 0x60c19e898d0106))) (q (q (w 0x10c00b80ad0032 0xc018808d004e 0x1bf200cc25f0042 0x13942d2840b079e) (w 0x60a00dc5190136 0x6c01984e700ee 0x23400c82810512 0x4401080030062)) (q (w 0x10c645825f002e 0x190a00cc939004e 0xc742c082bf07c2 0xb200dc43f1566) (w 0x25a449c80110032 0x1c9c2c1848a8033 0x137c020851101f2 0x97c010808d0032)))) (q (q (q (w 0x10ec00cc0310006 0x13440d08076804f 0x257a016c4e709a6 0xb0453b849d121a) (w 0x25c619840b06c2 0x1044dd801303fe 0x64659802709be 0x6601880030042)) (q (w 0x19c2013ccb30ce1 0xce01080190876 0xcc26f80130279 0xc400180210032) (w 0x27ac32680068027 0x21c58483cd005a 0x1e010846d146a 0x2e005837703a1))) (q (q (w 0x167c00cc4e50665 0xb4005858313d6 0x31c295400b879a 0x11fc28380b9136e) (w 0x1e003800b0a2e 0x34c58480190139 0xf32003c00702da 0x2e4f589b70a2e)) (q (w 0x6842c0836d0639 0x139c1e6866b0352 0x10c06d82ec8033 0x644b289c507ca) (w 0x97c0038021171a 0xc4009846d0016 0xf3409d402d8006 0x16041b7831d0067))))))) (q (q (q (q (q (q (w 0xb40b682bf15f6 0xc009802108da 0xcca016c25f0062 0x2e34005847f0066) (w 0xc00c80128017 0x275418b40198062 0x6ac2ed898d1272 0xb41c180450a0a)) (q (w 0xbb41608517106e 0x640b7847f07ca 0xc00980070016 0xce010825f0062) (w 0xe1c2ed80d51319 0xcf412f80170062 0x20dc010808d0306 0x4c003802d0032))) (q (q (w 0x10ec001825f0062 0x1c0058019106e 0x8412f80310006 0x19c019400b8026) (w 0x12443ad400b8016 0x1040b68021057e 0xc009800b079a 0x4dc21c401984be)) (q (w 0x26343508cb3075e 0x158c1fb8c130bb6 0x120c19984e50b3e 0x6c00b801908a6) (w 0x4c00384a9079a 0xb412f80310006 0x2bea003c00b0082 0x2c003847f0706)))) (q (q (q (w 0x239438e40078026 0xffc140861308e6 0x168c0b480990112 0x2fc21f80cf0126) (w 0x105466c400b863a 0x9d2009c2811476 0x102c1ef892306ca 0x5c05680130b46)) (q (w 0x263449c82310016 0x1614338896917fe 0x135c185833d063a 0x32cc06380910a56) (w 0x2d1429181ab0172 0x1c001825f0042 0x26840ab400b8062 0x1aec21f804d0052))) (q (q (w 0x2dbc26880dd004a 0x1c001800b09be 0x33c0ac400b8062 0x11dc59c89a1014e) (w 0xdbc283888f00be 0x1c018800b0ca2 0x24f41528cd88017 0x2ffc4c68cb31272)) (q (w 0x6621f80228027 0x304c00380210025 0x2c0c06183a68027 0xe2c37b401b9746) (w 0x1f3c3ec87d30e7e 0x10bc22340238042 0x13e41e340258d6e 0x6e00c801b0053))))) (q (q (q (q (w 0x257c29b842d0fa5 0x1d4062817703ee 0x2a0c1ef83eb0896 0xc745c680710b0a) (w 0xe9c0ff82230d76 0x6c26f8ba31606 0xc003800b0026 0x6401480210062)) (q (w 0xc400380030026 0xff40d3400b8016 0x33540688a930f5a 0x31a41cd86bb004a) (w 0xcd41b78013181a 0xc400180210016 0x35c07e400b800e 0x24e427783dd02ea))) (q (q (w 0x176c4b48bff127a 0x32cc003898d0042 0x25a409689388033 0x2c00c8cb30022) (w 0x1cc07f40119826 0x2a0c0dd83ef0202 0x1bc35d843f063a 0x7fc205802e8033)) (q (w 0x6419a8c6913da 0x25fc0bb82c109be 0x5a00cc02108b2 0x120406280190046) (w 0xc018825f0e7e 0x1f4c01087cf0022 0x1c3f487d908b2 0x66659800b0fae)))) (q (q (q (w 0x1fc43f6854b0879 0x843a087f31002 0x6411881088037 0x8e003800b0036) (w 0x9ca012c1110e91 0xa94381402988b2 0x8c01280290e96 0x4400580070036)) (q (w 0x32cc00c80030062 0x10ca00cc021004e 0x9ca00dc019000e 0x5f429b881b0076) (w 0xc4010801b12be 0x4400580070006 0x8400c80b30032 0x2e642c687c88017))) (q (q (w 0x840098641043e 0x1c018800304be 0x2e005816d02e6 0x16415b811d142d) (w 0x1bfc128401184be 0x333c0bb81a50952 0x443a081430eb6 0x20043f686d50462)) (q (w 0x158c12f80210f9e 0x5544f686b70b72 0x20c41d18c330502 0xc426f848d000e) (w 0x4600580130006 0x7c01b806b02cd 0x13ec27c84470d4e 0x31c0d08183029a)))))) (q (q (q (q (q (w 0x3c3208ba3001a 0xfbc1d1802105de 0x16e4619825913da 0x1c41886b702aa) (w 0x4c26f800b091a 0x97c04680310006 0x26145af40198042 0x5dc0d28ba30a16)) (q (w 0x4400c81430eb6 0x158c61981550502 0x137c2dc848d1062 0xc412f80210026) (w 0x46001800b000e 0x137c246883102a9 0x2c00881190026 0x1e0188003000e))) (q (q (w 0x142c2d282811309 0x132418e894709ca 0x342b1836f00f6 0x12b4081824f0f0e) (w 0x3bc5ff82c90176 0x11c4c6893d0092 0x97c01880070006 0xa34450400b8042)) (q (w 0x2c05285db17fe 0xc0238021127a 0x2f244c680c904be 0x304c018800709ea) (w 0x2e2005cc131966 0x414005400d8a46 0x19fc01e40119966 0x1e1c354836f08de)))) (q (q (q (w 0x2ec008803f1966 0x2c08c84ad0042 0x460188003000e 0x4e1ba80e900bd) (w 0x139407b816d0019 0x4c054836f063a 0x3625680470092 0x91419a81731591)) (q (w 0x12b409f8add0796 0x1400480aa8027 0x232002c4ad0026 0x19c0088005001a) (w 0xc02380210016 0x16003825f0062 0x22bc3b6857700f9 0x12b400284df049e))) (q (q (w 0x97c0188003000e 0x2562002cabb0007 0x32cc00180210002 0x1c0018be6800f) (w 0x68421f83e8800f 0x2d4075851d174a 0x2626f84d301c6 0x3052005c0790229)) (q (w 0x5ec2c18b650502 0x12ac06384d30e4e 0x21da006c4df0082 0xd421840118006) (w 0x4e3ec86f70146 0x300c31083f50e01 0x10fc00b8013001a 0x16f423e85450a3a))))) (q (q (q (q (w 0x3054205835d0502 0x1c9c2c180711506 0x1344070817b067a 0x97c25584d30012) (w 0x1c26f80410006 0x11f4028400d800a 0x5ec477813307be 0x25345518a5d0452)) (q (w 0x5c26f8bb30502 0xb74271825f0016 0x102c2c880411966 0x340018c63129a) (w 0x1c002801109be 0xa9a005c00317ce 0x4426f8397079a 0x1412f80210016))) (q (q (w 0x22c4fb400b800e 0x134c00484d10b6e 0xc12f84ab001a 0x137c00580670232) (w 0x2600280070022 0x9a006c47d149d 0x341e6801380a6 0x137c0048575129a)) (q (w 0x84003800b0022 0x333a004c0050006 0x2e4f083bf0852 0x2465b82a5137d) (w 0x6b40108cd712b2 0x31a450a400d8006 0x66541800f0aaa 0x64205831f040d)))) (q (q (q (w 0x30dc00b80ad13c2 0x2124229800d00aa 0x318c0d6802904e6 0x8465b895919ae) (w 0x24002800304be 0x4c65980070022 0xc5f380030042 0x2e255800a8013)) (q (w 0x2c006cac3077d 0x1400880070012 0xe010825f0006 0x40018cab0e79) (w 0xc65040058042 0x12003cc131956 0x8400087450a6e 0x160018b248003))) (q (q (w 0x2600180211621 0x165f68cab0009 0x2e0018cab0f61 0xc0108cab00fd) (w 0x32ac0154011800e 0xc00580090022 0x844af4009800e 0x2e00080050012)) (q (w 0x102c008caf311b9 0x14dc3db819d0072 0x5402d800317ce 0x42009c009000e) (w 0x674324840b1916 0x5402d8be70a6e 0x40028009000e 0x4600080050026)))))))) (q (q (q (q (w 0x2e8c0ff84fd0939 0x37411f839109f2 0x9cc62b8453009e 0x14dc3db881b1056) (w 0x2c0088be701e6 0xc010800902fa 0x4600380050002 0xc0078cab0465)) (q (w 0x32ac586400f800e 0x3c4d284e9095a 0x7400384df0006 0x1400080070022) (w 0xe5c1e68b88801f 0x2f9429b86d88023 0xe8c1408a130132 0x242148c330d6e))) (q (q (w 0x4002800f0022 0x112a009c00b000e 0x1adc16480a106e6 0x1f4c37e86251866) (w 0x10cc29b80f3091a 0x4400580130ef6 0x1400080210012 0x3c006800f000e)) (q (w 0x2e00380050002 0x400285370011 0x19c2002c00b0e8a 0x1408c86a906b6) (w 0x600380210002 0x41808003022d 0x2001c2f10003 0x23ec000400585f2)))) (q (q (q (w 0x617e8000800f 0xa2430381e504d1 0x44c0034009813e 0x175400486fc8017) (w 0x43a004c5370bee 0x1c29b800915a6 0x26003800312be 0x36003800312bd)) (q (w 0x2600380091751 0x7b40f383850df9 0x1c03180030fda 0x2c0038ba90012) (w 0x14dc05e4005800a 0x14003800d060e 0x263388004800f 0xaea003c0071271))) (q (w 0x1400480070746 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h61 h76 h95 h97 h103 h104
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2505101 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4078,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1184,Z2211,Z3489⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2370,Z3764⟩,⟨Z722,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨Z940,(R u34 Z1923 34),Z3003,Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4108 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,Z2243,Z3578⟩,⟨Z519,Z1433,(R u104 Z2472 104),Z3840⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),Z2804,(R Z3949 u103 103)⟩,⟨(R u82 Z998 82),(R u104 Z2056 104),(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,Z2309,Z3632⟩,⟨Z588,Z1500,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨Z797,Z1753,(R u55 Z2866 55),Z3966⟩,⟨(R u18 Z1077 18),Z2100,(R (R Z3227 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨Z318,Z4140,Z318,Z318⟩,Z1344,Z2341,Z3719⟩,⟨Z652,Z1536,Z2679,Z3912⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1836 98) 104),(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨Z1130,(R u98 Z2148 98),Z3395,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,Z2376,Z3794⟩,⟨Z735,Z1617,(R (R Z2752 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨Z961,(R u104 (R u98 Z1942 98) 104),Z3013,Z4013⟩⟩,⟨⟨⟨Z158,(R Z4112 u103 103),Z158,Z158⟩,Z1235,Z2255,Z3593⟩,⟨Z529,Z1464,Z2488,Z3854⟩,⟨Z785,(R u34 Z1719 34),(R u63 (R u55 Z2814 55) 63),Z3954⟩,⟨(R u82 Z1011 82),(R u104 (R Z2060 u103 103) 104),Z3177,Z4030⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1290 18),(R Z2324 u111 111),Z3639⟩,⟨Z622,Z1504,(R u55 Z2607 55),Z3896⟩,⟨Z819,Z1782,Z2912,Z3971⟩,⟨(R u18 Z1094 18),Z2109,Z3319,Z4047⟩⟩,⟨⟨⟨Z343,Z4144,Z343,Z343⟩,(R (R Z1366 u31 31) u59 59),Z2356,Z3733⟩,⟨Z659,Z1545,Z2690,Z3916⟩,⟨(R u82 Z902 82),Z1854,Z2971,(R Z3993 u103 103)⟩,⟨(R u55 Z1142 55),(R u98 Z2157 98),Z3424,Z4064⟩⟩⟩,⟨⟨⟨⟨Z88,Z4095,Z88,Z88⟩,Z1204,Z2228,Z3536⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1406,Z2380,Z3816⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2781,(R Z3939 u76 76)⟩,⟨Z970,(R u55 Z1974 55),Z3071,Z4017⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,(R Z2271 u76 76),Z3613⟩,⟨Z536,(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3863⟩,⟨Z789,(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),Z3958⟩,⟨Z1053,Z2080,(R (R Z3200 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨Z304,Z4132,Z304,Z304⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3683⟩,⟨Z630,Z1510,(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2935 u59 59) u61 61),Z3976⟩,⟨(R u82 Z1109 82),Z2117,Z3327,Z4051⟩⟩,⟨⟨⟨(R Z378 u40 40),Z4149,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1370,Z2361,Z3741⟩,⟨Z665,(R u127 (R u95 Z1583 95) 127),Z2697,(R Z3921 u76 76)⟩,⟨(R u82 Z909 82),Z1887,Z2990,Z3997⟩,⟨Z1156,Z2166,Z3452,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4104 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1217,Z2233,Z3561⟩,⟨Z512,Z1414,(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z777,(R u95 Z1638 95),Z2788,Z3944⟩,⟨(R u18 Z981 18),(R u104 Z2052 104),(R (R Z3096 u59 59) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z557,Z1479,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z793,(R u98 Z1742 98),(R u55 Z2829 55),Z3962⟩,⟨Z1065,Z2091,Z3223,Z4039⟩⟩,⟨⟨⟨Z309,Z4136,Z309,Z309⟩,(R u82 Z1329 82),Z2332,Z3704⟩,⟨Z638,Z1515,Z2647,(R Z3906 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),Z2958,Z3980⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),Z3339,Z4056⟩⟩,⟨⟨⟨Z406,Z4154,Z406,Z406⟩,(R u95 Z1379 95),Z2365,Z3759⟩,⟨Z700,(R u127 (R u95 Z1592 95) 127),Z2732,(R Z3925 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1901 u97 97) u103 103),Z2995,Z4005⟩,⟨(R u95 Z1166 95),(R (R Z2195 u47 47) u59 59),Z3464,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4079 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1187,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1395,Z2371,Z3765⟩,⟨Z723,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3931 u76 76)⟩,⟨Z950,(R u104 (R u98 Z1932 98) 104),Z3004,Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4109 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2250,Z3579⟩,⟨Z522,Z1438,(R u104 Z2476 104),Z3841⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2805,Z3950⟩,⟨(R u82 Z1000 82),(R u104 Z2057 104),(R (R Z3120 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4125,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,Z2311,Z3633⟩,⟨Z590,Z1501,(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨Z807,Z1763,(R u104 Z2897 104),Z3967⟩,⟨(R u18 Z1082 18),Z2102,(R Z3229 u128 128),Z4044⟩⟩,⟨⟨⟨Z320,Z4141,Z320,Z320⟩,(R Z1362 u31 31),Z2343,Z3721⟩,⟨Z653,Z1539,Z2680,Z3913⟩,⟨(R u18 Z894 18),(R u104 (R u98 Z1837 98) 104),Z2965,Z3985⟩,⟨(R u55 Z1133 55),(R u98 Z2151 98),Z3399,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4087,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1196,Z2223,Z3505⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,Z2377,Z3799⟩,⟨(R (R Z747 u31 31) u47 47),Z1618,Z2753,(R Z3936 u76 76)⟩,⟨Z962,(R u104 (R u98 Z1943 98) 104),Z3015,Z4014⟩⟩,⟨⟨⟨Z159,(R Z4113 u103 103),Z159,Z159⟩,Z1239,Z2257,Z3594⟩,⟨Z530,(R (R Z1469 u31 31) u61 61),Z2511,Z3858⟩,⟨Z786,(R u34 Z1723 34),(R u63 (R u55 Z2815 55) 63),Z3955⟩,⟨Z1023,Z2064,Z3196,Z4031⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4129,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z624,Z1506,(R u55 Z2613 55),Z3897⟩,⟨Z823,Z1792,Z2922,Z3972⟩,⟨(R u18 Z1095 18),(R Z2112 u97 97),Z3321,Z4048⟩⟩,⟨⟨⟨(R Z348 u103 103),Z4145,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1367 u31 31) u59 59),Z2357,Z3735⟩,⟨Z660,Z1546,Z2691,Z3917⟩,⟨(R u82 Z903 82),Z1866,Z2977,(R Z3994 u103 103)⟩,⟨(R u55 Z1145 55),(R u98 Z2158 98),Z3432,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4099,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1205,Z2229,Z3546⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1407,Z2381,Z3817⟩,⟨(R u95 Z753 95),(R (R Z1630 u31 31) u64 64),Z2782,Z3940⟩,⟨(R u18 Z971 18),(R u55 Z1977 55),(R (R Z3092 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4117,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,(R Z2275 u76 76),Z3614⟩,⟨Z551,(R u95 Z1474 95),(R Z2539 u97 97),Z3864⟩,⟨Z790,(R u98 Z1737 98),(R u63 (R u55 Z2823 55) 63),Z3959⟩,⟨Z1058,Z2083,(R (R Z3201 u61 61) u64 64),Z4035⟩⟩,⟨⟨⟨Z305,Z4133,Z305,Z305⟩,(R u82 Z1322 82),Z2329,Z3684⟩,⟨Z632,Z1512,(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z3977⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3328,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u104 Z394 104),Z4150,(R u104 Z394 104),(R u104 Z394 104)⟩,(R u95 Z1372 95),Z2362,Z3745⟩,⟨Z670,(R u127 (R u95 Z1586 95) 127),Z2699,(R Z3922 u76 76)⟩,⟨(R u82 Z910 82),Z1888,Z2991,Z3998⟩,⟨(R u95 Z1157 95),Z2170,Z3460,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4105 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2235,Z3572⟩,⟨Z513,Z1424,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3833⟩,⟨Z778,(R u95 Z1640 95),Z2789,Z3945⟩,⟨(R u18 Z983 18),(R u104 Z2053 104),Z3111,Z4023⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1268,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z558,(R u95 Z1484 95),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,Z3963⟩,⟨Z1069,Z2093,(R (R Z3224 u125 125) u128 128),Z4040⟩⟩,⟨⟨⟨Z310,Z4137,Z310,Z310⟩,(R u82 Z1331 82),Z2333,Z3706⟩,⟨Z648,Z1516,Z2652,Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1826 98) 104),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R u82 Z1121 82),(R u34 Z2131 34),Z3341,Z4057⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1381,Z2367,Z3760⟩,⟨Z703,(R u127 (R u95 Z1594 95) 127),Z2733,(R Z3926 u76 76)⟩,⟨Z917,Z1905,Z2997,Z4006⟩,⟨(R u95 Z1169 95),(R (R Z2196 u47 47) u59 59),Z3465,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1398,Z2374,Z3773⟩,⟨Z724,(R u95 Z1600 95),(R (R Z2750 u119 119) u125 125),(R Z3933 u76 76)⟩,⟨Z952,(R u98 Z1936 98),Z3007,Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,Z2252,Z3589⟩,⟨Z524,(R Z1441 u76 76),(R u104 Z2479 104),Z3848⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2808 55) 63),Z3951⟩,⟨(R u82 Z1007 82),(R u104 (R Z2058 u103 103) 104),(R (R Z3122 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨Z249,Z4126,Z249,Z249⟩,Z1282,Z2320,Z3635⟩,⟨Z618,Z1502,Z2594,Z3881⟩,⟨Z813,Z1769,(R u104 Z2901 104),(R Z3969 u103 103)⟩,⟨(R u18 Z1083 18),Z2103,Z3317,Z4045⟩⟩,⟨⟨⟨Z323,Z4142,Z323,Z323⟩,(R (R Z1363 u31 31) u59 59),Z2345,Z3722⟩,⟨Z654,Z1541,Z2681,Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2966,Z3986⟩,⟨(R u55 Z1136 55),(R u98 Z2152 98),Z3412,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1199,Z2224,Z3521⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,Z2378,Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1627 u31 31),Z2773,(R Z3937 u76 76)⟩,⟨Z963,(R u98 Z1948 98),Z3016,Z4015⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,Z1242,Z2261,Z3595⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),Z2525,Z3860⟩,⟨Z787,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2817 55) 63),Z3956⟩,⟨Z1038,Z2070,(R (R Z3198 u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z626,Z1508,Z2623,Z3898⟩,⟨(R Z824 u76 76),(R (R Z1794 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z3974⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),Z3323,Z4049⟩⟩,⟨⟨⟨Z353,Z4146,Z353,Z353⟩,(R u95 Z1368 95),Z2358,Z3737⟩,⟨Z663,Z1547,Z2692,(R Z3918 u76 76)⟩,⟨(R u82 Z906 82),Z1867,Z2978,Z3995⟩,⟨(R u55 Z1148 55),(R u98 Z2160 98),Z3434,(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4101,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1212,Z2230,Z3553⟩,⟨(R u65 Z452 65),Z1412,Z2435,Z3823⟩,⟨(R u95 Z756 95),(R (R Z1631 u31 31) u64 64),Z2783,Z3942⟩,⟨(R u18 Z972 18),(R (R Z1980 u40 40) u47 47),(R (R Z3093 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,Z2276,Z3615⟩,⟨Z554,(R u95 Z1475 95),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z791,(R u98 Z1739 98),(R u63 (R u55 Z2824 55) 63),Z3960⟩,⟨Z1059,Z2086,Z3220,Z4036⟩⟩,⟨⟨⟨Z307,Z4134,Z307,Z307⟩,(R u82 Z1323 82),Z2330,Z3697⟩,⟨Z633,Z1513,(R (R Z2645 u119 119) u123 123),Z3903⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1803 34),Z2946,Z3978⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3333,Z4054⟩⟩,⟨⟨⟨(R u104 Z395 104),Z4151,(R u104 Z395 104),(R u104 Z395 104)⟩,(R u95 Z1373 95),Z2363,Z3756⟩,⟨Z671,(R u127 (R u95 Z1588 95) 127),Z2700,(R Z3923 u76 76)⟩,⟨(R u82 Z912 82),Z1898,Z2992,Z3999⟩,⟨(R u95 Z1160 95),(R (R Z2191 u47 47) u59 59),Z3462,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4106 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,Z2240,Z3574⟩,⟨Z517,Z1427,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3835⟩,⟨Z779,Z1643,Z2793,Z3946⟩,⟨(R u18 Z985 18),(R u104 Z2054 104),Z3112,Z4024⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1271,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R Z559 u76 76),(R u95 Z1485 95),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z795,Z1746,(R u55 Z2860 55),Z3964⟩,⟨Z1070,Z2096,(R (R Z3225 u125 125) u128 128),Z4041⟩⟩,⟨⟨⟨Z315,Z4138,Z315,Z315⟩,(R u82 Z1332 82),Z2337,Z3716⟩,⟨Z650,Z1533,Z2670,Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3982⟩,⟨Z1126,(R u34 Z2137 34),Z3372,Z4058⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1384 95),Z2368,Z3762⟩,⟨Z709,(R u127 (R u95 Z1595 95) 127),Z2736,(R (R Z3928 u76 76) u103 103)⟩,⟨Z926,(R u34 Z1911 34),Z2998,Z4007⟩,⟨(R Z1178 u119 119),Z2198,Z3467,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨⟨(R u1 Z426 1),Z4161,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,Z2375,Z3774⟩,⟨Z729,Z1606,(R Z2751 u125 125),(R Z3934 u76 76)⟩,⟨Z953,(R u98 Z1937 98),Z3010,Z4012⟩⟩,⟨⟨⟨Z146,(R Z4111 u103 103),Z146,Z146⟩,Z1229,Z2254,Z3591⟩,⟨Z525,Z1447,(R (R Z2484 u111 111) u128 128),Z3849⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2811 55) 63),Z3952⟩,⟨(R u82 Z1009 82),(R u104 (R Z2059 u103 103) 104),(R Z3123 u128 128),Z4029⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,Z1288,(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z621,Z1503,(R u55 Z2601 55),(R Z3895 u76 76)⟩,⟨Z818,Z1780,(R (R Z2907 u119 119) u128 128),Z3970⟩,⟨(R u18 Z1089 18),Z2106,Z3318,Z4046⟩⟩,⟨⟨⟨Z331,Z4143,Z331,Z331⟩,(R (R Z1364 u31 31) u59 59),Z2351,Z3724⟩,⟨Z657,Z1542,Z2682,Z3915⟩,⟨(R u82 Z901 82),Z1852,Z2969,Z3988⟩,⟨(R u55 Z1139 55),(R u98 Z2154 98),Z3417,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4093,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1202,Z2226,Z3524⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2379,Z3813⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2776,(R Z3938 u76 76)⟩,⟨Z964,(R u55 Z1970 55),Z3017,Z4016⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4115,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1247,Z2266,Z3596⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3861⟩,⟨Z788,(R u98 Z1735 98),(R u63 (R u55 Z2820 55) 63),Z3957⟩,⟨Z1046,Z2076,(R (R Z3199 u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨Z302,Z4131,Z302,Z302⟩,(R u82 Z1316 82),(R Z2327 u125 125),Z3680⟩,⟨Z628,Z1509,Z2624,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3975⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),Z3325,Z4050⟩⟩,⟨⟨⟨(R Z377 u40 40),Z4148,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1369,Z2359,Z3739⟩,⟨Z664,Z1548,Z2696,(R Z3919 u76 76)⟩,⟨(R u82 Z907 82),Z1886,Z2989,Z3996⟩,⟨(R Z1150 u31 31),(R u98 Z2163 98),Z3439,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4103 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1215,Z2231,Z3559⟩,⟨(R Z484 u2 2),Z1413,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3824⟩,⟨(R Z772 u111 111),(R u95 Z1635 95),Z2787,Z3943⟩,⟨(R u18 Z974 18),(R u104 Z2051 104),(R (R Z3094 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4119,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1260,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z556,Z1478,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z792,(R u98 Z1740 98),(R u63 (R u55 Z2826 55) 63),Z3961⟩,⟨Z1064,Z2089,Z3221,(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z308,Z4135,Z308,Z308⟩,(R u82 Z1325 82),Z2331,Z3703⟩,⟨Z634,Z1514,(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),Z2948,Z3979⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3337,Z4055⟩⟩,⟨⟨⟨(R u104 Z399 104),Z4153,(R u104 Z399 104),(R u104 Z399 104)⟩,(R u95 Z1378 95),Z2364,Z3758⟩,⟨Z695,(R u127 (R u95 Z1589 95) 127),(R u55 Z2704 55),(R Z3924 u76 76)⟩,⟨(R u82 Z914 82),(R (R Z1900 u97 97) u103 103),Z2994,Z4000⟩,⟨(R u95 Z1163 95),(R (R Z2193 u47 47) u59 59),Z3463,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4107 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,Z2242,Z3575⟩,⟨Z518,Z1429,(R (R Z2461 u40 40) u64 64),Z3837⟩,⟨Z780,(R Z1658 u128 128),Z2794,Z3947⟩,⟨(R u82 Z997 82),(R u104 Z2055 104),(R (R Z3118 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,Z2307,Z3620⟩,⟨Z571,Z1490,(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨Z796,Z1751,(R u55 Z2863 55),Z3965⟩,⟨Z1076,Z2097,(R (R Z3226 u125 125) u128 128),Z4042⟩⟩,⟨⟨⟨Z317,Z4139,Z317,Z317⟩,Z1341,Z2339,Z3718⟩,⟨Z651,Z1535,Z2678,Z3910⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z3983⟩,⟨Z1129,(R u98 Z2145 98),Z3385,Z4059⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1391 u123 123),Z2369,Z3763⟩,⟨Z720,(R u127 (R u95 Z1597 95) 127),Z2745,(R Z3929 u76 76)⟩,⟨Z937,(R u34 Z1922 34),Z3001,Z4008⟩,⟨Z1182,Z2205,Z3488,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
