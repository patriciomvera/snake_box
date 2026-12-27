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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686285) (lf 120410819158163) (lf 3187075)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 121510733373595) (lf 3178821)) (node (lf 120407194820747) (lf 1548349) (lf 1908841) (lf 3506557)) (node (lf 1876149) (lf 15503794375) (lf 1666395641519816754) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 11745452199) (lf 14832804051) (lf 3277077)) (node (lf 117108525670547) (lf 12416639155) (lf 6241755165) (lf 3359067)) (node (lf 1302559) (lf 139100906021037) (lf 7181459531) (lf 128652524994576)) (node (lf 6715398561535624495238) (lf 1908937) (lf 112434528969722038816768052) (lf 1335363))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 119311441748167) (lf 3162407)) (node (lf 118209782145171) (lf 31339772715033) (lf 193520221224992) (lf 3342691)) (node (lf 2214846489) (lf 1499311) (lf 110016382146554406048989228) (lf 827416)) (node (lf 12416589993) (lf 6241755211) (lf 9298276040562678857908) (lf 16912449571))) (node (node (node (lf 25840603750407) (lf 15705350250) (lf 25840603750407) (lf 25840603750407)) (lf 92487031319405306755432466) (lf 8120901657) (lf 3424567)) (node (lf 32437673615379) (lf 1531963) (lf 57731273482279) (lf 3277173)) (node (lf 352291) (lf 614467) (lf 876647) (lf 126454307012636)) (node (lf 129205167022219) (lf 1646737) (lf 68727329235005) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 133605092909203) (lf 3285391)) (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 120960977617050) (lf 3162439)) (node (lf 6862900449933387776138) (lf 68723839311931) (lf 132506789404873) (lf 85771570872336)) (node (lf 56628540153895) (lf 15503777927) (lf 134706483585203) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 16443449557) (lf 3391773)) (node (lf 17044108140551) (lf 101717107859607) (lf 139103053766861) (lf 3539291)) (node (lf 1288046537603203086) (lf 139101174472861) (lf 130307900334251) (lf 138548129792016)) (node (lf 1384489) (lf 58829979607051) (lf 136905641320661) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 132504104607917) (lf 118761685926038) (lf 3244331)) (node (lf 819742003734659206) (lf 66524816023605) (lf 1053968771944571042) (lf 3178861)) (node (lf 2214830105) (lf 1581121) (lf 139104127639757) (lf 16107044888)) (node (lf 1400875) (lf 15906480331) (lf 1693419988130136120) (lf 105564793733166))) (node (node (node (lf 9731956871) (lf 16242221170) (lf 9731956871) (lf 9731956871)) (lf 133603213631667) (lf 119311374647496) (lf 3359035)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 6913024071) (lf 3375481)) (node (lf 1400995) (lf 630857) (lf 1974385) (lf 136349911810076)) (node (lf 3288703019) (lf 131955087179920) (lf 1711436585126035516) (lf 119858981978166)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1089990970819895442) (lf 3449251)) (node (lf 12013707411) (lf 1499191) (lf 6241869909) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 136905372803273) (lf 100065222246416)) (node (lf 88859811084653856798556166) (lf 7047028807) (lf 134156727763122) (lf 11678277678))) (node (node (node (lf 1138699) (lf 16107044931) (lf 1138699) (lf 1138699)) (lf 62126769446959) (lf 9003002018649834406036) (lf 3490079)) (node (lf 30238650327059) (lf 12282290327) (lf 139103053652125) (lf 3440993)) (node (lf 720663361889681550) (lf 9298023808194401697964) (lf 129758144512170) (lf 1335320)) (node (lf 3825606697) (lf 129207314784459) (lf 134706483601589) (lf 15704342563))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607889) (lf 1777753) (lf 3522863)) (node (lf 963870386419851398) (lf 136901614297269) (lf 860261) (lf 3211631)) (node (lf 35736342700049) (lf 1441187618913452064) (lf 139104396091565) (lf 86871887822876)) (node (lf 58827831894059) (lf 15906611405) (lf 136904835801273) (lf 11677769774))) (node (node (node (lf 11745222795) (lf 16913309820) (lf 11745222795) (lf 11745222795)) (lf 8929061900174174208146) (lf 1794139) (lf 3522875)) (node (lf 87421711769739) (lf 12685107379) (lf 128108608643239) (lf 3506553)) (node (lf 10773348927599370633250) (lf 1876169) (lf 16175177961) (lf 95668115193886)) (node (lf 4094042157) (lf 63228026183699) (lf 139104127525053) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 12885729344) (lf 2617368583) (lf 2617368583)) (lf 3154436111) (lf 7852433491) (lf 3326217)) (node (lf 12013756563) (lf 1396146674501828646) (lf 68725718605853) (lf 3408215)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 9150666052578913616040) (lf 117657408552976)) (node (lf 127004935774343) (lf 1646791) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 119861129461846) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 1540279456911474758) (lf 3227941)) (node (lf 47830836371463) (lf 66524279136309) (lf 23623073880) (lf 3162467)) (node (lf 35736342749213) (lf 1581215) (lf 129207784521898) (lf 12885426200)) (node (lf 89464347826477860678582280) (lf 15772246155) (lf 139104664330421) (lf 16241279011))) (node (node (node (lf 17043571204107) (lf 138553095848026) (lf 17043571204107) (lf 17043571204107)) (lf 32439284424723) (lf 5973401625) (lf 3309875)) (node (lf 1269787) (lf 136902151184553) (lf 1908965) (lf 3391859)) (node (lf 88521357631633) (lf 12953460897) (lf 9298240007367613317292) (lf 105563585773596)) (node (lf 129205167038635) (lf 13557612686) (lf 136904768684216) (lf 131953073193006))) (node (node (node (lf 6420178585566483398790) (lf 136354877866086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094107701) (lf 1558296054712582170) (lf 3440961)) (node (lf 102814874558603) (lf 12550824107) (lf 127558852821158) (lf 3375485)) (node (lf 1482921) (lf 125358554317000) (lf 132506990739632) (lf 10603749406)) (node (lf 12684992683) (lf 120410953392339) (lf 139104060407996) (lf 138550679928886))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 133604958691475) (lf 3195139)) (node (node (lf 1812111379) (lf 138554169589866) (lf 1812111379) (lf 1812111379)) (lf 12148170901) (lf 120410684874907) (lf 3260741)) (node (lf 120409073901723) (lf 35738222026805) (lf 66528037642313) (lf 3539325)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 1666395641519685682) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 11745452175) (lf 16443416787) (lf 3424537)) (node (lf 116560313360530) (lf 101717107957911) (lf 8389369885) (lf 3391835)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 7181459499) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 15638143177) (lf 112434676543674628493180980) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 132503030849705) (lf 119311441748119) (lf 3211559)) (node (lf 118208171532423) (lf 66524279136297) (lf 1859683) (lf 3178857)) (node (lf 35736342749201) (lf 1499295) (lf 139104396091627) (lf 1875992)) (node (lf 15637815465) (lf 7315497035) (lf 2039929) (lf 16912769148))) (node (node (node (lf 9961448974183116652550) (lf 16107044965) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 133602945179827) (lf 136903762043093) (lf 3506487)) (node (lf 50029859659795) (lf 33539064487979) (lf 7047274567) (lf 3309941)) (node (lf 417827) (lf 680003) (lf 876591) (lf 128653330300956)) (node (lf 6862972516324592599178) (lf 1974417) (lf 1711436585663037532) (lf 105565330604086)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 133605361344659) (lf 3293443)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 120960977551514) (lf 3211591)) (node (lf 8043618172539877081226) (lf 68723570860085) (lf 132506789404841) (lf 86871082516496)) (node (lf 30239724199943) (lf 127008023044231) (lf 133605898215603) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 14564368533) (lf 3359007)) (node (lf 30238650343447) (lf 12282388647) (lf 121510733389981) (lf 3318163)) (node (lf 10671579287) (lf 139100905971869) (lf 130307900137643) (lf 10469212184)) (node (lf 3288670247) (lf 12175328511995280900106) (lf 136905641320629) (lf 1876131))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 972895731106496662) (lf 3309867)) (node (lf 963857191810515078) (lf 66524816023593) (lf 1089997568963535010) (lf 3244397)) (node (lf 35736342732817) (lf 35738222010417) (lf 139104127639725) (lf 16241279000)) (node (lf 32438747504683) (lf 1810637) (lf 1693419987324829752) (lf 11677491246))) (node (node (node (lf 10671497359) (lf 16643981413) (lf 10671497359) (lf 10671497359)) (lf 133602945163411) (lf 136354006221012) (lf 3391803)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 6913024039) (lf 3408249)) (node (lf 1466531) (lf 11953940565911115726914) (lf 7584194665) (lf 138548935098396)) (node (lf 4094009387) (lf 1728595) (lf 139104664527069) (lf 12214640694)))) (node (node (node (node (lf 1006706695) (lf 12885450816) (lf 1006706695) (lf 1006706695)) (lf 3288719375) (lf 1089990970954113170) (lf 3514795)) (node (lf 10403111059) (lf 31339772796951) (lf 6241869901) (lf 3293523)) (node (lf 103914386186389) (lf 68723839311917) (lf 136905372803241) (lf 102264245534736)) (node (lf 100617059377319) (lf 4899528713) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 2885787659) (lf 16241279043) (lf 2885787659) (lf 2885787659)) (lf 62125695688721) (lf 1761367) (lf 3522847)) (node (lf 47830836371475) (lf 828762948696850582) (lf 995415378645057692) (lf 3490145)) (node (lf 1318945) (lf 1581243) (lf 1062978719843958954) (lf 11677319192)) (node (lf 3288670217) (lf 129206375243915) (lf 139104933028053) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 5973401685) (lf 3211569)) (node (lf 31338296188951) (lf 136902151184567) (lf 893029) (lf 3244399)) (node (lf 2214797329) (lf 1441187618913386528) (lf 132507057627309) (lf 95667980976156)) (node (lf 58827831861259) (lf 1663175) (lf 136905574121688) (lf 15369355310))) (node (node (node (lf 10671480967) (lf 128658296356966) (lf 10671480967) (lf 10671480967)) (lf 1482805) (lf 51133398278171) (lf 3350935)) (node (lf 120407194837147) (lf 12685107371) (lf 128108608413863) (lf 3539321)) (node (lf 1417379) (lf 1745101) (lf 132507057856689) (lf 100066161770526)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 139104597410012) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 15369502784) (lf 4764852231) (lf 4764852231)) (lf 11142049619144025096206) (lf 7852466261) (lf 3244303)) (node (lf 14161240211) (lf 1396146674501828630) (lf 8389369941) (lf 3424599)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 1925227) (lf 119856431841296)) (node (lf 127005875364007) (lf 14564270279) (lf 68727329415253) (lf 12885426211))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 1540279456911474710) (lf 3260709)) (node (lf 47832447049751) (lf 35737953558569) (lf 193520221224992) (lf 3195235)) (node (lf 2214846493) (lf 1532087) (lf 1941613) (lf 548888)) (node (lf 11879653543) (lf 129207314768011) (lf 9298276040563618513076) (lf 16241680498))) (node (node (node (lf 17043571204103) (lf 15435874405) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 66526426882073) (lf 3326259)) (node (lf 32437673631771) (lf 864792845495992488) (lf 1941733) (lf 3424627)) (node (lf 106113677893777) (lf 106115557171377) (lf 925803) (lf 10469531676)) (node (lf 129204227498123) (lf 1974477) (lf 1121530463204868280) (lf 133052584837166))) (node (node (node (lf 10035244966473436872712) (lf 138553901154406) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 7852204085) (lf 1558295504352788506) (lf 3506497)) (node (lf 120407060603019) (lf 12550824091) (lf 1044962122311188646) (lf 3391869)) (node (lf 1876137) (lf 1630279) (lf 1990771) (lf 117658348077086)) (node (lf 11611234445) (lf 133605092925651) (lf 1139544861982818492) (lf 105565599039546))))) (node (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 133605361377491) (lf 3227907)) (node (node (lf 3422724115) (lf 133057014022256) (lf 3422724115) (lf 3422724115)) (lf 16443154611) (lf 120960977617098) (lf 3293509)) (node (lf 120409073868947) (lf 35738222026797) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 1368103) (lf 15503909063) (lf 1666395090623021106) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 14295916693) (lf 3490073)) (node (lf 1237015) (lf 12416639143) (lf 139103053766869) (lf 3440987)) (node (lf 1288047087694594062) (lf 139101174472885) (lf 7181262891) (lf 133050571571216)) (node (lf 8486322021408760414342) (lf 1663051) (lf 112434676557187076642734132) (lf 14362632278))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 132504104607919) (lf 118211661586583) (lf 3309863)) (node (lf 118209782210711) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 2214846481) (lf 1433759) (lf 132507057873101) (lf 15435874328)) (node (lf 15637881001) (lf 1679563) (lf 1693419988130267224) (lf 100067235512366))) (node (node (node (lf 9731956875) (lf 16108003440) (lf 9731956875) (lf 9731956875)) (lf 133603213615283) (lf 136903762043081) (lf 3522871)) (node (lf 32437673615371) (lf 33539064487963) (lf 7047274535) (lf 3342709)) (node (lf 811043) (lf 811075) (lf 843823) (lf 131951865233436)) (node (lf 8633913990596238000266) (lf 16174915729) (lf 1711436585663037500) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 26941189349415) (lf 981902380739747986) (lf 3326211)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 12685058197) (lf 120410617757850) (lf 3342663)) (node (lf 1286173) (lf 68723570860077) (lf 136904835915977) (lf 10939924496)) (node (lf 56628540203047) (lf 1035945575462789254) (lf 134156727894226) (lf 138549069316126))) (node (node (node (lf 9740205152083657170950) (lf 15435874371) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622121) (lf 16443482325) (lf 3408159)) (node (lf 47830836387863) (lf 12282388631) (lf 139103053766813) (lf 3375457)) (node (lf 10671579279) (lf 139100905906333) (lf 129207851638955) (lf 10603446296)) (node (lf 3825541159) (lf 14698520779) (lf 139104664576213) (lf 15435874339))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 118761685827734) (lf 3326251)) (node (lf 963870386419851410) (lf 66524816023577) (lf 1089999767986790562) (lf 3342701)) (node (lf 2214830097) (lf 11806208974138999439392) (lf 130307900154029) (lf 16643981336)) (node (lf 58827831877675) (lf 1941709) (lf 136905641238745) (lf 117659421818926))) (node (node (node (lf 11745239183) (lf 16644874360) (lf 11745239183) (lf 11745239183)) (lf 133603213598867) (lf 136354006221000) (lf 3440955)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 6912794663) (lf 3424633)) (node (lf 1859747) (lf 1679561) (lf 7584194609) (lf 10603487262)) (node (lf 3020251149) (lf 63228026216531) (lf 139104664527037) (lf 15369420854)))) (node (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 3154468903) (lf 1744981) (lf 3547567)) (node (lf 12013723795) (lf 31339772698647) (lf 8389369947) (lf 3342675)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 8855486620552901755048) (lf 105562780467216)) (node (lf 127005338443943) (lf 7047159881) (lf 2007157) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 35737416605713) (lf 48934106587159) (lf 3178789)) (node (lf 47832446984211) (lf 1515577) (lf 1135028616763637916) (lf 3514795)) (node (lf 18144022470681) (lf 1581239) (lf 129758144315562) (lf 12214255640)) (node (lf 7046832169) (lf 15772377291) (lf 139104933028021) (lf 16107044899))) (node (node (node (lf 918828891648401546) (lf 133055537627226) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 5973401673) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 958565) (lf 3285391)) (node (lf 4362346521) (lf 1441187618644951072) (lf 8855504637150434525356) (lf 100066027552796)) (node (lf 90068884478223274941366282) (lf 1663119) (lf 136905574121656) (lf 126455514972206))) (node (node (node (lf 11745222791) (lf 131956831289446) (lf 11745222791) (lf 11745222791)) (lf 3825639475) (lf 1558296054712647754) (lf 3375425)) (node (lf 102814874558611) (lf 12685107355) (lf 127008828350631) (lf 3187075)) (node (lf 1482915) (lf 1876173) (lf 16175177905) (lf 102265185058846)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 139104597409980) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 11879702699) (lf 7852433429) (lf 3522833)) (node (lf 14161436819) (lf 1396146674501730326) (lf 6241820701) (lf 3490135)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 7315742795) (lf 15369109520)) (node (lf 127005338427527) (lf 15638012103) (lf 68727329415221) (lf 12886237248))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 1540279456911376406) (lf 3309861)) (node (lf 47832446984199) (lf 35737953558553) (lf 23623073824) (lf 3228003)) (node (lf 18144022437905) (lf 1532079) (lf 68727060930667) (lf 14362001432)) (node (lf 12416524455) (lf 1053962173263995018) (lf 9150688575524852891828) (lf 16643981347))) (node (node (node (lf 25840603766799) (lf 15436914790) (lf 25840603766799) (lf 25840603766799)) (lf 92484965266054652776169490) (lf 8120901717) (lf 3359031)) (node (lf 50029859676187) (lf 1116998273120780468) (lf 2007269) (lf 3506547)) (node (lf 105563922088080) (lf 869298094524989600) (lf 925799) (lf 117658213859356)) (node (lf 129205167055019) (lf 1679505) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 9731956877) (lf 131957099724906) (lf 9731956877) (lf 9731956877)) (lf 4094074901) (lf 121510733439179) (lf 3522881)) (node (lf 120409073885339) (lf 12550758555) (lf 127558852591782) (lf 3416479)) (node (lf 1482925) (lf 12027736542807803314182) (lf 64329148424243) (lf 119857371365406)) (node (lf 15906218155) (lf 118211795902611) (lf 1139544861982818492) (lf 12482797626))))) (node (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 120410953375891) (lf 3260675)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 990912328639266970) (lf 3342661)) (node (lf 120409073868939) (lf 35738222026781) (lf 136905372803303) (lf 9663873040)) (node (lf 30239724216359) (lf 14430036103) (lf 134706483716307) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 14832836821) (lf 3522841)) (node (lf 17044108140563) (lf 12416639127) (lf 121510733455517) (lf 3490139)) (node (lf 1288047087694561294) (lf 139101174472877) (lf 130307900334283) (lf 136349106503696)) (node (lf 8486322024707295297670) (lf 50032947060747) (lf 139104933028083) (lf 14630469667))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 118761685926086) (lf 3408169)) (node (lf 118209782145159) (lf 35737953542169) (lf 133606435250403) (lf 3342697)) (node (lf 4362346527) (lf 864793395251757214) (lf 132507057873069) (lf 15704342552)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 1693419988130267192) (lf 102266258800686))) (node (node (node (lf 87420906365063) (lf 16241279077) (lf 87420906365063) (lf 87420906365063)) (lf 133602810945683) (lf 1117012018962530504) (lf 3211577)) (node (lf 50029859659787) (lf 33539064422427) (lf 57731273252903) (lf 3252619)) (node (lf 1368227) (lf 598083) (lf 1648379043383132206) (lf 133051376877596)) (node (lf 1417261) (lf 16174882961) (lf 1711436585662906428) (lf 117659958689846)))) (node (node (node (node (lf 89070240874630) (lf 136351925076026) (lf 89070240874630) (lf 89070240874630)) (lf 3288719403) (lf 1089988771796639890) (lf 3350935)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 1810525) (lf 3342667)) (node (lf 51131384569877) (lf 68723570860061) (lf 136904835915945) (lf 95667175669776)) (node (lf 56628540137479) (lf 1646665) (lf 134156727894194) (lf 11677319203))) (node (node (node (lf 109960827576454) (lf 15704342595) (lf 109960827576454) (lf 109960827576454)) (lf 35737416622097) (lf 16443416725) (lf 3440927)) (node (lf 47832447000599) (lf 100617327796375) (lf 139103053717661) (lf 3408225)) (node (lf 10671546511) (lf 7084401006900703232156) (lf 129758144512202) (lf 286744)) (node (lf 7046766631) (lf 15772262603) (lf 139104664576181) (lf 15436374118))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 118211594469526) (lf 3440943)) (node (lf 963870385950048390) (lf 94298575369917379513745432) (lf 827491) (lf 3162479)) (node (lf 4362346525) (lf 1441187618913452080) (lf 139104396091597) (lf 16912449560)) (node (lf 32438747488267) (lf 1679501) (lf 136905641238713) (lf 119858445107246))) (node (node (node (lf 10671480971) (lf 16912449637) (lf 10671480971) (lf 10671480971)) (lf 6863008549520194945170) (lf 136354006204616) (lf 3506491)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 128108608643271) (lf 3449251)) (node (lf 368681) (lf 1745097) (lf 7584161841) (lf 10940039198)) (node (lf 7315234859) (lf 63227757748243) (lf 139104664395965) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 3154468879) (lf 5973385299) (lf 3383707)) (node (lf 14161207443) (lf 11437233557518980268054) (lf 6241869853) (lf 3359063)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 9150634525732254580904) (lf 9664225296)) (node (lf 127005875314855) (lf 7047028745) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 47834326425623) (lf 3195173)) (node (lf 30238650327047) (lf 35737953558581) (lf 1135028616360984732) (lf 3539297)) (node (lf 18144022470673) (lf 1581231) (lf 1062978719843958954) (lf 12482723864)) (node (lf 7046897705) (lf 14698504331) (lf 136905641074869) (lf 16107462768))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 8120901719) (lf 3277107)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 1876195) (lf 3359091)) (node (lf 4362346513) (lf 12953559225) (lf 9298226494919463764140) (lf 102265050841116)) (node (lf 129204361732267) (lf 1630351) (lf 136905573990584) (lf 128654538260526))) (node (node (node (lf 11745353871) (lf 133056342933606) (lf 11745353871) (lf 11745353871)) (lf 7852171315) (lf 1558296054712647706) (lf 3408193)) (node (lf 120407060603027) (lf 103916399648939) (lf 127558852821190) (lf 3219847)) (node (lf 1417385) (lf 1876181) (lf 16175145137) (lf 105563719991326)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 139104597278908) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 128655746220096) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 14564368595) (lf 3178773)) (node (lf 10182981059645553156114) (lf 1396146124410372118) (lf 8389369933) (lf 3539287)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 7315742763) (lf 126453501706256)) (node (lf 127005875298439) (lf 1777865) (lf 68727597867061) (lf 548899))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 3326245)) (node (lf 118208171532435) (lf 66524816023607) (lf 23623041056) (lf 3309923)) (node (lf 35736342749209) (lf 1532063) (lf 68726792233005) (lf 14630469656)) (node (lf 15637749927) (lf 1679437) (lf 9298262528114529304756) (lf 16644333688))) (node (node (node (lf 25840603750411) (lf 15704342629) (lf 25840603750411) (lf 25840603750411)) (lf 92487031301390908245950482) (lf 8120901705) (lf 3408183)) (node (lf 50031738724379) (lf 1116998273120780456) (lf 1892455) (lf 3539315)) (node (lf 319523) (lf 581699) (lf 925743) (lf 119857237147676)) (node (lf 129204361715851) (lf 1974473) (lf 68727329366109) (lf 138550143057966))) (node (node (node (lf 10805715087) (lf 133056611369066) (lf 10805715087) (lf 10805715087)) (lf 12416622771) (lf 121510733439131) (lf 3547567)) (node (lf 120407194820755) (lf 102816351084699) (lf 127008761233574) (lf 3441021)) (node (lf 1876141) (lf 14430052551) (lf 1666395641519816786) (lf 10604027934)) (node (lf 12685025453) (lf 133605361361107) (lf 3162371) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f22448c405088d 0x1c52119c233047a 0x224e119870f0462 0xde244ac2cd0e91) (w 0xe641ec4897873e 0x21d42af87d49133 0x15742b287d89137 0x1c14315489b9136)) (q (w 0x48c44fc675113b 0x193e377864e9143 0x19d2451c4610e89 0x11843a448a58e0a) (w 0x3a409148a7910e 0x203c455c1471153 0x1e2456c8570f16 0x185433e48af808e))) (q (q (w 0x21e2458c3550cfb 0x184c33d48a39146 0x1bb2459c63106aa 0x22de33c88b58dde) (w 0x13da45cc39f08dd 0x227437448bb898e 0x22fe37786b0917b 0x230625f86ed8dda)) (q (w 0x51c25f48c38b92 0x213c0748806918b 0x232644e86ac918f 0x1c1437448cb824e) (w 0x233e38286ac919b 0x1ab4468c7050cd1 0x12fa46ac2ed11a7 0x9ac00748d782ae)))) (q (q (q (w 0x2336466865c91b3 0x121246dc4610e79 0x6fc28c48dd876a 0x23861e2889691bf) (w 0x238e1ee83e106f1 0x1d92472c6150c65 0xf62473c853092e 0x2ec45448e986f6)) (q (w 0x1d92476c14711d7 0x158443a48ef860e 0x3a409248f18ab6 0xf6247ac14711e7) (w 0x9b400748f791c2 0x1bd432a48f982d6 0x5c412f86350cab 0x23f615f829891f7))) (q (q (w 0x170247fc309069d 0xc2c2f249018516 0xe7c22649038b3e 0x2ac09349058732) (w 0x9fc13749078282 0x7e40fe85f49213 0x243646886749217 0x107c470490f85d2)) (q (w 0x244e0cd84f89223 0x14ba48ac5a70b21 0x227c09349178a86 0xc6c408491986a6) (w 0xc8c3fd431b904e 0x1aba18dc31b0652 0x1dc248dc6fb0dfa 0x247e19c891d866e))))) (q (q (q (q (w 0x1be2490c7a5001d 0x1ad435949238c2e 0x12f4493c67b124b 0x1982495c3531253) (w 0x24b614e86118c22 0x19da497c8c90979 0x3a498c6fb0dfa 0x1a82499c0f701f6)) (q (w 0x24de35689358e0a 0x19aa49cc6130cdd 0x24ee316866b8dfa 0x200249cc9390d4d) (w 0x3a49ec7991266 0x3d407c87a98f52 0x1be207ac93d01fa 0x1f0c00740f9926a))) (q (q (w 0x1e763ce800e927b 0x1a1a3ccc799001d 0x24fe31f836b0c1e 0x250625483ad0915) (w 0x3a4a1c92706a5 0x19723d5c3790f56 0x22dc2e449458e0a 0x25264a28674928f)) (q (w 0x954175494b853a 0x253e3098662929b 0x17ca4a8c631053a 0x1a6a4a9c4db09ba) (w 0x255e31789558dde 0x1c1434b4959887a 0x18ba4aec6e912b7 0x1e54007495f8c22)))) (q (q (q (w 0x194630a86508f2b 0x20543f382bf108d 0x258e254837892c3 0x25963f384570fed) (w 0x1bea4b3c95b0d59 0x184c31849698dfa 0x18c645286968c27 0x18ec13086090cad)) (q (w 0x20f43d281828c13 0x2296340836a8f4b 0x25ae26d84dd0be9 0x1f0e43887c30305) (w 0x21c62af85650a09 0x183e0b8860f0c7d 0x175a31fc6970879 0x13742c7496d8b4e))) (q (q (w 0x101c224496f89ae 0x25ce037879c92e3 0x3a4bac1dd0a69 0x19ac32f49778132) (w 0x25ee2d3858e92f3 0x3a4bec4c70a61 0x1bf4351497f81fe 0x11dc4c1c6991303)) (q (w 0x261e2d385d2930b 0x26264218507107d 0x6544c5c50b09f9 0x193e3278660931b) (w 0x1e12330c3b70909 0x213a4c7c7870ab6 0xc1c3b5499187da 0xc1c3b049938612)))))) (q (q (q (q (q (w 0xc1c4064995900e 0xc543ef49978ece 0x22cc09349998ea6 0x26763c8800e9337) (w 0x267e26b84dd0b19 0xebc0eb854d0a65 0x68e0b381a29343 0x145e2bc83a10a2d)) (q (w 0x268e2b0855d10f9 0x201c3c180db0ec1 0x136426e85d4934b 0xe7c1e283e8934f) (w 0x158c3ec49a987b2 0x156c3eb49ab90fa 0x13324d5c9ab0abe 0x1f724d6c04d0a6a))) (q (q (w 0x14d24d7c7cd08ae 0x15624d8c1f9040e 0xfa24d9c4db079a 0xb724dac36f06e6) (w 0xd5216ec2df02f2 0x1bbc36d42df845e 0xef24dbc66d0db7 0x26ee1ec89b9878a)) (q (w 0x19d44dec7050dad 0x270629d8578937f 0x179c4e1c93106a1 0x271e37e865e938b) (w 0x248c36b49c98db2 0x272e1c383d89247 0x3a260c6ed0981 0x155a376c0c3017e)))) (q (q (q (w 0x2434175455789b6 0x273e0aa873c939b 0x17fa327c64f0531 0x5c400086350dea) (w 0x274e28085c693a3 0x1e2a4eac4610b91 0x1bf436c49d78b2e 0x220415f881e8db3)) (q (w 0x275e4eb878c93b3 0x24edc2bd0e79 0xe32300c6010bfe 0x165c2c149dd8732) (w 0xa7446685ca93bf 0x27764ee83d893c3 0x12da4f1c2cd0e79 0xafc3a649e58842))) (q (q (w 0x243417649e7857a 0x203c0e887dc93d3 0x1f1415f87c893d7 0x27be1ef837893db) (w 0x275230ac6150ce1 0x11842608671858a 0x5b426b84ca93ab 0x27c646886f88997)) (q (w 0x27ce025804d0a71 0x14e24fac3b507b1 0x14c24fbc0470092 0x16542c049f98a86) (w 0x27f62ca85f293f7 0x27fe2ca83010bed 0x1cf2500c5430be5 0xafc3bb4a03858a))))) (q (q (q (q (w 0x281e12d8584940b 0x12144b1c4a512c5 0x282e4a4829a9413 0x283624785950bed) (w 0x17ca4bcc97905d1 0xbaa507c5f9051e 0x108c2074a1184b6 0x28562ba85549427)) (q (w 0x13ea50bc61505d1 0x10b42fc4a19830a 0x1a0437a86909437 0x28762ca85c88d23) (w 0x26724bfc97f10ad 0x123250fc07300ee 0x140427d4a21876a 0x28962d985f69447))) (q (q (w 0x289e3ec822f0e45 0x289a514c20b0462 0x61414e4a279126 0x14f629e85e89457) (w 0x1232516c2c51049 0xe141ec4a2f880a 0x28ce18787589463 0x28d6013802b089d)) (q (w 0x112451bc42706f1 0x28ee1e58a39920a 0x11224b9c07312e5 0xf1c2444a3d8736) (w 0x2446488844c947f 0x113a520c42906f1 0x109c2444a43870e 0xe6c1bc4a4586f2)))) (q (q (q (w 0x271e4e386a2948f 0x1b5e30b86d70afd 0x16fa524c42106f1 0x292e2e985d90516) (w 0x1452526c45b0b91 0x293e2e985d7038a 0x17a2398c731001d 0x274230bc6170df2)) (q (w 0x292a528c25704b2 0x5c2529c5d309ba 0xc042fc493f927e 0x295e21485f294ab) (w 0x29663e282bd0e65 0x33a264c4d70991 0x250c25d4a5b812e 0x297e202844894bb))) (q (q (w 0x298625483b10915 0x1224531c42d0b19 0x7142eb4a6587fe 0x28f42274a678ba6) (w 0x29a602e8710947b 0x17dc3ef4a6b8f8a 0x1826304817094db 0x10ea537c2f30be9)) (q (w 0x232425d4a7192ae 0x123c53ac12314e7 0x1014517848501b2 0x28fe51f848c94ef) (w 0x18b253cc0ad0245 0x24ec0924a7b8dfa 0xe841cc84fc94fb 0x2a06263858c94ff))))))) (q (q (q (q (q (q (w 0x49a541c93b05d9 0x60a542c29b12be 0x299c2f98287040e 0xc541a84a878bae) (w 0x251e4a383509513 0x185e23a86170d41 0x15e2545c3ed0fcd 0x259c25f4a8d849a)) (q (w 0x1a8a548c43d151f 0x11e445486a394f6 0x154c1bc4a7b81d2 0x14ca2a9c39f0af2) (w 0xe7c4708379079a 0x2a5646484be9527 0x36c0914a97824a 0x2b422c89589533))) (q (q (w 0xe142274a9b94f2 0x2a7e24a8478953b 0x11dc550c9370975 0x15fc35a86dc9547) (w 0x29e43994aa58d4e 0x1834339868e954f 0x14ba554c0010756 0x2ab61d78aab8a92)) (q (w 0x16a40c185470a31 0x9542c84aaf8b62 0x2ace0a087329563 0xa6c4a7c94f0d39) (w 0x2ade2ca8ab0956b 0x48c4afc95f0535 0x2aee2a187de9573 0x12ea55ec5470305)))) (q (q (q (w 0xa7a34dc69b117e 0x1acc35a866309da 0x255c09348bf8176 0x2a540914abf8876) (w 0x25664ac81229583 0x142c27c4ac38176 0xbba563c197158b 0x17a412f830d03aa)) (q (w 0x1ad433787011206 0x1f7c24a84bb0d66 0x192c32c889b0a86 0x2cc000860b0d56) (w 0x146c3c787cb0172 0x68a481c0e90a76 0x54c3994ac98376 0x1d4a566c70f1597))) (q (q (w 0x179424c8301023a 0x2aec44d4acf8bc6 0x12ec568c4951577 0x22a431587050d5a) (w 0x1d4a315c7710f8e 0x125c3ef8ad38646 0x1c1431f4ad5892a 0x29b231fc6ad117e)) (q (w 0x1cca45fc49515aa 0x123c45f4a6d815a 0x2ec31f84ba917f 0x2ace559877095af) (w 0xdaa56cc4610e65 0x34c39946878d0e 0x1a642e484bb087a 0x1bec37e86eb0d5e))))) (q (q (q (q (w 0x16b43ef84950bc6 0x116c39940d38b2a 0x15640cc8ac495b7 0xac27c4ac58306) (w 0x2b140bb8aaf09ee 0x131c2c685b10b5a 0xab42244add86e6 0x16a4231859115bf)) (q (w 0x1dc40a0862a95c3 0x1ccc230833b15c7 0x10a422480a5018a 0x2b445514ae58fba) (w 0x1834339869507ea 0x50405480a70002 0x1e3c3e5873315c6 0x1dc40748433082a))) (q (q (w 0x2b8c39940a98f8e 0xc41a180a887eb 0x9ac134800f15b2 0x2b843ee8ae50b22) (w 0x293a054c57b0f22 0x175a20aca67157a 0x99420a4abd9212 0x16442248095157a)) (q (w 0x1cca20ac5a908c6 0x1bec37e86eb0ce2 0x1f1429d84950bc6 0x2b462d687df0b2a) (w 0x12ec32ec8cf0cb9 0x2ac0a088cf8536 0x2b9649885e895c3 0x2b9e184815506a2)))) (q (q (q (w 0x2b9c574c91f0f91 0x2b843b8833f0f8e 0x226c2a187df092a 0x1ccc16282550a76) (w 0x2b442c887c508a2 0x27b40a388ce95c3 0x233e19987c50f92 0x226c2a187df092a)) (q (w 0x12bc1f1855895d7 0xa0c38787530862 0x9bc0a2813b02fa 0x1e443b88aeb0c56) (w 0x2bae12a83730fa6 0xcfc3e48ae70f8d 0x150c3ef84950672 0x2bac39982c51136))) (q (q (w 0x25405287c50a76 0x16445708ad90892 0x1f4c20a87dd15a2 0x2a63e780a90f22) (w 0x2b8c0a088bf15ad 0x105605787d50ee2 0x125415a8ae70f91 0x15c43ef85d50672)) (q (w 0x1ac3e383e90a86 0x11443998415067e 0x9542d483730a76 0x2b462b885d2882b) (w 0x1f3420a87d3149e 0x175220ac7c50b52 0x1941f485710542 0x164420a826b001e)))))) (q (q (q (q (q (w 0xf641b987910b52 0x246c2f14415871a 0x1f7c24a8ae18972 0x2b5a571c5950b5a) (w 0xc243e34ae7828a 0x23e41fa4aeb8f92 0x12fa1fac7710176 0x19438781450c7e)) (q (w 0x1f543b880bb07ea 0xce416e43f584aa 0x15d40c1802f038e 0xfa413385470ae2) (w 0xfd4037806b001e 0x1f4c3c887c5034e 0x18aa017c9af0f9a 0x1dc438781451206))) (q (q (w 0x1f1c018806f00ca 0xa441358269001e 0x15ec3c88591005e 0x2b8c3ee87cd06e6) (w 0xe341ec853b135e 0xbe3e780a9082a 0x2a605781551521 0x1a720d3c4590e65)) (q (w 0x78447c41c78d6a 0x9bc00481e285bb 0xbac4f885e887eb 0x3c08387c7061e) (w 0x1d4c06c82550132 0x1f7c2c887911266 0x121424784a5085a 0xbe29d802f091a)))) (q (q (q (w 0x25420ac3b9001d 0x10dc14f462b8892 0x11d43e280d309ce 0x197c350826b0b8a) (w 0x1bf4382800f0dd6 0x178c37d86f90772 0xe9429d8791092a 0x1f742c982550b2a)) (q (w 0x16342d687df0b52 0xcfc3b844e78a4e 0x1f3c27387d48c7f 0x16342d487dd15b6) (w 0x1222273c7cd0a4e 0x18ac27383bb12ee 0x16342c98429085a 0xbe01785270f22))) (q (q (w 0x139e35b867d1511 0x1122332c67f0cc9 0x1f3234ec4470052 0x841ec4903834e) (w 0x2b6e52183871267 0x1dc448f833f15d5 0xcec19a8aea95db 0x2bb457387c515d7)) (q (w 0x95435a87010bd2 0x2b8c25c85910d66 0x16a45684ae3892a 0x1f345718451135e) (w 0x226c1f1870f15b6 0x1f3c01787d50a76 0x138c0694abb9576 0x1bec37e86eb0b8a))))) (q (q (q (q (w 0x1f742ca84950bc6 0x1f542d687df0b52 0x1a743e689af15c7 0x149c2c684290b52) (w 0xbc29d87cf1576 0x2b9e18782ea9577 0xbec35a87c70cde 0x1d4c06c84b90d66)) (q (w 0x1f340d382550fbe 0x109c216869d0b22 0x121424784a7094a 0xed455d802f091a) (w 0xbfc0f1402f9576 0x60c563826e85ff 0x131c0fe82dd0ab2 0x13e415781a09577))) (q (q (w 0x1f12157c4c7155e 0x13e41568185053e 0xabc0bb85590a16 0x2b3c37d86fd0cbe) (w 0x2aec29c8043009a 0x11240528095001e 0x1f4c56e83730a76 0x10a42d885950f22)) (q (w 0x164c12a842d085e 0x131c2c685ad0fbe 0xee446c42af805e 0x2abc29c84f90342) (w 0x1bee263817703fa 0x13dc1bd89af01a5 0x1bec2ac81830a16 0x14ec3e782af0f9a)))) (q (q (q (w 0x1e443e98add06e6 0x16a43ee85930b62 0xbc263858d0b5a 0x1214026897681a7) (w 0x164c21680d314ca 0xbc2638add0b1a 0x226a017c7d30f22 0xbc069c3790a8a)) (q (w 0x12c17f42af8fa6 0x65c16e83f485ff 0x143c27b84f90056 0x14e414281830b82) (w 0xabc263858d0b26 0xde41e485490a9a 0xbe3e98791005e 0x11dc157c9370979))) (q (q (w 0x1dc43e480e9028e 0xcec1a183350f8e 0x1bee05d8aec87eb 0x1c0434b85e90876) (w 0x1ab43e286b50e0a 0x14ec25c83f50d66 0x2b4446cc9af092a 0xfec20f84230f9a)) (q (w 0x150c2a287df06f2 0xbc1f587d31136 0x2abe05d812292ef 0x1f3c3e983ff01a5) (w 0xde2069c02f12ee 0x2aee1fd8977879a 0xdac35c86f50d01 0x12641d286168d03)))))))) (q (q (q (q (q (q (q (w 0x2b3e3a989990a72 0x168c34286ab0dc5 0x255421d46e386d6 0x175a577c6b115bb) (w 0x6f42ec4af18542 0x60a579c50f09f2 0x108c2d583790a9a 0x131c57985d715eb)) (q (w 0x143c0cb84f895ef 0x16ac131858e95f3 0x108454385f695f7 0x15242d38379083e) (w 0x1f4c2118976950f 0x1f4c4bb4afd805e 0x2c0635684b895ff 0x2c163508b038e0a))) (q (q (w 0x7f429c83a508ea 0x125457f83730ab2 0x131c01783eb0fa6 0x122a583c5dd01a6) (w 0xf442a6853905fe 0x131c1ff83790792 0x2c1c2c787cf05ff 0x1f7c06984c715fa)) (q (w 0x1e443e9802f150e 0x1f2408e8ace95fb 0xbec17c82f10412 0x60c21284210666) (w 0xa8413f840d04de 0x2bdc57a858f013a 0x14ec2388abb15e6 0x1f7c06984c707d6)))) (q (q (q (w 0x1e443e9802f150e 0x3a543cafd08a2 0x143c02584f90332 0xf4457a85390916) (w 0xbfc1bc858f0792 0x2a1c3e783ff0816 0x131c01787d30f22 0xb7413742ff81a6)) (q (w 0xac20a4a87832e 0x146429c84f709f2 0x68220ac17703fa 0x13dc27c82630712) (w 0x2a1a55dc5190306 0x131c27b84f90712 0x2c0c34b4a8782f2 0x13fc1bd8439159f))) (q (q (w 0x1e4455d8a87037e 0x2bd626385390fa6 0x66457bc38909fd 0x2bd457ec3b9001e) (w 0x26bc3e683eb1576 0xfec20a84230b1e 0xbfc0178aff0806 0x1e443e980d3098e)) (q (w 0x1ab409984be95eb 0x12c0208705022e 0xe2421c800f0d2e 0x2a1c0df84ff06f6) (w 0x2aec57e84c70a72 0x2bd424b8753098e 0x1f344d7858f082a 0xfec21284230842))))) (q (q (q (q (w 0x1f4c3c88aff0806 0x34c263802f07d6 0x237c27f42ff85fe 0xffc4bb441589ee) (w 0x1f4c01782ff0f9e 0x1a5e28385d285ff 0x1f342a188d90fbd 0x107c21187cf0d2e)) (q (w 0x15141bc83ff07f6 0xbc1f587d305fe 0x3a4576402f81a6 0xbfe17482ef01a7) (w 0x23663e48a5906a1 0x2aca46fc5a70be5 0xbba376c7910dda 0x1c3a543c7c701d2))) (q (q (w 0x69c25c4ab382ae 0x2bd619f87c69577 0x179a57ec1bf0a29 0x98c2c84aff8b2a) (w 0x3a423c4b078b56 0x2b3e567843c9613 0x1212342c68506d5 0xa142e04b0b8762)) (q (w 0xd42586c58d0b26 0x5545744b0f93da 0xf6c1bc4ae98282 0x226c589c7d31623) (w 0x27b40ab8350962b 0x1f1a58bc3430f92 0x2b4e07480dd15a6 0x2af2348c69106d5)))) (q (q (q (w 0x3c29a81e1055a 0x112434e80950c56 0x1f1258cc79108c6 0x2b5c58dc7c70676) (w 0xd4c3e44ad781d2 0xbe417f87c6963b 0x236217fc2550392 0x1dc448f8aed0686)) (q (w 0x1f1246cc49515ae 0x175c15a82a10536 0x11d446c843508a2 0xbfc29a83a5153e) (w 0x19ec331866f0d42 0x1acc35686b50e0a 0xf8c3878acb097a 0x1f3444d82550b52))) (q (q (w 0x236624a802f0faa 0x11e258fc6b50d4d 0x37c1d282eb1272 0x1d4c0c187c71362) (w 0xc0414082f114ce 0x17d42478427095e 0x16a43e9879111be 0x23643ef4b2184aa)) (q (w 0xbc58c802f1642 0x236658a85a90b22 0x2af258cc1070919 0xbe404c842715e2) (w 0x2af629a848d090a 0x2af231fc63f0f8d 0x23643e78791076a 0x2c542d48591005e)))))) (q (q (q (q (q (w 0x2af605d829a91b3 0x7843a980550239 0x1f1c06c80dd03b2 0x179c45481230602) (w 0x1ad433f87010c66 0x51425e86b30d6e 0x2752319c70f092a 0x1f243e2873302ae)) (q (w 0x18cc3b8891f0686 0xf4c1f185350e1e 0x112422380a51136 0x2a7a319c4950fba) (w 0x2b5c0008541074e 0x1b9c47d85ff0d96 0x2ec05c80b30dea 0x2b3c0a286350c72))) (q (q (w 0x138c57681f502e2 0x17142f381b704f2 0x1bc438086a10b92 0x1acc35686b50e0a) (w 0x15a41f184b90e1e 0x1f344d78ae31136 0x1f443c787cb0c66 0xdcc017851b0af6)) (q (w 0x16543ea88d90fba 0x1254216842f0852 0xe9e58a85ad0fbe 0xe9c2ffc8dd0f9d) (w 0x2a1a1d3cb15085a 0x18ce12a81c905f2 0x29415688cf0f8d 0xf4c54f844f01d2)))) (q (q (q (w 0x9543198535074a 0x2c3c3e44633892a 0x1dc448f8aed0686 0x19ec33786a10c66) (w 0x1acc35686b50e0a 0x17fc3ee84950976 0x164446c873315d2 0x109c2f987df08a2)) (q (w 0x17fe01783a7162a 0x2c5a319c14515ad 0x18cc3b8891f15da 0xbfc29a83a5153e) (w 0x1c1433d866f0d42 0x1c3c35986ad0d6a 0x125444d83e30972 0x9543ee87d5005e))) (q (q (w 0x23743e786338f9a 0x1f7c2ff84510b22 0xe9c01784270be6 0x18fa2ffcb1511b2) (w 0x18ca31fc0dd01be 0xe9c2c888d9135e 0xbac58186688c67 0x1d4c3e389af0c7e)) (q (w 0x123c257830105e2 0x18cc3ef85f30bea 0x95446c8b15005e 0x452319c3a70b22) (w 0xf8c25a825306b2 0x226c28b84310bea 0x9bc0bc82830502 0x784025804103b6))))) (q (q (q (q (w 0xab4315800f0a6a 0x18cc224869d012a 0xbc3e9879108e2 0x164446c8b1506e6) (w 0x1cca08ac5ff074e 0x5f4137435995d2 0x26408481e30686 0x14d424682f90096)) (q (w 0x12d646e83b5094e 0x1f3a2ffc4a50be5 0xbc3c88115096a 0x4561d38591162a) (w 0x3a425d88d305d5 0x139c25d43a7828e 0x139e2f987de896b 0x1f12315c48f092a))) (q (q (w 0x14042bc46338176 0xd542e582290d43 0x1ace3e489ed02ae 0x233e17b81f903c5) (w 0x1a9c2f380d3153d 0x19bc38286b50df2 0xbe417f87c70cd2 0xe1422340d3892a)) (q (w 0xed406987ce85ff 0x16544be85ad0fbe 0x14bc1d2858d0b26 0x19a608a802f098e) (w 0x179a069c0d30fbd 0x17e406946a793e2 0xde41d883c70f9e 0x16342ca87d30cd2)))) (q (q (q (w 0x14bc02788cf074a 0x4544be84c70b26 0x29e2069c791005e 0x18fc3a94115826a) (w 0x13260b684c88c7f 0x682138c16b04e1 0x13742de41a182ce 0x16fe26e85be8b7b)) (q (w 0x78a266c16d0999 0x5a40f241e382d2 0x6960b381a483cb 0x9ba2ddc4dd0b75) (w 0x1374480426f82d6 0x170626e85c08cd3 0x14522aac4db0aa9 0x136428c451589b2))) (q (q (w 0x156626d85588a33 0x289a382c16b1211 0x1bc50f47918692 0x233e0b588ce91a7) (w 0x14120eac16103a9 0x13542d1450589a2 0xeae1b083aa8b47 0x16822d2c4d50b49)) (q (w 0x58c13045a189aa 0x97e0b1825e84c3 0x150212ec16304b9 0xd8c1fb454189a6) (w 0xfce1b183f287ef 0xdf20c8c15f0321 0x594262437d86be 0x21c62688870898b))))))) (q (q (q (q (q (q (w 0x25fa46cc4db1429 0x58c47d49018f7e 0x24261b08aa891f7 0x2a24bfc16d1359) (w 0x1c56240a988b2 0x182e3058000935b 0x2306c60d0001 0x181400046038c06)) (q (w 0x630380008c0b 0x5c2303c63502e1 0x18e40b846358c6e 0x18e631d81708c6f) (w 0x6e20b8c63d02e1 0x1a0c1b541b98c8e 0x18ee369856686d7 0x159a31ec6d10acd))) (q (q (w 0x1bf431445678d9e 0x188e37786228c53 0x1872312c6b50c49 0x19fc313461d8cfe) (w 0x191e37a86b88c4f 0x190233fc6f50d11 0x1bd42b346418dea 0x1a0e37b86ba8acf)) (q (w 0x18d2301c6f70c05 0x1b9c35e46358dee 0x181637386048d13 0x231bc6e70c6d) (w 0x1b5431c40018daa 0xdae36a836a8c73 0x182a349c6ab0d25 0x1aac342460b8d56)))) (q (q (q (w 0x186633986188d0b 0x196a326c6730c99 0x19cc306465b8ce6 0x59e0b3800e8c1b) (w 0x3a0bac175001d 0x5a4007416d82da 0x5ae0b5800e82d3 0x3a0b9c173001d)) (q (w 0x1dbc00746738f42 0x1ad63d7800e8d57 0x3a35cc7bb001d 0x1efc00746bb8f6e) (w 0x1b3e3d9800e8d7b 0x60a007c70d001d 0x2c0c14007800e 0x3600681828017))) (q (q (w 0x60e26783650989 0x2362262c4d70999 0x12c4bf44cd879a 0x1b4e0a08a9a8da3) (w 0x1f1236ac4db1359 0x67c13746e78566 0x1bd633582ea8ddf 0x1c1237bc0df15cd)) (q (w 0x15843ea42a38546 0x1f5a386c7d70dfb 0x1c0b5476f8ac2 0xc1c1a847a18016) (w 0x103404e858e8f5f 0x1ede33e83528f67 0x1f123ddc3430ee1 0x4923dfc7710686))))) (q (q (q (q (w 0xc2417548d98d46 0x17244ae843a92ff 0x1bd637a862c935b 0x2aba50ac6650535) (w 0x10845314a1f81ba 0x163c2118592944f 0x2a1e19a87c494c7 0x155254dc1250ee1)) (q (w 0x183a554c5f7040e 0x3e423c4ac58626 0xc3c24c80df0bd2 0x2b5e1bd841481f3) (w 0x1032571c5a90d2d 0x18343604ae7812e 0x2c0e45b85ca95e3 0x2c00680071339))) (q (q (w 0x2c5e1f58590962b 0x61427e4b2184aa 0x15c0924b238a02 0x18bc22d8adc964b) (w 0xc7618e85f895bb 0x18ce48f83350c65 0x2c9e06080c71339 0x1d4c18480fd0f8d)) (q (w 0x1dc2544ca8906a2 0xfac2444aa7954e 0xcec3e34b2981b2 0x2cb633e83509657) (w 0x11da4d6c0af1359 0x227c1a84b2f8d46 0x2cce12d8ab89663 0x17da59ac1230ee1)))) (q (q (q (w 0x7f42ac4b378646 0x14bc59dc5391673 0x2b760568adc967b 0x59a59fc0af0875) (w 0x96c55a4b418046 0x26b616289ac9687 0x2d1626185950afd 0x17225a3ca010fbd)) (q (w 0x19f4374835113fe 0x14125a4c69f12b6 0x60a362c6350d8a 0x13a42bf4af195e2) (w 0x122a5a6c4391697 0x24c4ce4b4f876a 0x122402684490d3a 0x2d4e1fc8b51890a))) (q (q (w 0x17225aac8dd1355 0x24225abc29b0afa 0x3fc4ce4b598786 0xa1c58a4b5b8202) (w 0x175c2f985f70a96 0x2d763e985b314ce 0x16cc554caa90be5 0x2d8606c848896bf)) (q (w 0x122a595cb2b14b1 0x16cc2f94b6381b2 0x2cf61da8b3c96cb 0x11225b3c0d9155d) (w 0x16542eb4b6987d6 0x165c2734b6b856a 0xa3c2fc44e78b2a 0x2dbe14785bc96db)))))) (q (q (q (q (q (w 0x11d25b8c6db0d49 0x942274aa5954a 0x17cc5b785f896e7 0xf94559835296df) (w 0x14ba559c5790452 0x249446b4b75878a 0x2acc1f2867b0e1e 0x2ace3e98b1491af)) (q (w 0x1f24559850b11ad 0x16bc1808329065a 0x123c2a7862b0bf2 0x297246bc4970ea6) (w 0x2b542fc4b15829e 0x7a41764b77891e 0x14040c284f896f3 0x1f1c12d85cb11fa))) (q (q (w 0xcfc3e289ed0f92 0x2dee3b88343123e 0x1f12282c1b70a09 0x2df61a187c704b6) (w 0xde25bfc3510f91 0x17e4258c4af0962 0x37456987531703 0x130c2c24b838fa6)) (q (w 0x2e1e1f58474970b 0xfac29783a508e9 0x295a5c4c0d3098e 0x2e2e5b78a57884e) (w 0x178a5c6c15506a1 0x25c2084b8f92d2 0x15025c8c44d088e 0x7d62f185e703ea)))) (q (q (q (w 0x13da365c6cb0a81 0x2e561c18b938a12 0x2e425cbcad90fb9 0x16025ccc36f0706) (w 0xe0c27b4b9b8306 0x2e7e1d08578973b 0x14ba5d0c4c71619 0xfec2c64ba3898e)) (q (w 0x2e9e0cb84fc974b 0x13f25d2c5ad1749 0x16bc2c74ba98706 0x2eb6079848a9757) (w 0x122a5d7c3991175 0xffc0694bb18776 0x17225d9c7d306f2 0x1f22282c5c50a0a))) (q (q (w 0x3dc4ce4a87950e 0x15fc26184f6976b 0x15fc04783f2976f 0xec4297408f8b02) (w 0x3ec4ce4bb98a8a 0x2eee242848b080e 0x10a45dec39b08dd 0x2efe0608591089e)) (q (w 0x14125a8c40516a1 0x2f060fa850586d2 0x12ea3ddc7bb13d9 0x2f162f38bc39236) (w 0x1f1c3b88309028e 0xcd419d83430f92 0xd4449384ba978f 0x2e841b780d29793))))) (q (q (q (q (w 0x1a440474bcb8fa6 0x1a460fc81e2811f 0x15625e6c6450321 0x14e401781fd06da) (w 0x13e25e7c4c71746 0x17e25e8c4ff073a 0x2bbc25d4bd385ea 0x2c561838b1495df)) (q (w 0x11325eac3590975 0x24bc0914bd78716 0x2f6e12a829a97b3 0x2f763e282c50535) (w 0x163a5efc25504d2 0x103a5f0c5af04ca 0x1efa5f1c48b0136 0x25323dfc25b01d2))) (q (q (w 0x2f96244859101b2 0x2e1a5f3c4f70fa9 0x2e1e5e78bcb074a 0x2e42543c2cd150d) (w 0x2da25e5c36f0732 0x60c2bf4b69814a 0x2fae2a78b6e97d3 0x27025b4cb6908ed)) (q (w 0x25a41a985e90452 0x12f435b86af0cfa 0x2bb415a83509383 0x2fb648f85d70f92) (w 0xde25f7c1c905d1 0x2ce2253c4ab094e 0x12ae297853907a2 0x192631b864903a9)))) (q (q (q (w 0xbaa4e0c5071381 0x1f1412d8b39860e 0xcfc1a187c90f8e 0x8a44954bf18672) (w 0xf142ab857897e7 0x68424581770376 0x13e41a1802b16b6 0x16125fac50709ee)) (q (w 0x1f1412d82eb1652 0x2bb419f83430f8e 0x246c2f44b298ee2 0xc3c5fbc4bd1237) (w 0xac0d04bf98946 0x2df619f8b7c97f7 0x2fee27c8bfb09ed 0x2bca5fec451097d))) (q (q (w 0xd0c27b8bfb0736 0x11942264bff8a1a 0xa945fd4c018706 0x300e27c8af30bb2) (w 0x10e2602c2b50ba9 0x15142974c07834e 0x119423183789813 0x303602581e29817)) (q (w 0x303e29785390a9a 0x2e72608c50d09ed 0x31c5eb4b9d8a1a 0x30560568ac09827) (w 0x1a5c60bc42d1495 0xf2c44b4c198a0e 0x307660c8c1b884e 0x292a17ec2fd1819))))))))) (q (q (q (q (q (q (q (q (w 0xd42606c36f0a22 0x2dae18485e716d6 0xcd419d87c90f8e 0x2f8e5f18484983f) (w 0x30862a589b10bf1 0x14e2611c54906f1 0xd4217ecc2105fa 0x309e3e48c258612)) (q (w 0xd4a614c0f70911 0x141c6014c2b8612 0x30be19485f8985b 0x30c62da82d10ba9) (w 0x17da619c3b11555 0x64261ac5b5063e 0xbf424546438c86 0x5040568a9085fb))) (q (q (w 0x29842a48bd2986f 0xdbc1d08a4a97a7 0x1f244498c2a9497 0x30ee49284bc9873) (w 0x2da40914c3d8e02 0x17cc5ff8c2296d3 0x160c2c285950986 0x17e25ffc7d316fa)) (q (w 0x30fe2a58c23865a 0x1762620c3590979 0x150c28985790382 0x31160fb82529887) (w 0x2aca623c4cb0a5d 0x2cd2624c32b065a 0x297259ac0a5018a 0x31242fb4c4b8612)))) (q (q (q (w 0x313624784970ea6 0x123c24b8c3f0ea5 0x31461828606989f 0x2fea629cc490bf9) (w 0x102c2c94c5595e6 0x31662638c0298af 0xbc62dc96311bd 0xc244e04c5d8fa6)) (q (w 0x318610385f698bf 0x26415082fb04dd 0x17542c88c6384fe 0x319e055812298cb) (w 0x31a61e883c90909 0x11a2635c4a911bd 0x31a46054c6d883e 0xf2c1bc4c69880a))) (q (q (w 0x31c62478b6298df 0x31a66058c6918d5 0x17d2580c4951601 0x153c46f4c6b8aa2) (w 0xffc4b18c7386f2 0x1ece3d9858c98eb 0x32263bc4c71739 0x11c0f14c798006)) (q (w 0x247c47987c698f7 0x2cac1aa4c7d8666 0x31f43e488931872 0x19f447288f700ae) (w 0x1c3c35b838502a6 0xf7425c87d91136 0x302c231873307b6 0x972595c4510fa6))))) (q (q (q (q (w 0x1ccc2c280af05ca 0x17a41be859d09d2 0xf0c34686590bc6 0x2424306860b06d2) (w 0x11dc00f80870072 0x25a421c843b08ea 0x1abc4ad8935137a 0x1f341f684b90d5a)) (q (w 0x1e3c3e58b2b18ff 0x2cae28d87db08a2 0x26f41ec8b251651 0x36426188e50c2a) (w 0x14bc35b86ad0882 0x2ba425c88dd0916 0x302c3998c1b079a 0xed43ed84510fa6))) (q (q (w 0x12ac1b98be2964b 0x107c5f14b29967a 0xed45928c1b11ba 0x1f4c5958b258f9e) (w 0x141c3ea4b2b8fbe 0x32063eb85611356 0x2bd44574b2b9656 0x15c63e85351872)) (q (w 0x19f447283d90046 0x1adc1c284fd02a6 0x12e43ec889b0e1e 0x1ccc1e683db07ba) (w 0x11443e98c0b075e 0x30e62a2837895eb 0x1e3c3e58af518fd 0x2bd628d87db08a2)))) (q (q (q (w 0x123406c812d1535 0x23944ad843907d6 0x15c25d86b70d5a 0x1f4c57a8b2498fb) (w 0x2c961c284f695eb 0xfb421c895b1601 0x2a9a641c7df18ff 0xf4c24380d916b6)) (q (w 0x256c21c83eb1836 0x12ec35b86ad11ca 0xe241bd84510fa6 0x2d6e1f18acc954f) (w 0x1f3464187cf154e 0x1f5427b8b2506f6 0x1f5c26285611356 0x11443ed8b2b15ea))) (q (q (w 0x107c46e4aa78fbe 0x2cae60d85f295eb 0x14d402382f303c5 0xe1447b8c210bf2) (w 0xf141e6889b1356 0x302c2318c1b07b6 0x18fa179caa70fa6 0x24d428784771892)) (q (w 0x28042fb86ad1136 0x17346408c1b0972 0x226a31fc4510fa6 0xdf421484df1402) (w 0x24241df836906f2 0x15845f343bf8a36 0xefc3eb84c517cf 0xe4043860d0d1a)))))) (q (q (q (q (q (w 0x11d423b837b003e 0x256c49a84390876 0xe7c60d84b90d5a 0xbcc3e683ed0c7e) (w 0x1f6c3c787cb0fa6 0x2a6a179caa708a2 0x23dc1dfc05711a6 0x110425d86b711ca)) (q (w 0x121406c8ae9080e 0x12a41d689410e66 0x11443e98c0b08c6 0x2a6e1d68be28c7f) (w 0xf4c2aa857117cd 0x121410387d7098a 0x107c52b85f711ba 0x306c23483730852))) (q (q (w 0xbcc3e7863f073e 0xde2179caa70fa6 0xda41be463f875e 0x21c30689090d1a) (w 0x11dc00f803906d3 0x2a9e21d843908ea 0x12e4356895b126a 0x320e0fe81e297cf)) (q (w 0x8fe11f86350ca5 0x2d72329c5b3149d 0x321e1bc8c85895e 0x1f52329c36f0ca5) (w 0x13146408561164a 0x1941ec4c898fae 0x323621183789917 0xe145c8842116b9)))) (q (q (q (w 0xf4c5554c8f85fe 0x2aae5e58b9106f2 0x324603480651339 0xee423a86ed055d) (w 0x26d464883d9074a 0x113421183fd0d2e 0xbfc1c283eb1722 0x234c45742af88e2)) (q (w 0xe941ec85330042 0x11341f583fd08ea 0xf4c2974533888e 0x1ab449a85338a66) (w 0x15c41ac86ed897a 0x14ec5c74c9387c6 0x1bb625e86ed0d5e 0x324c2e9859506b2))) (q (q (w 0x226c1f183db06f2 0x2f2c3e982af0996 0xcba5c7c2f308e2 0x12bc537828706ae) (w 0x14c42fa85d71216 0x2aac2a185b316ba 0x2e3c265889b0fbe 0x11c43e98c89055e)) (q (w 0x9dc2d242af85e6 0x60c537c57f0b0a 0xdac34286e10d7e 0x10ec00f83689557) (w 0x69c01cc0390872 0x256c49a847508ee 0xfb43c787cb0d5a 0x1f343ed8abb09be))))) (q (q (q (q (w 0x14ba1b4c51b055e 0x13a42bf859515a2 0x26f423a8c07074a 0xfb4356895b126a) (w 0xf8c3878acb097a 0xda43ea84cb1136 0xbcc15787cd0fb6 0x55434d843886d3)) (q (w 0xb4c39987c908b2 0x1f5427b8c5506f6 0x131464085610bb2 0x1f341f683690fae) (w 0xabe17987db055e 0x1dc40a288cb0979 0x15c648812f0e1e 0xda605283b507b2))) (q (q (w 0xe14203844d1912 0x2f8a465c7cd05fe 0x2e3e3e9896316ba 0x301e216842311b9) (w 0x1d4c5578bf10ee1 0x237424684a701b2 0x2cfa5f8c3b50fa6 0x2bb457f4b3f88b2)) (q (w 0x25a435b867d17da 0x15c4744c938d5e 0x2ec0938c95887e 0x1f145f883eb1926) (w 0x239433e83b5183e 0x1ab44ad86b70c2a 0x292c1ac86af12d2 0x1f6c46587d30fbe)))) (q (q (q (w 0x2fc617982af0f9e 0x8c0de82a50341 0x29fc28683d90bb2 0x2fc455d42a58702) (w 0x10cc1da82a5171e 0xbcc15787cf1196 0x232e5af8378854b 0x232c54dc3731535)) (q (w 0x300c286850712c6 0x32046014abb898a 0xa9617982a5098a 0x2b441bc842d16a5) (w 0xf343e989b31496 0x17ac1d085d296bf 0x2d7c17e896317e3 0xed4297853903fa))) (q (q (w 0x1f3c3e68c890fa6 0x300e6038ad096bf 0xf3452589b306f2 0xbf45f88b8e9497) (w 0x14bc29c81fd1496 0x292e26587d3076a 0x2d964b18b6506f1 0x2d7c2198a4b0edd)) (q (w 0xa943e787d50996 0x1dc2152c2f3055e 0xed459442af824e 0x292e06c83be85e7) (w 0x29ba594c4a70915 0x7c1be4b5f8dc2 0x178a5c7c43b0872 0x15ae2cb85c50ad6))))))) (q (q (q (q (q (q (w 0x15c052812f055d 0xde42a48b6e855f 0x2ba415783d897e3 0x1054399844f0a4e) (w 0x307e20f87d3070a 0x1f34553c3ed154d 0x1f7c5f88a57183e 0x24d44b488b50ad6)) (q (w 0x1abc35888e512b6 0x306c25c86b70d5a 0x1f2c3e98451073e 0x1f6c28d87dd0f1e) (w 0x2a9260fc4df0fb2 0xf641d2852709ce 0x10841fe84c31922 0xfac5c88415136a))) (q (q (w 0x1f4c17f83851732 0x32063e787db0fba 0x1f344d783ed17cd 0x1f2c26f8c1f1902) (w 0x1f3c28d82a50f1e 0x2f025f3c89b0fb6 0x1b245a38bc18b2e 0x25a445a85670d86)) (q (w 0xde435786b10852 0xe7c60d83db0972 0x15a428d87d308a2 0xf0c0fa4b4789be) (w 0x2a9436d86ff0bc6 0x1b2434181830afe 0x1f7c2cb85670c7a 0xfac21084231402)))) (q (q (q (w 0xe145a382ff1722 0x1f6c3e7851b09be 0x275454341f58ad2 0x2ba43ef85970b92) (w 0x10a439988b51402 0xf6c25c83790d62 0x1f4c228839f1836 0x1bb237fc7db0fba)) (q (w 0x150c29946ed8b2e 0x1ab449a86ed0fbe 0x1c3c1bc8acb097a 0x1bfc5e583e307b6) (w 0x1f743e981f50996 0x2d320fac7db0f9e 0x165c580895b137a 0x1a0c5f4453387da))) (q (q (w 0x14cc580863d137a 0x14ce1f685690b2e 0xe41d284df188d 0x256c49a8aa308ea) (w 0x12e438786ad1596 0x14cc3ef854307c6 0x7d43e689af07da 0x1e3c3e587cf17ce)) (q (w 0x146c3ed82a50fba 0x1ab426186d683eb 0x2d5425c841507d6 0x226c1c2839f1836) (w 0x1f6c2cb87d308a2 0x101c1b445338fba 0x1b5e1c282ff089a 0x2fc2299c5331136))))) (q (q (q (q (w 0xe7c60d88dd083e 0x111c04b83688ddb 0xbf44b1837f120a 0x1f7c37686d70996) (w 0xda61da87d30a66 0x15aa299c42715e9 0x1abc3588969116a 0x1f643ed856b8972)) (q (w 0x10e464888e88ddb 0x2fc41f5809b136a 0x1f4c4b188dd0916 0x4b43b846ff876a) (w 0xfac21b848d024e 0xb2c016412d80ae 0xd5403d8619059a 0xdf43e482330d1a))) (q (q (w 0x4b421d801f0c66 0x1c3c02b8acb18fa 0xe3c1c083e107b2 0x239430e895b0dfe) (w 0x12e435b86ad0cfa 0x1f7c3e687d909be 0x1f741da89af0dda 0xa941b4889b054a)) (q (w 0x14cc45c402d83ea 0x12f2096c6d700f7 0x1c0449283e3159a 0x150c3ef85970bc6) (w 0x4b4265852f0a76 0xed43ed82a50fba 0x2802096c02d03ea 0x1b245e087df12c6)))) (q (q (q (w 0x25a445a85670d86 0xde435786b1180e 0x137c1ed83df0972 0x15a428d87db0fa6) (w 0x1f7c2cb8ae08467 0x132c297853b0a86 0xb409689af0466 0xa943ee81f5076a)) (q (w 0x32444da402d8fb6 0xe1417f8b9107fa 0x2a740528126825b 0x1ac1bc83fd0ee2) (w 0x15c3e983dd1922 0x172c2b7835483eb 0xda61d78c088467 0x237424584071495))) (q (q (w 0xefc4744437876a 0xfac06c809b0872 0xefe1da88dd0916 0x295c5658b8316d1) (w 0x17142cb87df16f6 0x24d445a8b250a02 0x1ab435888e50cca 0x1f6c3ee84b90d6e)) (q (w 0xf8c38785710f9e 0xe1420a83db06f2 0x131459283a1054a 0x1f7a2b3c7d3005a) (w 0xfe42cb82ff14ae 0xf6c45a83790b8a 0x12e420a86b10ae2 0x140456c85670742)))))) (q (q (q (q (q (w 0x1f743e98385164a 0xb426287db054a 0xa443df825c8acf 0x8c2cc86590342) (w 0x15fc2c2860b037e 0x21c27f84f707b2 0x7c1d285210752 0x10ec23a847706f6)) (q (w 0x256c49a89bd0872 0x1f3c1f684b90d5a 0x7e3eb878f0f96 0x165c27389630fbd) (w 0x1f4c28085710b8a 0x9762cb85e6810f 0x258c25387df1332 0xf4c24243a98fa6))) (q (q (w 0x18cc1f587c90752 0x13dc1bd8acf0872 0x22d44d583df010e 0x1abc358895b12d2) (w 0x26bc00f84b90d5a 0xa943ee85670f9a 0x7e3ed802d098a 0x1c32152c3a10829)) (q (w 0x12ca00fc02d003e 0x8ec307402d86de 0x36409243a9846e 0x2ec09345678ee2) (w 0x10e41bd8bb68b33 0x18760178b888c33 0x2eba32cc27511f5 0x11d41f580d30a1a)))) (q (q (q (w 0x2f3c1d283b50f9e 0x24d400f889b0d87 0xdfc06946c98d5a 0x1b263648bd48daf) (w 0x682376c40306f1 0x1b244d546ff8046 0xebc5d146c98fba 0x31dc5d2802f06f2)) (q (w 0x237a380c4c70fa6 0x317401787b3144e 0x10e41bd88bb0a1a 0x2a041f587010f9a) (w 0x256c44d85a7098e 0x23da3dfcbd50d5a 0xbfc54e8463055e 0x26aa157c3850fa6))) (q (q (w 0x7c3ee86c90f7e 0x1efe1e38a368d93 0x1f4c26382a51175 0x170c4d582a5870a) (w 0x29da474c01f0d92 0x1ccc1db877115d2 0x26660528b27018a 0x27564d58b05170d)) (q (w 0x1f3c4d583b5179d 0x7c36485c313aa 0x2b5c21c49d59136 0x16343d983eb06de) (w 0x22ec1c0861c946f 0x28dc2ca85c50a02 0x1ac44ad8935116a 0x170c3e687d30d5a))))) (q (q (q (q (w 0x26ac25c84c708e2 0xe041d088ba8c3b 0x28de2638c331766 0x23f453bcb230b95) (w 0x95413487c513da 0x28dc4d54a878f92 0x23a430e87cf154b 0x226c00f89d50d92)) (q (w 0x24d436189aa8c3b 0x1b0e62087dd0d5a 0x1b2620480c10891 0x111a474c5a90b19) (w 0x41424646d78dae 0x1b0c44d49d58816 0x108446f46c3803e 0x28dc540802f0f66))) (q (q (w 0x169c28684c70e02 0x1b0c2d385d31136 0x1f7430e8451003e 0x187630e8ad91356) (w 0x1b0e3e983db1815 0xdec15a8a2b09f9 0x2bc2d4843d0baa 0x28ae3e6873308d2)) (q (w 0x1f142ea82a10b21 0x11a451585a9083e 0x1ab44ad86b70cca 0x7c28386c30976) (w 0x18741cf8b5b0c3a 0x34c20f8b108d87 0x1f543b787d307be 0x28de1ed89ee9457)))) (q (q (q (w 0x187400f86c31455 0xbfc2c38b248d87 0x2c4a515c5070d2e 0x1dbc1ef86d707f6) (w 0x28ae51586d78faa 0x2b36361861d003e 0x1f12567c50718b1 0x2fb421d80bb07ea)) (q (w 0x1f3c2d4867d12b6 0x1adc3568acb07d6 0x1c3c0698bb306f2 0xf8c1ed83df0972) (w 0x1bf256bc7cd0fa6 0x1f5c1ed89ef15c6 0x1f4c3618acd15ae 0x1b0e3ef861d003e))) (q (q (w 0x28aa566c3fb146d 0x1b0c48187dd08a2 0x1b0e30e87dd003e 0x150c1cf8a5706f1) (w 0x2b5e45886b69457 0x175415a835716fd 0x2b2c2b883010cfa 0x1c3c46f85f70d6e)) (q (w 0x11441f18c1b0972 0x34a1abc5a70fa6 0x289a56cca010842 0xde446f8ad90992) (w 0x1a5c3e983db15a2 0xd5c2d385d30a22 0x187400f87dd0d86 0xde41fd80d286af)))))))) (q (q (q (q (q (q (q (w 0x29dc14e46c38fa6 0x1dc406287c5058a 0xe1454e80a51152 0x1f3c4cc8bdc94ef) (w 0x2945ef87c714ee 0x16442648255153a 0x199445a8ae90b1a 0x1ccc1fd842911ca)) (q (w 0xde436186b70d62 0x1f4c1ed83df0972 0x11441ab861d003e 0x180c0d5864295c3) (w 0xc405e88fd06aa 0xcec47c87c513da 0x1f2412a878f0f96 0x2a1e1998a868c87))) (q (q (w 0x2ba648f86331151 0x2bd61a183a70ee1 0x2ba43e489ed0612 0x2bb455787c49603) (w 0x12245f280d915d6 0x2ba45808c26960b 0x164412a8b050f9e 0x27b455e877095d3)) (q (w 0x9a4199833f0f8a 0x164412a8ae90f8e 0x17a428f82e895d3 0x2b2c5744b018612) (w 0x19f447286650c2a 0x119c35b8429083e 0xf7c60d84b90e1e 0x114457087cd07c6)))) (q (q (q (w 0x170c30e801f0fa6 0xbfa233c7df06ae 0x2b863e98acd959a 0x8c37346d78dae) (w 0x1dc445782b50176 0x138c2c588d30b96 0xe4297853507b2 0x11d41bd80a5074a)) (q (w 0x22d423b84390876 0x100c3e7895b126a 0xde45d986ad0d62 0xfac1f183db0972) (w 0x1f4c28d80d3005e 0x26bc3e6878f0f96 0xa0413740398b86 0x2a362858a8c8dcf))) (q (q (w 0x1d4c1f584a70911 0x2a6421d80d90f9e 0x18cc55787c711d6 0xcd43e28333123e) (w 0x28742c84ae98fa6 0x287619d8a8713da 0xc245808ab70bcd 0x15843ea8a1d0f8e)) (q (w 0x1bec2f44a878f92 0x11d41fa851d0f8a 0xfac1ff843b0f9e 0x25a4356893512b6) (w 0x2c3a37dc4b90d5e 0x1f243b88aed0686 0x8d411c88fa956f 0x1f1c52e859f1602))))) (q (q (q (q (w 0x1f1419d8aeb178e 0x10e40458ab70176 0x1bec543837b087a 0x199433e857b0fa2) (w 0x25a44ad86b70c2a 0x1ab435888b50d5e 0x1c3c57487c90972 0x1f4c1ed837907c6)) (q (w 0x1ab44ad86b711ca 0xf8c3878acb0972 0x1f343ef80390fae 0x1b5c1ef85c3135e) (w 0xd5c30e801f08ce 0xab45ee87328073 0x132412a8a9d014a 0xfec5d286650b22))) (q (q (w 0xde436186b70b5a 0x119e3e983db097a 0x1acc3e7830115e9 0x1f242d685ff0bea) (w 0xaac47e87c48d67 0x1acc2b884fd030a 0x164450e82550f8e 0x1f242d683e30e1e)) (q (w 0xd441fa89ec8557 0xffc2fb87cf0602 0x1f2415583eb0842 0x239433e87cd15d2) (w 0x1ab44ad86b70cca 0x26bc25d86b1116a 0xde42d685c308ce 0x1eea155c7d307b6)))) (q (q (q (w 0xc043e78351074e 0x1adc33e85f7090a 0x2ce21fac7c90976 0x12bc3e7875301be) (w 0x190c3e383f512c6 0xfac045859104aa 0xf4c1c48439087a 0x2ba415587c906f6)) (q (w 0x16b456c870d09be 0x18544ad83db06f2 0x1ab433e88e50cca 0x1f344d784bb0d6e) (w 0xd642e187d308ce 0x18741ab803907be 0xf1c524401f803e 0x256c49a8aa68073))) (q (q (w 0x2c92155c4bb0d5a 0x23042e243578a0e 0xdec5368a9087eb 0x239421b446789ee) (w 0x12fc1c386b707b2 0x1d4c24783b51776 0x7c24a87cf0946 0x303c59e461d9356)) (q (w 0xf640108bd70996 0x122c5dd80fd070e 0x187422889ab076a 0x1f3c2518753091e) (w 0x187600f87df092a 0x3244321c38907b1 0x26c07d89b5133a 0xbcc2458be30996)))))) (q (q (q (q (q (w 0x18744d588dd076a 0x1d4c24a87cf091e 0xbce3ef801f0946 0x1ab4472895b077d) (w 0x7c24784bf0d6e 0x14e42a381e2877f 0x26bc34b84cb0a5e 0x301c29987cd077e)) (q (w 0xde407e80fb07f2 0xed41ed83df0916 0x1d4c24787d311ba 0x7c24a87cf0946) (w 0x1f742cb83f48d67 0x1bf459283570a02 0x1b0e3e687d70fbe 0x1bf436bc357172d))) (q (q (w 0x1b0e3eb87cd0d86 0x119e262850708cd 0x122237dc6ad097d 0xe241f58661176a) (w 0x171428084f70c32 0x1c3649284be8c33 0x1d4c24788c10c31 0x256c24a87cf0946)) (q (w 0x7c2cb86fb137a 0x131436184670fba 0x1f6c17987df0d66 0x1f7c35987d70dfa) (w 0x30b437e446785e6 0x10cc2338451135e 0x1acc3eb84c50d86 0xbce3ef87db05e6)))) (q (q (q (w 0x1f4c30e83f913dd 0x3cc24583ad0912 0x128c3a982f30ee2 0x1f7c24a87cf091e) (w 0x2df42c14467803e 0x1f742cb86fb137a 0xfac4d584c517ea 0x3cc24583b50912)) (q (w 0xbcc3b887cf091e 0x125425187530fb6 0x1dba30cc7df003e 0x1d4c079848b076a) (w 0x12543e7848f0946 0x2fd44d5461d803e 0x18743ea8619135e 0x122c1da84c508ce))) (q (q (w 0x123c179877101e6 0x12543e784a30ea6 0x2b02179c01f0fbe 0x26745218467814a) (w 0x36407980f70ee2 0x101422886610912 0x128c3a9848f16a2 0x1f7c24a87cf05e6)) (q (w 0x67c57b4619803e 0x1ace2058c288c3b 0x67c361c38909f9 0x28761ff89ee8f77) (w 0x122c2448a49875a 0x9d412f4a6d8fa6 0xc24544865705d6 0x2ba402c87c90002))))) (q (q (q (q (w 0x239430a895b024a 0x1ab405d80b30cfa 0x12fc560870f0d6e 0x1dc400883e307be) (w 0x3ec07987c7133a 0x26ac53680d901fa 0x15ec3c787cb077e 0xbcc35986190f9a)) (q (w 0x12543e784a30ea6 0x4600f848f0fbe 0x4213ac3bf0edd 0x4630c87cd034e) (w 0x1042179c41f0821 0x186664782af08c6 0xe7c3efc9b508dd 0xee41ec812d1922))) (q (q (w 0x2b543e3412d870a 0x10a42938a770bf6 0xe7c47b8415083e 0x1994472848f0fa6) (w 0x1f7435888b50d6e 0x17ea536c38507b2 0x108c293812315a6 0x1a745c88415014a)) (q (w 0x1ccc5368bcb089a 0x239430c87d307b2 0x7c24783850d6e 0x2b6a2fdc0110f9e) (w 0x32441ea89b50822 0x1864096899d0bf6 0x4b600886b711ca 0x2a745eb841f1171)))) (q (q (q (w 0xf641dc899d0186 0x1864096877111a6 0x1adc4728011070a 0x23cc4838b1a825b) (w 0xf745ff80788bf7 0x118c60583eb11ee 0x1f6c3e98c8f055e 0x29b439942af870a)) (q (w 0x113404b82fe8c33 0x7d43ef48b9870a 0xabc45c839f0c32 0x26f409680050012) (w 0x123c35b86ad11ca 0x443e787cd003e 0x13f2096c9ab097e 0x142c2bc81f58376))) (q (q (w 0xabe2a185f91892 0x1866211842905fd 0xf6c2b883790bfa 0x13dc5ca81bf1892) (w 0x4b415784c509fe 0x1d4c008848f0fa6 0xe1400f87cf092e 0x24c54e412d8f9a)) (q (w 0x17ec39942af8136 0x17ee02b806b0ee2 0x78a3efc4631909 0x234e29785310772) (w 0x29b62a18c4f16ee 0x1f54265889b0ede 0x7c00887cf025a 0x2e443ef8b96825b))))))) (q (q (q (q (q (w 0x226a3efc451070a 0x1f7c543c4cb14da 0x7c3e784970ea6 0xaa615485d68fbf) (w 0x10540df80270342 0x1b5c5c8844d0846 0xbfc5cc84ff09ee 0x1bf422887d3070a)) (q (w 0x4b43ef87d7098a 0x3132096c0110f9a 0x1b7a36bc50f0b9a 0x1f242bf8a59165a) (w 0x31241948595032e 0x149c2fc862b0602 0x1b5c27b84fd0986 0x18ae24b8753091e))) (q (q (w 0x1b5e27b83a30829 0x256c2ca86e90b89 0x14040df8b8f189a 0x229427f84f70cfe) (w 0x2fc45b7838f0a4e 0x123c3e587d10fa6 0x1f6c1f684910926 0x17123efc7dd09be)) (q (w 0x19f437583530ade 0x15fc3e486df0db2 0x17e427383010652 0xdbc20a84c30a4e) (w 0x1d4c24787d30fbe 0x4b41f6801f092e 0x1f6400887cf0fb6 0x140c1fa44e78fba)))) (q (q (q (w 0x2ddc63d85348a07 0x159c08b47df989e 0x1f40358b5d0856 0x15241f4837900fe) (w 0x1f4c1ec80570fbe 0x1f624b8753091e 0x1f41e2862b190d 0x1f4c2e18aab071e)) (q (w 0x442ee87cb0fa2 0x125c3a984910926 0x1f626f851b003e 0x1fe452867f171d) (w 0x26d42fd84e707b1 0x4424787d317e2 0x137c4ad807f071e 0x1f2c00f84930922))) (q (q (w 0x1ab44de807d0fa2 0x4b41f686b711ca 0x1f625f87db0f9e 0x139e18083291639) (w 0x159e1bd8a8f0871 0x1f6c09683ed00fa 0x71c36e407d8f9e 0x19f411484e68bf7)) (q (w 0x15fc28586df0af2 0x130c2fc85951892 0x1f453685431402 0x7c24b8753091e) (w 0x1f3c3ed812d07da 0x7c0088a870022 0x159c27b407d8f9e 0xdcc5f545678a0e))))) (q (q (w 0x65c2b88c528c57 0x18cc4f684ff09ee 0xe442e585c50b2a 0x10ec21c807f06f6) (w 0x1ab4358895b116a 0x137c3e587d1097e 0x2aca319c5670fba 0xde42fc85b90aa2)) (q (w 0x142c2848c49189a 0x125c3a9848f0fa6 0x123c31989aa8cff 0x1d4c24884930022) (w 0x4b41f6801f092e 0x1f426287cf0fb6 0x69c03e87d70dfa 0x7d825a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,138550142418976),(15,11677696046),(22,995415378108162204),(23,8966185102140568354862),(28,1026942225236975816),(61,136355214221529),(62,1089990968268406816),(63,56826565873199333472240387547522990146),(67,62478604439551780454143534518198009902),(71,503637179181652529255754080857739783372866),(84,391851654850732057),(105,8966176081197418266670),(122,707150362641645626),(124,4612172457219889520669),(138,10551929440373821358105),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,95117554827398),(186,99515601338502),(193,194620672491619),(200,10847144907794660253702),(208,819750800968704134),(209,1035923583082487942),(210,1035927981128999046),(220,125732122414916735919767560),(227,3514711),(234,10994736874783114616842),(241,837765199746654346),(242,1053944578930204810),(250,1044962120431968425),(281,931027628072796158036596424736),(287,2271877479334687806636249575604240),(302,14020088512500852293692),(303,11289920813158069854226),(304,11289920815357093109778),(311,837769598330101906),(312,1089973376486105234),(314,66195108554757744208756768),(337,837771247530205330),(338,614091710584585833373368696878),(340,9187577545775973195927),(341,19109802627393729415829663466138124320),(343,127008022683795),(366,8966176068551625236614),(367,11806208971939372072977),(377,1089990971155439762),(382,76473229078274415552708782),(383,127008090284242),(397,851266649557827642),(398,1139540462862344379),(427,1121528813870399703),(428,11677319201),(436,132506923581645),(437,14794739153262386675778),(446,1468229558448218118),(467,227808473537825927333132255263),(468,123616834470152191827386402),(469,1486246156249423882),(479,71032472359938468310532128),(505,12470404365078758055954),(506,544999333566283808),(507,12470512453668838203410),(522,74962256293719262832951494),(539,5801351044961842591056592841850912),(563,680091924392304666),(595,1026942225773822109),(597,9298240006267967611082),(600,1139536064882999453),(602,37782326460219229361930269),(608,207264116572192),(610,16242262243),(612,15705358563),(613,16242229475),(614,130307832815788),(627,792358096674386973742997028896),(641,4464634545522799616032),(642,931039717331005828323848421453),(650,1080992019110232232),(651,74962293209726508034556072),(652,1117024664621220008),(665,129207314882773),(670,14020088508102268911676),(672,13429734148749316948012),(681,72846340947971635288604845),(682,1080994218401956012),(683,1135037413930401964),(684,1135039063399170220),(691,616566985868164782261489254432),(693,4612231017211802386520),(716,10551929453568162258958),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(733,1135043461982863540),(734,1117027414004367540),(735,1135041812513849524),(736,1135043461982617780),(765,3039575),(767,1139544861982810325),(768,14351864145614343323654),(769,14499438098204019736582),(770,14647012050793696149510),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,3449143),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,134705678311637),(782,127008761110663),(785,3449113),(786,3514649),(787,3547417),(788,3416349),(789,9335169527061703000269),(792,2810177),(794,14499591230488700059682),(795,14647165183078376472610),(796,14794739135668052885538),(797,1783487032204247086),(798,1765472633694765102),(799,1058471270986375368),(800,3186983),(801,127007150162055),(803,3187043),(804,2150183021712667094620374800023562),(806,3350827),(807,1364621477110235174),(808,3547439),(809,76473745650164372365574357),(810,3186995),(812,282280554205729115229634494482),(813,3350835),(814,2892087),(816,120960977617035),(818,3547447),(820,1135043461982617785),(821,3416379),(824,1693419988129865753),(825,80273610948675),(830,3547457),(831,5132046387251260477695346929786926),(832,13097638698481107927106),(833,3219811),(834,14942313105852063088706),(835,15052993570294320398402),(836,3252579),(840,851282595832750218),(841,3318099),(843,1121530463808970968),(845,188572418900000),(846,118761685926023),(848,132506990280809),(849,2842911),(851,1418702609883824188),(853,711649014735487006),(857,1094495670428213395),(858,1035908187906162790),(860,1089951383434608754),(861,1080944184179867760),(862,1116972981198831736),(865,127558852329607),(866,2271889873848535090615370251567138),(868,1094493471136735379),(869,14610325769466728251436),(871,1053922586415644778),(872,8929287106547042967691),(873,391851652568793113),(874,623993417178057513059625566343),(875,74962256293719262833090758),(876,3416435),(877,3449203),(881,2515308503280075497729613917339700),(883,851282596369686674),(886,8966144556550051135635),(887,69822329082286605218234503),(890,1292566082363998234),(891,11585118278274758623261),(893,27649572896),(894,126455515013166),(895,819750800968704143),(896,626472924476849522508379308078),(898,837771247731761298),(902,28790423584),(920,80273610948632),(951,128654538235950),(968,1080959577744744497),(970,819735405792378934),(972,837749804301860922),(974,864771402066083904),(976,8412526043962317013138),(978,963869287847886934),(980,981864992377716826),(981,7822338331537795268742),(983,11806208973589243494429),(985,9003105606939157643476),(987,1950094376806252576),(989,127558852468871),(991,1026942225639629000),(993,1135006073687965820),(1080,1621353595046060072),(1096,1094495120471548102),(1097,864786795631353905),(1098,1080930438539124793),(1099,125358889926860),(1100,13557637262),(1101,16108011694),(1102,3383583),(1103,2629919),(1104,1445673074652561430),(1105,136354877718617),(1106,14315123807345938333762),(1107,136355548889177),(1108,10551947470165694996502),(1109,10551947473466041819158),(1110,708176663915671796788658446358),(1111,6420237140058287759494),(1112,1950094376537817120),(1113,1292568830941724704),(1114,3449209),(1115,3088705),(1116,127008090284179),(1117,1094503917638443206),(1118,3088671),(1119,9002853376764332957742),(1120,25300762656),(1121,544999332492279840),(1122,193519952601119),(1123,8486484160886587252763),(1124,2892063),(1125,626472924366164552817562976456),(1126,3088695),(1127,851278747542053002),(1128,3383611),(1129,8707921672960638042284),(1130,1589803657770385434),(1131,42041764588988573802080702489122504750),(1132,1562766664964194318),(1133,117655865073750),(1134,129207382008018),(1135,1139547611231781084),(1136,125358889926859),(1137,15302557841),(1138,3547423),(1139,1080983767806247005),(1140,1121529913046376658),(1141,86441553801713007995387935),(1142,86441553801716306798895135),(1143,8855139778499468304443),(1144,16108011627),(1145,10551947470165694996494),(1146,10551947473466041819150),(1147,1026940026280788110),(1148,1094477525801844870),(1149,282280554095039643588122443794),(1150,11437526296992653131814),(1151,11806479192865622130736),(1152,74959267578856266007511130),(1153,117659421843502),(1154,14430052502),(1155,1288059732078305294),(1156,32039338462675541940060166),(1157,139104596893867),(1158,2629947),(1159,1445688469694595114),(1160,8412683687543541645462),(1161,1044962122311065775),(1162,1139547611231568050),(1163,1139543212648317130),(1164,19647258394216945615552526),(1165,1589839395187032124),(1166,106113475657758),(1167,12952387614),(1168,963850593868234838),(1169,3121523),(1170,3514721),(1171,2892097),(1172,21542699040),(1173,414366903872913440),(1174,1896046233139855382),(1175,19260997664),(1176,3121473),(1177,111063963197575),(1178,3383643),(1179,2892123),(1180,2842939),(1181,2580767),(1182,1134987379708313724),(1183,2028448957264014187371642338213922),(1184,139102919434394),(1185,1589806406616612896),(1186,3383607),(1187,36574286084320138514333728),(1188,2629943),(1189,1445686270402805782),(1190,1414228693312036890),(1191,2810167),(1192,1292563883072208918),(1193,16980418780),(1194,3449175),(1195,2810143),(1196,26599578080260235488083990),(1197,3383639),(1198,3088727),(1199,1292563883072307222),(1200,9150548936445525671993),(1201,1139536064883155144),(1202,1117010367546597430),(1203,2892119),(1204,3416445),(1205,16980418748),(1206,1139547611231617208),(1207,16309330098),(1208,986407080079573139),(1209,864778549428609088),(1210,1062978718233223343),(1211,130307430449352),(1212,1400652473420890154),(1213,1139547611231699122),(1214,1094504467595583658),(1215,11585118263981107462170),(1216,3416411),(1217,2842967),(1218,1544785255830536218),(1219,1139547611231748312),(1220,9187528005075795230806),(1221,1085494517078237350),(1222,1085494517078286505),(1223,131957100101662),(1224,8486484121853924925523),(1225,1134992872366907451),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,601705055714242920642851307566),(1229,19647110820264355939139598),(1230,783706608773414958),(1231,16309330130),(1232,1058470171004756141),(1233,16108044391),(1234,8486340030308973068315),(1235,16711983288),(1236,1080983220869267598),(1237,16108044462),(1238,36574286084332234618626073),(1239,1117010367009726510),(1240,129206173802669),(1241,138554573168812),(1242,16107872400),(1243,3039547),(1244,128657491845258),(1245,1053962172860842122),(1246,3383667),(1247,3039553),(1248,616566985867709920896671514656),(1249,1715907196183052320),(1250,37783211921949166198521888),(1251,2842935),(1252,3039543),(1253,118211057139847),(1254,1445688469694595098),(1255,117653516066849),(1256,2028404384168011861222355525255174),(1257,1693481561117065272),(1258,1094495119531794579),(1259,9298275992726473170974),(1260,9150639008432972570679),(1261,963817603619823671),(1262,1035945575596540038),(1263,13651153631026661179442),(1264,36573843362457421347078166),(1265,963836846482661433),(1266,1135028616293875868),(1267,136343804387383),(1268,1445688469694529562),(1269,9150422825756194070571),(1270,7084369475102281506862),(1271,132506453704908),(1272,3121467),(1273,129207784136843),(1274,129207314727054),(1275,129207784038539),(1276,1139543212648317098),(1277,1666466560019808306),(1278,139104060407925),(1279,139102985822269),(1280,1139544862318485724),(1281,963836846482595895),(1282,7084261359569871495198),(1283,13651108582383788974135),(1284,9335079442422691348680),(1285,1445686270402904086),(1286,139100838338653),(1287,139104060407989),(1288,11585073225236054728730),(1289,1103514963975757970),(1290,1950089428668399638),(1291,1950091627960090666),(1292,1044962122311188519),(1293,1139545411738575036),(1294,8966203112692062511308),(1295,86441553801710807428620317),(1296,129207314825370),(1297,1040455772025438313),(1298,1139547609688088764),(1299,133605831188693),(1300,1080943079768596527),(1301,9335137998015148269772),(1302,9150449786876590481433),(1303,1094495120404332698),(1304,127008023068814),(1305,7084252354570109820987),(1306,118211594215559),(1307,16175104212),(1308,8412710711340798935190),(1309,1026942225505468566),(1310,118211594494102),(1311,120410617782426),(1312,1103507267595632840),(1313,118211594076295),(1314,68916852369334729294020762),(1315,1026940026280837319),(1316,8966203112692062511307),(1317,86444616267521853103652896),(1318,13872496542762007986201),(1319,75264635363109006095352008),(1320,16616688732438838669006218255830958086),(1321,9298280542513307254996),(1322,139104060407869),(1323,139104060383445),(1325,963886330949066886),(1326,3394597262067920928800),(1327,1094495120471548054),(1328,1139539913039519898),(1329,133605831123122),(1330,1094498968963555482),(1331,136905573990569),(1332,6715263390866586460175),(1333,6715398548333900587023),(1334,626470506330021824329761382446),(1335,921139219441970303187357958226),(1336,1292581477406097430),(1337,157786093322272),(1338,3394597243924032733206),(1339,281384922989391088857444150865446795927783854850703385),(1340,10551929440923711389721),(1341,27808651491856696322809878),(1342,1418651476888338446),(1343,15503794342),(1344,1099011915513651410),(1345,1292566082363932698),(1346,16926990841650492131688462),(1349,7896026181907895705654),(1350,1085497268072095913),(1351,23019061280),(1352,396364600662294550),(1353,8670996659617908031658),(1354,19260964896),(1355,396334361475235854),(1356,10551803340134145040406),(1357,1089992070801309901),(1358,127008023134358),(1359,1558314196654440474),(1360,190771442155552),(1361,3394610785512663023642),(1362,76473524289236037002444846),(1364,9335151511563212128460),(1366,139103993348301),(1367,10551929453568162258970),(1368,134156727762995),(1369,810743601982406702),(1370,1544765462205054998),(1372,16926990841650492131721238),(1373,42041886285922983444512673184706379950),(1374,11437373169657520209951),(1375,26599578134303431016497166),(1376,396334361475235862),(1377,26599578080272879938953242),(1378,1012672734756945604285477224482),(1379,1085494518957400233),(1380,1035925232752582790),(1382,8966203114341933973719),(1383,75264598474127207284015278),(1384,1121530463809020120),(1387,1589806406348177440),(1390,10588976081698453446681),(1391,972895731106373811),(1392,73451135912682525975494702),(1393,9187573055923462799573),(1394,1445724207111176252),(1395,981902380739747991),(1396,6937292246604754730125832374042656),(1399,3394597274164025098262),(1400,262474119589653374185372729350),(1401,1121523315976634537),(1403,127008760971399),(1404,1121523315976364201),(1405,1121529913046130869),(1406,8855486620552901755047),(1407,1711502556964552764),(1409,1445722007819452472),(1411,1121529911972389045),(1412,12765561280205473407007),(1413,1058466873409683661),(1414,76171477315282266889027794),(1416,132506453704904),(1418,3394597262067853819933),(1419,134156727500883),(1420,986403780672577675),(1423,3514715),(1424,134156726722611),(1426,127558852821207),(1428,8412701696994047139994),(1429,1139544861982884057),(1431,1292583676697788442),(1432,1292568831210225696),(1433,284744042757759830836367278102),(1434,708166688986333843889513037850),(1435,1139544860908806301),(1437,76171182140359338062610634),(1438,9298240006267967594700),(1439,1540278906819895321),(1440,91819019985034),(1441,12654984380961251581974),(1442,1666466567536140370),(1444,849303339624973870246088081440),(1445,13651113095330674655303),(1447,129207382007962),(1448,73450361095388234645880878),(1449,66499000725604620700074030),(1451,7626953570371634206016490371997718),(1452,32947139632030936394186758),(1454,626472924181634055088144498734),(1455,990463861641951598581708914770),(1456,120960977616923),(1457,120960977551387),(1458,76473745632148873740386504),(1459,10552235715936553009183),(1461,7708108006276379231926934898696224),(1462,1139545411738632373),(1463,9335169527061367455956),(1464,3039579),(1465,968389378673074311),(1466,129758144512205),(1468,11584825526706122367002),(1470,783713754054811694),(1472,9335115476166841434269),(1474,1666456664415027250),(1477,9335169527061367455961),(1478,1441187618913452057),(1479,103375185313602399407587400),(1480,8929206035155875692742),(1481,1085494518957547718),(1482,1085494518957662409),(1483,136351119515694),(1484,8929264583050610270409),(1485,111838699131638170830815282),(1486,1121523315976626377),(1487,132506990485680),(1488,623996742166823858302160109778),(1489,1094504467595583690),(1490,1139544311555875029),(1491,1044962120432017577),(1492,1044962121573015718),(1493,1139544311555596466),(1494,990912328102043805),(1496,1058466873409224843),(1500,1085496717980950733),(1502,136354006204615),(1503,614091709735945522443162370195),(1505,209463139827744),(1506,4612208486567603830816),(1508,3394597262067920994336),(1509,1089990971088363721),(1510,14905428604010761609222),(1512,127008761258150),(1513,9335110968170442760379),(1515,1040450275608019079),(1516,414348759984717846),(1517,1396214294534086678),(1520,1139544311555645621),(1521,8929215044004330766538),(1522,777500098112323837167787278395),(1527,1414224295265525810),(1529,797187715942023200),(1531,563009333223718944),(1532,563009331008897053),(1533,8560329705972183711912),(1534,23624097824),(1536,1121523315238314134),(1537,75264524669136513131020501),(1538,136905574121529),(1539,134705946779861),(1541,1121521666105204940),(1542,76171514204273961640591561),(1544,1121523315976511686),(1545,1040450275608289415),(1546,3247018787734728949785),(1547,623997044472097264001439473880),(1548,623997044361412295409798979800),(1549,15302631641),(1550,76171514204273961842016477),(1552,1139539913106604205),(1553,1139540462862180509),(1554,11806479192865622130720),(1557,11806479192865622065184),(1558,9187564043226314375342),(1559,1139540462862344349),(1560,1139547610493149365),(1561,1139539913509396685),(1562,1139547609687875765),(1563,396364600662286361),(1564,8892398125847609508040),(1565,28790456352),(1566,25569230880),(1567,1139539913106366621),(1569,9335174030111171870889),(1570,7084346957107501006992),(1573,37782326460219229563387936),(1574,76473560885451965942423598),(1575,76473228844061387949563950),(1576,960671696029296940649682370594),(1578,75264192600716640590938286),(1579,1094498968963268755),(1581,76473745663678469782593736),(1583,616566985867709920896671506464),(1584,1139544862049927341),(1585,12416606363),(1586,9187577560622668857499),(1587,10551785325735635533849),(1588,76473745663674071132086487),(1589,1139544862318100653),(1590,119311374639304),(1591,125359158362312),(1592,120410079993883),(1593,626472924476876542457211945160),(1594,626472924476876542457144828104),(1596,819742003734659211),(1599,4612203982418220867654),(1601,1067455377946534026),(1605,111063963148427),(1606,1103507267192979656),(1608,783706609243250734),(1610,12618482721376321060879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x843568bfd17ad 0x11421b899d113a 0xed4203848b07b2 0xe1400f848f11ba) (w 0x36459a81a0825b 0x69e2448a9d146a 0xeb44a08a4b07b1 0x69c1fc840706f2)) (q (w 0xf620d3c3850fa6 0xeb44a0899d008a 0x22e42268379004e 0x1ab425f845116a6) (w 0x6fc1d081a7113a 0x4b42628b2509fe 0x7c24787d3070a 0x26ba096c01100fa))) (q (q (w 0xefc5f1845116ba 0x1f400f848f076a 0x69e09687cd0022 0x13da1dfc3811821) (w 0xefc465850707a6 0x18ce0d389aa886f 0x13dc28488c1010d 0xeb421b87dd0fb6)) (q (w 0x69c26283eb090a 0x18cc3e9801f091e 0x12141e9807d0022 0x7c247807d07d6) (w 0x1f7404384f6886f 0x26ac1bd856707be 0x1ac44ad88b50872 0x1f3403e84bf0d5a)))) (q (q (q (w 0x1f6c0d384c5025a 0x2aec4d74087886e 0x4b40d3808708a2 0x21e03e80110fa6) (w 0x1f424783b505f9 0x7c04384cb0022 0x1f604387d50ede 0x2aca043c7010549)) (q (w 0x2f4414284f7037e 0x34c2c9858d0702 0xefc017412d898e 0x1fa0d3c4c711be) (w 0xbc4fe407f951e 0x1f7403f838f0a06 0x1f3409683eb034e 0x131c53687d9010e))) (q (q (w 0x123c3e587d109be 0x7c62784910926 0xbe008807d0f9e 0x28042c383df01a5) (w 0x226a03fc48f14da 0x1f43e7807f005e 0x1752017c01f0022 0x1f1a03fc50f05aa)) (q (w 0x199445a88bf14ee 0x1ac42d683fb11ca 0xde439987dd0d6e 0x2b841ef8c0b097e) (w 0xbc4d588d70fa6 0x1f3c008807d003e 0x2cc02c8600810f 0x1dc445488f30172))))) (q (q (q (q (w 0xb244f686070686 0x8d415a85d50fba 0x1f4457487c906a2 0x1f1c472878f0f96) (w 0x22fc18084e70352 0x19f44ad85f7189a 0xde435b86ad0b5a 0xf8c1ef84bf0e1e)) (q (w 0x235c33f80870f9a 0x1f424787d31356 0x1f3c24b87530022 0x1f5c37e802f003e) (w 0x299c626402f805e 0x1f40088b970b4e 0xbc228801f0f9e 0x30c5608770805f))) (q (q (w 0x2a7415780a5133a 0x22f4338408781b2 0x26643b887c50246 0x267422780c3014a) (w 0x11bc2ca809906fe 0x13245d2858d0b26 0x1f7406c8733010e 0x31a4330848911ba)) (q (w 0x1f4c5a8840508a2 0x4403e801f091e 0x2a940084087805e 0x262a069c02f00fa) (w 0x9bc5598389033e 0xbd404c8281133a 0x287433084890b22 0x17cc2fb85510a9e)))) (q (q (q (w 0x16b451b412d8fa6 0x1f4c069812d034f 0xbc008801f091e 0x9d43e6401180fa) (w 0x443ea802f010e 0x461ac80871206 0x4c200fc3ed0875 0xfb421c402f81de)) (q (w 0x21e2cb894680fb 0x34e1bf8409088d 0x3be23a8983087d 0x175a096c93905d9) (w 0x10a42ea41318b6a 0xa9660d85d284eb 0x2ac54242fd8be6 0x10de16c85d886b3))) (q (q (w 0x1754273c4290b7d 0x159e2518bc48a07 0x11da237c41f08dd 0x131c20a463381be) (w 0x9c04b8166882b 0x1bf61c3844c8cff 0x12fa380c4951895 0x1cd2387c2cd15ae)) (q (w 0x12d23a9c7f708c2 0x16443fa44b58946 0xc542518a5c8edf 0x1f1e0a987348f1f) (w 0x30aa3e7c2cd0fed 0x14e23e8c4951252 0xf741de47d3898e 0xc3c2f447d587b2)))))) (q (q (q (q (q (w 0x1f6620f88f68faf 0x1f7e5218387089a 0x30aa45ec57d11f5 0x165c3b748bf95ca) (w 0xb345e4476f8b2a 0x39430648c188c2 0xc441a848d781c2 0x9ec2f349038592)) (q (w 0x181a13dc31106a2 0x30aa4a0c22b045a 0x2c524c5c30913d2 0xb1c1a84999892e) (w 0x12bc51242c78606 0x340058794933b 0x125c55149af8fda 0x26be00389ae93db))) (q (q (w 0x27f6214841f0b19 0x1dca50ec4950555 0x2b439a4a35868a 0x55c11787d09497) (w 0x1f143f087e30ff2 0xd1419f83391402 0xde421485330fd2 0xe7c1f183db0e22)) (q (w 0x1f1252cc7ed1836 0x1fcc2af8a6d868a 0x28743fc4a5994b2 0x29454e8a010fce) (w 0x12fc35b88e5024e 0x1f941f18711028a 0x287626f851b0f26 0x23da53bc4c713f9)))) (q (q (q (w 0x23943f088f300ae 0x12fc3e286b712ea 0x1fcc388855f028a 0x23841ed83cd07ba) (w 0xe7c22887ed06f2 0x1f12543ca590ee6 0x1e543f980750abe 0xde4022809b07b6)) (q (w 0xed446e848b11ee 0x1fb460d839f0a66 0x2a2454387e89513 0xfb453888a8950f) (w 0x2a2a552c7e114e3 0x24d4052847b153a 0xe9407486ad1582 0xf643f08147118a))) (q (q (w 0x1b419e87f50fc6 0x1fbc3e28a77066e 0x1fcc1f4855d0abe 0x107c1b9839f08a2) (w 0x1dcc54487e9150e 0x22c45e4a8b94b2 0x8e455183a70bce 0x3a418488a9046a)) (q (w 0x1f8c3f08c2b04f6 0x5143f58337067a 0x28743fa408b892a 0x29ac2b287ef14ee) (w 0x23944b4808b0f8a 0x12fc35b86af0cfa 0x280438887f9028a 0x10a420f8a8b07c6))))) (q (q (q (q (w 0x1dcc54487e9150e 0x1fb460d845114b2 0xbac55884c4917b 0x17dc2b8830109ee) (w 0x1f843fc80e914ae 0x1f1460d833d0116 0x10a42b087ef0ac6 0xe7c1ed8379083e)) (q (w 0x1854472867d0fda 0x12fc35789690d6e 0x11441f18711028a 0x22f43f8855b0fe6) (w 0x1fdc2cb85c4943b 0x131427b85010a0e 0x1fbc2ad87f30fea 0x28d252cc7f10ac2))) (q (q (w 0x1fc42b187c5143a 0x158c5364a1d917a 0x1222535c8bd0fe2 0x141c27b84c518ca) (w 0x72417787e0950f 0x13f42bb8227067a 0x26412a8795033a 0x12242c883d501b2)) (q (w 0x15c452b4a89890a 0x131452c84f70ff2 0x18542b187c51512 0x12fc35888b50d6e) (w 0x1c445358773028a 0x28743f4845107c6 0xf6c1bc8429083e 0x1fcc2b087ef073e)))) (q (q (q (w 0x306c45e87f10ab6 0x1c41ec4a598fda 0x1fa452c83b714d7 0x1fc42b187c5143a) (w 0x107c33048bd917a 0x306c1cf83db06f2 0x131c5494a1d8fda 0x77c29988dd081e)) (q (w 0x156c3f787f1070a 0x306c50e87f30aba 0x287600488bd0fda 0x231252cc3cd0a69) (w 0x1f8c544c95b0d5a 0xcdc545c07d0ee6 0x114426387f5068a 0x22f41c287e706f6))) (q (q (w 0x1fbc3f881df0a72 0x1fa43f9855d0ab6 0x1b9c2fb4a93943a 0x22c3fa87f90b22) (w 0x19f4472896900fa 0x1adc35786b112aa 0xcf43b987e3118a 0xe143f38345066e)) (q (w 0x2445e837b08a2 0xf8c3888c1b0fd2 0xf6c1bc841f0852 0x1fe2553c7ed073e) (w 0xd1450087730116 0x1abc33e88e512d2 0x1cd40a984bf0d6e 0x2a9c3f785610fe2))))))) (q (q (q (q (q (q (w 0xf6c38883790852 0x1fb460d8a9307c6 0x28743f4839f08a2 0x287636987348117) (w 0x22a549c2810bed 0x1f8a045c8bd07a6 0x12fa553c7730672 0x1f44ad86ad0f8e)) (q (w 0x114453b87c78fea 0x1fa43f788bd06f6 0xf6c38883790a66 0x1fcc1c287e707c6) (w 0x15942af87f10fde 0x1fb404587c50ac6 0x12e2045c8bd073e 0xf6c3f944b9892a))) (q (q (w 0x2612555c7ef0aba 0x1fa24c2c07d07da 0x2f8c1a283371516 0x306c1e68ba30fea) (w 0xf6c3f9855f0f8a 0xebc55583850fce 0xdec22887ed06e6 0x31fc3f44a8b917a)) (q (w 0x22f41bd84510a66 0x2a2c1bc8a570ff2 0x1f9a555c7ed073e 0xde429987e918fe) (w 0x11443f6839f1516 0x2ac645e837b0fea 0xec48480b91155 0x261423d82ed0782)))) (q (q (q (w 0xca43f087e301d2 0x23941f687930646 0x1a644c0869f0c2a 0x22ae18087f900fa) (w 0x1d5406e81150e69 0xe243ca80811156 0x17dc3f9855d0fde 0x239455887f91456)) (q (w 0x11443f3807d0d3e 0x146c04588bd06f6 0x14cc3f48429084e 0x1fb41cf8a8b06f2) (w 0xc2446041158fea 0x1fe43f187e1092a 0x1f145158337067a 0x15742b281410fe6))) (q (q (w 0x302c3f787350fee 0x1fa445e8115070a 0xe7c54583790a66 0x159453641158fda) (w 0x22ae45e83850fde 0x17a24c2c1151469 0xc24555853b092a 0xcfc19c87e10fc6)) (q (w 0x157c3f98a2b0ff2 0x1a644b489850f8a 0x1dcc45587e700fa 0xdec22887f5022a) (w 0xde429987e9117a 0x4563f6839f1516 0x9541848495074d 0x16443b987e30fc2))))) (q (q (q (q (w 0x11441a28337067a 0xe7c1bc841f0852 0x28ac3fc83a78fda 0x15742b287f30f8a) (w 0x1fa408a8a770fde 0x1fb454583790a66 0x147c2f24115873e 0x3fc50e87729157)) (q (w 0x1f9c1bd848901b2 0x1fbc1c48795070a 0x22c08a87f10ac2 0xeb41bc841f117a) (w 0x12124c2c7ed073e 0x2614536c48b0136 0x15843f783890f2a 0x45404588bd0fe2))) (q (q (w 0x306a4c2c7ed1836 0xcac2fb4a8b8fda 0x1f141ed83a69557 0x256c03e87f50ac6) (w 0x156c3f984b90d5a 0x1fa422883850fce 0x1fbc45e837b130a 0x1fe408a87f10ac2)) (q (w 0x13d40f28226874f 0x15d42a889fd067a 0x1dca25cc4290be6 0x12e43e34ab18672) (w 0xf8c1bc8711074e 0x11443f683d707b6 0x1f14045837b073e 0x1f9c2ad87f30ac6)))) (q (q (q (w 0x1fc42b087ef070a 0x26143f488bd022a 0x65427c408b9516 0xe9e1848086822b) (w 0x11d225cc41f15cd 0x22f625d87c7926e 0x261623d89830871 0x11ae235836f08d9)) (q (w 0x17e2236c7ed135d 0x6924d7c1ff0406 0x131c59d4a8b837e 0xe8c1bc4ab79746) (w 0x1e5447c8c569577 0x9942d5858e9597 0x2b5600480ce95a7 0x45c08c820500a9))) (q (q (w 0x2b6606e8124840b 0x122256dc14d0ea1 0x1142434ae192c6 0x2b961db83d91836) (w 0x1602573cc170ba5 0x272414e4ae984b6 0x17642ca82b50afe 0x6941134aeb8ba6)) (q (w 0x2bb6197817703fe 0x2bd6223867f0899 0x13fc280818513c1 0x90428b4b0189ee) (w 0x27a41a94b0582ee 0x2c3e4a5835493d3 0x5aa589c2f30899 0x10846374b1b812a)))))) (q (q (q (q (q (w 0x9ba58ec48d0916 0x2c8e2c9858d050a 0x164a593c4050b25 0x2cb6202858d050a) (w 0x1014596826f0b25 0x291651f8a44965b 0x682587c2bd161d 0x2cd627b84ff037e)) (q (w 0xd4a59cc1550e7d 0x113259dc3070296 0x2d1e1c38a43083e 0x28f62248a3d1489) (w 0x291629c8c830a5d 0x1cc25a6c3a309f9 0x13fa5a8c73d017e 0xe6458e4b53870a))) (q (q (w 0xe0c1bc4b5587b2 0x2d761c28b3496b7 0x160a5b4c9b70b05 0x14ec29a4b7784b6) (w 0x2dfe4d3886c96f7 0xfa25c1c231161d 0x96c14c4b878796 0x1364592885c9713)) (q (w 0x244454e4b9789ae 0x23da488c3851462 0x27425d7c41f0882 0x13f25d9c365099e) (w 0xf4c2274bb5870a 0xf8c1294bb7891a 0xe8c1ce844c9777 0x19d44a282989783)))) (q (q (q (w 0x83610682e8978f 0x2f26011802509fd 0x30aa5e7c3830899 0xc56a4bd5845e) (w 0x2dee0e48b7a95ab 0x2c6420784210915 0x103e210840e97bb 0x2f7e1bc83ff15c1)) (q (w 0x9d25f3c50709f1 0x13e45fd8c55037a 0x2fae22d873e97d3 0x1e825f6c39f1871) (w 0x136417c85310a96 0x299c2e9870504fe 0x302c3d94bf18bae 0x14e42fb84db08fa))) (q (q (w 0x163c17c82f10a62 0x17525fac5a70b1a 0x9bc38281811576 0x2745f88bf51577) (w 0x2fc62d3858f0b1a 0xa0429b82f704dd 0x15242f985f5078e 0x152c19085f485ef)) (q (w 0x1c1413f84d90f42 0xf1e2eb8a670ba6 0xbdc1e389fd17e1 0x169c2c7858d013a) (w 0x14e426d88e085ef 0x27455d82f90a62 0xbe64fe858f0b1a 0xf1e29883c90a71))))) (q (q (q (q (w 0xbe617c83cd16e9 0x1c5229bc0bb0875 0x2aee3bb88e1828a 0x202c3c380db0ec9) (w 0x2fc625184ba96eb 0x14c25fac0ab1335 0xccc16d4bff8a8e 0x299c2eb827f0e0a)) (q (w 0x163c2c6809d05f2 0x302605d8a8485f3 0x1ae2607c4590e59 0x3046434800b000e) (w 0x201400580070f31 0x10842084c17801a 0x2c3554c1f88fe 0x1e040068781000e))) (q (q (w 0x2c006879c984f 0x155a614c81b000e 0x17222abc579079a 0x131c27f44c18982) (w 0x310626384f89873 0x16f2623c4210819 0x31842f945bd9436 0x31262a88b049437)) (q (w 0x75c625c54b0a61 0x16ee2de85ba989b 0x16f624a84970ed5 0x313e3b484610e55) (w 0x314e42b84610e7d 0x15e262cc4970ead 0x128c42c4c5d8a86 0x17d22dec5bd0ebe)))) (q (q (q (w 0x1a6c00f4c618b4e 0x15561e885548d37 0x17da58bc595162d 0x3222aac5f50aaa) (w 0xd3a632c4490d3a 0x9046134bc7978e 0x258c2594c778486 0x31ee21684b10796)) (q (w 0x2bf263ec1d717fd 0x2bf62ea85d70746 0xd0463fc55f0ee1 0x320e230872c9903) (w 0x309a642c1c10af1 0x28da127c24b049e 0x2db450046198c32 0x31ec2fc4b6d8a86))) (q (q (w 0x141c2bc4c7b8bea 0x322615e872c990f 0x18643bd845707e9 0x17cc3c585170b2a) (w 0x28dc1ed84a516ca 0x18662bc85010f02 0xe9429289b10f09 0x185449a82ed08f2)) (q (w 0x37c25e86b70d5a 0x52c30c877d092e 0x7fc18081770e16 0x1dd43bb832d0ea2) (w 0xf7c63d83270642 0x42230cc7810aa2 0xf8c30c4c8f809a 0x16d418f85f48c33)))))))) (q (q (q (q (q (q (q (w 0x324e2b08784863f 0x15c41524c978f06 0x16d461a831f0f02 0x17642f58c84854b) (w 0x1e0460d851314ce 0x32660aa872c8bd7 0xd4464dc70d0cf5 0xc043bb872d02aa)) (q (w 0x17542fb82b505b2 0x1e0a64ec4510a26 0x10f4276818509f2 0x1bec4a2895b053a) (w 0x1cb415e80af02aa 0x153c2628c0b0ef6 0x1dcc22887810a86 0x326c6448350993f))) (q (q (w 0xc041918751029e 0x11443b98c9f0bf2 0x32742d385130676 0xccc3bb45eb8bd6) (w 0x16cc51b45eb8bd6 0x17ac64eca671913 0xa963c082a5184e 0x6f427c85610f05)) (q (w 0x310c2ec8785098a 0x17ae53385a70a26 0xd4264fc5b50ba5 0x1d441838ca19252) (w 0x5542fb848f0962 0xa1c16b87770e5a 0x14442da8781056a 0x32962a185f49947)))) (q (q (q (w 0x16d464f8ca30bad 0xa943ba85eb184e 0x17345008c92854b 0x1e0460d85070f06) (w 0x1e0460d45eb854a 0x250c25f4c93854a 0x1e0463d830102ae 0x1c2c3bb839f08a2)) (q (w 0x8a4127824d0aea 0x19f46028350849f 0x250e0aa84bf0d6e 0x1ddc602c2d90ba9) (w 0x16cc2fb83011286 0x15e42a783790e5a 0xe7c2288781049e 0x324c2f582a5184e))) (q (q (w 0xa962da85f2849f 0x16d42fb82870ba9 0x93e2f58c93049e 0x22c22f5c3e706f1) (w 0xe8c28c48b18452 0x233a2e8c5d1038a 0x233e4be8ba3009e 0x1df24a1cc810f0d)) (q (w 0x5243964c81892a 0xe6c45d4c938ea2 0xf345d14c9f8746 0xde4653c3af1947) (w 0x2912654c78114ee 0x6541378cab8012 0xb746138197832e 0x131c2c685930b56))))) (q (q (q (q (w 0x32a61c08ca8995b 0x131c2d58af3184d 0x328e1dc8ca2995f 0xbdc1318af9184d) (w 0x1aac1dc8ca3156e 0x32bc2c78697013a 0x328e1c484c71952 0x2e8c35583af0dd9)) (q (w 0x1e0465181fd03b6 0x1aaa376c3810712 0xf1c1dc83790806 0x131c3c086ed0a72) (w 0x13e2376c3810712 0x32b46138ca38a1e 0xf1c1d78ba30a9a 0x16342d485ab06f2))) (q (q (w 0xe2426387810dda 0x4cc08b46ed8702 0x1ab437b84bb0ea2 0x10e434f895b0c2a) (w 0x1bde3c6849508ae 0x150c654c55f0f0d 0x1043ba87710dee 0x14e416e81df0096)) (q (w 0x1df435583b91746 0xfac1ff84250806 0x298c12a8a270ef6 0x65c27c46f7898e) (w 0x7f416e8c270a16 0x131c5d18539156e 0x81c08e8750832f 0x14ec2ac80f90412)))) (q (q (q (w 0xf4c0cb40f98f1a 0x1bdc2c685b10b5a 0x1e2c653837914c6 0xe141c483810dda) (w 0x65e1bd84c70f02 0xb76396845b1359 0x1bb62c7826305f1 0x1bde2a2850906f1)) (q (w 0x1bdc28c836d156d 0x298c2d589ad8b5e 0x2cd461382630b1e 0x13c0ef81db1746) (w 0x13fc0df87810006 0x329e0cb88bb098e 0x78c04e819d0d55 0x16ac569858d0b1e))) (q (q (w 0x1aac0ce81e295a7 0x16342c7809d04ca 0x32b42d889ac995b 0x7f42958c2715a6) (w 0x131c27f81bf0f02 0x14ae65381971176 0x26b60cd833b03c5 0x1e042af8a370f0d)) (q (w 0x5f465685b10ee2 0x131c0cb84ff194e 0x102416e877a995f 0x1dcc657819d0d56) (w 0x16bc58683eb135a 0x32b43c585950b62 0x13fc3c0817d15a6 0xb766538197098e)))))) (q (q (q (q (q (w 0x1428389431669 0x75c211840d0b82 0x22ec0df82dd184e 0x250e263819709fe) (w 0x274377c6ef0d55 0xec457a8942935b 0x170428685cd06f2 0x1e044d6858f14c6)) (q (w 0x7642958ba3194e 0x6fc16e8c270bba 0x65c45d84c709fe 0x141358b348a57) (w 0x17e2377c4ff0dde 0x18646544943891e 0x1bbc2c9852b0f1a 0x309c0eb81d90ee2))) (q (q (w 0x13fc0df8ca705ba 0xb760cb88bb098e 0x1dc40ce83b90d55 0x13fc2a187870abe) (w 0xb742988539032e 0xcf4137452b898e 0x31fc3b8c17d0336 0x14641b785c10b1e)) (q (w 0x65c45d84ff037e 0xf1c2ac817d0f0e 0x131c16e85310a56 0xde42d482f8935b) (w 0xf1c0cb88bb0a1a 0x2b4e3c084c705ba 0x1dd4377804d01f1 0x10943be8ad304d2)))) (q (q (q (w 0x298c2c6877107fe 0x14341bc85a9144e 0x1e042ac817d135a 0x14c40cb84ff1176) (w 0xb7429c83a5078e 0x2c0207cc52b098e 0x1cb422b82c5015e 0x16341fd877b0ee6)) (q (w 0x309c53185b104c6 0x141c5ff86f70f16 0x13fc0df878101f2 0xb7429881971176) (w 0x99c53140f9898e 0x1e045ff86f7184e 0x65c45d84ff037e 0x3e426382dd0a62))) (q (q (w 0xdbc2d4841484d3 0x2c342868378882b 0x1634613854b082a 0x6fc3c0809d04ce) (w 0x14c40cb88bb09fe 0x3e426382dd078e 0x152c2e040f984d2 0x16bc2ac4415984e)) (q (w 0xde4286841502fa 0x9a407c858f14c6 0x6fc16e8531078e 0x131c0cb88bb09fe) (w 0xac422640f98f02 0x9a61f680ee832f 0xb76407845b0e6d 0x1d3220ac3a10a31))))) (q (q (q (q (w 0x211a295c45708b2 0x1792377c52b11b6 0x11643a346f79246 0x236e22c874a8ee3) (w 0x2fb2491c0f90f11 0x17642ab85d50852 0x2b4e057872c935b 0x319a5f6c5130aad)) (q (w 0x11a42e94c67826a 0xdc426e837709b2 0x1a3e326868e98ff 0x329e0a381570e15) (w 0x1fba656c5490bf1 0x157c3f94caf8aca 0x292e52587e69963 0xde2659c5630fe1))) (q (q (w 0xf3452045b98b72 0xe7c60d8c7b0bee 0xc1c0a7892a9483 0x133610184cc9257) (w 0x307a25cc4430971 0x1b46484c1f8136 0x2df61a28b7c9923 0x17fa55dcca71575)) (q (w 0x343d045ff8b5a 0x31260bf8c488f43 0x3032368c4d70da1 0x5945d94c0d86e2) (w 0x2c364cf8b0c82cb 0x30da329c3770ca5 0x269c57e4bb388b2 0x1e3e0a7878e95fb)))) (q (q (q (w 0x154a5f6c17717d9 0x14068455382fe 0x11945e540cd819a 0x2c160bf8b0481a3) (w 0x2f4a460c1551181 0x186c0314bd38952 0x201460b40638c0a 0x298c2e0858e8c0b)) (q (w 0x2dce0108b728c37 0x305e00180050211 0x122261bc0ab0e6d 0xed45aa4cb5891e) (w 0xac2798a8a996f 0x136426d85788057 0x66c0c9851689e7 0x2a2e0a487588327))) (q (q (w 0xb3e31a8667059d 0x2e8c02781f703c5 0xa3c2ea463592fa 0x1d403886aa8ccf) (w 0x32ee0a9872c9973 0x32f629883c70ab1 0x1af265fc32f0bed 0x21b4003800b001a)) (q (w 0xc1dc89dc9983 0x21142cb88489987 0x331e2ba852e998b 0x15fa664c5290af1) (w 0x116c3964ccb87da 0x15442dd8c6a999b 0x334601480ca999f 0x1c005800d02d9))))))) (q (q (q (q (q (q (w 0x340b34cd389ae 0x16fe21185be99ab 0x190a66bc5970fed 0x10142c6464380ea) (w 0x336e202869c99b3 0x2c6266ec3b90a71 0x16ec2fa4b198776 0x338622d801e99bf)) (q (w 0x175a511c37b1445 0x1602671c5b3084e 0xfac65a4ce58db2 0x11dc58b85e6996b) (w 0x339e2ae8782962f 0x33a63c480f90f09 0xb1422d80af13c1 0x33ae12d829a93c3))) (q (q (w 0x334a37bc6f70b01 0x30162ea8c0505ae 0x33b616882d519a5 0x141c62a8be9148d) (w 0x10cc0618b50948f 0xfac5b482ee96a3 0x2da6245848501b2 0x3400580070d9d)) (q (w 0x1c0b44be990c2 0x17b42bc4c55801a 0x29042ec4cef8baa 0x31ea678c5c316fe) (w 0x33ce2d983790a9e 0x17dc2a78ce306f1 0x33c42888cf30bea 0x21ca671c5c316fe)))) (q (q (q (w 0x1d7a678c5650ac6 0x141c5fd4cf381b6 0x2ace19b8ab299eb 0x5a44fc8be90ac6) (w 0x34005800719a6 0xc9419385c316fe 0x1b6c3174b7f99c6 0x33e62d385d499ef)) (q (w 0x33ba679c0e919e5 0x338c5bf824d0a26 0xb5c2a88ab296ff 0x2fa42b18b7f05b2) (w 0xb6416b85430aa2 0x159435a4ce396fe 0x33ee2b2885c99df 0xb6416b8cef000e))) (q (q (w 0x33ec0054cfd96fe 0x2dfc16b82d919fa 0x13641ad857899f7 0xb646718cfb001a) (w 0x13742fa8b7f05ae 0xb5c6718cfb001a 0x82c67a8b7f05b2 0xb5c16c8cd305a6)) (q (w 0xb6416b8ab316fe 0x173c63542d396fe 0xc9c1248b7f0af2 0x1f9a169cce305a6) (w 0x1cf216bc73d06b2 0x11221adc0bb0156 0x52438345cf814a 0xfc02a414d829a))))) (q (q (q (q (w 0x1d4201fc11f0232 0x1d5a02ac0df01d2 0x2b43ff411981ba 0x292a559c7370eea) (w 0x2ac3a2435b86b6 0x3400386b49497 0x30425bfc85d0016 0x101451e4c11801a)) (q (w 0xe741d18890947b 0xe641cf8890873b 0x2541db816a99c7 0x1efc2168cdb0b22) (w 0x28f4517839d06f2 0xe762028489147e 0x319a67dc0bb0539 0x2c6c2244cfd81b6))) (q (q (w 0x312e0ec8c4a99ff 0x340615e813f06a1 0xba4175803703a9 0x8bc02e899a9a07) (w 0x2dde1f68b769a0b 0x179a2dbc5b7146d 0x25a4175858308e6 0x1b92239c66b0db2)) (q (w 0x9dc12f85a10cb6 0x137426c85d28b43 0x28a444988208cb7 0x28a6004826e9127) (w 0x341e3a2813f0f05 0x11e2684c0950891 0xd6c599412d825a 0x156c4214d0b8fce)))) (q (q (q (w 0x1bbc3874d0d9082 0x13ea387c73d108e 0x158c41f8011033a 0x248442085710ac2) (w 0xed41e984c50be6 0x2f7c2118401076e 0x28dc1ef8ae10916 0x20e424783db107a)) (q (w 0x12f42518849092e 0xc041a9867b124a 0x1d741f1871902ae 0xd0412d87e689f7) (w 0x4421883ff108a 0xcbc17581d1051a 0x17cc420820705da 0x36417083011402))) (q (q (w 0x1f9c0c982269243 0xbac0e8825b0022 0x7fc0fc82ed07aa 0xcbc42088451412) (w 0x301c2d685b30846 0x36449085ed051e 0x28dc1ef82e109f6 0x19d44688349107a)) (q (w 0x20e424784bf08a2 0x12f42518849092e 0xc041a9867b124a 0x1d741f1871902ae) (w 0xcf42b187cc8327 0xbd424583b51082 0x125c41c81930ffe 0x19ec49284bd091e)))))) (q (q (q (q (q (w 0x1c640ab830106a6 0x4920c9c75d07c6 0x1dea0e8c0e900ba 0x19f45c6428f80ba) (w 0xc461888ac485eb 0x126e24f849b0d0d 0x64227dc19d15ed 0x2e2400e8d0302de)) (q (w 0x23444a28ceb04b6 0x24861ad877a82df 0xae616182b90c1d 0x1cf2562c0fd169d) (w 0x5e41374af7827e 0x21146628ae8969f 0x181c320819095d3 0x75c4be4641803a))) (q (q (w 0x343e1da8a6c9a07 0xba2688c17d0c35 0x23a689c581136e 0x117c24a849f137a) (w 0x21c4e2867508ba 0x30ec337408f86a2 0x125407482ed1a2b 0x1cf268bc1470612)) (q (w 0x234468cc6751a02 0x347607286009a37 0x347e263855d107d 0x1752690c3091a35) (w 0x15744214d238a0e 0x5e441e85171a4b 0x2c4428a4d27907e 0x17542eb83a3083e)))) (q (q (q (w 0x14560bc883d1a4e 0x3a4588cb551071 0xd4433a88d105da 0x20540a3883d12c2) (w 0x346e68d82e89a4f 0x34a63f388150612 0x346e422825b1a35 0xbb406c822316a9)) (q (w 0x19d468b88d11072 0x724184883d06a2 0x87428a4d2b828e 0x164440a8d2b056a) (w 0x163c263852d0a52 0x144c69245159082 0x34ac15a89610baa 0x131c41f85150f4a))) (q (q (w 0x21040eb858f0a5a 0x640934515902a 0xbb446b80b7053a 0x126c44e894511a2) (w 0xd444e2845f0cea 0x20a44238961128e 0xc243f387a31076 0x328a294c815028e)) (q (w 0x34962638ca3832a 0x28dc2978d1f1085 0x88c44c8379079a 0x20f468b8839076a) (w 0x14a42d488410392 0x72440a85150b2a 0x18de31b86ca8a2b 0x1454422825b1a51))))) (q (q (q (q (w 0x14563bd81c90fce 0x210c6938a491071 0xbb42ad80d901d2 0xd4433a822311a2) (w 0x724184883d12c2 0x155a365c815028e 0x210c4c48c8703fa 0xe7c6364a4989be)) (q (w 0x156c421869718db 0x146c264877b0d96 0x1ffc28a858f0b22 0x349e2b0883e8d97) (w 0x292412182410f49 0x16ac693855b1086 0x146c0e485dd0a52 0x1dec28a86cb0b2a))) (q (q (w 0x1f9c0e48d1b0ffe 0x1dec3ff88150612 0x20e40748a9e8a2b 0x28da365c3a5076a) (w 0x1644524c83907fe 0x17942f48595092a 0x25a436585350a76 0xd4433a8677126a)) (q (w 0x346e184883d028e 0x344465e4d278ef6 0x258469388431a3e 0x210a688c8150bba) (w 0x346e41f855d1a36 0x151468fc3af0a69 0x1dec4ed8d1a9a4f 0xefc1bc4d1b9082)))) (q (q (q (w 0x346c26383c714c6 0x20543f3883d1a22 0x34841754d119082 0x14e41da883901d2) (w 0x211412d83090996 0x1914325816e9a37 0x7405880370c16 0xa6467582e905d6)) (q (w 0x346412d894511a2 0x211418487a31052 0x764208d1b09be 0x5be2a283b10a69) (w 0x1f9c40a89db0039 0x761058d110ef6 0x177e0a385df0979 0x177c2f484951491))) (q (q (w 0xc2441e85950b22 0x14a22efc55b1086 0x205418485e50a3e 0x19ec4b489250bbe) (w 0xc240a383510cee 0xffc2444529902a 0x147c1768a3701b2 0x192c2ef85e48c97)) (q (w 0x270424784951072 0x20fc0a38309107a 0x23442ad88430ac2 0x19ec2948969124a) (w 0xc241a886750cee 0x28da294c815028e 0x258469185df8b52 0x210c41f8529056a))))))))) (q (q (q (q (q (q (q (q (w 0x1dec41e855b0ac2 0x166c1f94529803a 0x235c2c085850d2a 0x2c405b852301d2) (w 0x26f467582e905d6 0xd4433a894511a2 0x51c4ed825b0612 0x211440a87a31052)) (q (w 0x145400e85290fce 0x103200ec77b0ffe 0x721f9c59314c6 0x260458b401d868a) (w 0xcdc00e451592d2 0xaf45058d00803b 0x9543f3873d06b6 0x1ffc40a8309003a))) (q (q (w 0x724113401d8ef6 0xba402b81850a53 0x25144688127052e 0x7214bc675113a) (w 0x3454175401d868a 0x166e18780db0946 0x3a4325c49517b1 0x7619b801c93b7)) (q (w 0x15744208c41107d 0x70c0dd88430ab6 0xcb43d24a498486 0x142c62e4b178656) (w 0x17e45cf84b09a23 0x152c6814d198aa2 0x156c2ae8841107e 0x340e41e8d191086)))) (q (q (q (w 0x20fc0ca84c717a1 0x346e5cf89629a33 0x29264248a49162d 0x16542d38671108d) (w 0x20e42568a490bee 0x19e444e88b51152 0xaf442483550cea 0x15844204a498452)) (q (w 0x20fc2ae884318ba 0x14a2690c195037e 0x227409282ed00ae 0x29fc41f452991a2) (w 0x150c1bc88410ac2 0xde2694c83d0a9e 0x15744208d19195a 0x348469488430ab6))) (q (q (w 0x17e42d685af0f4a 0x20e268cc83d0bee 0x34a606c80e90916 0x34ae37481b50b8d) (w 0x29263f38a490ef5 0x89c02783b503c9 0x22a469480571072 0x19d444e8529120e)) (q (w 0xcb458b8d011a42 0x7442487ff0602 0x14a63f3873d06b6 0x14a4681cd031a31) (w 0xd6c524801d1092 0x1ffc00e873d0ef6 0xfac48a86ee8a53 0x260435684770976))))) (q (q (q (q (w 0x3a4454862d113a 0x14a424784ad1072 0x1dec40a87ff06b6 0x18ca294c01d1092) (w 0x22746334d19892e 0x19d46804d2181b6 0x1d7439e83071a42 0x1ffc29488150ef6)) (q (w 0x148c2c045298fce 0x169620c85a48a47 0x348618085f71091 0x33ac27281af0c81) (w 0x211c4b085c711fa 0x211412d87a31076 0x205418183050fce 0x156c61f8840835f))) (q (q (w 0x13e40e189890f4a 0x130c0c284eb107e 0xbbc01a81248c83 0x2c405b816501ca) (w 0x2e2414f82bb02cb 0x16040d785b50c82 0x26f445a8d210b2a 0x19e444e894511a2)) (q (w 0x211412d88490cea 0x205418183050fce 0x19040b2829e835f 0x251446889bd0b02) (w 0x596422825b113a 0x19060e18bfd0bb1 0x34361208c3f1a19 0x1ab468686410f49)))) (q (q (q (w 0x17dc2ca85b502ca 0xd5415a89610576 0x212410587e7035e 0xc0c18283010452) (w 0x1b040c14165902a 0x96c2948844835f 0x14a63f387ff04aa 0xd6c1148a0b0699)) (q (w 0x1f9c39e82bd0ef6 0xaf414b8d00869b 0xd3439e87e706b6 0x1bd467e42978ef6) (w 0x29240b2434d81b6 0x1d7439e877b06b6 0x59640a8297060e 0x1d741808d031091))) (q (q (w 0x59440a8297060e 0x5963ff801d0a52 0x160c1f58b611a15 0x22a441c85f70b2a) (w 0x198c32f86130db2 0xc040b2884519d6 0x1cf41ad82bd052e 0x7442487e70ffe)) (q (w 0x596294877b102a 0x20e414bc0e917b1 0xd32320c48f095a 0xd6c320875d060e) (w 0x1ffc29481650e7a 0x205400e88490fce 0x20543bd8af70ef6 0x5962ca8a00803b)))))) (q (q (q (q (q (w 0x721a6c5a70bed 0x2344508401d868a 0x22645c345298cea 0x1adc30a8a108c83) (w 0x282e19387a48deb 0x231200ec3370039 0x29264c485d908a2 0x26b42ec84290aa5)) (q (w 0x210c4c48c871a46 0xd1a2a9c83f107a 0x127c34049ad803a 0x271422f845d0306) (w 0x21146628087011e 0x23e424883b1052 0x291408089f716a9 0x125425e445d876a))) (q (q (w 0x131c22e88390d03 0xd4433d8925011e 0x159441f8841107a 0x212418487cd0ac6) (w 0x211c4b089cf0ffe 0x23e00e8815135a 0x131c45d8369148d 0x1d741da8bac88bb)) (q (w 0x123c24a84a31072 0x291c4e789c0948f 0x15944218841107e 0xc243e6855f0ac6) (w 0x743ff808f148f 0x23e4d688151092 0x26b62638a63146d 0x21124bcc9790531)))) (q (q (q (w 0x2d8612a825b135a 0x210c3f3883d12f2 0x20fc2b188410abe 0x2d845424b878aca) (w 0x20f4099835b16c3 0x126c2f44bad8fce 0x2c429d80310c1a 0xa6c5d18a4508be)) (q (w 0x184437c86cb0b96 0x19b44688b1f116a 0x95428082e90cde 0x20a426389ad09f2) (w 0x1f9c3d1883d1076 0x157c42188490ffe 0x159441f85631082 0xc6423801d0f9a))) (q (q (w 0x19b427c88b513a5 0x96c68982e90986 0x1f9c0188845198a 0x1f342b2883f0ffe) (w 0x21c2018c847003a 0x62c018487188be 0x1ffc3f38b87030a 0x23ca018c01d0f9a)) (q (w 0xed4354883911ca 0x271c14c49d38d96 0x26b43e982550d96 0x28824e3c849107a) (w 0x160c41c80d907d6 0x19ac36c84731422 0x331412d8b890cbe 0x211c42489c7108a))))) (q (q (q (q (w 0x1f9c01881c9042a 0x21042af88430ffe 0x1f342b2883f0ac6 0x1dec3f38a03003a) (w 0x1745b04031908e 0x1cf41ad8719058a 0x1f9c41e813302b6 0x158c420855f1086)) (q (w 0x56e4238565107e 0x2a12239c64f0435 0x1f9c39e835b0282 0x1c62327c2550ef6) (w 0x2d8602e8a8587c6 0x210c41e89ad0c9e 0x20fc2b188410abe 0x743e6877b0aca))) (q (q (w 0x172443885c68c9f 0x60c57489bd0dd2 0x20ec30786c10d8e 0xc342b285630f46) (w 0x21c666288490616 0x21c40c38b6108e5 0x1ffc327884504b6 0x157c421877b0fce)) (q (w 0xc4423801d0f9a 0x18d42b98bfa88e7 0xa540934573898e 0x1b7c32888e50436) (w 0x1740a2857315d2 0x94412681830e32 0xad415c835d0d82 0x1f9c3d1883b08e6)))) (q (q (q (w 0x158c420855f1086 0xc044238565107e 0xc3c3ae815b061a 0x23c3bd88490062) (w 0x86e3ff801d0f9a 0x5141ae82510e31 0x1f4c4e389d3056a 0x2dc578424d9092)) (q (w 0x1b640948ae90162 0x20a4331865f0c26 0xb0c4e842518f46 0xa7c5c480b1016e) (w 0xb8c126884504a2 0x85c10a81cf05ce 0x1d740ad821b0392 0xc04187830d0616))) (q (q (w 0x1e8c41d88290062 0x23c42487e70ffe 0x21042af88430ef6 0x1f342b2883f0ac6) (w 0x210a018c847003a 0x158c420855f175a 0x32aa058c565107e 0xd7458f87050d96)) (q (w 0x25e414c83010cc6 0x20f405889ad04aa 0x23c3ff88490fce 0x2104263855f1086) (w 0x1f342b2883f0ac6 0x211c3f38a03003a 0x251469588708163 0x8441078b8912f2))))))) (q (q (q (q (q (q (w 0x280c422825b198a 0x83c10982110162 0x1f9c42380310452 0x743e6877b0ffe) (w 0x184c483873c8063 0x25e417482190cde 0x16dc27340b184b6 0x2c415a8d230bb2)) (q (w 0x210441f845d108a 0x26243f3883d0ac6 0x1f342af88430aca 0x1b042ca8b9a8163) (w 0x18b43078d230db2 0xb5c48382c1056a 0x174186830b0e7a 0xf8c38c81450f9a))) (q (q (w 0x20fc22e884504b6 0x21243f3883d1082 0x30120adc83b0f46 0x151c26186f70b2a) (w 0x72429a85390a76 0x5144e9815b0162 0x96c1f1871900ba 0xc44c4845d108a)) (q (w 0x15944218841107e 0x1ffc41e855f0ac6 0x23c00e87cd0fce 0xa62018c8490ef6) (w 0x3472058c2c3030e 0x191c0c1415b81c2 0xc210dc607039f 0x1f32018c08f0672)))) (q (q (q (w 0x298a047c01d0aca 0x2e7c51b8c7b119e 0x21042a184c70c6a 0x20f42af85631086) (w 0x936018801d0f9a 0x96c5e3820f12f1 0x1f9c3ff824d108a 0x20fa128c01d0f9a)) (q (w 0x243c1a7424d849a 0x211412d8211042a 0x1f9c3ff8251049a 0x258441f801d0f9a) (w 0xbf2126c08f102a 0x210c4c485431912 0x1612128c83d0abe 0x1b940c185810b4a))) (q (q (w 0xa56303860f0c8e 0x9462b182511081 0xb06018801d0f9a 0x93216bc4c705ed) (w 0x28da047c08f0582 0x9362a185f9095e 0x157c2b188431082 0xc400e87cd107a)) (q (w 0x23c183875d0602 0x2102047c8150ffe 0x159412842c18ac6 0xb8e1928a0a84a3) (w 0x17e42fa842d146d 0x21042a18a8d05c6 0x20f42af85631086 0x23c018801d0f9a))))) (q (q (q (q (w 0x743e68565107e 0xc62418538803b 0x1f32047c9630bed 0x27413742e38abe) (w 0xd762d685f685cf 0x1452239c55f1085 0x72241c49501d2 0x345c58844e78682)) (q (w 0x14e44fb81c90096 0x20fc26386cb148a 0x20f42b185651082 0xd4433a89350f9a) (w 0x139c3ff8309028e 0xd0c00e44e79092 0x139e273877b0a2b 0x1cf43778155010d))) (q (q (w 0xc242738845108e 0x1f4a273c7ff1092 0x21040e4821713a6 0x15ce2b2883f0ac6) (w 0x14e44fb804b16a9 0x16de1da8a450b4b 0x131c2b98d171072 0x158c2b28841107e)) (q (w 0x1f340a387ff107a 0x211c4f184e68ae7 0x3a44a6848289cf 0x15cc523877a8907) (w 0xd0427388490ffe 0xb543d24573803a 0x80c29a463585a2 0xf942f5420383ee)))) (q (q (q (w 0xba404686588bd7 0xd043e6408d85da 0x123c62f464f803a 0x1d745ff811b0996) (w 0x17409280d901b6 0x7fc100871902ba 0x7431a824b03ee 0x1dec327857309ce)) (q (w 0x8a41a98675113a 0x20543ff88490612 0x7dc2b28a4883ef 0x8a41a9867b124a) (w 0x139c3ff88490612 0x210c3bd88150c9e 0x8062b2883e83ef 0x7431a8547190e))) (q (q (w 0x15942a9424b89ce 0x139c42181f70496 0x193c2af88150c9e 0x273c28a864f0582) (w 0xe8c25841f7902a 0x92e4b68cf9069a 0x1c3a100c2010c9d 0x8bc54244e78452)) (q (w 0x2e7c63d8b170326 0x150c10084e71a22 0x20540fb864f107a 0x168a0c9c64f08e6) (w 0x8062e385cb0836 0x64e32781930581 0x1552160c4b11449 0x9440c944738b6a)))))) (q (q (q (q (q (w 0x2e020c9c1f70c9e 0x273c0c941f787ce 0x9ac62b4193902a 0x125453981d084a3) (w 0x7419a819289cf 0x1d9c2cb876a8a2b 0x23c44d188728aa7 0x15ce15f87548aab)) (q (w 0x168e447849510ad 0x1ba41a885e10b91 0x18d61f685828bc3 0x10fa327c89f0249) (w 0xd52328c35f06c6 0x1bde15d86cb8472 0x263c3c380f919cd 0x2ec4af8aae81f3))) (q (q (w 0x179e24a85e68e0b 0x14d2387c05d1231 0x256c29b454d8a9a 0x81c0ff8c868ebb) (w 0x1c3e117870e8f47 0x29d2423c55b10a5 0x143c27e487181ba 0x109c1d18468919f)) (q (w 0x1cd21d1c5d70baa 0x1ce23e7c9e70f9e 0x2b4a478c9e7145a 0x1d3a487c43306b6) (w 0x7645ff4919857a 0x1176283845c83b3 0x347a4a6c00b18a9 0x125c539495f8a92)))) (q (q (q (w 0x18fc2974961943e 0x1e1c2a187848c7f 0x21c24bcc55f0ac6 0x267c4344871892e) (w 0x267e4348c109313 0x26b639382bf0e21 0x271e1a98351045e 0x14d24e7c48f14a9)) (q (w 0x32043c649d38776 0x280e10a82ee93c7 0x83c1a94a0b853e 0x2274335867505da) (w 0x28960928a1f8c5a 0xbb2516cce90f05 0x262a523c8d1042e 0x287c4798213042e))) (q (q (w 0x17624c5c30901d2 0x2ec3f44a498a0e 0x252467d48399072 0x24b252ac14706aa) (w 0x26aa496c62f0422 0x1f82539c89b098e 0x16cc2eb4a7581d2 0x28960a38a24950b)) (q (w 0xd4c5128a470ce9 0x27ac4404a47828e 0x28941098a4693d7 0xafc22b85ca944b) (w 0x15ce2b98768948f 0x2b4e23682bf1981 0x2ba612d83ed0b09 0x1ed44318831127d))))) (q (q (q (q (w 0x15e41038556927f 0x220c24a88509623 0x3ac076860a962f 0x3b618d875881d7) (w 0xc6e1bc85490c7d 0x1d6231fc13b0eb1 0xc9c6674b61892e 0x1e8400683f29703)) (q (w 0x1e140e88720970f 0xc946694b9b9012 0x24bc56c4bad864e 0x5143844ad9892e) (w 0x1e841f94bc78276 0x2f1c56d870a97ff 0x2f1e09d8a9895b7 0x2142608c4db11a5))) (q (q (w 0x1be429e4b9b9736 0x19ac3088a0a8a7b 0x2582505c62d0c5e 0x51427349618276) (w 0x1d240aa882089cf 0x51c0a0873898ab 0x32060a38c9898af 0x2ffe0068cd317fd)) (q (w 0x3400580070f51 0x50409d872a9933 0x150c5464c939926 0x215c074880e951b) (w 0x32664268c989957 0x1c22662c461101d 0x5360a6872b02a6 0x339e3e981fd1745)))) (q (q (q (w 0x33f63a78461111d 0x1da2662ccc50e6d 0x11644244d038946 0x340c4474d0b8e9e) (w 0x343605687469a07 0x1c1a65dc1451975 0x32ee65d870b0282 0x1d92689c4590e89)) (q (w 0x29120a4c7490292 0x15c5aa4d17876a 0x1e844bd4d1d81b2 0x2e060be8b809a3f) (w 0x330a690c54311a5 0x301c3344d2993ee 0x170660385c08cd3 0x34ae40880e910b1))) (q (q (w 0x1c4a696c6d70899 0x48c02e871b01d2 0x31c0b64d2f824e 0x3ec2434d318182) (w 0xe145cb8d2c9a67 0x322e1dc8c8a9a5b 0x34b269ac4151649 0x136427b4d2d89be)) (q (w 0xbfc2118b909a6f 0xe142264d39870a 0x34f60f085389a77 0x3356005800719a9) (w 0x2ef62248bbd089d 0x23da57ec5a715f9 0x31644004d3f870a 0x350606e880098b3)))))))) (q (q (q (q (q (q (q (w 0x350e54c88a90ebd 0x210a6a2c1690a71 0x21026a3c74908b2 0x11643ff47718ee2) (w 0x1dc65c4d498e6e 0x224e10588929973 0x243a1cec4d90739 0xb4c5c0490f8522)) (q (w 0x145e27985169703 0x18da667c17d199d 0x50c387463789a6 0x352e0a18d048e1f) (w 0x29422cdc13b0b35 0x4ec4384a5182c6 0x12d60a784b490e3 0x2c4a09dc13b15b1))) (q (q (w 0x253256ccb73004a 0x37c4f641fd83fa 0x1e1c09a876493db 0x2c4e3288828826b) (w 0x2dce3b080df109d 0x21da3ffc4570ffd 0x21ea6a6c87f0ac2 0x1d2a6a7c8830ac2)) (q (w 0x25c065445b88b6 0x212622b88489aa3 0x354e4048561100d 0x35563b085610ec5) (w 0x355e427856110a1 0x1d226acc05d0e41 0x2c843194135826a 0x18ce468893505d6)))) (q (q (q (w 0x2c945a981bf1a69 0x356e20284849a6b 0xc3c6aec0db05d5 0x202c2ae88069abf) (w 0x1e9422b8cc09ac3 0x359602b89f49ac7 0xfac6b3c48f11b9 0x221c22b88429ad3)) (q (w 0x35b62ae88789ad7 0x215a6b7c7ff101d 0x33cc3be4d71892e 0x51425f4d7380aa) (w 0x35de6b688869aeb 0x2efa6bcc1691979 0x2efe20486c904d6 0x1dda4b8c0c112e1))) (q (q (w 0x1c526bdcc571902 0x55439b415382a6 0x5e40d14d7d8ff6 0x68e33485c10566) (w 0x1ad22e0c3431af5 0x1642334c6bb0aba 0x12dc1568d7f885a 0xd0444d4d819472)) (q (w 0x12545e185e69b07 0xed42558a6c9787 0x36161a187828957 0x2ca26c3c0651985) (w 0x123c5774d8981f6 0x2bbe246848b07d6 0x64a0a9c1530e71 0x362e22884570892))))) (q (q (q (q (w 0x1cc231fc63f0eed 0x33742aa47318126 0x36361fd859099bb 0x1ac433e88b50465) (w 0x205a119c4bf0d6e 0x51c3a84b6196c2 0x122231fc63f029e 0xcd42e04d8f895a)) (q (w 0x3646141811c8b83 0x20746c9c561103d 0x1ad42b086ce9b2b 0x366667880109b2f) (w 0x1b2a6cdc5610e89 0xd046cc46cb8596 0x367e2b288069b3b 0x8b40464da18022))) (q (q (w 0x30ac1a8822b041e 0x207433e86150612 0x12ec2b286b710b6 0x262c6c2422d892a) (w 0x442b2881d1b0b 0x368e19d8da1066a 0x446d2c56510f5 0x226463d4da39b46)) (q (w 0x289429a8301008e 0x21743c180e90772 0x150c1a18565103a 0xcd40088d831b46) (w 0xd0419d8d9d1b42 0x368e2b187469b43 0x34844fc81f9199d 0x165c1848bc29b4f)))) (q (q (q (w 0x201c6c2887a9b53 0x132c6d38565103a 0x366419a833b0022 0x8b443d4d859b06) (w 0x441488565100e 0x69c2fa422d88ae 0x201c0748a250602 0x15943c1881d10ba)) (q (w 0x4411685430686 0x27e430d41a78af6 0x5b40b4817502d6 0xcd40d38192845b) (w 0x36146cc833b1b06 0x36646c2822d177e 0x24f20d3cda11b06 0x1e743cc86b91b52))) (q (q (w 0x69e1a081a6927b 0x42512c565109d 0x28965128bbf8682 0x28926c2c5471609) (w 0x159400841a7834e 0x6fc0e282b29b43 0x31762a18c5d0a2e 0x3482564c2b31592)) (q (w 0x2f126d4c9f903f2 0x17c468d4dab8b2e 0x36b62b2881c9a37 0x34a45224daf8022) (w 0x33ba694c4cb076a 0x122424584070776 0x36ce1848daa9b63 0x1594403887710f6)))))) (q (q (q (q (q (w 0x36646948db1091e 0x69c19d8daf0022 0x136c5aa4d29866a 0x33bc1dd89f70a5e) (w 0x115c0c9897119e2 0x442658d2908a2 0xd0419a81a70676 0xa161428a929a53)) (q (w 0x360c0088da719e1 0xd04694833b0996 0x33c41dd86b49527 0x102c1a080110aca) (w 0x69c54984890916 0x2974117871e9a53 0x64c35a84571b0e 0xed42468a2f0816))) (q (q (w 0x2074403887b0612 0xcd4008856519e2 0x2a4c694833b091e 0x2f7a694c341034e) (w 0x33c442e8a6107be 0x69c54980110aca 0x2a4e1a08d831a52 0x1d623d4c93d0f51)) (q (w 0x2a4a49ec8270946 0x34a66ce84cb13e6 0xbb416581e911f5 0x19f430a835105d6) (w 0x36ac26a859f0d6e 0xc2424a8bc30976 0x15945df4d878e02 0x201a6d8c81d1b5f)))) (q (q (q (w 0x361e1488d871b5e 0x36c46c38daf10f5 0x34a43d4808101b2 0x289454983350676) (w 0x26c1a1810a8f53 0x1ea423087311b16 0xcec54983351a52 0x132c1da8d448f53)) (q (w 0x34a61878daa944b 0x208c4138759127a 0xc542b34d878ff6 0x264c6b38bc48acf) (w 0x23ea2b3c5670eae 0xb2c2cd861516f2 0x12d43c4880d0d6e 0x165c18a8bf10f1e))) (q (q (w 0x159c26a85530b3e 0x72446a84ba8aa7 0xed446e8539091e 0x361c2a988111326) (w 0x20404d80ff01ee 0x132c4f980d9144a 0x362c0b480308aa7 0x11840c9873112e2)) (q (w 0x27cc2a9845108ae 0xa446ce833b0f52 0xc62658a93066a 0xfa0c9c3450021) (w 0x22c435b455382ba 0x13402289dc8acf 0x1e3e143832e8e63 0x2db42fc80f7065d))))) (q (q (q (q (w 0x14bc582848102d2 0x150c4fc8da713e6 0xc419d81a71b3a 0x2a4c6c183350996) (w 0x26404d85928063 0x10146c084848f53 0x135c2a185451986 0x12c07d89f30a6a)) (q (w 0x2a4c116804d008a 0x69c0188d9d1b06 0x26bc24082029163 0x2b2462e81c119a6) (w 0x1ea42c881a30b5e 0x22c404c80930136 0xc46ce8a931b06 0x1c1a018c341034e))) (q (q (w 0xc20d1c15702aa 0x107c1bc40318b82 0x21e42b287dc834f 0x21e20e0c3410062) (w 0x286c65f42038aca 0x1f761da8b1c8903 0x27d452283890995 0x290a458c003076a)) (q (w 0x23560028b470822 0x30424b8c00515b1 0xaca4d7c4d702fe 0x2d4c2c584fd0ba2) (w 0x27ce2d68d8c8b17 0x289613584090b25 0x290e004810717b9 0x2a4e1b983c917c5)))) (q (q (q (w 0x2d4a36bcd370dad 0xe1445c8af502da 0xe840cb84fc9173 0x2b661fd82fe9593) (w 0x28424e1c9c30bc9 0x2ac3a349b7936e 0x290e1db8a42968f 0x2a72487c90f1241)) (q (w 0x23346754921814a 0x2f760b98d7896f3 0x304618a85971389 0x2ec25eec16d17b9) (w 0x2d6c4484bb18202 0x13e40dd8bec9123 0x1aea5adccf50a0e 0xd145ae4bed80de))) (q (q (w 0x32fe1de83d898bb 0x14ba69bc86506f1 0xd945784d67879a 0x264c4e6834e95e3) (w 0x35e647887e2939b 0x360601280210899 0x361e0a181390e11 0x1a8c6c5c0e908ed)) (q (w 0x51c40b4d8d9152 0x36d60ab87209b63 0x1d226d8cdb10ef9 0xc3c0964db78282) (w 0x2ce440b4db981be 0x207c0aa87469673 0x36f61628b009b77 0x228668080ab1141))))))) (q (q (q (q (w 0x426dfc6af0979 0x4fc3834dc1866e 0x2541514dc38286 0x293e32d8a4e8547) (w 0x18b4241c66b0905 0x174c277858c9b8b 0x372610e80109b8f 0x22226e5c3410fc5)) (q (w 0x2c226e6c87b0aba 0x2fea550c1471542 0x2c2626b817b09b2 0x112459180950b25) (w 0x37464a881229b9f 0x8026e9c543173d 0xf2c25946e58dca 0xb61b6802c9bab))) (q (q (w 0x54a6ebc2c90c0d 0x2cc454c41538346 0x1541754dd9860e 0x23be47788209bb7) (w 0x11da6eec7cf06a9 0x185402a8ddb1642 0x2c8635689350d6e 0x376e404855b1015)) (q (w 0x35fa632cd0918c9 0x6544674d098842 0xe2c0ce84fe919f 0x377e05587489aff) (w 0xbd26f0c1410e6d 0x52c38542f5857a 0x51c3c5414b8ea2 0x37962a18c7a9bc7)))) (q (q (q (w 0x334c68f4de792d6 0x52e6c3814a9a3f 0x97617589f104b9 0x89a6c3c6ad0979) (w 0xa741148057030a 0x23943328355024e 0x2b442f94de98cfa 0x140c28984369bd7)) (q (w 0xb4c0bc851305b2 0x10de4a98c7285b3 0xd6e1ad890f0ee5 0x36e2281cab50875) (w 0x16ac5c344998932 0x37c09647b38f66 0x243e4ab843e825b 0x46609188a90231))) (q (q (w 0x22e2147c28f0e31 0xf7403289579816 0x844b84b879462 0x131457a8b5292e3) (w 0x21a41d683b51816 0xd143c44c73870a 0x31ce1db8c729b73 0x22326f6cd811171)) (q (w 0x16fa6f7c67d184a 0x16fe34b8a490516 0x208a6f8c28b05b5 0x19d46154df38672) (w 0x36c3278b3a9beb 0x1bf606386fc9677 0x32326fbc4610e95 0x14462ec85d70a22))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1425454),(14,117660227911766),(15,12618090910408166268950),(21,128106460790951),(22,121510666248348),(23,5903674262249538740366),(24,1117019163707097209),(28,1026942225236975816),(31,544755279439118145865691332752),(42,711654509138894875),(49,163421989087055435124835434502),(61,136355214221529),(62,12618090910408166268998),(63,1121530463137489065),(67,309521584070535900715876286496),(69,14564114486),(70,52174511276858908223245567086349860904),(71,9335151504965135564988),(84,391851654850732057),(88,11437526291494759424041),(102,117659959279767),(104,1121529362753708233),(105,1094493471136882835),(117,122407096840672632358789126),(118,7084400972808057208860),(119,27808651550416138681237526),(122,707150362641645626),(124,133606770196510),(138,1044962122311000233),(140,86445058993852977741291542),(150,27808651491857247890653213),(152,1139547609419415733),(154,1080950782457413665),(157,50029859676174),(164,131951865233441),(165,711654512695713825),(166,10470162465),(169,12886081569),(173,117570471193471488694116358),(178,1139543212648267893),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,1085496717511073962),(184,14905419600110310195234),(185,95117554827398),(186,99515601338502),(193,194620672491619),(200,10847144907794660253702),(201,1302574),(203,972895730301067431),(208,819750800968704134),(209,9664208929),(210,1035927981128999046),(211,1026940026213728456),(215,224307486441571),(220,125732122414916735919767560),(224,136354878382214),(227,3514711),(231,213862125977699),(232,86441553675605619815735313),(234,10994736874783114616842),(236,1085496717980688557),(241,837765199746654346),(242,1053944578930204810),(250,1044962120431968425),(251,76473450484243692306800785),(254,1067478468093370536),(256,931043344219167655751412285492),(257,136354877866031),(258,544755278406032920444406988938),(262,94902890714777104454901799),(269,262474119626695491017844785186),(278,74962367019223544285446278),(281,4464621020978478514208),(287,2271877479334687806636249575604240),(293,76473745663674069051441309),(294,9335137998015148032157),(295,9335174030106943537182),(296,1094498968963309715),(302,309521584070553912365539541018),(303,11289920813158069854226),(304,11289920815357093109778),(308,34760011924705551143452694),(311,837769598330101906),(312,1089973376486105234),(314,1121523865128444088),(317,114859759342597481028821024),(322,139102986346675),(327,7895918111459421577231),(330,4125806661722910743014263376384913609589063714),(331,3394610769566388969494),(337,102266997989527),(338,1139547610761887925),(340,9187577545775973195927),(341,19109802627393729415829663466138124320),(343,127008022683795),(348,123617129618052973334986786),(352,76473745596111829109014685),(355,11806208973589042167833),(359,2028399433919380983149711151349784),(361,139104932995265),(363,9335174031210683621558),(364,1121529364297031849),(366,1116994968142667834),(367,11806208971939372072977),(369,117659422040150),(371,950361788171845811),(377,1089990971155439762),(378,1950094376806309913),(379,9335174031210683580598),(380,9187577560622870315190),(382,9335174031760506552548),(383,127008090284242),(392,123617277192009961460531234),(397,9335110972568959090888),(398,1139540462862344379),(399,1139547610761617589),(422,1139547611231649980),(427,1121528813870399703),(428,16926990841650492131713038),(429,117659959279639),(430,1139544311153205436),(436,132506923581645),(437,14794739153262386675778),(446,1468229558448218118),(462,1094502817254269082),(465,1121530462466654392),(467,309521584070535900715809177632),(468,123616834470152191827386402),(469,1486246156249423882),(479,136904701657289),(483,129207784546474),(505,8966135553199758000274),(506,544999333566283808),(507,12470512453668838203410),(519,1089992620221554834),(522,136355549880488),(539,76473745663681218024734920),(557,1089937637928280151),(558,616567590700050082071458529454),(563,680091924392304666),(565,16644776150),(566,819754099772031030),(567,136354006196424),(569,76473745650166568704188588),(576,76473561092630749182853276),(577,126039482375444899532595231),(588,4612095886679368613917),(589,15053106169082238533698),(595,1026942225773822109),(597,9298240006267967594643),(600,1139536064882999453),(602,562998336295469085),(604,119861331779735),(608,4464634533977927385120),(610,16242262243),(612,15705358563),(613,16242229475),(614,15906717873),(627,37782289566727782803955729),(633,16175112368),(637,127008761045127),(641,26599578134316626766872598),(642,931039717331005828323848421453),(648,75264524628593670587252920),(650,14362820694),(651,9150670557827942449320),(652,1117024664621220008),(657,13651113095330942828587),(660,11843327642267988451354),(661,16643727447),(665,129207314882773),(667,12617969311018801094687),(670,15200680128819680215100),(672,13429734148749316948012),(678,1058458625931321514),(681,4462635250374772020400477166534800),(682,16108044518),(683,9298244509318241452204),(684,1135039063399170220),(691,1589867979603378208),(693,4612231017211802386520),(697,9150404801458388541468),(709,40380168722265586348964987512863113366),(716,10551929453568162258958),(717,562982392370028573),(720,36272091640008663909163026),(721,1135043460169924701),(722,8670996659618042167435),(731,8670996659618042036398),(732,9335156008563756302517),(733,9150688575525389566132),(734,138553096110173),(735,76171514204273961841918163),(736,1499169),(743,118761685925911),(744,131957033476281),(751,1121531013699084516),(752,8357145076113027251948350610014240),(755,1711436585662898236),(757,132506453704849),(765,3039575),(767,1139544312226996437),(768,14351864145614343323654),(769,14499438098204019736582),(770,837768498281513018),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,3449143),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,1139543208487010334),(781,9298276039463032750258),(782,127008761110663),(785,3449113),(786,3514649),(787,3547417),(788,3416349),(789,9335169527061703000269),(792,2810177),(793,8377239354492949303023205873852442),(794,13651113095329869389874),(795,277331515939561726010775109666),(796,14794739135668052885538),(797,1783487032204247086),(798,1765472633694765102),(799,105563720744993),(800,1080985420160958606),(801,127007150432391),(803,3187043),(804,2150183021712667094620374800023562),(805,4612095863587745251350),(806,3350827),(807,1445673074652561422),(808,188022327369750),(809,9335174029561080512725),(810,3186995),(812,282280554205729115229634494482),(813,16711983320),(814,2892087),(816,120960977617035),(818,3547447),(819,1121523863249158325),(820,1080990364205138054),(821,3416379),(824,1693419988129865753),(825,80273610948675),(830,3547457),(831,116009685147786),(832,193522435842080),(833,3219811),(834,14942313105852063088706),(835,15052993570294320398402),(836,3252579),(839,2711851),(840,851282595832750218),(841,3318099),(843,1121530463808970968),(845,34760011924706101771370518),(846,118761685926023),(848,132506990280809),(849,2842911),(851,1418702609883824188),(853,711649014735487006),(857,1094495670428213395),(858,1035908187906162790),(860,1089951383434608754),(861,1080944184179867760),(862,1116972981198831736),(865,127558852329607),(866,2271889873848535090615370251567138),(868,1094493471136735379),(869,11806461178465904492561),(871,1053922586415644778),(872,1090000867430719627),(873,391851652568793113),(874,623993417178057513059625566343),(875,9150666051479267909830),(876,3416435),(877,3449203),(881,2515308503280075497729613917339700),(882,1010272715659251607974130942004),(883,851282596369686674),(886,9187577560622870315189),(887,16644751449),(890,13023919262985399754778),(891,11806208971389213605905),(893,27649572896),(894,118761685704839),(895,819750800968704143),(896,37782289566731082144284704),(898,26296202859679909463449626),(902,28790423584),(903,2398346971400487747601),(920,1035945572442398854),(937,136351656386614),(942,15237406969485557424159),(951,63475320946320323218677814),(952,128657222615129),(967,7084401006901038776476),(968,1080959577744744497),(970,819735405792378934),(972,837749804301860922),(974,864771402066083904),(976,1026919683100868776),(977,1121528813870096557),(978,963869287847886934),(980,133605830647955),(981,7822338331537795268742),(983,11806208973589243494429),(985,5050921699085469258634026959601832),(987,1950094376806252576),(989,127558852468871),(991,1026942225639629000),(993,1135006073687965820),(995,1589821252104241226),(999,136351656190009),(1000,4612095881731566338080),(1001,1094503917571096746),(1002,8634058120076220022922),(1003,14020088505352482938909),(1004,1026940026213679246),(1006,1058471271456112794),(1007,1026938922607952007),(1023,963872582959571002),(1052,8043744286519219970071),(1059,131956025942106),(1060,1135024762164027481),(1080,409875946682949654),(1096,601708682971479263127449272524),(1097,1080969473349263407),(1098,1080930438539124793),(1099,125358889926860),(1100,13557637262),(1101,16108011694),(1102,3383583),(1103,2629919),(1104,19647258425742143007178777),(1105,136354877718617),(1106,14315123807345938333762),(1107,136355548889177),(1108,10551947470165694996502),(1109,14020088509751536091179),(1110,708176663915671796788658446358),(1111,6420237140058287759494),(1112,73148683042790293212610695),(1113,1292568830941724704),(1114,3449209),(1115,3088705),(1116,1040450275607920774),(1117,1094503917638443206),(1118,3394610785512663367712),(1119,309517654212968340240143351840),(1120,544986136809275417),(1121,544999332492279840),(1122,193519952601119),(1123,8486484160886587252763),(1124,2892063),(1125,626472924366164552817562976456),(1126,3088695),(1127,1121523314097250473),(1128,3383611),(1129,8707921672960638042284),(1130,1089990971020722311),(1131,123615100291544634567647238),(1132,1562766664964194318),(1133,133048558100567),(1134,129207382008018),(1135,1139547611231781084),(1136,864770297587572767),(1137,15302557841),(1138,3547423),(1139,1080983767806247005),(1140,1121529913046376658),(1141,86441553801713007995387935),(1142,86441553801716306798895135),(1143,8855301932278463569979),(1144,136352327213111),(1145,10551947470165694996494),(1146,10551947473466041819150),(1147,1026940026280788110),(1148,1094477525801844870),(1149,282280554095039643588122443794),(1150,11437526296992653131814),(1151,11806479192865622130736),(1152,74959267578856266007511130),(1153,11806479223652350337056),(1154,14430052502),(1155,1288059732078305294),(1156,32039338462675541940060166),(1157,139104596893867),(1158,2629947),(1159,1292580927314640918),(1160,1040456872677785742),(1161,1044962122311065775),(1162,1139547611231568050),(1163,1139543212648317130),(1164,1134975280180830263),(1165,1589839395187032124),(1166,106113475657758),(1167,12952387614),(1168,127008023134231),(1169,1058472916629209118),(1170,3514721),(1171,2892097),(1172,21542699040),(1173,414366903805804573),(1174,10588683330128273858582),(1175,19260997664),(1176,3121473),(1177,111063963197575),(1178,3383643),(1179,2892123),(1180,2842939),(1181,2580767),(1182,1135012669683376192),(1183,594245071879327059109264850984),(1184,117269494144196338226946082),(1185,139104060145757),(1186,3383607),(1187,36574286084320138514333728),(1188,2629943),(1189,1445686270402805782),(1190,1026919682631098536),(1191,2810167),(1192,1292563883072208918),(1193,16980418780),(1194,3449175),(1195,75264155693711646170103942),(1196,26599578080260235488083990),(1197,3383639),(1198,3088727),(1199,139103993176234),(1200,3357703786014794047517),(1201,1139536064883155144),(1202,1117010367546597430),(1203,2892119),(1204,3416445),(1205,16980418748),(1206,1139547611231617208),(1207,16309330098),(1208,1089990971020664967),(1209,864778549428609088),(1210,1062978718233223343),(1211,130307430449352),(1212,1139541008456212510),(1213,1139547611231699122),(1214,1094504467595583658),(1215,11585118263981107462170),(1216,3416411),(1217,2842967),(1218,27506309415048039130251290),(1219,1139547611231748312),(1220,15369650290),(1221,37782289463144991374442527),(1222,1085494517078286505),(1223,131957100101662),(1224,8486484121853924925523),(1225,1134992872366907451),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,3357703773920434716701),(1229,19647110820264355939139598),(1230,1139547609218121885),(1231,1089970077414260850),(1232,1058470171004756141),(1233,16108044391),(1234,8486340030308973068315),(1235,16711983288),(1236,1080983220869267598),(1237,16108044462),(1238,9150404794861318774800),(1239,129207985717422),(1240,129206173802669),(1241,138554573168812),(1242,16107872400),(1243,13688002049638943612954),(1244,128657491845258),(1245,1053962172860842122),(1246,3383667),(1247,3039553),(1248,616566985867709920896671514656),(1249,37783211994006760236449824),(1250,37783211921949166198521888),(1251,792356585258722879859044245536),(1252,3039543),(1253,118211057139847),(1254,623968930305139101836910133274),(1255,139104059367485),(1256,2028404384168011861222355525255174),(1257,1062978719373934731),(1258,1094495119531794579),(1259,9298275992726473170974),(1260,9150639008432972570679),(1261,4612095878431219376150),(1262,1035945575596540038),(1263,13651153631026661179442),(1264,4464580488031405129753),(1265,1135026963468754974),(1266,1135028616293875868),(1267,136343804387383),(1268,19647258443765338347929626),(1269,9150639005139001606187),(1270,3357703783266283421725),(1271,132506453704908),(1272,3121467),(1273,1139544310817661106),(1274,129207314727054),(1275,129207784038539),(1276,1139543212648317098),(1277,1666466560019808306),(1278,133605831155925),(1279,139102985822269),(1280,1139544862318485724),(1281,11584821018158558404634),(1282,7084261359569871495198),(1283,13651108582383788974135),(1284,9335079442422691348680),(1285,86742604520875811462660118),(1286,139100838338653),(1287,139104060407989),(1288,11585073225236054728730),(1289,1103514963975757970),(1290,1950089428668399638),(1291,1950091627960090666),(1292,1044962122311188519),(1293,139104597278893),(1294,6715006694484389126170),(1295,86742825904327641916506138),(1296,129207314825370),(1297,1040455769877454919),(1298,1094498968694874259),(1299,133605831188693),(1300,837769598330101899),(1301,9335137998015148269772),(1302,711631420401696798),(1303,1094495120404332698),(1304,127008023068814),(1305,7084252354570109820987),(1306,100067302621214),(1307,16175104212),(1308,8412710711340798935190),(1309,1026942225505468566),(1310,8966144560948835467414),(1311,120410617782426),(1312,139103523512508),(1313,1089991520709730443),(1314,8670987639222433071242),(1315,13872496536164938293303),(1316,1121528813870317752),(1317,1035883993079472151),(1318,13872496542762007986201),(1319,9187577558973267247304),(1320,2028404386284037923462673126735878),(1321,9298280542513307254996),(1322,26296534905579585715617823),(1323,139104060383445),(1324,129206375235754),(1325,963886330949066886),(1326,3394597262067920928800),(1327,1094495120471548054),(1328,1139539913039519898),(1329,133605831123122),(1330,1094498968963555482),(1331,136905573990569),(1332,6715263390866586460175),(1333,111063963394187),(1334,120960977551507),(1335,921139219441970303187357958226),(1336,284753715345052498618726211606),(1337,133606770761902),(1338,6863008500583537827867),(1339,1094503917571219669),(1340,10551929440923711389721),(1341,27808651491856696322809878),(1342,1418651476888338446),(1343,15503794342),(1344,1099011915513651410),(1345,1292566082363932698),(1346,1139547609419653304),(1347,5050924178894851949597395089244358),(1348,188572150276127),(1349,864776894657339417),(1350,9335137998015349399721),(1351,23019061280),(1352,396364600662294550),(1353,8929291605748087439565),(1354,19260964896),(1355,396334361475235854),(1356,10551803340134145040406),(1357,1089992070801309901),(1358,127008023134358),(1359,1558314196654440474),(1360,27808651554915339658027039),(1361,3394610785512663023642),(1362,30908242585300873994083168421199208470),(1363,100059853537310),(1364,9335151511563212128460),(1365,1139544860908757149),(1366,139103993348301),(1367,10551929453568162258970),(1368,106115086336030),(1369,963872585442344983),(1370,1544765462205054998),(1371,76171292834334579537576138),(1372,16926990841650492131721238),(1373,105563720646689),(1374,11437373169657520209951),(1375,26599578134303431016497166),(1376,396334361475235862),(1377,26599578080272879938953242),(1378,1058466873409495197),(1379,1085494518957400233),(1380,8523368657784315363511),(1381,601707171482019217629267410998),(1382,8966203114341933973719),(1383,75264598474127207284015278),(1384,1121530463809020120),(1385,74960116241692341310070841),(1386,117659959222411),(1387,1589806406348177440),(1388,1094501717541314773),(1389,86871888756769),(1390,10588976081698453446681),(1391,972895731106373811),(1392,9335079442422691332250),(1393,9187573055923462799573),(1394,8412701705241055772811),(1395,76171514204269013838307544),(1396,111829881506892948957519927),(1397,5050894460773731803735194545209366),(1398,313091682872998208164800610350533086134406),(1399,66196141802109452939427862),(1400,32040297801453765893636102),(1401,1121523315976634537),(1402,972895730300936330),(1403,963817603619627039),(1404,1121523315976364201),(1405,1121529913046130869),(1406,76473745663680668939780263),(1407,1711502556964552764),(1408,571996609764109550677930729494),(1409,1445722007819452472),(1410,9150670557827942441133),(1411,1121529911972389045),(1412,127008962429102),(1413,1058466873409683661),(1414,9298276039463033012434),(1415,19647073926779507122053142),(1416,9298244509318241558704),(1417,188030850195478),(1418,3394597262067853819933),(1419,1135035763588415581),(1420,1058466323049701515),(1421,98416425255046),(1422,1026941125121343642),(1423,3514715),(1424,7160294778276284340555670570369083),(1425,8966135548799832473746),(1426,127558852821207),(1427,1094498968963571890),(1428,8412701696994047139994),(1429,1139544861982884057),(1430,73450582456316567458594962),(1431,1292583676697788442),(1432,1292568831210225696),(1433,284744042757759830836367278102),(1434,8523413684433464967302),(1435,1139544860908806301),(1436,119859653066785),(1437,160950038533970314825782403086),(1438,9298240006267967594700),(1439,1540278906819895321),(1440,91819019985034),(1441,12654984380961251581974),(1442,1666466567536140370),(1443,1053900590612209687),(1444,849303339624973870246088081440),(1445,13651113095330674655303),(1446,1040450824424702118),(1447,837769598262911122),(1448,968361341193633816),(1449,127008761372838),(1450,1026941125120966798),(1451,7626953570371634206016490371997718),(1452,32947139632030936394186758),(1453,623997044324487282064853745838),(1454,8523413693779313803398),(1455,990463861641951598581708914770),(1456,981890282352779328),(1457,120960977551387),(1458,76473745632148873740386504),(1459,10552235715936553009183),(1460,544759813427198308464242081834),(1461,7708108006276379231926934898696224),(1462,1139543212648267957),(1463,9335169527061367455956),(1464,3039579),(1465,8486484144393913065499),(1466,8855274911783164182555),(1467,111829918476942290041921591),(1468,13909362977973501091862),(1469,129206173147179),(1470,87418892345390),(1471,1035926881885814886),(1472,1139543762806513837),(1473,279794095952418218034696757270),(1474,1666456664415027250),(1475,75264155693711646035943558),(1476,11437499272096421175334),(1477,9335169527061367455961),(1478,1441187618913452057),(1479,103375185313602399407587400),(1480,8929206035155875692742),(1481,1085494518957547718),(1482,1085494518957662409),(1483,15369691238),(1484,8929264583050610270409),(1485,5801348568476083368658189708288032),(1486,1121523315976626377),(1487,132506990485680),(1488,623996742166823858302160109778),(1489,1094504467595583690),(1490,1139544311555875029),(1491,1044962120432017577),(1492,1044962121573015718),(1493,1139544311555596466),(1494,1139535513248047272),(1495,1026940026482221198),(1496,1058466873409265803),(1497,47833453682713),(1498,127558852731046),(1499,986406529988247702),(1500,1085496717980950733),(1501,8892195431974916423848),(1502,1117010919316668566),(1503,1499182),(1504,128107534688406),(1505,4612208486017848016928),(1506,4612208486567603830816),(1507,1288061931101593622),(1508,127008760782983),(1509,1089990971088363721),(1510,14905428604010761609222),(1511,1040450275608436886),(1512,127008761258150),(1513,1139539913039519931),(1514,96718677547955175890878481),(1515,1040450275608019079),(1516,414348759984717846),(1517,1396214294534086678),(1518,9298240006262598221958),(1519,76473524235186243397812378),(1520,1139544311555645621),(1521,8929215044004330766538),(1522,777500098112323837167787278395),(1523,1121528813870399654),(1524,1053941280395296874),(1525,981851245260775511),(1526,8855153307995283177584),(1527,1414224295265525810),(1528,1585335794216992797),(1529,797187715942023200),(1530,160949132097932079029763121166),(1531,563009333223718944),(1532,563009331008897053),(1533,8560329705972183711912),(1534,23624097824),(1535,73450656238788712510881960),(1536,1121523315238314134),(1537,75264524669136513131020501),(1538,9187577554575019221164),(1539,134705946779861),(1540,26296202859679909463449614),(1541,1121521666105204940),(1542,9298280542513911234761),(1543,86867391995934),(1544,309521584070553915114117136413),(1545,1040450275608289415),(1546,3247018787734728949785),(1547,837756402579759239),(1548,623997044361412295409798979800),(1549,15302631641),(1550,76171514204273961842016477),(1551,133055739748507),(1552,1139539913106604205),(1553,1139540462862180509),(1554,11806479192865622130720),(1555,810742502202261534),(1556,864790096045736000),(1557,11806479192865622065184),(1558,9187564043226314375342),(1559,1139540462862344349),(1560,1139547610493149365),(1561,1139539913509396685),(1562,1139547609687875765),(1563,837701420219359255),(1564,1094503917571063974),(1565,28790456352),(1566,25569230880),(1567,1139539913106366621),(1568,1094503917638443174),(1569,9335174030111171870889),(1570,7084346957107501006992),(1571,995415378779332754),(1572,9335169526511208620205),(1573,1139539913509134509),(1574,1139539913509036205),(1575,136349911556124),(1576,960671696029296940649682370594),(1577,136354072313945),(1578,131954281152545),(1579,12885172255),(1580,981886983817895994),(1581,76473745663678469782593736),(1582,8523413693779313680518),(1583,616566985867709920896671506464),(1584,1139547611231781052),(1585,12416606363),(1586,7969961829223347151006),(1587,10551785325185745502233),(1588,76473745663674071132086487),(1589,1139544862318100653),(1590,14564376787),(1591,125359158362312),(1592,120410079993883),(1593,75264561535594266424336498),(1594,626472924476876542457144828104),(1595,8892141388779454971934),(1596,819742003734659211),(1597,1139540463399272636),(1598,1085496717980590253),(1599,16711983318),(1600,10603733025),(1601,86869539495966),(1602,1085497268139139241),(1603,1121528814205984944),(1604,1139547611366039780),(1605,129205905006731),(1607,7490215850328657715346),(1608,80274080784430),(1609,10604478497),(1610,12618482721376321060879),(1611,128658296782878),(1612,981883686357368922),(1613,21542666272),(1614,9335174030110702108841),(1615,1094503917571219657),(1616,414366903872978976),(1617,1121523315976298665),(1618,1139544862318485692),(1619,86871082803233),(1620,131951998918686),(1621,9150566947541339070491),(1622,1139539913106628796),(1623,126456051449903),(1624,131953609588783),(1625,128655074705455),(1626,120406858768467),(1627,1058471271455735950),(1628,96217066496030),(1629,10604380193),(1630,9298240006267967209642),(1631,8634058123378311676042),(1632,1116991675178483832),(1633,1058472370631721099),(1634,136351924822074),(1635,1085496717980811441),(1636,8892389116999019921579),(1637,13651113095330339184727),(1638,711635267551420446),(1639,9335169527061702738093),(1640,963879732268687506),(1641,124806650757288),(1642,1026919682631073959),(1643,9150404784419448447030),(1644,1099011914909573335),(1645,1094495120471548039),(1646,1080990369574109323),(1647,9335169527061367193780),(1648,103367622207080622914215958),(1649,133605361377481),(1650,1878064824006230066),(1651,1094503917571096749),(1652,1040418382992457758),(1653,11437499272096421175318),(1654,1121521114201645228),(1655,1035908187906162735),(1656,15705358383),(1657,981870484633411611),(1658,75264524642109965081100456),(1659,3039519),(1660,1139547611231748280),(1661,11437373169657520111647),(1662,138555109113945),(1663,7969961829223145488518),(1664,11806208974138932191257),(1665,1135043456009175133),(1666,19647110815760756311769105),(1667,1035914782559445025),(1668,133605495578802),(1669,138552827412569),(1670,1053900592759693335),(1671,129207382007955),(1672,9335137998015349260457),(1673,126450683027543),(1674,21140045856),(1675,8670987648568281907338),(1676,1558295504352665629),(1677,76473450448211049077776560),(1678,1026941125119926287),(1679,76473745663674068514472104),(1680,76473450479738993033724076),(1681,1121530463808970936),(1682,9187573052624927580329),(1683,132506923409578),(1684,309521584070553927758702182429),(1685,9298140900131283918875),(1686,9150666051479267893398),(1687,708167595791243854139286085654),(1688,1022435325195247754),(1689,8117553796212875042955),(1690,1117024664487215319),(1691,1080980472493310064),(1692,9039994594235728462039),(1693,127008090284182),(1694,1058470170803527819),(1695,8523422702080295075982),(1696,8043618117555973234715),(1697,86446239585456102966550550),(1698,8670987639219748421766),(1699,131955757547609),(1700,117660227149882),(1701,2398328957001978265617),(1702,133056612319346),(1703,138554170458236),(1704,963886329338454150),(1705,128658297012282),(1706,128658296766492),(1707,128658297274458),(1708,8633724803119682150415),(1709,1094495670428688586),(1710,11584825526706189361181),(1711,11585118260681968443421),(1712,131956831895610),(1713,9150548929847785488473),(1714,129207314726927),(1715,129207784546506),(1716,129207313866835),(1717,1117024663345430617),(1718,136354877866097),(1719,1117010367815032890),(1720,1117012562409136157),(1721,981871590654828571),(1722,193519952322577),(1723,136355549855864),(1724,1116998272918487097),(1725,12886196257),(1726,105565598990369),(1727,1040455773166362759),(1728,118761685377159),(1729,16108011703),(1730,9150670557278186627245),(1731,27649605664),(1732,8412701696994047139979),(1733,12765561280206010277919),(1734,27808651527885493341773846),(1735,1139531116342124698),(1736,66497856869826268782346380),(1737,128655746195520),(1738,128658297061440),(1739,1053968766440915078),(1740,15705358510),(1741,15435915288),(1742,15705358519),(1743,126456319918127),(1744,1425511),(1745,15703859224),(1746,138553901154351),(1747,626472622208528154501192302766),(1748,76473450479738993235148974),(1749,37783396492987540009615392),(1750,126456722620463),(1751,1499239),(1752,981890282486972449),(1753,309521584070553927759105056800),(1754,1053921484755968033),(1755,131948911796255),(1756,133052651946014),(1757,128655746220065),(1758,571996609764109550677863374870),(1759,27918041120),(1760,1581102),(1761,79169199546399),(1762,86749393237969451354644511),(1763,75264635376620353927921863),(1764,11879669806),(1765,105564860842038),(1766,138554573111420),(1767,73450582442805770187129014),(1768,16926990787607296603275286),(1769,1139543212648112304),(1770,121510666338460),(1771,960678044181140015910979174434),(1772,19647221536757595215470614),(1773,131957100331066),(1774,11807033199941621514272),(1775,1080925486911315991),(1776,102258473967647),(1777,1116979577060073505),(1778,9335137998015148130492),(1779,1139543212648104124),(1780,8782716688776668839248514517295126),(1781,9335174031760841998552),(1782,1040450275607961738),(1783,1072132245276512617471679070240),(1784,1103487474238668968),(1785,133051578204224),(1786,15200680102428179562528),(1787,133049028067417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x492104c2090239 0x240654c8d81b6 0x5543a54df98006 0x37f62038a9c9bf7) (w 0xb7a6ffc5b30d2d 0x184c0914e019936 0x20c0914e0382b6 0x37ca041c0a701aa)) (q (w 0x157c3ed40a79bf6 0x1e240a0874a9be7 0xcdc6f940a7814e 0x2212702c8851bf7) (w 0x3c408b4e078abe 0x23940934e0980a6 0xdcc5158e069c17 0xdcc2b48aa910d2))) (q (q (w 0x21fa706c429084e 0x22145008e0f8ac6 0x383621384291c1a 0xefc0de827506f1) (w 0x2e3213ac50f09f2 0xdec057843d0c62 0xb5441184fd0fea 0x175460282b5037a)) (q (w 0x1d2c228850f04ea 0xb564348c0b108a 0xd0435b82f50fe9 0x55424b87db0976) (w 0xcac41187671c1a 0xc0416a899f064a 0x14cc2fb8c2110aa 0xde43a58429084e)))) (q (q (q (w 0x2caa16ac86908a2 0x297217ac8690b6a 0x1f6c0a784970462 0xc8c4ba88230ece) (w 0xcba0a7c301063a 0x51c4ac431d9bf6 0x21146dc80e90176 0x37cc467837b070a)) (q (w 0x16d4194899f1046 0xb52191c5f30bf2 0xbd418e42d5873e 0xb542a485f90646) (w 0x21546108451101a 0x306c0a785f885eb 0xb520a7c86908a2 0xf6c515431d8a92))) (q (q (w 0xc740a788850647 0x306c17a414f90d2 0xc8c4428471029e 0x1ae20a7c7f510d2) (w 0x2ebc0f182f580ea 0x12c6108a6d17c6 0x29845e984a91412 0x14cc434836d12be)) (q (w 0x24dc23c431d85aa 0x1d9c24b80df0976 0x267c61a832b101a 0x17dc2a5852704ea) (w 0x1efc1bc842914ae 0x114416a83a5073e 0xc7213ac869014e 0xd046f942d5876a))))) (q (q (q (q (w 0x53c4348323110a 0xb5442a8275075e 0x9d6055874a829f 0x205a0d5c1ab0621) (w 0x26f42c242d5803e 0xc7605687388623 0x209a191c95d1499 0xc4435643258b2e)) (q (w 0x33842cb83228623 0x66e0cd84fe8647 0x18c606180bf0f39 0x1c123dfc90f0251) (w 0x1c1249bc25b01b6 0x253c21e497584b6 0x29860e3807c933f 0x3b607480dd01d9))) (q (q (w 0x17da602c3ed08f5 0x30d62da85d7050e 0x2dda2fdc5fb087d 0x93c3c549b7936e) (w 0x1a8e351847a9b73 0x1c126fdc2bd0e91 0x2aba706c25b01d2 0x2bc3f14e119276)) (q (w 0x1f3c6bc4e138e72 0x385624784749af3 0x140a672cce50d31 0xd043f9450384b6) (w 0x386612d829e9c2f 0x280270dc9130021 0x2b4270ec4470846 0x15446114e1f8b66)))) (q (q (q (w 0x2bcc62184c49847 0x23ca621c513130e 0x28da710c0e90d46 0x37fe34b8dff09ba) (w 0x1c4a689f91b2d 0x388e669800d0016 0x3662712c3ed08ed 0x31f46c94e27868a)) (q (w 0x1ab431980110996 0x4ec25e87fb00ba 0x1d6438a832101da 0x1ddc614881d102e) (w 0x32841808abb0bba 0x2d942d983011576 0xf6c1ef865b146e 0x174a076cdff07c6))) (q (q (w 0x30a22f6c5710bda 0xc04076832d1942 0x3b61f18abb0bda 0x13cc2f6ca85146d) (w 0x2aec61483530452 0x17b2319c30107c6 0x1adc33e863302fe 0xad41f18abb097a)) (q (w 0x387c51b40ed81da 0xf7c4b585ed98f6 0xf7c1608a368c67 0x3b607686328583) (w 0x3b6076817b1939 0x175a08cc1191001 0x2a162da8633850e 0xc7a08ccd430231)))))) (q (q (q (q (q (w 0x23942da811915a2 0xd6a08cc4bd0d6e 0xb4408c80a51476 0x23c2fb85d70842) (w 0x93c51b8a850582 0x3b40be81810b6a 0x3b61f18abb07be 0x37ac08cc4dd1911)) (q (w 0x3b6076848f0583 0x123c180815717e5 0x254c4b5871d09e6 0x32142ed42d19036) (w 0x18cc711431f8a26 0x17bc18f83e305a2 0xb6c4b644dd8be2 0x13740be85f1063e))) (q (q (w 0x389a18fc3430bde 0x7e418f84cb13f2 0xf7c2f6431f89ba 0xb0418f83e305a2) (w 0x2c3a160cdff01da 0x2282168c0ab027e 0x1a3c0ea431f827e 0xec1e083ab8756)) (q (w 0xbac6c5847b03d6 0x1b7430a8b1f05de 0x7ae07485850dbe 0x4226ec13f14f1) (w 0xcfc3bd4513867a 0xccc28a45db95ee 0x17b42ed88148bdb 0x125425d45db8a2a)))) (q (q (q (w 0x17be14386668bdb 0x17622f8c4ef0ba5 0x72319c5d31be2 0xaf44cd46678666) (w 0x176c39e835b0d1f 0xa3e147877b0fce 0xb8a239c17d08e5 0x1b12171c01d067a)) (q (w 0xcf400e45db836a 0x7419f828e8d8b 0x1b143e68719045e 0x210c1f18667102a) (w 0x129c562401d85c6 0x162417d8488851f 0x17a428e847885c7 0x29fc2058b408a3b))) (q (q (w 0x238a2c4cb1d091a 0x26403c8591085a 0x11fc59a816d01fe 0x199e1ec8b090b12) (w 0x305c21682fb0b21 0x8c53f84a706f2 0x162423f866700e6 0xbee58483cb07b2)) (q (w 0x2cd458e83df14e5 0x2c2417d8003008a 0x2dec17642fb87b2 0x1a1a23fc30f0fae) (w 0x7a2c4c45308aa 0x1164333c4bf12ce 0x1b165b687f88d0f 0x4c0f8827d13a1))))) (q (q (q (q (w 0xd5404180d50366 0x375a009c12701ae 0xd4c1a882350472 0x121464784888107) (w 0x4e00983508367 0x7c606080c70d75 0x1f421e88390ef9 0x203c15f87fa84fb)) (q (w 0x1e2405385988e33 0x3a4405473d8fea 0x22ac17447cd90a6 0x145a3ebc66b12d2) (w 0x357a28bc1770aa2 0x2d0c21e47e79276 0x28ac16048a1815e 0x33ac4a48c249157))) (q (q (w 0x27461cf83e892cf 0x11ec22883eb05fd 0x215435480e90466 0x14b405283b51bd2) (w 0x28c448884c5074a 0xafc2ae88771a6a 0x1b405388691116 0xd043fa83371046)) (q (w 0xd143c4833d101a 0xfac23d452d8ad2 0x302c31682ff1302 0x21541ee88a901d2) (w 0x24441d28c73014a 0x1b405388691462 0xd143c4833d101a 0x2a142ae8876950b)))) (q (q (q (w 0xf8c442452d8a5a 0xfda296c52d150b 0x105e21e843f082e 0xcdc562c55f0021) (w 0xc24680874a95a3 0x222c0768af7911a 0x1144090882308b6 0x116e22d888a9613)) (q (w 0x425a0c2bd0e95 0x251a5a1c3451c0e 0x17e42ca83011bee 0x1fd415f80a71402) (w 0x150c19c88230686 0x23043a54b7b9686 0xcfc2578bf3932e 0x31ce24783391046))) (q (q (w 0x2fca637c39918dd 0xce44118b91095a 0x2dec6398c6f091e 0x1c925f9c869067e) (w 0x1adc2f5867d05be 0x2fcc42284570976 0x21a45bd848f18e6 0xafc1a28011014e)) (q (w 0xce441183430fea 0xd140088e0f1686 0x3cc1da8b288bd7 0x128c24a876710aa) (w 0x29c25e4b7b90d2 0x2dee1ef8b7a97e7 0x158c492887f17e6 0x17ac4468c250cf6))))))) (q (q (q (q (q (q (w 0x20341a28011014e 0xd0c3fa82bf067e 0x17ae5a183391046 0x2fce1a28e0f0021) (w 0x165435b8a011bdd 0x21a460d88c3097e 0xcfc40680a708a2 0x208c1a187f5057e)) (q (w 0x2fcc2f58b430672 0x21dc0a7887e8bd7 0x53e2b285630582 0x21dc43f8b7b1381) (w 0x223418485650ac6 0x20341a28011014e 0x222c19c8823067e 0xd14008814f0bd6))) (q (q (w 0x381c2f5888b0672 0xa5a0a7c3450022 0x1f6c1a087f504ea 0x223425688550abe) (w 0x1e2405389970612 0xa5e247880d029e 0x15c2f5c9111089 0x22a447988eb014a)) (q (w 0x53c3c480a710d2 0x29ac60d8dec9687 0x1cf25bdc3851462 0x2dec4228aaf1a3a) (w 0x1fd45a18855076a 0x21fc43b889d0682 0x156c2ae86750fb6 0x21a414b83530abe)))) (q (q (q (w 0x20340a78789014e 0xdec4878122852f 0x12141ec80d907d6 0x156c43f4b7b8916) (w 0x2ec5bd8bf3876a 0x1e2405383410fea 0x2dee14b8ac5029e 0x1d435c8bf314d9)) (q (w 0x2dec2af87db00e2 0x29ac17a4b7b852e 0xed41c28a6d1462 0x15743ed887f10ee) (w 0x2dec422855f0ab6 0x2d041aa4297852e 0x2d0c44e867505eb 0x1f6c43b83410fea))) (q (q (w 0x2034053855f0aba 0x231214bc29710aa 0xc0c0b84b7b91b6 0x3a465b885497e7) (w 0x53c3c4886901b2 0x22743568b7a98df 0x31bc557814f0f12 0x21fc296806d108a)) (q (w 0x1c941a087f50ab6 0xa5c118823d0fb6 0x20340a78789014e 0x42296ca85052f) (w 0x2ec2f54b7b8ac6 0x266a2f5c869014a 0x29c6a685eb1682 0x222a639c14f0f12))))) (q (q (q (q (w 0x80628085070402 0x61431c84f90dc2 0x30941a8829d0606 0x22d430886751682) (w 0x17ac093862f113a 0x1e2405387b910ce 0x8e411a8d4d029e 0x31ce262888518e6)) (q (w 0x211217ac0a705e9 0x13fc5a9837b082e 0x1a545a0829d030a 0x2d0c09180e111ae) (w 0x20cc44e894512b6 0x1e242f580a70f72 0x380c3034417829e 0xd4414d83030cc6))) (q (q (w 0xbd411a8b4114a2 0x17ac20b86750dee 0x31cc02d80591a9a 0x29c3dc88671066) (w 0x105e262814f0f12 0x492100c20109f1 0x35322f5c0b702b6 0xc0c31c86e10402)) (q (w 0xd546128351046a 0x1bdc26287b910ce 0x17ac6f44201814e 0xc0c379860711ca) (w 0xd541a88201046a 0x219c41986f71682 0x53c3c480a70f72 0x2112100c3410fea)))) (q (q (q (w 0x227439e8d4d16a6 0x88c11282010cea 0xd043fa841700ae 0x53c262887f16f6) (w 0x1c9414b8885101a 0xf7c59442018a5a 0x36c1da8767044b 0x23cc092885501b2)) (q (w 0x53c3c480a710d2 0x1fd220bc675113a 0x1f6c091834104ea 0x105c02b805d18de) (w 0x1e240538675113a 0x77c29c4417829e 0x9d409145eb8772 0x1fd40a78789014e))) (q (q (w 0xb1c62842758682 0x204300874b063e 0x219c41983870d72 0x53c3c480a70f72) (w 0x2ec584843c8d2b 0x17ac34a88450d73 0x1fd41a4814f0f12 0x9d431789550682)) (q (w 0x89a34ac37b18de 0x13bc17a82291992 0xd043fa84cb09ea 0x116c42242f58d2a) (w 0x114444684471156 0x11ec1f588c5153e 0xf6442a83db074a 0x1ab417a845b93ea)))))) (q (q (q (q (q (w 0x9d4316889d1302 0x1f6c1a087f50dee 0x21a402d805d00b2 0xd240a78789014e) (w 0x116a13acc6f082e 0xd240a7878910d2 0xd2435c42f598de 0xd043fa862f12aa)) (q (w 0x227435682f506f6 0x31bc092862d1302 0x116e053814f0f12 0x30941808de71119) (w 0xdfc3a582bd063e 0x1fd417a845b108a 0x18b44c084170682 0x9d4092889d0d5a))) (q (q (w 0xa5c442852d0e4a 0x1e24406820118de 0x265a17ac0a7029e 0x287c4468301049a) (w 0x49417a801117aa 0x29c4348c6f04ea 0x80420b814f0f12 0xa5c442852d0e4a)) (q (w 0xc041264275901a 0x2cec1a9888d0ece 0x21a4008822f17aa 0x20340a78789014e) (w 0x150c1ea8534849b 0xd0411187f515ee 0x105c13a8057049a 0x1e2429687250402)))) (q (q (q (w 0xa5c442880d029e 0x80470288228403 0x1741f18724849b 0xcdc008814f0f12) (w 0x9d612682011046 0x158c43f83b50449 0x36c42a876710d2 0x53c3c480d901d2)) (q (w 0x122c2108a36844b 0xa5e43483b51442 0xbd642288db1585 0xbd21eac869146d) (w 0x1e24053837b070a 0xbd619a87f5029e 0x1d9c44683291bc9 0xdbc25e813b092a))) (q (q (w 0x2274356886907aa 0x29c0a78789024a 0x116e2a18c2e882f 0x8942b1841710fd) (w 0x1bba20bc3370022 0x301c25f8ded0d2e 0x27d41ea80450a66 0xbd420b8855052e)) (q (w 0x158c2b2887f10ee 0x894092889d0d5a 0xcdc008824d04ea 0x1e2405382011046) (w 0x2802053c80d029e 0xf7c51b8963180e 0x8063278352829f 0x48a112c3b50b49))))) (q (q (q (q (w 0x29a126c8e5014a 0xed444c42758666 0x2fd217ac057052f 0x374c6f243d5857a) (w 0xaf409f8358882f 0x14b61148d1086b3 0x169605d890f0b31 0x193e24589e50919)) (q (w 0x1a563c181410e89 0x1ae61a989310bcd 0x205239ec4590e0d 0xf1452c42d585aa) (w 0x104621184108ecf 0x13123c4c2f30bae 0x1ee65a98a310772 0x11a20eec1dd0a61))) (q (q (w 0x348c5248429073e 0x1164057843c8feb 0x1cc60018730901b 0x2a621e2c3c507b1) (w 0x15f42f347e78fce 0x25a417588339b16 0x3a4316866b1302 0x10e2422c49511e6)) (q (w 0x12a454d48c587d6 0x24c645a8a4691b7 0x265e1b785b3011d 0x2b824f2c4570975) (w 0x1d1a52cc36f07f2 0x136c0fe4ac3857a 0x16b41ff859083fb 0x1d761f5875c95ef)))) (q (q (q (w 0x1d643bb81370e29 0x169c2c641378296 0xb0616982c08297 0x3822315c4a90c55) (w 0xddc4cb4b0982b2 0x2a4e1e88a92932f 0x306a1eac13f07a9 0xddc52c4b4189e6)) (q (w 0x2b9e32d8ae694b3 0x19225a1c96b18f5 0x4e459d416182c2 0x134626885da8c93) (w 0x238a2edc2d31155 0x10cc13e48ab86de 0x162e2c58a9c84fb 0x22aa018c5c30061))) (q (q (w 0xe142c548ab86e2 0x17411782008b17 0x2cee162874e8403 0x13025a4cb490875) (w 0xf446304bf588ae 0x28143b94c2f8bee 0x314649389e4940b 0xe140018d3f15e9)) (q (w 0x2bd65ae8b531792 0x111a4bbc89912ed 0x33cc6a045878b0e 0x122c07a875698df) (w 0x31ce238848f0946 0x31ee02280491639 0x1642642c41f0a21 0x125439f42a38546)))))))) (q (q (q (q (q (q (q (w 0x12fc25e84591a16 0x16a46e34c898866 0x32762858114991f 0x23d246cc8d908ed) (w 0x1fa2664c3091b8a 0x203a68ec73f0156 0x1dda6a0c737059a 0x1df43ba878d0fa2)) (q (w 0x28a651481e29a87 0x3536204826d0b25 0x1e2a6c5cde31049 0x1c643f04d93940a) (w 0x208415f88868e33 0x81c46f4dc58fe6 0xafc6124dc7869a 0x378e184831e9baf))) (q (q (w 0x1ddc3c3823d0e15 0x2ac39c4d439a86 0x1d5c18a88109bd7 0x16bc55549939326) (w 0x122c207848c9bdf 0x22fe18488be881f 0x14e26f8c3451b41 0x36220fec52f03fa)) (q (w 0x158c40f4d89876e 0x11ec49c82ee9bef 0x10fa6ffc3ed04b6 0x2aea21fc29f129e) (w 0x157440e4e038686 0x157443d4e059042 0x38261a2889a9c0f 0x1e0a663c3d3198d)))) (q (q (q (w 0x14d2707c7ef0176 0x2bcc0fe46918d22 0x16ac3764af3898e 0x26c04c89148b57) (w 0xa140d385908ddb 0x298c3d541a78b5e 0x1e840038cd3001a 0x582003c1a70016)) (q (w 0xbac174803703d2 0x1cb4166878a801b 0x316062872c834f 0x2efa3d5c5650f05) (w 0xcf45624e1f8abe 0x1e0c2ae87869c47 0x1e0c2b2891e9c53 0x38ae2b28512923f))) (q (q (w 0x354a716c55d10b9 0x1543ab4e2f867a 0x156679880101ba 0x299a597cb2f0245) (w 0x27fc5bb4cf38b4e 0x27fe36c866b1422 0x38c64128d010e99 0x38ce39f82bd102d)) (q (w 0x9c404c8091022d 0x29d653a87e89c6b 0x1d9271bc2431a21 0x1e2a71cc7870272) (w 0x11442f64ccd999a 0x30362bd8c0c9c77 0x28da71ec3cd190d 0x318c2eb4e3f86e6))))) (q (q (q (q (w 0x16a41ff85330b22 0xed41ef8a37163a 0x196c1438d1e98c7 0x33ce1a6896d19e6) (w 0x33fa68fc4c70f51 0x33fe1fd8a6313fa 0x1d3441288f11719 0xd76257835c91e3)) (q (w 0x225a520c96b1481 0xcf43fd48978a66 0x390635b84be971b 0x2ac3328ceb1719) (w 0x1f8c41284611c82 0x2e3639c8c571af2 0x390e62b8461097d 0x199448382190539))) (q (q (w 0x4472186b711ca 0x209439c80ab171a 0xbb25c6cd790fc6 0x3fc51046a78d4e) (w 0x42721c9730816 0x20742b28e4580ea 0x9601180251872 0x391e02280f70f39)) (q (w 0x3682724c0251442 0x102c3ce8e4b80e2 0x2882724c0251c92 0x94725879d0816) (w 0xb0423f88269c97 0x12ec4f28451104a 0x19ac4b486ad1c0a 0x18fc646862d113a)))) (q (q (q (w 0x1fec1da88dd091e 0x1143ce840b020a 0x39243ac8e4b01b2 0x390c3bb802500ae) (w 0x347c5104e4989be 0x131c4fb879d0816 0x39260128e49103a 0x392440a84051441)) (q (w 0x209c1878bc49c97 0x237431f8963091e 0x297c2ca8451073e 0x26404987fb0b22) (w 0x391c3ce8759020a 0x9440d8e4b008a 0x392440a84051c86 0x19c42ef8824978b))) (q (q (w 0x22d42ca87391036 0x1fec07481290c5e 0x1ddc02b8bc5102e 0x16443f18e2b1c0a) (w 0x29405f8b1b0182 0x943ce8409103a 0x10241eb844e8bbf 0x1c42ef80250f3a)) (q (w 0x33ca012c81d1b42 0x6ec67a45df9b8e 0xe8a0ddcbe7190e 0x50c3c343a38b4e) (w 0x23820a1c8210e46 0xee453548e19b86 0x370e45c838519e7 0x15c06c8cb7102d)))))) (q (q (q (q (q (w 0x206c2cc81231152 0x165c5bb4e2b8176 0x29dc64f837896ef 0x285e50b86b6993f) (w 0x46a715ce2b0ff5 0x2402980a3051a 0x28e25388dc80a7 0x46e19a881b11c5)) (q (w 0xd0400883351bed 0xffc0518c16851b 0x3052051c36f196e 0x1ddc39c8d7b08b2) (w 0x1fec721c81701d2 0x390a723c3350eee 0x206c08d828d0146 0xd0c3bb8069102a))) (q (q (w 0x46e19a833b0ff6 0x205472388b11bed 0xd04008834300d2 0x1e7419a833b0236) (w 0x3a423d411b866a 0x26c46678324851b 0x14d422b81e307ea 0x141c2b88e03104a)) (q (w 0x4440a855f1042 0x208c3dd85010682 0xe240cf84ff098e 0x1e7408d8daf103a) (w 0x3882192c3350676 0xed440b83ed11c2 0x131c4118325074a 0x17419d87fb102a)))) (q (q (q (w 0x1ddc38a83410022 0xe240cf84ff0686 0x1e7408d8daf103a 0xd040088df7066a) (w 0x332c41d411b866a 0x1354267884b10ce 0x1c8c02e8786864b 0x20562d38c2e899f)) (q (w 0x1eea41dc3af1489 0x202c40388678a0e 0x1d224d8c55f0aca 0x29ca60ac787182a) (w 0x30be433861d0682 0x50c15a80ad1335 0x157c2eb87870e92 0x145454d8a13112e))) (q (q (w 0x15c00280030236 0x219c03a80111126 0x129c46e833500d2 0x27d403987dd182e) (w 0x1364286833b0712 0x187461784c50f76 0x78c0be8e348287 0x5743b383cf0566)) (q (w 0xfe45eb83790ba2 0x305c25388dd0286 0x1a403980750042 0x13144fa87dd0676) (w 0x67c19a8003185e 0x219c286861d0712 0x23520a1c7bb09b2 0xc6988bd70b16))))) (q (q (q (q (w 0x30522c5c61d033e 0x14543c38d470f9a 0xd046bd80110abe 0x162c19d8343066a) (w 0x22a20a1c8670286 0x1ca22c5cc25113e 0x262c42745d180ba 0x227e6d288678f06)) (q (w 0x159a54dc56510cd 0x13cc2e084bf056a 0x1144605881b134e 0x159e1ed83350dfa) (w 0x116440dc5650e89 0x2f5443d4c158a2a 0x1594678871f0bb6 0x19f41f183db1362))) (q (q (w 0x31fc60a84bf0d6e 0x46c1a080110b82 0x159c19d8003000a 0x50e0a18d830286) (w 0x159e04b80931441 0x1143ee839f1591 0x17061da8a31070a 0x269c2238423146d)) (q (w 0x256c33e85e0934f 0x15b45fb45e18d3e 0x140e1f685028adb 0x2c8a4d8c06b1221) (w 0x3092564cb35088a 0x8f440f4927924e 0x161c5ca4bf78e42 0x2b8c34b83790732)))) (q (q (q (w 0x161e2798e3d1816 0x305666a8cd317cd 0xbba60bc5771649 0x9c3ef4c2f8392) (w 0x1bfe5a98b5d0dfe 0x1d3263fc3c506f1 0x306c56c4ccb8156 0xa8c2eb4ad9946e)) (q (w 0xa8e1fd85a90892 0x2a726d7c0ab1151 0x1bc0b68409017e 0x380e26b8d3f00e6) (w 0x1b9e13786e71b21 0x36465cb80771a7d 0x31fe1c28b9718fd 0x111a71ac2ff07f6))) (q (q (w 0x13bc6e745f18be2 0x2542274e43888e 0x16362c6859109de 0x111c72184ef1a99) (w 0x11d22c6c58d0b9a 0x98c1f94e43963e 0x391e2ad888084c7 0x49c091805b02b5)) (q (w 0x123c5b685a29c93 0x29e19e80a696db 0x2a125f8c45717e1 0x15442fc4a859be6) (w 0x11847004e4b8642 0x2372700c155059a 0x125422888550b7e 0x215644684bd097e))))))) (q (q (q (q (q (q (w 0xad469184291491 0x215435b867d05be 0x28dc1ed85db183a 0x21fc43b8e011116) (w 0x1f6c43485630aca 0x9d4411874b02aa 0x37cc4428a850e4a 0x10a610c8a5484eb)) (q (w 0x9d2392c4610465 0x24ec64640a7814e 0x193436642759abe 0x147c0eac1d50a82) (w 0x17a40f6803300a2 0x1441d545418222 0xbb423c81ed0066 0x18a433589810222))) (q (q (w 0xe1c03a83d88067 0x70c0fa4051876a 0xec1e181d48223 0x24d445f847903de) (w 0x7aa0e1cc2b0cea 0xd043e441d587da 0x1e8c19841ed866a 0x7d606f875883df)) (q (w 0x2dea198c55f03d9 0xeae3a383878682 0x1d1c3a28dc30021 0xf0e2ad855d0abe) (w 0x130c39f825b03d5 0x35fc02883eb0e6a 0x1d14008869d1826 0x15742af83c30e8e)))) (q (q (q (w 0xf8c3a443c38ab6 0xd14326c7330abe 0x1b3661c80a68d3b 0x1cce24884931149) (w 0x3c4584842b00a5 0x3c640a80a680a7 0x320217bc2f7014d 0x2e2234ec1a30d3a)) (q (w 0x1932106c25b041a 0x2c9c053464d866e 0x19363268cba8e97 0x1fca241c483014d) (w 0x1e123e4c749015e 0x164c05347db8672 0x20565cf8b428b27 0x208e4ff848f1b19))) (q (q (w 0x27fa42ac33311a5 0x24540534869891e 0x21fe605813090ef 0x207c442c55b1041) (w 0x26044b4851c9117 0x223634e87388a3b 0xa1c08f83cf007d 0x3a44bf403f8512)) (q (w 0x2e842d88a80823f 0x96c15b800c8513 0x129c69943cf8362 0x25f405345b1876e) (w 0x25f6187878c922b 0x29a4bfcc830f15 0x15ec1384405880a 0x99613280a684e3))))) (q (q (q (q (w 0x29a133c267014d 0x163c05345af8b5e 0x16462c880a68b1f 0x29a263c4c7014d) (w 0x15ec26248f991f2 0x169e2d380a6898b 0x29a2d6c5ad014d 0xffc05343fb87f6)) (q (w 0x100e20180a687ff 0x29a209c57b0825 0x1024053440b8816 0x16a62d480a68813) (w 0x29a136c26d014d 0x15ec368426b84d6 0x27fe51780a68da3 0x132a509c57b1425))) (q (q (w 0x15ec52944cb8af6 0x294e53280a6945f 0x29a532cb0d014d 0x2c1c05348df91be) (w 0x2c1e5d080a6950b 0x2e42584c57b16dd 0x2b8c0534b0d8af6 0x2c9e5d280a695c7)) (q (w 0x29a45dc8bb014d 0x298c0534a27944e 0x17fe2ff80a694c7 0x29a5b7c57b1831) (w 0x2e8c0534acf959e 0x2e662bd8b989723 0x29a5d0cc69014d 0x15ec5f14ba397ca)))) (q (q (q (w 0x2f8e63a80a6974b 0x29a364c6c9014d 0x15ec5e549d593aa 0x2e2e2bd8b8a9797) (w 0x29a4fec9fd014d 0x15ec06840d381a6 0x29de53b80a681a3 0x29a359c6b3014d)) (q (w 0xbe40534b2d965a 0x2ade55b80a685f3 0x29a5efcbdf014d 0x15ec5734acb9596) (w 0x16ee2bd85ba95cf 0x29a5f2c57b183d 0x186c053497b92f6 0x304e66d80a68c37))) (q (q (w 0x333a60cccd9014d 0x31840534c1f8af6 0x2eae5d580a69873 0x29a630c57b19bd) (w 0x2c8c0534c6999f2 0x316e62d80a69647 0x29a1cec39d014d 0x28f40534c7599c6)) (q (w 0x2f865f080a6947b 0x29a1a6c34d014d 0x92c053496d92da 0x2bee57d80a68497) (w 0x29a1f9c3f3014d 0x117405342d785ae 0x1f4e3e980a688bb 0x29a640cd25014d)))))) (q (q (q (q (q (w 0x29cc05340f981f2 0x320e67380a694e7 0x34e2540ca81014d 0x15ec5c04ccf8af6) (w 0x2bf657e80a69703 0x29a512ca25014d 0x27cc053425184a2 0x33662bd8da693e7)) (q (w 0x18aa549c57b1525 0x15ec4b8462b8af6 0x8b611680a692e3 0x22c246ac57b11a9) (w 0x15ec52148b18af6 0x1ea63d480a69487 0x29a66dcdcf014d 0x2c840534cdf9ab6))) (q (q (w 0x224644880a69643 0x16fa16cc57b05b1 0x2ffc05345bf8af6 0x1ece3d980a697ff) (w 0x29a0a5c14b014d 0x10dc0534987930e 0x310662080a6886f 0x29a17dc2fb014d)) (q (w 0x15ec3c442e385c6 0x2b3656680a68f13 0xbca46dc57b11b5 0x2bdc05342f38af6) (w 0x1ee62bd87b895ef 0x10424b7c96f014d 0x323c05344118af6 0x23a647480a6991f)))) (q (q (q (w 0x29a207c57b081d 0x1bb40534ce39b8e 0x2bce57980a68ddb 0x29a673cdef014d) (w 0x318c05345ab8b56 0x33e66a680a698c7 0x29a003c007014d 0x2b640534cc99992)) (q (w 0xd761ae80a695b3 0x30721d1c3a3014d 0x98c0534c1d8af6 0x347e68f80a684c7) (w 0x29a64fcc9f014d 0x2f140534d259c06 0xc962bd8324978b 0x29a2bdcac9014d))) (q (q (w 0x177c0534ac99c6a 0xa8e15180a68bbf 0x29a67fccff014d 0x161c0534a5f94be) (w 0x28e05180a68b0f 0x29a2c6c58d014d 0x34240534025804a 0x29e14480a69a13)) (q (w 0x202a144c9ad0e29 0x38b41bc49ad91de 0x15540fe83af1a6e 0x2400289569a67) (w 0x304615f8c1092af 0x33aa69cc2bd0e6d 0x16e26a6c675128a 0x6042fc85f70a9e))))) (q (q (q (q (w 0x356e22b88568b73 0x27c617489f10bc9 0x21426afc8fd10ad 0x34643b44847908e) (w 0x1fc42ad87f29a33 0x1a760aa869c9b4f 0xfb456e4dc39852 0xec45d24add94f2)) (q (w 0x12a45d24dc786e6 0x2e926e7c3730762 0x2a9a6f7c485083e 0x1642553c14102aa) (w 0x2a9c39a4df38132 0x29469d835a954f 0x38d618083509c07 0x1fca3e2ca350f89))) (q (q (w 0x9ba51ac7ef0aba 0x393614285f705e2 0x393e407871917e9 0x5fc2a885ff146d) (w 0x39460ff85168bff 0x5fc729cc1b0581 0x15e42e682c09cab 0x15442fc81ff0b9b)) (q (w 0x307a72ace551436 0x395e2ff8e551ca2 0x27ac15f820d069d 0xba4332867d0022) (w 0x18fa1a7c25b0c2a 0x384400e49eb868a 0x6cc06c82af1422 0xd1430c829115c2)))) (q (q (q (w 0x2c24211861993d6 0x2e040bf89631436 0x2e7c19683210602 0x307c72b81ff0aa2) (w 0x171a584c5ff1caa 0xafc50d8e598b2a 0x2dec37988811a36 0xc040bf8b09069e)) (q (w 0x15442bc85010642 0x17fc72a8c1f03fe 0x108c30c8010869f 0x346c1bc85631436) (w 0x2e040bf834f103e 0xcb419083010c56 0x7fc2a88e57173e 0xd3e2ff8e55183e))) (q (q (w 0xbfc2ca8d6f128d 0x286c5c5842313d6 0x202468d837916f6 0xd3c40787fb0e32) (w 0x18ac5c0817f0522 0x2e7c19683210602 0x307c72b81ff0aa2 0x5fc0a785ff1caa)) (q (w 0x5361f1814c869f 0x318230cc32d183d 0x28da315c17d0642 0x159438f49478b5a) (w 0x2c260bf8a3693d7 0x9262a882491029 0x17d25c0c32d0299 0x15440bf8c1f128e))))))))) (q (q (q (q (q (q (q (q (w 0x12c461149479702 0x5340a9817f07ce 0x33d20a6c94705a6 0xf9e0bb8c870482) (w 0x251e0bf8e531845 0x18625c0c3991725 0xd745844619928e 0x92230cc32d0c32)) (q (w 0x25843ba4249864e 0x743ab88010ffe 0x14042e543278522 0x251e1208b7a8fff) (w 0x144a584c2bd0e89 0x2e4e4038c4b19e2 0x15940088c7d1c5d 0xb025c9c4cb1726))) (q (q (w 0x90458285cd1656 0x15440bf85650022 0xb0452b8a368b9b 0x19d43d782bf10f2) (w 0x20741838a1111a2 0x5fc2e68b730ec2 0x92430c814d0aa2 0x205a2e6cb93069e)) (q (w 0xb42fc41f583ea 0xf9c3d184c51bca 0x12f2016c55102fe 0x171c2ca85f3091e) (w 0x19e433d88b5124a 0x203c38c87fb06a2 0x1bd2582c5790a02 0x205c3ac84bd01be)))) (q (q (q (w 0x215a37ac92906a2 0x7d42b982bf01be 0x12f435b86151422 0x2c1424782910dea) (w 0x18ac60f830103fe 0x17341a78619005a 0xa442a8814d0492 0x171c45b835081bf)) (q (w 0x215c49888168ae7 0x1bd650889b70cda 0xba431a82151abd 0x19d44a288d1137a) (w 0x7d41a28011138e 0xf8c00e86f51ae6 0x2e2c50d8595199e 0x1404582825b01be))) (q (q (w 0x18ac18081ff0af2 0xa442e6802d183e 0x18640a6834f0aa2 0xafc2b9402d8492) (w 0x338c5a082c081bf 0xd142d68b208ae7 0x17365bd8a37097a 0x1da442b88811ae2)) (q (w 0x207c5b085cc8c57 0x5fc31580df102e 0x92430c814d069e 0x7e448a85790a02) (w 0xb42a88517102a 0x17347298ce28b9b 0x37522e6c02d02fe 0xd3c31ac5f5085a))))) (q (q (q (q (w 0x17340ff85f90c32 0x1a8406f45cd8aa2 0x392c2fc880f03fe 0x1a8237ac14d0aa2) (w 0x203c40480df128e 0x20541908634902b 0x18640a6834f0aa2 0x394240ac5cd0dea)) (q (w 0x16b42108ca51502 0x1bd440a83cb0966 0x17340168619069e 0x18d631a85f88deb) (w 0x154437a87fb0642 0x17341248619069e 0x1bd60ff85728b9b 0xb42a885cd1872))) (q (q (w 0x1bd438c8ca08b9b 0x7d2190c3210ff6 0x185445a82eb148e 0x12f435b86b10c56) (w 0x534124848f0642 0x1404210859104aa 0x7448589150af2 0xf2c259851715b2)) (q (w 0x17cc63581ff0c32 0x16540bf834f0aa2 0x536148802d0b9a 0x5320fac34516f5) (w 0x165463581ff0ae6 0x18d2016c02d0b9a 0xd3c30c802d0602 0x5543a2402d8aa2)))) (q (q (q (w 0x2c241a087ee829b 0x19f471a808e83ff 0x12fc34386b7109e 0xd043f780af10ba) (w 0x16cc20f81ff0296 0x302c51b8745107e 0x132442e83db073e 0xb042288b7b029a)) (q (w 0x1554169881d10e6 0x9262b087ee83ff 0x2472190cb3f0e59 0xe6c5a645179952) (w 0x17361a18aa68ae7 0x186644681551515 0x18ae3f68c7512c5 0x1d2c3d480951479))) (q (q (w 0x9243f84635965a 0x1d2c1718c188493 0x922171c7ed0c6a 0x304c44887951632) (w 0x9b42028a3f1816 0x9b63f686350e96 0x9b407e83cb096d 0x1fb431a840514ca)) (q (w 0x93451c40fd944e 0x3f425d84a90d6e 0x2b2c3b98c1308a2 0x101455381070206) (w 0x3f624787ed0c6a 0x289c136862b14c9 0x36407e4103880a 0x304a07ec2e30206)))))) (q (q (q (q (q (w 0x22c52f41038116 0x13408187950126 0x40e2028cdf0912 0x1e540808bd90ee5) (w 0x1324510856701b2 0x3f42028aa705fe 0x2946098103091e 0x2a5a07ec08b14be)) (q (w 0x3ec3ca410381b2 0x2724574424d81ee 0x30ec36e426d9712 0x1a5c1458c1485c7) (w 0x90612182411492 0x2ce4719896710b1 0xfb459f428b902e 0x1a1e15f83508c57))) (q (q (w 0x1d2437ac55b0e8d 0x264c51988268f53 0x21ce37c8b6a902b 0x1a1a3c0c3450f01) (w 0x23043a1489198a2 0x242e489885c916f 0x159443081dd0021 0x77626d84d70ac2)) (q (w 0x2e2248ec55f10c9 0x2cf44304931928a 0xdd426b88650ab6 0x2a6054874286eb) (w 0x13da197c4ad065d 0x13cc42e8861198e 0x136426b81dd16f6 0x22da4a3c33d0e87)))) (q (q (q (w 0x7f41da884d092a 0xc2426b856110c2 0x5fc0c0817b1852 0x25bc1738988916f) (w 0x22dc5cb496f8302 0x114432d886d1ac6 0x30ac33d8925097e 0x8a4123871d02ae)) (q (w 0x5ec3e18c2909e6 0x251c402818102fe 0x5ec5dd84f2848f 0x1d0a123c24702fe) (w 0x136426b81dd1216 0x34845bd886083bb 0xd0438ec17f09ae 0x27e20eec24703ba))) (q (q (w 0x1d0e27984d7043a 0x13dc3d2837b0151 0x21842b0885d172e 0x30a426b871d0e86) (w 0x13640bf818102f6 0x251c0ee87ed048e 0x34cc2af8e1a8153 0x5ec1b884d70302)) (q (w 0x2a443284d906ee 0x115c11941dd92de 0x254a1b8c2bf048f 0x5fc0c0896b065e) (w 0x21942ae8b96865f 0x309a1bbc83d0152 0x123c1a2869b0176 0x21b432d895308a2))))) (q (q (q (q (w 0x6040bd8c2906e2 0x370c054886502fe 0x6040bd83410fda 0xcbc42681dd02fe) (w 0x31c46a432f86ee 0x44054891c86ef 0x38b4432432f865e 0x2ec3c0465b8152)) (q (w 0x2e5c3d283ed087e 0x1fb412d8375109a 0x6141bd89af1226 0x136426b84f909ee) (w 0x5ec19788050152 0x196c26f818102fe 0xcbc2ad8860865f 0xcf40ee80a910ca))) (q (q (w 0x2a60548865158a 0x21520eec55b10c9 0x5fc26b832f866e 0x77443080a909b6) (w 0x2fec2b28b7e83bb 0x77427982450022 0x5fc0bd84d70302 0x2a6054833509b2)) (q (w 0x1e0a0bdc2b50f11 0x5fe04b8cb91b42 0x175a0c0c0211aa1 0x2a42e082a7199e) (w 0x1c2c0628e010f16 0x110c00887770d56 0x32e40bf80210302 0x32a20eec335012e)))) (q (q (q (w 0x774262424586ae 0x314700878b048a 0xcd43bb817f0302 0x25c65c80110e16) (w 0x350c153896c83bb 0x774202833b159a 0x110c0628e010f16 0x1ddc0ab817f0302)) (q (w 0x32e4008870b066a 0x33320bfc0a9012e 0x3ba0c0c6ab0286 0xe94500877d13c6) (w 0x165427189f50072 0x172c64b83df07b2 0x15743748787149a 0x10ec3c581a712b6))) (q (q (w 0x6040a180290042 0x2946fc80cb0e5a 0xcd43bb809707d6 0x3be054877b0f06) (w 0x140421d895d0b95 0x50c3dd878b034e 0x2946fc80cb0302 0xcd43bb809707d6)) (q (w 0x1ee2077c0ef0ef6 0x1940c0ca4f0552 0x1e2c0d3872483bb 0x7740bf8180834f) (w 0x3143bb8787034e 0xfec21183351af6 0x25c37e86ab06de 0x12f2062c0ef0886))))))) (q (q (q (q (q (q (w 0x1d4424b81818f8e 0xe94021804d022e 0xfac0bf815d07b2 0x110c37e86ab088a) (w 0x109419a8d7b012e 0x3bc1fc877d0842 0x28da062c0c507c6 0xee44c741a78152)) (q (w 0x1bf435580c5034e 0x77607780970886 0x11140ee817f07b1 0x2a406288e301de) (w 0x324445c8cee818b 0x1bf404b83d900ca 0x28dc44d40ef8886 0x1f4c4d5417f8152))) (q (q (w 0x1bf4457817f03bb 0x28dc07783410886 0x17044d5417f8152 0x1e40bf8b0d1136) (w 0x110c37e8a370682 0x1d8a0bfc0a901de 0x4ee5bd88510276 0x4ec50085bd0979)) (q (w 0xcd40ae83e9022e 0x294093889d0d5a 0x108c2108045007a 0xdbc1b983f9084a) (w 0x31453580ef02fe 0x45c09b40c580ae 0x11401e80c50266 0x108421280ef066a)))) (q (q (q (w 0xd0403c403d82fe 0x110c37e803d018b 0x1a8a01ec3d901de 0x1c4c69780ef81d2) (w 0xee435a413b8e36 0x2b220bfc56519e2 0x91626f87b914fe 0xf40bf88b9032e)) (q (w 0x65e04b84430dfa 0x2efa077c0ef1151 0x1240624197832e 0xf422186fd032e) (w 0x3162af880a8093 0xac43c482450381 0x1bf404b88e307f6 0x12403282a70886))) (q (q (w 0x126054803d076e 0x22e41a0817f0021 0x110c37e803d0092 0x27d46ce403d812e) (w 0xf404b80cb0042 0x219c5008da48093 0x1594678889b100e 0x46c19d83410022)) (q (w 0x25c2068423188e 0x32fa024c03d0092 0x103420983730d9a 0x29fc1ff83788197) (w 0x13fc4fa83c5098a 0x32c0cbc0a90042 0x12427f816d0042 0x35ec33f803d012e))))) (q (q (q (q (w 0x13408b4049866a 0xc1c50f40cb8086 0x2dec40f88090ec6 0xf46fc8048822f) (w 0x445bd8d58807b 0x9160a388208093 0x1b3a153c3a501dd 0x3342154ccb716f6)) (q (w 0xf604b803d088a 0x1fea158c849111d 0x10ea1abc8151326 0x15744274375951e) (w 0x136607784d790a6 0x60226dc8ad1049 0x8401483d9074a 0x13ce544843a8303))) (q (q (w 0x238a066c03d0199 0x170605480cd07f6 0x226a32dc4950301 0x111451b80270d9a) (w 0x25c01e80c907f6 0x3582351c0a9019a 0x1a8c19e80f909b2 0x1b341ec8a37074a)) (q (w 0x32465d80270042 0xfac05283fb0b82 0x334222803d012e 0x1545ec44d98152) (w 0x1dd415e89668b83 0x1ddc3b9878d0e5a 0x57410285bd0b82 0x29419e810b066e)))) (q (q (q (w 0x280406480031976 0x602085c0970822 0x20420c0c77d13c6 0x33aa2dece210cb6) (w 0x1fa44008c5302f6 0x184435684bf0b7a 0x4ec317889d00ba 0xf641d280a51a5e)) (q (w 0x32ec0c084450042 0x33404b803d0192 0x38cc682413b87d6 0x5ee3f4871b102e) (w 0x209c02e822f0d1d 0x196c3a787f90e52 0x60409d833302f6 0x26d4500810b0022))) (q (q (w 0xfac05280c91976 0xdcc04b8411007a 0x13645868421084a 0x42e0668443088a) (w 0x196c4448e231021 0x200209dc0a501de 0x4419e83370516 0x4ec3f488530abe)) (q (w 0x13641f580a50302 0xf641d2810b07c6 0x25c01e80c90042 0x17ca09dc0cd088a) (w 0x213c0bdcb530a4e 0x194a0c0c3d90aba 0x604429428b82f6 0x16f65c687768303)))))) (q (q (q (q (q (w 0xcdc6bc84db0466 0x2942af8011067a 0xb14009882089b7 0x1f3444380e70666) (w 0x218c41887b50e92 0x11ec26d87870fe6 0x19f44728627126a 0x29425f86b70d5a)) (q (w 0x15740bd88a289b7 0xe9426d88a707b2 0xa2c010818107b2 0x841f183d90276) (w 0x104401e83eb0192 0x13645868421012e 0x42c0668443088a 0x37843ba413b8cfe))) (q (q (w 0x5041e1874882f7 0x5ea0c0cd7b0a2e 0xf8c6bd81810666 0x1364221813b0216) (w 0x11140858c8b019a 0x49c4bc410b819a 0x2b6c25e86b711ca 0x6840bb89b3095a)) (q (w 0x122c29a8a7f091e 0x11c63d84cb0022 0xed41128cf3008a 0x4ee05489f500ae) (w 0x4ec0b4816d0a71 0xed40108a3711c6 0x42c20283f913ea 0x111401e8097014a)))) (q (q (q (w 0x1552085c0a9019a 0x131409dc67f16a6 0xfe451b810b080a 0x26aa0bdc0a9019a) (w 0x111451b817b14d6 0x2a408580cd07f2 0x60619e87fc82f7 0x13140bd83b70275)) (q (w 0x28dc06684050216 0x4ee05480cd07f2 0x31fa010c0211375 0x137c33f8ded14fe) (w 0x3bc3f0417b8886 0x25c63c428b8fd2 0x24cc06443c3807a 0x2c341b98097077a))) (q (q (w 0x33409d8443088a 0x25c63c803d0216 0x846cb403d807a 0x42c09d8445012e) (w 0xf41fd83c302f6 0x1cf41ba4021819a 0xf61f583e302a6 0x82066c3e302a5)) (q (w 0x11f4623410b8686 0x840618c5c8277 0x1bbc1ba417b8216 0x42c1f580a5003a) (w 0x125c08e8c4e8787 0x12fc25e830118a6 0x104633a86ad06a2 0x251414d817f16f9))))) (q (q (q (q (w 0xef402680430822 0xf6c212842107f2 0x13140bd80a9146e 0xf0c0618097014a) (w 0xfec51b40438042 0x10e05483c30086 0x107c21186971c4d 0x10e0108043034e)) (q (w 0x12543a982c10ff1 0x2c7c4928475097e 0x19ec16f8192809b 0x1fa41f18711009a) (w 0x30c2218795076e 0x42c010809707d6 0x11641ba404d874a 0x10c39a804d003a))) (q (q (w 0x10e08583eb014a 0xa40d383c51909 0x8404b80cf00e6 0x175a026c0a90216) (w 0x1342218445134e 0x42c02182b51af2 0xad42888d788087 0x1a5c6ca404d8152)) (q (w 0x11845808d9482f7 0x1314026817b104a 0xf140d3842307f6 0x25cc0528443088a) (w 0x1f8c39c8021012e 0x2cfa0bdc10b0086 0x5ec00e8459151e 0xfac02187390fc6)))) (q (q (q (w 0xb7c39c40438216 0xd1421d801108b2 0x1ab433e895b009a 0xf45008c890d6e) (w 0x7409d840d0846 0x8404b83eb014a 0xed425c83af0216 0x368435a403d8086)) (q (w 0xf406188b9068a 0x10c1da83b90972 0x2e0a01ec021012e 0x1e5435a8011031a) (w 0x18c445c8b51068a 0x42c04b80a50d76 0x10e22180210186 0x3174262834514e5))) (q (q (w 0x84061810b0aaa 0x10e01e80430772 0xa401381971371 0x25c08580cf15aa) (w 0x2a43ec404d8086 0xf402685548277 0x108c52783c2809b 0x104c20686cd06de)) (q (w 0xa402683b50276 0x10c067802700e6 0x42c0108097007a 0x296a01ec0210672) (w 0x10e0858029088a 0xf4021812f07b1 0x37c4010403d8042 0x5b420983f28087)))))))) (q (q (q (q (q (q (q (w 0x2d74095812f0552 0xd1408580430d6a 0x25c0b68b1b0042 0x131c1de40438152) (w 0x25c0cb84ff0826 0xf141ec80c30cfe 0x8402180730052 0x54c1f1889a8053)) (q (w 0x8401e83450672 0x109406540298052 0x18641f088e30072 0x11141ec833902a6) (w 0xf4099810b15aa 0x2a4010802900de 0xa619a8c788043 0x28ea01cc0a906f1))) (q (q (w 0x2a44b1403d8152 0x13605488f68087 0x2a065c0a9160d 0x2a44f7400b8152) (w 0x4ae0548b6e819f 0x302a099c0a916c9 0x2a4465413b8152 0x5fe0548a2a82f7)) (q (w 0x306a0c6c0a91741 0x2a45f141978152 0xdd605484a68553 0x12c217ec0a905f9) (w 0x2a457243798152 0xf0e05487de877b 0x2c72208c0a91221 0x2a45aa44138152)))) (q (q (q (w 0x110e05487a0884b 0x2822253c0a917bd 0x2a457044b18152 0x13660548bae8973) (w 0x316a26dc0a91471 0x2a451e44ff8152 0x92e054824a8a23 0x11720fbc0a903ed)) (q (w 0x2a44a6445d8152 0x18660548d3e8b83 0x1f72318c0a91651 0x2a4047465b8152) (w 0x19fe0548b86811f 0x1eca347c0a917fd 0x2a414746a38152 0x1ad605488e2851f))) (q (q (w 0x8920a7c0a9029d 0x2a42ed42258152 0xc6e054831a8bb7 0x2bd2367c0a919a9) (w 0x2a44bb46ef8152 0x1c760548d888dfb 0x318a392c0a91c7d 0x2a465b473d8152)) (q (w 0x1e05480068e87 0x30723a9c0a915b1 0x2a464f47818152 0x1bfe05486fe8f13) (w 0x305220bc0a9082d 0x2a44d847a18152 0x16de05485b68f4b 0x225a051c0a90145))))) (q (q (q (q (w 0x2a405347b38152 0x16c605485b0814f 0x255a3dcc0a910fd 0x2a431a47c38152) (w 0x2a605482408c6b 0x3762120c5950b21 0x21da09cc1390176 0x159451647c787d6)) (q (w 0x2c4a3ecc01116f6 0x1cea3eec8290176 0x8469d47df88b2 0xcdc5bd42ff85fe) (w 0x201619f87788fdb 0xbfa40ac2ff1051 0x21361ed883d8276 0x1cea42ac33d16f5))) (q (q (w 0x20a4589885d815e 0x71c42e865090c3 0xd9412d85850dba 0xb9455e485d86c6) (w 0xaf468084dd05cb 0x204c433c73b10cb 0x2394332886690db 0x2ec328869f0cfa)) (q (w 0x1fb440981f50ef2 0x20d20fac8550ffa 0x161c26888b50b96 0x96c11482350c5e) (w 0xf54483871704ae 0x1e7c02b806d06b2 0x2dec26f856906ce 0x1cec15e82ff08a2)))) (q (q (q (w 0x21543fe81f51052 0x1d6a1b3c7ed1026 0x57406c80db040a 0x109c21583e31582) (w 0x136402683c5077a 0xbfc228838506ce 0x2ac077882b0242 0x1cec09f836306c2)) (q (w 0x21543fe81f51052 0x1de2026c7ed1026 0x2dec02681f5868a 0xaf41098354809b) (w 0xd9e1fc8488840b 0x161e1148301082d 0x1e7e15f83550d0e 0xc041bc816501bd))) (q (q (w 0x15e420b8dd30a02 0xd9450341658a86 0x1994436457986c6 0x194434f867d11ca) (w 0x194617f88290176 0x20d626383690f11 0x20ac299c533034d 0x194441a825b03d6)) (q (w 0x134417836306ca 0xd9619b81810416 0x2ec23d89831625 0xbfc415882901d2) (w 0xd8c1b088350b6e 0x20bc26382e106ca 0xd841464651809a 0x2ec40a428d86c6)))))) (q (q (q (q (q (w 0x85c69381290f66 0x239412d82ef0392 0xd943e586df0c2a 0x1b7458f828d1056) (w 0x13441786510af2 0x122c21081a6902b 0x364433ca2110ab 0xa3441583b5102a)) (q (w 0x19442bc86dd163e 0x219a328c04d105e 0x2056026882f076a 0x1efa299c53305fd) (w 0x19cc05d83891aca 0x41c29981051052 0xd8c1af881501b2 0x19443fe804d105e))) (q (q (w 0x20561f187168f7f 0x4f439d486780ba 0x1f2c4338127102a 0x2c4c34f88e506ca) (w 0x22f21b2c4330176 0x5fc41b8d7b092a 0x10ce228836306c2 0x20a417f833307b6)) (q (w 0x484026882f06ca 0x1efc41586510ffa 0x1d6a328c80506cb 0x294c08e882b0932) (w 0x9bc0488099144e 0xda430d88370072 0x5f401681f903f6 0x2e040dd88d30392)))) (q (q (q (w 0x131c1488361122a 0x20bc1a286510ffa 0x2461b28779009a 0x28a459a83d30fa5) (w 0x150c263861b0daa 0x2fea08ec5470a8a 0x2b3c08e81790ae2 0xd1404885450f12)) (q (w 0x131c1b287790522 0x246328804d105e 0xf6c0bf411d90ba 0x125441b41f985fe) (w 0x14cc415847503f2 0xd8c1b0811d1052 0x1b7458f804d105e 0x1ff2026c0910af2))) (q (q (w 0xd943bc804d067e 0x2461ef8374809b 0x20aa08ec40511ba 0xcf43a187fd11d6) (w 0x1694091805701b2 0x7ee05d836306be 0xed44ee80a3034d 0xcf43fe828d1056)) (q (w 0x51438b43658ef2 0x26040fd836500da 0x2c4c34f869911ca 0x1341a287790176) (w 0x173c07741459052 0x1de41b183610866 0xf40528bd883f7 0x329c06c803d891e))))) (q (q (q (q (w 0x1de41f18a2111ba 0xd9619b8813080a 0xf6c65383fb03f5 0xd9441583e3034e) (w 0xcf43fe83371026 0x7d20a2c145068a 0x7ee41581f5851a 0xd9629c80d9185d)) (q (w 0x20ac219c3b50826 0x185458f83df03ea 0x96c2bc86df0dba 0x514265833d0ffa) (w 0x140472c4145809a 0x15162b287ca8933 0x516026882d028a 0x20b40a28561105d))) (q (q (w 0x664366404d809a 0x173e26385b6828b 0x131c17f89fd0ddd 0xed463a84b08ca3) (w 0x157c3e546d5880a 0xcf43dfc04d1062 0x205603a83c2900b 0x134418855d1059)) (q (w 0x347c2058a20906f 0x7d44c187dc90cf 0x288404a882b153a 0x1a644c081f490db) (w 0x102420587dd1056 0x21b42c946998f7e 0x347c1a287790d32 0x131c2f584fb0ce6)))) (q (q (q (w 0x1b7441b87bf0af2 0x134418855b105e 0x7ea0c0c7bf0302 0x20bc03a838913ea) (w 0x28c442e882883f7 0x7ec33980710772 0x20143fe855b105e 0x20dc3df804d1062)) (q (w 0x21820fdc181163e 0x36ba2bcc181038e 0x20ac3fe87790282 0x27d419e80bf0e76) (w 0x60430987bf0822 0x19ce41b8579070a 0x1b43bc8d750e2d 0x24943df867300ee))) (q (q (w 0x15e417f84510302 0x241c3bc4673906e 0xf1439d8d9100ae 0x131436b87c308c6) (w 0x15e417f83850ce6 0x20dc26f804d03f6 0x7ee0c086130f7e 0x7d4415863510c1)) (q (w 0x131c0c08b1f038e 0x20dc0fd833d0ffa 0x20ba0c0c2910f7e 0x13441881810ab6) (w 0x1341a087e4809b 0x7d65bd882e8303 0x7ee41681810a89 0x23a22a2c7df0871))))))) (q (q (q (q (q (w 0xd0c3f2457987fe 0x38ec5b54673809a 0xd7c2a288288d33 0xc1c6ae435f86c6) (w 0x2554208835e8a8b 0x388405286a500ae 0xd8c1b080ef051a 0x204c3398779028e)) (q (w 0x7ec02687e5066a 0xf8c2af8830851b 0x19cc3bc805d0e2e 0x48c06c8a2086c3) (w 0x18c2085c0a50216 0x1d6c06c836387be 0x23941b08c8d024a 0x20c4299835f0d3e))) (q (q (w 0xa3441583b50abe 0x204c3398779028e 0x7ec02687e5066a 0x1343f2833b0ffa) (w 0x7ee0cb82fe809b 0x136026820b03e9 0x13602681810f95 0xe20c0c40311d1)) (q (w 0xebc01c41f58732 0x14f4413428d8702 0x27344688821103e 0x2cc4091435f85d6) (w 0xe66459812486c3 0x14f659e83b51acd 0x422339c3f90071 0x27fa36bc48b14da)))) (q (q (q (w 0xf8c03c4717876a 0x1cee2998a3112e2 0x1fca339c67309b5 0x2a0c091475b9bbe) (w 0x1efe2d484688ef3 0x12f23e1c0e90ef1 0x1f760ab87cb95ae 0x13424984910dc5)) (q (w 0x1f7e0608dfc8dc7 0xb7a3f2c4c70c35 0x117443d415182a2 0x82c5bd85651106) (w 0x126624c858e8ffb 0x201601c8789179d 0x20142a483af1721 0x1862409c4c7164e))) (q (q (w 0x131c5eb8bc914ee 0x102467f80ca9053 0x1122415c4c70012 0x1e24402882d87f6) (w 0x13c1e68b90900b 0xf1c414882b02d2 0x2a027c4c7100a 0x2e2638af915f6)) (q (w 0x2c8c22085ab15e5 0x76c0f0800b166a 0x20a400483b303be 0x13c2638805078e) (w 0x5dc514400b9026 0x310413382210342 0x33e4512858d0b26 0x13c00581690812))))) (q (q (q (w 0x131c40283c71052 0x82c44d400b9026 0x6860528410809f 0x251467d829d003a) (w 0x86410983550cea 0x24b44cd41db80ae 0x76c3ad81e1824e 0x13c1a48dc50fe6)) (q (w 0xbe0ac802e83b7 0x29e05385af1501 0x12fa110cd13107d 0x116425f434988ae) (w 0xf1e2518d288767 0x1d222c6cbc11751 0xe2c36645ab863e 0x111c03289d08eb7))) (q (w 0x9c3ad480587b2 0x26e451840279052 0x204e6fe85548eb7 0xcdc41089ad063d) (w 0x3643a488298f0e 0x1fcc08280f701fe 0x1057 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,626464158805286995980201558130),(5,1058472920454709362),(6,52174349017582079009859655311515041832),(7,657604719695413264),(8,1425454),(9,239478555724302879372056982676053456799775627191435274),(14,14362787926),(15,12618090910408166268950),(16,1728663),(18,71032878373012853006155840),(19,1058472920454586482),(20,869281599635734667),(21,128106460790951),(22,139104395567159),(23,5866771763054372855950),(24,126456119214201),(25,567608602161276513951392656056229189337105),(28,14228750536),(30,8154429269950375125018),(31,66497746189357978435690640),(33,139103053766856),(36,1053937979980242959),(38,67),(39,16108011567),(40,1058466323385147527),(41,66498926686395956645208203),(42,8043618172539943247899),(49,163421989087055435124835434502),(61,136355214221529),(62,12618090910408166268998),(63,1121530463137489065),(65,7870367244415686452791706793541649),(67,309521584070535900715876286496),(69,14564114486),(70,52174511276858908223245567086349860904),(71,1139544860841803964),(72,132505984000157),(81,581898015011903361951812608114),(83,9150643533480057020530),(84,9187564043225642967215),(88,11437526291494759424041),(98,131953878057007),(101,76171477279255118197964914),(102,16174809121),(103,16174973132),(104,1121516168412733555),(105,972895730502099058),(111,36574286156377732552253472),(117,122407096840672632358789126),(118,9335174030109896605854),(119,27506087995559712257204246),(120,1139547608681250930),(122,707150362641645626),(124,131951999467550),(126,986406528108871734),(129,698106322901786638),(133,86446867058549563322531871),(136,127006882013353),(138,1044962122311000233),(139,5821630970221717283651234472132634),(140,139104933028081),(141,963870935370252352),(142,8892389109851388878962),(143,94905288935630121780789279),(149,76171514199764863985320051),(150,27808651491857247890653213),(152,1139547609419415733),(153,9335174027361318961352),(154,1080950782457413665),(155,864778000343892001),(156,26296534919090934823247901),(157,136903762043084),(161,16711606407),(162,8671010155020405497970),(164,131951865233441),(165,1139547610090717298),(166,126450682830881),(167,139104396075227),(168,11806208971939372015633),(169,12886081569),(173,117570471193471488694116358),(176,262473513392659557448776220682),(178,5132046387853694033956232042569760),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,1085496717511073962),(184,14905419600110310195234),(185,95117554827398),(186,99515601338502),(189,76473745650166570851860680),(191,1139543212648243404),(192,1121520566324584562),(193,194620672491619),(198,9335174018015335997554),(200,10847144907794660253702),(201,1302574),(203,1810649),(205,1040455772025577647),(208,127008022577175),(209,9664208929),(210,1035927981128999046),(211,1974484),(213,1012672734756945604285275889698),(215,224307486441571),(217,66499000698567076326113426),(220,125732122414916735919767560),(221,75264524664630714949877934),(224,136354878382214),(225,1393949039022681677936019624959045249339228186),(227,3514711),(231,213862125977699),(232,86441553675605619815735313),(234,2332739577330310879197648960995359),(236,1085496717980688557),(237,614090801749844775826272550943),(238,8855477597956860100722),(240,160949132097927575430135726094),(241,837765199746654346),(242,1053944578930204810),(245,2332739577330310856679650824142879),(246,12281446446),(247,623997044324473749823011897524),(248,8855405529915917942896),(250,14228750535),(251,9335137998562219237521),(252,1139543212648358103),(253,15503958231),(254,1058470170803470504),(255,1139547610627752038),(256,19647258389713345988214801),(257,136354877866031),(258,96716463893623736394522639),(260,71636972226331059042861204),(262,6369444173129812637842476311650351),(269,262474119626695491017844785186),(272,126458199326809),(274,129207784661131),(278,74962293205176722878677106),(281,4464621020978478514208),(287,2271877479334687806636249575604240),(288,115460667252850),(290,1080969471201648671),(291,4464621020428722700320),(292,128658296979510),(293,9335174000970690699378),(294,8080493645739030790198),(295,9335174030106943537182),(296,1017933924591100018),(302,309521584070553912365539541018),(303,11289920813158069854226),(304,11289920815357093109778),(305,68312352552513623454531698),(306,102816485367922),(307,99517816004722),(308,34760011924705551143452694),(309,100617327632498),(310,284755831075917288663650066470),(311,837769598330101906),(312,837768498751094899),(314,37781108803955435071840270),(317,114859759342597481028821024),(318,846816880043695580120248672326),(322,139102986346675),(324,9150449851753615007760),(325,4422025862299828705672540457263126),(326,1058472920253817031),(327,1058466322378612893),(330,4125806661722910743014263376384913609589063714),(331,129207314751630),(337,9187451444438664429682),(338,1139547610761887925),(339,61356343022191452939870230),(340,76473745654661923538010226),(341,19109802627393729415829663466138124320),(343,127008022683795),(344,1135043459901522009),(348,123617129618052973334986786),(352,139104932995288),(355,11806208973589042167833),(359,2028399433919380983149711151349784),(360,2398324453952576544793),(361,139104932995265),(362,846816881224440323224990384150),(363,9335174026812368273522),(364,1121528811319795827),(366,1116994968142667834),(367,11806208971939372072977),(369,24898142240),(370,767549120744280908782603853851),(371,950361788171845811),(377,981904029939548275),(378,129207314751503),(379,9335174026812032729202),(380,9187577556224219463794),(381,571995099381963135538676744306),(382,1139547611298889960),(383,15503917271),(392,1589833896957722674),(397,1139539913509339336),(398,864738961506164759),(399,2398346975798534291481),(400,12618284562992717029406),(401,309521584070549423609117614102),(402,1666451723256750181),(403,539806541522675632447970295863),(407,1062978719843885228),(408,12281847872),(420,193522167373856),(422,1139547609687883890),(423,1139543211574140983),(427,1135012671697158205),(428,2398324455051618361358),(429,117659959279639),(430,1139527816330846322),(431,2810220604970916102376215509899396685070991386),(432,19647258430245742634549270),(433,1085487920276807834),(434,94909347827387610566189106),(435,990912328974901402),(436,132506923581645),(437,14794739153262386675778),(440,4464621020428722692128),(442,121510733349021),(443,981902928548782195),(444,139103053611165),(446,1468229558448218118),(451,1499243),(460,19647110820264355939172366),(462,1049459124130234482),(465,9335174019114646044786),(467,309521584070535900715809177632),(468,123616834470152191827386402),(469,15704973336),(473,193519885221913),(478,986407629500235915),(479,136904701657289),(481,118207567478919),(482,13758939278),(483,37783396492985339039973405),(487,427413762655321143917864083924467887513646),(490,2398324453952106733582),(499,75264524664630714949877933),(505,8338910223695174844530),(506,544999333566283808),(507,12470512453668838203410),(509,118211795902578),(511,120410819158130),(513,117112149532786),(514,120410953375858),(516,118211661160562),(517,120410684416114),(519,8080637785666051260531),(520,127008022642830),(521,120410080870554),(522,136355549880488),(523,1139543212648005808),(530,120410080493710),(532,215421213946507966182945185807),(537,94909347827396959434924082),(539,76473745654662473360932978),(543,26297162157928486757777430),(545,98968060395688),(557,9335137998014611202205),(558,75264524660127112369651826),(563,680091924392304666),(565,16644776150),(566,819754099772031030),(567,136354006196424),(569,9335174029561348718773),(575,7708093146764150929878369727389722),(576,76473561092630749182853276),(577,126035128894303908177338399),(588,113647624244424871515144248),(589,15053106169082238533698),(595,9335038901779036323954),(597,9298240006267967594643),(600,1139531116342493384),(602,562998336295469085),(604,1139531116342476954),(608,4464634533977927385120),(610,15705333875),(611,129208120270962),(612,15705358563),(613,15436898419),(614,15906717873),(615,8855148803294063091727),(616,277330306866150144393750085666),(619,131956832157786),(620,119311441748110),(621,995413729243398294),(622,10551929459065653248025),(627,37782289566727782803955729),(633,3247018815224801386518),(637,127008761045127),(639,9335174027361318928498),(641,284753715345052498620337020950),(642,931039717331005828323848421453),(648,986406526230118514),(649,1531950),(650,14362820694),(651,131954348638238),(652,1117024664621220008),(654,126035128862779262621941786),(657,13651113095330942828587),(660,11843327642267988451354),(661,16643727447),(662,9335137998015349202993),(665,1085496718316495063),(667,12617969311018801094687),(670,1135039063265132763),(672,4237528169261099874800303179665015762296455185),(674,11584848044704326213661),(678,1058458625931321514),(681,4462635250374772020400477166534800),(682,16108044518),(683,9298244509318241452204),(684,1135039063399170220),(691,129207314342035),(693,4612231017211802386520),(694,4612194975766842581024),(697,127008157278374),(700,1121520566727778418),(701,38386042735230309766337391595998986354),(707,1139543212646965297),(708,15052993573043837698114),(709,309512515282083774287235506198),(710,1040449724912812182),(711,134155586650226),(712,134154512908402),(713,124258908258418),(716,10551929453568162258958),(717,562982392370028573),(720,36272091640008663909163026),(721,1135043460169924701),(722,26297162157928485549760526),(723,139104933027954),(724,136905641074802),(725,72539681540317226241089562),(726,139104664330354),(727,139104664068210),(728,986403780538114187),(731,1058470171944370350),(732,9335137989766931775669),(733,9150688572223633391731),(734,9150449851754555007040),(735,76171514199764863649734771),(736,98967590625448),(742,10670751777),(743,8671010166566418759794),(744,9297807599668830658575),(749,1139547611097555148),(751,1139547609688113266),(752,849264650346164774728439889952),(755,1711436585662898236),(757,129207784300683),(758,1585335794418778144),(759,136904768463029),(760,75264635322574959376261330),(765,1670883296013762582),(767,1139543211574141042),(768,14351864145614343323654),(769,14499438098204019736582),(770,837768498281513018),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,3449143),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,1040450825364340878),(781,9298276030114096889970),(782,127008761110663),(785,3449113),(786,3514649),(787,3547417),(788,3416349),(789,12618090910408098897945),(792,986399382491603098),(793,9187523502581048852648),(794,8338914727845095194738),(795,277331515939561726010775109666),(796,14794739135668052885538),(797,1783487032204247086),(798,1765472633694765102),(799,105563720744993),(800,1080985420160958606),(801,127007150432391),(803,3187043),(804,19647221500728248306376718),(805,4612095863587745251350),(806,106113475551256),(807,9298145413631751454874),(808,8671010164367127068786),(809,9335174029561080512725),(810,3186995),(812,282280554205729115229634494482),(813,129207314743450),(814,2892087),(816,120960977617035),(818,3547447),(819,4243161012903637942294),(820,1080990364205138054),(821,3416379),(824,1693419988129865753),(825,8154447287109207785622),(830,3547457),(831,9187518998432336453766),(832,193522435842080),(833,3219811),(834,14942313105852063088706),(835,11806461178467179749408),(836,3252579),(839,8043744285425212391538),(840,71335294236808805858263178),(841,3318099),(842,126454441230369),(843,1121530463808970968),(844,63145470000320874737934851022581620768),(845,34760011924706101771370518),(846,532513),(848,132506990280809),(849,616562451916671906465533198450),(851,37783211921946417352228890),(853,711649014735487006),(857,990912325082046578),(858,1736849),(860,37783211917445566571085856),(861,1080944184179867760),(862,1116972981198831736),(865,127558852329607),(866,72846451592388036992663606),(868,972895729294139506),(869,11806461178465904492561),(870,1058472919313989746),(871,98967590600871),(872,1062974317032202355),(873,391851652568793113),(874,1139539913039601778),(875,66499000662538279307149450),(876,3416435),(877,3449203),(881,307044495029306095980255969332),(882,1010272715659251607974130942004),(883,544749839051600474697813344396),(886,1139547605325471858),(887,8523413693781327134894),(890,15704399896),(891,11806208971389213605905),(893,27649572896),(894,130306356625550),(895,8523413693779313803432),(896,37782289566731082144284704),(898,26296202859679909463449626),(902,28790423584),(903,2398346971400487747601),(907,1058466323384975474),(908,9150449853955188408377),(910,120409946300555),(914,1974477),(920,126458199761035),(921,14315123812294747291714),(925,4888642616121915793419812939579507),(926,1121528814138777714),(929,129207314366606),(933,1017933926738837618),(937,1085494518622118002),(941,8634116677871189737610),(942,15237960912789815353375),(947,15772262570),(951,63475320946320323218677814),(952,128657222615129),(956,18136064199188913963876374),(960,9298280541963484373107),(964,1058472920589369458),(967,7084401006901038776476),(968,1080959577744744497),(970,819735405792378934),(972,837749804301860922),(974,864771402066083904),(975,792358098593123057195991621664),(976,9187564043223227007144),(977,1121528813870096557),(978,1040449722094108817),(980,16108044312),(981,126454440779806),(983,11806208973589243494429),(985,129207314882764),(987,1950094376806252576),(988,9335174015815440072885),(989,127558852468871),(991,9187582049927437025394),(993,27505276271257128777539606),(994,100059182383134),(995,1139547606868705363),(996,1080963973643952151),(997,414366903604477984),(998,8855419042361449373723),(999,136351656190009),(1000,4612095881731566338080),(1001,1058472919582457970),(1002,8634058120076220022922),(1003,126035128903319903525101618),(1004,95668115750942),(1005,128655813328926),(1006,414366903604477969),(1007,1040451924875731091),(1010,76171477279255116050219122),(1011,37781108803955435071840278),(1014,1581163),(1018,1121528813870301368),(1022,76171514199737919440044079),(1023,1693481561116835896),(1026,72543482222697531081015435),(1030,1540278906014588953),(1033,8855491118104342347923),(1034,118209245266055),(1037,15435423768),(1041,4650049758758457268843672161872494016852082710),(1044,4868238871467349545100039606714393),(1045,72543629670533385117917296),(1046,972895731307430002),(1049,63145347823026137274167280543772074015),(1050,1085496718316478578),(1052,8043744286519219970071),(1053,8670987640871700512906),(1054,136904701567180),(1058,309519769796236659144075239438),(1059,131957100593242),(1060,1135024762164027481),(1062,136905372786903),(1066,1085487920881156250),(1074,6491138682434297600114784385359897),(1075,1058472920723120242),(1076,8458391237142673787398800298926106),(1080,409875946682949654),(1081,8357145113593232685493246939848736),(1083,1139547609016713330),(1090,131954281111616),(1093,131957100380224),(1094,12885172248),(1096,36573400636101000828477472),(1097,1080969473349263407),(1098,1080930438539124793),(1100,13557637262),(1101,16108011694),(1102,3383583),(1103,5111736738430579021288643240517664),(1104,284752808613717738307371589657),(1105,136354877718617),(1106,14315123807345938333762),(1107,136355548889177),(1108,10551947470165694996502),(1109,1646737),(1111,6420237140058287759494),(1112,71032472414028946530689139),(1114,3449209),(1117,1058473471284658290),(1119,37782916774043986778521632),(1120,544986136809275417),(1121,544999332492279840),(1122,1540347076943732806),(1123,8486484160886587252763),(1124,2892063),(1126,3088695),(1127,1121523314097250473),(1128,3383611),(1130,981902926334189683),(1131,123615100291544634567647238),(1132,27808651527870649867649038),(1133,1139531116610953331),(1134,129207382008018),(1135,1139547610761887858),(1136,105562780213279),(1138,3547423),(1139,1080983767806247005),(1141,86441553801713007995387935),(1142,86441553801716306798895135),(1143,8855301932278463569979),(1144,11807033205442870738999),(1145,10551947470165694996494),(1146,10551947473466041819150),(1148,842271545871089778),(1149,282280554095039643588122443794),(1150,11437526296992653131814),(1151,11806479192865622130736),(1152,74959267578856266007511130),(1153,11806479223652350337056),(1154,14430052502),(1155,1288059732078305294),(1156,32039338462675541940060166),(1158,2629947),(1159,1292580927314640918),(1163,1139543212648317130),(1164,1134975280180830263),(1165,1589839395187032124),(1167,126456790499358),(1168,127008023134231),(1169,1058472916629209118),(1170,3514721),(1171,13023964301730452537376),(1172,21542699040),(1173,414366903805804573),(1175,19260997664),(1176,15237528551280588808230),(1178,3383643),(1179,284752505349182113926925770781),(1180,2842939),(1181,2580767),(1182,1135012669683376192),(1183,594245071879327059109264850984),(1184,117269494144196338226946082),(1185,139104060145757),(1186,3383607),(1188,2629943),(1189,1445686270402805782),(1191,2810167),(1192,1292563883072208918),(1194,3449175),(1196,26599578080260235488083990),(1197,3383639),(1199,139103993176234),(1200,3357703786014794047517),(1202,1117010367546597430),(1203,309519768837001462063827255318),(1204,3416445),(1206,1139547609419415666),(1208,981902925864427635),(1210,284752505349182113926925770778),(1212,1139541008456212510),(1213,1139547610090455154),(1214,9297870615429802868765),(1215,136350045773854),(1216,3416411),(1218,27506309415048039130251290),(1219,1139547610493419634),(1221,37782289463144991374442527),(1222,1085494517078286505),(1223,131957100101662),(1224,8486484121853924925523),(1226,8486340029205837258813),(1227,1139547609620979900),(1228,3357703773920434716701),(1230,1139547609218121885),(1231,1400667868462891030),(1232,1058470171004756141),(1233,16108044391),(1234,8486340030308973068315),(1236,1080983220869267598),(1237,16108044462),(1238,8855301948774091194429),(1241,138554573168812),(1242,16107872400),(1246,3383667),(1247,3039553),(1248,616566985867709920896671514656),(1249,37783211994006760236449824),(1250,37783211921949166198521888),(1251,792356585258722879859044245536),(1253,118211057139847),(1255,139104059367485),(1257,1062978719373934731),(1258,986399381619105906),(1259,9298275992726473170974),(1260,9150639008432972570679),(1261,4612095878431219376150),(1262,1035945575596540038),(1263,13651153631026661179442),(1264,4464580488031405129753),(1265,1135026963468754974),(1266,1585333595462623264),(1267,136343804387383),(1268,19647258443765338347929626),(1269,126453501255696),(1270,3357703783266283421725),(1272,37783211994004011390222378),(1273,1139528917520367730),(1274,129207314727054),(1275,129207784038539),(1276,1139543212648317098),(1277,1666466560019808306),(1278,124259378307186),(1279,986406529451376754),(1280,1139544862318485724),(1281,11584821018158558404634),(1282,7084369466306188484638),(1285,86742604520875811462660118),(1286,139100838338653),(1287,139104060407989),(1288,11585073225236054728730),(1289,1103499570611110003),(1290,1950089428668399638),(1291,1589803657770450986),(1292,1044962122311188519),(1293,139104597278893),(1294,6715006694484389126170),(1295,86742825904327641916506138),(1296,129207314825370),(1297,1040455769877454919),(1299,124259646742642),(1303,9298280537014675341427),(1304,127008023068814),(1306,131956831862838),(1311,120410617782426),(1312,16980320444),(1313,986405978688807027),(1314,8670987639222433071242),(1315,13872496536164938293303),(1316,1121528813870317752),(1317,1035883993079472151),(1318,13872496542762007986201),(1320,2028404386284037923462673126735878),(1321,1017933926604423282),(1322,26296534905579585715617823),(1323,139104060383445),(1324,1139531116678127770),(1326,3394597262067920928800),(1327,986407080079573106),(1328,15827824379233628250182),(1329,124259109585010),(1331,136905573990569),(1332,6715263390866586460175),(1333,111063963394187),(1334,120960977551507),(1335,921139219441970303187357958226),(1336,284753715345052498618726211606),(1337,131956630470770),(1338,8043618185727237677083),(1339,1058472920589443186),(1340,10551929440923711389721),(1341,27808651491856696322809878),(1342,1418651476888338446),(1343,15503794342),(1344,1099007517198532722),(1346,1121511768218574962),(1347,5050924178894851949597395089244358),(1350,9335137998015349399721),(1352,396364600662294550),(1353,1067473522573025395),(1354,19260964896),(1355,396334361475235854),(1356,10551803340134145040406),(1357,569518310358178036727345963040),(1358,127008023134358),(1359,1558314196654440474),(1360,27808651554915339658027039),(1361,3394610785512663023642),(1362,30908242585300873994083168421199208470),(1363,12214255649),(1364,9335151511563212128460),(1365,1139544860908757149),(1366,139103993348301),(1367,10551929453568162258970),(1368,106115086336030),(1369,963872585442344983),(1370,1544765462205054998),(1371,76171182131349938308202610),(1372,16926990841650492131721238),(1373,105563720646689),(1374,11437373169657520209951),(1375,26599578134303431016497166),(1376,396334361475235862),(1377,1053900591283511351),(1378,1425521),(1379,1085494518957400233),(1383,75264524660127114651353202),(1384,1581169),(1385,74960116241692341310070841),(1389,86871888756769),(1390,299616249482075199291347124249),(1391,972895731106373811),(1393,9187564043225643262066),(1395,9298280537015010918515),(1396,111829881506892948957519927),(1397,5050894460773731803735194545209366),(1398,313091682872998208164800610350533086134406),(1399,66196141802109452939427862),(1400,32040297801453765893636102),(1403,1139531116543623282),(1404,1121523315976364201),(1405,1121520564311597170),(1406,76473745650164369412382834),(1407,1711502556964552764),(1408,571996609764109550677930729494),(1409,1445722007819452472),(1412,1035883993750773815),(1413,1058466873409683661),(1415,19647073926779507122053142),(1416,9298244509318241558704),(1418,3394597262067853819933),(1419,1135035763588415581),(1421,98416425255046),(1423,3514715),(1425,8338874179505261527154),(1426,127558852821207),(1427,1139534964968824946),(1431,27808651527870649867649046),(1433,284744042757759830836367278102),(1434,8523413684433464967302),(1435,1139544860908806301),(1437,1134975283938926647),(1439,1540278906819895321),(1440,132505983983792),(1441,139104060244156),(1442,1666466567536140370),(1443,1053900590612209687),(1444,42041297796418856933272514776873041942),(1445,13651113095330674655303),(1447,837769598262911122),(1449,127008761372838),(1451,7626953570371634206016490371997718),(1452,32947139632030936394186758),(1453,623997044324487282064853745838),(1454,8523413693779313803398),(1455,990463861641951598581708914770),(1457,120960977551387),(1459,10552235715936553009183),(1460,544759813427198308464242081834),(1462,74962293205216308182843485),(1464,3039579),(1466,8855274911783164182555),(1467,916113412467674390415538610231),(1468,13909362977973501091862),(1469,1425515),(1472,132506655146185),(1474,1666456664415027250),(1476,11437499272096421175334),(1479,103375185313602399407587400),(1482,1085494518957662409),(1484,8523377665534265466995),(1485,5801348568476083368658189708288032),(1486,1121523315976626377),(1489,777500097263769101223275757627),(1490,8117553798412569755763),(1491,1044962120432017577),(1493,1139534962686836850),(1494,1139535513248047272),(1496,1058466873409265803),(1497,47833453682713),(1498,127558852731046),(1499,986406529988247702),(1500,1085496717980950733),(1502,1117010919316668566),(1503,1499182),(1505,4612208486017848016928),(1506,8670956108524597166144),(1507,1288061931101593622),(1508,127008760782983),(1509,981903480452620403),(1510,14905428604010761609222),(1512,127008761258150),(1513,1139539913039519931),(1514,96718677547955175890878481),(1516,414348759984717846),(1517,1396214294534086678),(1518,9298240006262598221958),(1520,1139534963089514610),(1522,121510196109427),(1523,1121528813870399654),(1524,1053941280395296874),(1525,981851245260775511),(1526,8855153307995283177584),(1527,1414224295265525810),(1528,12987070844371237863453),(1529,1000285777286429109445917474850),(1530,4464634533977860276256),(1531,8633940996796946661425),(1532,563009331008897053),(1533,8560329705972183711912),(1534,23624097824),(1536,1121523315238314134),(1537,75264524669136513131020501),(1538,12765664862997775466522),(1539,134705946779861),(1540,26296202859679909463449614),(1542,9298280541962477576307),(1543,86867391995934),(1544,309521584070553915114050027549),(1547,1085494518957662385),(1551,9335169526508390031475),(1552,1139539913106604205),(1553,1139543211641249949),(1554,11806479192865622130720),(1555,810742502202261534),(1556,864790096045736000),(1557,11806479192865622065184),(1558,9187564043226314375342),(1560,1139547610493149365),(1561,1139539913509396685),(1562,1139547609688113333),(1563,837701420219359255),(1566,25569230880),(1567,1139539913106366621),(1568,1058473471284396146),(1569,9335174030110903435433),(1570,7084346957107501006992),(1572,9335169526511208620205),(1573,1139539913509134509),(1574,1139539913509036205),(1577,136354072313945),(1578,131954281152545),(1579,12885172255),(1580,981886983817895994),(1583,616566985867709920896671506464),(1586,7969961829223347151006),(1587,10551785325185745502233),(1588,1139547610493157490),(1590,14564376787),(1591,8043618171432042995739),(1592,120410079993883),(1593,66196141946249932333359162),(1595,8892141388779454971934),(1598,1085496717980590253),(1599,8523364152535352983654),(1600,9187537021625127215218),(1601,1058472919582482546),(1603,1121528814205984944),(1604,1585405621929959456),(1606,10551803340134145040398),(1607,75264155639667351533183090),(1609,10604478497),(1610,12618482721376321060879),(1611,128658296782878),(1612,981883686357368922),(1613,21542666272),(1614,1085494518957334697),(1617,1121523315976298665),(1618,1139544862318485692),(1620,131951998918686),(1621,9150566947541339070491),(1622,1139539913106628796),(1623,126456051449903),(1624,131953609588783),(1625,128655074705455),(1626,120406858768467),(1629,10604380193),(1630,9298240006267967209642),(1632,1116991675178483832),(1633,1058472370631721099),(1634,136351924822074),(1636,37783138130469271665631246),(1637,1116958681976791063),(1641,124806650757288),(1643,9150404784419448447030),(1644,626472622171607639805522198643),(1645,68312278770055771986509938),(1646,1080990369574109323),(1647,990912328974811250),(1648,103367622207080622914215958),(1649,1139547609687761010),(1650,1544798451580813362),(1651,1139531664151781490),(1652,1040418382992457758),(1653,11437499272096421175318),(1654,1121521114201645228),(1655,1035908187906162735),(1656,15705358383),(1658,75264524642109965081100456),(1659,3039519),(1661,11437373169657520111647),(1662,138555109113945),(1664,11806208974138932191257),(1665,1135043456009175133),(1667,1035914782559445025),(1668,121510330515570),(1669,138552827412569),(1670,1053900592759693335),(1671,129207382007955),(1672,9335137998015349260457),(1674,21140045856),(1675,8670987648568281907338),(1676,104581233684353502224728123),(1678,981884780364947479),(1679,1058472916428152946),(1681,1121530463808970936),(1682,69823841881953629843480690),(1685,9298140900131283918875),(1686,9150666051479267893398),(1687,708167595791243854139286085654),(1688,1022435325195247754),(1690,1117024664487215319),(1691,1080980472493310064),(1692,837705268711596087),(1694,1058470170803527819),(1696,1116994966531817529),(1697,5111761497232619485844655166455838),(1698,8670987639219748421766),(1699,131955757547609),(1700,117660227149882),(1701,2398328957001978265617),(1702,11843327641718031310870),(1703,138554170458236),(1705,128658297012282),(1706,128658296766492),(1707,128658297274458),(1709,1117012560395837527),(1712,131956831895610),(1716,129207313866835),(1717,1117024663345430617),(1718,136354877866097),(1719,1117010367815032890),(1720,1117012562409136157),(1721,981871590654828571),(1722,193519952322577),(1723,136355549855864),(1724,136352328237113),(1725,12886196257),(1726,105565598990369),(1727,1040455773166362759),(1728,118761685377159),(1729,16108011703),(1730,9150670557278186627245),(1731,27649605664),(1733,1116998271308333089),(1734,27808651527885493341773846),(1735,1139531116342124698),(1737,9150449851754554531870),(1738,128658297061440),(1739,1053968766440915078),(1740,15705358510),(1741,15435915288),(1742,15705358519),(1743,126456319918127),(1744,1425511),(1745,15703859224),(1746,138553901154351),(1747,131957100298294),(1748,76473450479738993235148974),(1749,37783396492987540009615392),(1750,126456722620463),(1751,86441553675610017862246425),(1752,981890282486972449),(1753,309521584070553927759105056800),(1754,1053921484755968033),(1755,131948911796255),(1756,9335137963375833579550),(1757,128655746220065),(1758,571996609764109550677863374870),(1759,27918041120),(1760,1581102),(1763,8670960626972396986483),(1764,11879669806),(1765,105564860842038),(1766,138554573111420),(1767,9335110967620351402099),(1768,16926990787607296603275286),(1769,1139543212648112304),(1771,96718677800160054364004384),(1773,131957100331066),(1774,11807033199941621514272),(1775,1080925486911315991),(1777,37781330205429360616488985),(1779,1139543212648104124),(1780,8782716688776668839248514517295126),(1781,864726316518465559),(1783,8117553800061971415155),(1784,1302631),(1785,1098993768202395762),(1786,15200680102428179562528),(1787,128655745876015),(1789,1080925487582617655),(1790,1040451924875460755),(1791,284753715308100463677694885914),(1792,544971292194054161),(1793,1040450273393491991),(1794,131956831944768),(1795,138553901154417),(1796,16108011679),(1797,1950076232918024206),(1798,284753715308032908034016804895),(1799,8486322015906839584791),(1800,11621840609843316252698),(1801,864791189852258327),(1802,1558366973212639306),(1803,131953140301878),(1804,11437499272096353927190),(1806,626470506329994825829929623750),(1807,1499249),(1808,27506087995559712257204238),(1810,12765664863547799822362),(1811,15705358495),(1812,131956831666206),(1813,5801351036498143792124092439855135),(1816,96723216018987997093879839),(1817,981890277923299383),(1819,9335137998015349252265),(1820,8855148809891133005857),(1822,1121528813870227632),(1824,28991750176),(1825,1932094823784398922),(1826,9597673518),(1827,136355146301553),(1828,7890565457472423925014783756255249),(1830,9335151500564605853842),(1831,5030513006902465600555706632060960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20be109821713d1 0x1e1c06c8a1f191a 0x4144d687651016 0x3dc07f88211c72) (w 0x15c53e48318022 0x14bc0e486fd05de 0x237409a84a50a72 0x3642aa84ab076a)) (q (w 0x3fc3c380f70136 0x1fcc082880b04b6 0x2372255c4cb1b06 0x297c26487b30796) (w 0x26c04c80930e96 0x18a44b485408e97 0x210a2a0c7790c5a 0x123c4978aaf0e96))) (q (q (w 0x12ac09a855511ba 0x26c06c8d830fe6 0x12ae07b80ff0f0e 0x221c41089ad0d0d) (w 0x3dc08286ed066e 0xbb2314c3410fe6 0x222418785e50a3e 0x19ac4b486750c52)) (q (w 0x1fcc557862d113a 0x16441a088430b2a 0x347c43e89ab1026 0x26c04c809301b2) (w 0x41440580ff0f0e 0x18a625580f70eca 0x2aba376c3411055 0x210c12d80bb1416)))) (q (q (q (w 0x20c419a8dfd0fe6 0x24c06c86ed0022 0x41440580ff0f0e 0x3dc09a86290956) (w 0x6c404640ff81fe 0x19f430a835306a2 0xb140a084c0811b 0x123c2288465110e)) (q (w 0x12ae0a08786826b 0x10b401c813501a5 0x1e1c3a485910b2a 0x28fc28880bf012a) (w 0x34e20580ff0912 0x4d651083451355 0x208451083371355 0x1994472867d10ca))) (q (q (w 0x4d43c345118d6e 0x1d246a384bb0a22 0x102c07f8489091e 0x1fcc06988431016) (w 0x25a457f859081a7 0x2a643f3862d04aa 0x315209ac30f0176 0xce441045118672)) (q (w 0x1bb628880d28c53 0x34c37684ab0e91 0x12ae46489e481a7 0x944376c34114e5) (w 0xcf453940d381a6 0x34c47c840b0b26 0x1722069c0050012 0x1d22128cabd119a))))) (q (q (q (q (w 0x55c314481385a2 0xf8425e872300f2 0x2fba0abc009000a 0x1b7c29a830f0c2a) (w 0x16143b28a931112 0x130c31880390086 0x202c0048d1702ae 0x10041f5848f01a6)) (q (w 0x55e07f847d084a 0x26aa187c33b1015 0x130c18846299442 0x345c0fd83eb02ae) (w 0x244d58d0f1442 0x34c405825b01fe 0x4f46a38abe82af 0xfac39188430e92))) (q (q (w 0x210c1a287870176 0x4f620086b5080e 0x2862188c47d0849 0xe041be843f0742) (w 0x122c1d68039071e 0x15544d1868b0622 0x1643a18603098a 0x1c8c09e805700b6)) (q (w 0x34c3da80810d6a 0x1e1c05d840107d6 0x101c42180ff068a 0x202a09ece17009a) (w 0xd043f9825b067a 0x26aa09ec0d3027a 0x2400280790e86 0xc4619f813d01fe)))) (q (q (q (w 0xc4618884010d69 0xd0c3f981571135 0x1d0c03c8311027a 0x3fc00480051356) (w 0x4f620086b5027a 0xd140abc0ff0c52 0x2ac09f89668623 0x20843a4813f857a)) (q (w 0xc443c3880b01a6 0x3fc09e8d8f1112 0x20a2069c157066e 0xc44069874916ea) (w 0xcf40ab8e1702ae 0x3fc09e8a211356 0x2f1c49d854481a7 0x4f66a687ae81ff))) (q (q (w 0x12ea0abc0bf0015 0x10c20a4c8e70292 0xa342ca84030142 0x11ac52282c5149a) (w 0x123c17b833f110e 0x242f684bb1112 0x1ab40a486e910a6 0x2cd41bd880d12b6)) (q (w 0x1fcc3a48843000a 0x34c0ab8d470686 0x226c4d58a730a22 0xaf450a40a1868a) (w 0x2cfc410825b0d3e 0x1fcc3e483391016 0xfb43a48343067e 0x34c42980a11086)))))) (q (q (q (q (q (w 0xaf455a801e8293 0xaf40a8428d84b6 0x12544948c2482a3 0x2d741f58b8485ef) (w 0x2082188c89b153a 0x1c8c19c867d02a2 0x226c18887a50dbe 0x202c12d83450022)) (q (w 0x2fc1a187f3067e 0x1d2400280a10292 0x1f3418485aa8143 0x1f346f141499016) (w 0xc2418741519016 0x2efa187c3351042 0x133c1cc43119316 0xdf63c380110f22))) (q (q (w 0xe8640587cd1665 0x11ae4bd84f118d1 0x2bf223ec1471315 0xc3c444446b88d6) (w 0x18542d082ea861f 0x2f0c55186b70832 0x222418784950bda 0x170c19d880b10ee)) (q (w 0xa4406988530102 0xcd4410814704d6 0x114420480a10f0e 0xd044d5430f8d92) (w 0x2ef46c18a770833 0x102406086c9061e 0x172c1c886e28183 0x221c1668a4d0da6)))) (q (q (q (w 0x12ec31788b510c6 0x137444e86ad0bda 0xaca187c1471086 0x25ec04b8ced08d6) (w 0xb1c187887719c6 0x123c444833b1016 0x19d435684bb0bda 0x210c6a384dd113a)) (q (w 0x20840a387490182 0x34c429833504d6 0x1f1a04bc0a10f0e 0x202c175853704aa) (w 0x177c59b830108a2 0x125444485a7069a 0x19ac429848f11ce 0x30631789550c5a))) (q (q (w 0x1ab40608d470975 0x3064218aaf113a 0x25c3f980d31b6e 0x2b02163c0a10f0e) (w 0x20840a3830f8176 0x504187446b8fe6 0x210c1638d6b0e92 0x25c3f980a10f0e)) (q (w 0x1e1c6ef8ac0858f 0x36dc04b87f30142 0x133e45380a10f0e 0x1d2444481410c95) (w 0x1124052809510ee 0x2843c3885308a2 0x133c06982c70812 0xca418f8820812b))))) (q (q (q (q (w 0x123c444834d0602 0x1d9435684bb0bda 0x2ac0918871113a 0x133c04a87490282) (w 0x34c42980970fe6 0x204ac0a10f0e 0x1343054001809a 0xb1e026860c812f)) (q (w 0x1a12194c04d06d5 0x134452436b809a 0x13760268600899f 0x235a155c04d0555) (w 0x13424d44f1809a 0x14460268a508937 0x3aa0adc04d02b5 0x13400940eb809a))) (q (q (w 0x14de02685888027 0x3922031c04d00c5 0x1343994545809a 0x162617f889a809b) (w 0x16864d58a730a5d 0x2f6a064c0090191 0x165435b85910cca 0x35408784ba8b57)) (q (w 0x18bc44e86230d5a 0xaf4055831f18ce 0x76c008410f828e 0x1aec69280710f0e) (w 0x104454e840907f6 0x1c435d46019a5a 0x182e17085148c07 0x152306c10d18dd)))) (q (q (q (w 0x2401440558242 0xfe0be803e8053 0xbce17f82f31539 0x5e40e282710565) (w 0x226c0cf87bb082a 0xcec06981430682 0x20bc092419f90a6 0x3ec71c89ad143e)) (q (w 0x103c008878701b2 0xcd441083410686 0x1aec1db833b1016 0x67e42980d3033e) (w 0x26b410086b50e45 0x36419a88210f0e 0x18fc2af83410022 0xd0c1ff80fb066a))) (q (q (w 0x69c1a080110676 0x287c64641c587fe 0x1d82138c0db060e 0x9c46cf44158aca) (w 0x18fc6d687d9082a 0xffc0d342718022 0x188e1db848d082b 0x1092314c3311041)) (q (w 0x2adc44d464b876e 0x12b432580711356 0xdb41db848b0c46 0x1c40ee82708d0b) (w 0xcec19a8057008e 0xedc31186850c96 0xf442d041dd8686 0x188c0ee80390682))))))) (q (q (q (q (q (q (w 0xedc245848d07fe 0x1141db889883bb 0xf2c0d9427183ba 0xcec0e283430012) (w 0x136a1e8c1dd01f6 0x34242648cc3055a 0x1141e88039144e 0x2407d81b304e2)) (q (w 0xd0c19d81dd038a 0xe43768a26855b 0x3ec0d982710796 0x7141a1833b0012) (w 0x80440f41b383ba 0x158c1e8c7850e42 0xd0400881b307c6 0x12c41ab82ad0fa6))) (q (q (w 0x3ec0e2863f04e2 0xd0c0ee80d90096 0x6ce19a83b70676 0x7161a08b7b1011) (w 0x19ec4928771097d 0x207c5188db517aa 0x343428a41dd866a 0xcd440f83090e1e)) (q (w 0x2a741fc81a684e3 0x1e1438780a504e2 0x207c18481dd00de 0xf8c19a83871106) (w 0x7141db83410022 0x7745bd872083bb 0xef20eec34107c6 0xe1417f81a7083e)))) (q (q (q (w 0x9c452181dc84e3 0x1e320eecd9d0366 0xab641387290402 0xef63898bf90e11) (w 0x136e3fd8bf90eb1 0x8043ba8bf90ea1 0x14ec15683bd09b6 0x1b441ab81370022)) (q (w 0x103c06c80fb0682 0xd0c26582711486 0x241f181dd044a 0x4de0d98335076e) (w 0x1c8a0eec1011951 0x77406c82010abe 0x28c4085819e83bb 0x159443a89ab143e))) (q (q (w 0x11c42af880b0f0e 0x36409b81b3076e 0xd040088101008a 0x4dc314833506ae) (w 0xcd4080863f066a 0x1d9432487228217 0x32a42af88211016 0x1bc03880111126)) (q (w 0xcd409b805700ca 0x2012085c10b0c96 0xedc2d8836d06fe 0x84482871c833f) (w 0xedc004840f033e 0x4dc08580fb0366 0x2414021410b8676 0x103c246848b0042))))) (q (q (q (q (w 0x42c0d983b70012 0xdfc1cf8446826f 0x20820cfcbe50086 0xc040ee82718abe) (w 0x1bf40d386b51686 0x12141fc863f1132 0x6cc19a83b7033e 0x3ec008810b0686)) (q (w 0xf420cfc137008a 0xf8c31f81dd96f6 0xacc27a85b71552 0x12041808281050e) (w 0x441a183350bee 0x108c46d80fb01b2 0x8439883d9174a 0xcec0cf810b090a))) (q (q (w 0x4dc02283b70366 0x67c44c8042833f 0x42c1db8137008a 0x2bb42fc410b8682) (w 0x10c1fc86fd141e 0x3ec19e88990962 0x28c4085804b066e 0x4de0388003076e)) (q (w 0x69c1fc803d0cc1 0x132c1128cdd192e 0x12c19b863f01b2 0x40403883b71462) (w 0x15d4113419f81f6 0x5e40be81a50ab2 0x12dc29a8d0904de 0x337c31a83cb0992)))) (q (q (q (w 0x12c07d8137033e 0x28c419e80090006 0x10940858071076e 0x369a09bc071076e) (w 0x175c15a8ddb12ea 0x67e00e8a13083e 0x376c6d3825b06bd 0xac15a82270452)) (q (w 0x65c2168ae70bae 0x240cf8661091e 0x3ec1ab804b01b2 0x65c647402b820e) (w 0x263a0cfc3ff0cc2 0xae080819f0056 0x69605d890f155d 0x12141f5898f1b4e))) (q (q (w 0x226401580390796 0x42c00e8a6b06f6 0xc038813713ba 0x40431f80d9076e) (w 0x16fa015c33701f6 0x67c3c084851bde 0x2774535802b034e 0xedc0018071026e)) (q (w 0xaa46f780ec8057 0xf3446d84fe833f 0x12c4021819f02f6 0xedc03888990056) (w 0xae19b8101026e 0x67e1ad852b1521 0x18fc1db8a6b06f6 0x4dc00e802b0202)))))) (q (q (q (q (q (w 0xae19b80fb0216 0x1ecc60385d3033d 0x14d427783cd0dfa 0xcdc31f802b044a) (w 0x277400e8a6b06f6 0x3ec02583b700e2 0x4dc08580030202 0x263c05d8da68057)) (q (w 0x67e2ad8762826f 0xedc038802b0849 0x20246eb88808057 0x1c644187f1103e) (w 0x1d8c12d804904e9 0x220c3f888090f0a 0x19465d41b396f6 0x33c213ac64b00de))) (q (q (w 0xac00884cb044a 0x122c0fd83b713fe 0xac6cc4287876e 0xdec2d28cb28553) (w 0xac00882a905f6 0x7413a864b00ae 0xa1c004840f0216 0xedc246848b07d6)) (q (w 0x192c037802b0fb2 0xedc1438009081e 0xedc42a848c80df 0xaa6497859884eb) (w 0x11c3e982751135 0xa1c004840f00de 0x11e1db802b0c96 0xf8c56d803d0fb1)))) (q (q (q (w 0x3424137817d1366 0x1bf466f8405094a 0x89429a8cc30996 0xac08583b70012) (w 0x11407d804b01b2 0x33c40238101020e 0x324a037c02b0022 0x5f6023810101f6)) (q (w 0x1854508897912f9 0x2fe43c642758dbe 0x9d42c283eb0962 0x89429a84c30a76) (w 0x442b1825b0f0a 0x226402580d90056 0xedc085877302fa 0x1dd407d8751008a))) (q (q (w 0x1f6402381070202 0x89602381010056 0xac37e81a70b41 0x9d60238045076e) (w 0x1fc444181350ec5 0x158c40441358ac6 0x19842478135050f 0x4413a83ff0962)) (q (w 0x226408380fb0056 0x42c0228a31003a 0xedc3e9822502fa 0x4d603780470096) (w 0xfac0d28b7b0fe1 0x226406c802b0962 0x8940be83d906f6 0xedc0378a31003a))))) (q (q (q (q (w 0x9d6023810b008a 0x9d44d583e30365 0x40408380fb0056 0x42c023813502fa) (w 0x6ce2478bd8826b 0x2ec0d283eb11ba 0x5f41ec837b01b2 0x42c518801d044a)) (q (w 0x11c02283b7026a 0x53c658404580de 0x1d543f08bf90ff2 0x4d429a853b008a) (w 0x12c07d810702fa 0x42c0158011008e 0x16dc678402b876e 0x343c6a240458022))) (q (q (w 0x29b4015816d0056 0x1be2028488808f 0x196207dc2bf16ad 0x1cfa083c1b103d2) (w 0xf0a085c74f023e 0xdc17540c7818e 0x14a41a9403785d2 0xaf405583a0826b)) (q (w 0x19ac29282ee82fb 0x14520d8c62d01de 0x1d22112c0a50822 0x32d425d417d82fa) (w 0x19ec4ad89250876 0x1c3433142758cea 0x2ac0a0829b055b 0xbee0a0870c8567)))) (q (q (q (w 0x39c249857d1545 0x195426e832904c2 0x107404f861f0c42 0x3541cb8015010a) (w 0x5613b814101ae 0xa7400a86271c81 0x1bc433186710b96 0x50405582b305f6)) (q (w 0xce465d401588c2 0x13743034085911a 0x3561da8046813f 0x35e1a283371af5) (w 0x157c65d83e30f0d 0xce413bc01104c3 0x2082159c14101ae 0x157c0aa82b307c6))) (q (q (w 0x54a0aac0d70022 0x35c13b81550672 0xfb42fd40d78282 0x55626184c715d2) (w 0x2c8a042c0d70109 0x35c4464277898e 0x91612287868567 0xcf63fd81470ee9)) (q (w 0xd7e3c68147104d 0x1a6a1b6ccd303f9 0x24e47124397892a 0x7cc04643b785da) (w 0x77e0ef89d283e7 0x278a03dc07b05fd 0x16021dec48f0bf2 0x2ac55c43cd89c2)))))))) (q (q (q (q (q (q (q (w 0x107612d82c507a3 0x108e508890d0d0d 0x120619583790b71 0x12de40b80e90ff5) (w 0x136e20380f71441 0x1d12151c4630545 0x2dec2b287470ca2 0x35c32644e18022)) (q (w 0x111436640d78672 0x13d62638bfa888b 0x160227fc3370fb1 0x37ca058c0b10436) (w 0x5ac30d421b8812 0x2dc44ef440982da 0x3dc243447788ee 0x114417f4529880e))) (q (q (w 0x35e06b82b28aeb 0x16422bec4210071 0x422d0c3fb0b52 0xdfc01c45a580da) (w 0x5d60ba84088b63 0xd0c0b68b5d19dd 0x237a204c3450022 0x30c1e145b98a92)) (q (w 0xba033c40900ce 0xbe03380bf00d6 0x16240ac819700a5 0xbe1a2802f07c6) (w 0x14e11883e310f9 0x19e22684d9089d 0xe00183890fa9 0x36ec3a381410fb5)))) (q (q (q (w 0x127c29b84be80d7 0x166400c829e817f 0x30e05d889d128a 0x50625d85ab17e9) (w 0x49a0acc0af1521 0x34943c280ab152a 0xf143778057098a 0xe1441e845108c6)) (q (w 0xcd43f8806b05fe 0x4467883370e8e 0x23945cd4231866e 0x1adc1bd8a870672) (w 0x2b8c2d48427083e 0xccc0d383b31522 0xb4c5ad84c507c6 0x4403589ab19e2))) (q (q (w 0x21040578771066e 0xcd43f887470462 0xd1623086fa8463 0xa7410c89070fb5) (w 0x1ac1a2889d128a 0x220416283370022 0xcd43f887470462 0xf0e2cb84c0868b)) (q (w 0x1fc41a280ab0fb5 0x1a1a1a2c747066a 0x165433e85f70602 0x102625f88c30d6e) (w 0x127e03582ad19d5 0x10a26cc5971185 0x177c4c385898a1a 0x23ac67b8b768b57))))) (q (q (q (q (w 0x17ee46780108ba7 0x13a60d284e903d5 0x4a30dc01f10ad 0x39433e88e50c4e) (w 0xece1d98ac10d6e 0x187e40b84b715b9 0x22ea310c9270bd9 0x18bc1bd88b50ffe)) (q (w 0x2b407488a912b2 0x1dd408680148c47 0x1f843cb8803064e 0x192e0748ac08c7f) (w 0xb143f487e10ee6 0x22d427185ca8c9b 0x188c31786d30fde 0x1f843b988a901d2))) (q (q (w 0x2782311c64d0fd2 0x1e0c0ac84e309da 0x193431f864b1246 0x3e20acc01d0c46) (w 0x2d2c03e44e388d6 0x12541f685970556 0x17b435689bd12b6 0x255407d843a80fb)) (q (w 0x204207dc8b50c22 0x36321cbc801072e 0x4a311c3ed092a 0x189c15e8a7901ce) (w 0x1e5c401867d11ca 0x29c434f87e10ff6 0x4a313c0ad003e 0x39431286130cea)))) (q (q (q (w 0x33ac55c8663128a 0x1fa440082bd04b6 0x189c3d3884b102e 0x2a943b94013815a) (w 0x64404b86448c4b 0xd2e1a583ce8323 0x1ac41a443cf99d6 0x19d406184f08c4f)) (q (w 0x96c1d48c2b026a 0x123c36246458612 0x1fa43c982ab00fa 0x186a32ac4570a36) (w 0xb5430dc95501f6 0x13459742d592aa 0x2ec1f680e910d6 0x25946ad845708aa))) (q (q (w 0x19543fb46598c16 0x375c3cf88588cab 0xb5442b88170cf2 0xb5630580bb14e2) (w 0x199430a83cf1855 0x23345c443cf8cfa 0x3862305c5010b96 0x34c35d46618176)) (q (w 0x2f0c184879a8d0b 0x1a2e22b859700fa 0xac43c580bb0c45 0x35aa362c96508ae) (w 0x1e1a364c4571ada 0x1ddc3c58d930466 0x1b8e411862c8da3 0x2202376c0bb14e1)))))) (q (q (q (q (q (w 0x1fc2377c8790ac2 0x325c70780bb0ac2 0x207c47688088df7 0x204238ec8510fe2) (w 0x1cc642c87f911d6 0x1da4399c4570c95 0xafc09c47918176 0x1f1e3f4875f10ae)) (q (w 0x1ab20cfc19f0ec9 0x23aa0a0c1410eba 0x1d7624a84ab8956 0x220a3eacc9b1bad) (w 0x32923edc8890ab6 0x27922d7c5af0656 0x115c3ea47ff9236 0x201626e80828fab))) (q (q (w 0x7dc2dd817904a5 0x150c60f8417194a 0xd4c2968cc083ef 0x7dc180832b065a) (w 0x308c5078cd284a7 0x223c1848a10882f 0x108a296c8250fee 0x10743a345bb8612)) (q (w 0x1f8c20e87389047 0x20ae00a87369053 0x33f43a780ab1581 0x2c2228cda905f) (w 0x37442288849030a 0x1452222c4c71582 0x20c605280bb0016 0x3a4418858b0889)))) (q (q (q (w 0xb340434445857e 0x20de42b873f18a6 0x1b7a41fc5750a29 0x15fc11488418f6e) (w 0x105c2ca83011a22 0x316450085f9082f 0x1fec6b782ab091e 0x150c28d84df0f2e)) (q (w 0x210e28a83ed0986 0x23cc46c89cf143d 0xf74259484981d2 0x32942fc8709085a) (w 0x27a4180830703ee 0x2124109821700ba 0x10b607480110a86 0x10b4412861f0e71))) (q (q (w 0x7e428a83ed1086 0x2a5a259c34119b2 0xbfc228861f81d2 0x1261f180488e13) (w 0x1c261c2819b0e12 0x220422b80490c3d 0x1c2428a834116f6 0x12ce25984c5038a)) (q (w 0xde208bc1171735 0x7dc2fc821f14fe 0x186a10fc54302ca 0x1e7c05d867905ba) (w 0x14543fd880f0fc2 0x123c61f875485bb 0x195415589ed08da 0x7ac0b1825b12ca))))) (q (q (q (q (w 0x38dc31d86890306 0x146c2b484df0416 0x115c16a416387da 0x58c21687e3104a) (w 0x145416e83ed03f2 0x2c020b1c4b303f2 0xe1422882dd986e 0x10b63f0880f05fe)) (q (w 0x145405d8d6f09e5 0x186e009873689e7 0x10b428a83ed09e5 0x12cc3fd87e10e32) (w 0x2b02279c163098a 0x283a31dc4511996 0xb42b886cf1682 0x2d4c592808b0a16))) (q (q (w 0x15c626282ff182e 0x23b412d80bb0361 0x3a441287f71102 0xc145f941b187da) (w 0x137404b80830d96 0x1adc02c867d0107 0x187c1f183490e22 0x1fac3c980b30172)) (q (w 0x195622b86ed14e2 0x1f8c344c4570dd9 0x15c428a81b10caa 0x58e259816309e6) (w 0x114424a8d410981 0xc8a0d8c80f05fe 0x145439b8d411566 0x203c2cb81210362)))) (q (q (q (w 0x6c60b187fb1022 0xc8e4128311111d 0x12ce1f185d1152d 0x3a41a080111316) (w 0x1c52279c2ff08a2 0x7b441384e707c6 0x13ce17f845109e6 0x1d3a2b8c4b30021)) (q (w 0x145456e87390622 0x220a279c0e909e6 0xe1c2e8c81f0622 0x6c427983228d97) (w 0x15c112432382c6 0x184c47988a911d6 0x3a43fb852d0cde 0x1d3c2dd8738844b))) (q (q (w 0x13ce17f808b083a 0x19543f185d3104d 0x3a411284f30a2a 0x58e0b183230362) (w 0x6c61fd8adf13e5 0x8966118ce719a5 0x1812191c50b174d 0x2482279cc2319ce)) (q (w 0x1d5c551887107d6 0xc8c279805518b2 0xbfc2288753070a 0x1c2a78a0e8647) (w 0x2634016842d19a6 0xc8c1a387e10e32 0xbfc1c28753073e 0x379a191c1630242))))))) (q (q (q (q (q (q (w 0x131c5c0842d9b52 0x442b1880909e7 0x12bc0d3450b8682 0x12bc6b78408895f) (w 0x1c6419387e1101e 0x203c191850b0fc2 0xc8e0b181210ff6 0x2904003820714ad)) (q (w 0x10b2003c3db034e 0xd04279420787be 0xde42b18116864f 0x45e00880e90242) (w 0x45c2fb830103b9 0xf7c1f181a70b5a 0xc8c1a0801101d2 0x45e0b183270242))) (q (q (w 0x1d4c1cf898d000d 0x2eaa003c2ff070a 0x13ec347822d04ce 0x131c71b8c7d0bd6) (w 0xc1c3c841dd800e 0x29ec335852505da 0x3a447580bb0c5a 0x1adc11a808c84cf)) (q (w 0x115c4b0442d8a4a 0x13ce44087f10ec6 0x99e13384970f21 0x26644f2842d1541) (w 0x1c443aa8497060e 0x99c3f587f712ca 0x99e28a84f30a2a 0x16440e389651189)))) (q (q (q (w 0x24373866f0176 0x12c02082ed0f86 0xf5c11381c903ca 0x13340ca898d06f6) (w 0xd742f9868f0602 0x99c25784811846 0x3a41ef81a70b5a 0x1c28a83e30646)) (q (w 0x45c090834703ba 0x1ab41a4404182c6 0x2094025c8eb113a 0x1c28a80410fc6) (w 0x4841918117068e 0x320c1b6404182c6 0x131c00483b904c6 0xe0428488ba822f))) (q (q (w 0x8b41358a630072 0xda43c482ff022e 0x45e2638ac70c3a 0x17b20cac163038a) (w 0x1b2c0ca41dd9ade 0x6560b18041022e 0x200c22884b51055 0x20443f087190f2e)) (q (w 0x2a72131c7fb101e 0x11440d383fb08ce 0xbfc13180e905fe 0x98e0ca804102c6) (w 0x2af452381b50c11 0x199445a831306aa 0x2244071859f0cfa 0xc3c5fa86b70d62))))) (q (q (q (q (w 0x14546b781dd092a 0x1c6440787971006 0x58c3fd88110fc2 0x1fe20dac1950082) (w 0x1a3a0eec88f088a 0x69c20180a7193a 0x31f42f584fb045a 0xc3c3fc40a7898e)) (q (w 0x147435742678562 0x3a44b284950bda 0x209c3ae88248647 0xc8c3f8442d8fc6) (w 0xc8c05d89da8647 0x99e07482670612 0xc8e05d84571581 0x29c13387e3104a))) (q (q (w 0x98c28a81b501d2 0x29e0ca804102c6 0x776216898b03b9 0x6d40ee82671bed) (w 0x29c00882630a2a 0x1060ca804102c6 0x1314428819b16f5 0x1eda053c38503f2)) (q (w 0x1c6c18086b7045e 0xf7c1f18de70692 0x440b1c857102e 0x66e5bd8850832b) (w 0x29c28a8341032a 0xd040cd40a78082 0x1040538327032b 0x20041848836814f)))) (q (q (q (w 0x45c0ca419b90b2 0x10440b80a70336 0xb545f58514814f 0x1fa442b880103f2) (w 0x182a08bc041014e 0x2d4c5928451030a 0xd2442b419585fe 0x145455e8663124a)) (q (w 0xafc08b84c5032a 0x1fa412d881710ae 0x45e0208801014e 0x259c04385751071) (w 0x200408b88590612 0x215c05387e9057e 0x2a4208bc041102e 0x32644c6837b1ab6))) (q (q (w 0x20e43e384af19ce 0xb41a380070a2a 0x1fa440b88010242 0x1e08b8041014e) (w 0x145208bcbfd05fd 0x19ec49281170faa 0x1fa400388591bae 0x200440b8857014e)) (q (w 0xf8c47040078082 0x5f43f94007800e 0xbfc6b74041800e 0x387c40540a788a2) (w 0x15c54b4117800e 0x28c41dc8d308337 0x387c44341b58822 0x8be6b5861e83bb)))))) (q (q (q (q (q (w 0x4841a0889506f9 0x107c35a426381d2 0x7c417f8385089e 0x19602b8065045e) (w 0x6e20dac1b51a69 0xe4c1c889810596 0xc0c602898502e2 0x25c26e84cf060a)) (q (w 0x124c05989e91212 0x86402f80610922 0xaac5388213042e 0x14546b5822f07da) (w 0x26ac5bd8065036a 0x218c13183410022 0x17e07484df0f6a 0x114422b82ff0a29))) (q (q (w 0x77470f805e80c3 0x214a02fc117000e 0x17e003805f1c3e 0x1c6411940418082) (w 0x1962032c0a7101e 0xfb437681eb039e 0x45e3fb825b0a2a 0x1fdc08b863b05fd)) (q (w 0x3a42af855b09be 0x6d602f804100ca 0x124c49a89091809 0x1ab402d80590166) (w 0xd2430f8a710556 0x22c17f851512ca 0x137c15f82890f26 0x8ca0dcc06501d2)))) (q (q (q (w 0x1c441b881cf907e 0x145422b8d7483e3 0x249445480a50822 0x19d433d8057113a) (w 0x7c411e83550732 0x6e603280e90372 0x104404580a51665 0x91c28a41f185fe)) (q (w 0x6e403687cf03e2 0x4403280e9036a 0x17c020855f0ab6 0xdc415f81ce8083) (w 0x10442b88530fd2 0x10662b805f000e 0x1fec25b83311051 0x10441288211af6))) (q (q (w 0x2202020c0070242 0x1b4c3a4405f870e 0x28c41ec851506f6 0x187435d83b913ee) (w 0x1f3420c8095098e 0x6d602080071c3e 0xc20880c90eb5 0x194405400380da)) (q (w 0x35aa032c1b5000e 0x20c4010864b0016 0x1c04a87f31646 0x3a402084c7036a) (w 0x6d43e7406d80ca 0x1c9c1ee80388193 0x95411e8bd114c6 0x374455c8355030a))))) (q (q (q (q (w 0x22a444e86750192 0x6d426387f71062 0x1b403280e90082 0x73e4b282328373) (w 0x95462088b50931 0x23ac38281850c5e 0x131c0e788311ba2 0x34d4064851501d2)) (q (w 0x131c032806d0372 0x1960da8041000e 0x1b603280071bb5 0x26a405280750c01) (w 0xe1422880030c96 0x76c008812105fe 0x14546b5846a8193 0x6d402080070192))) (q (q (w 0x1b603680e900ca 0xbfc22887cf0465 0x6e615f8da68193 0x14540dc8371039d) (w 0x1c0368e470192 0x180a032c065036a 0xdc428a406d80ea 0x215c42984c71a6a)) (q (w 0x6d403287e9108e 0x18a4032c041000e 0x1ccc28a40c9800e 0x10426388311a6a) (w 0x1c41287fb102e 0x10603280c90fc6 0x2084020855b103d 0x1e62b800700ca)))) (q (q (q (w 0x126a020c49b0979 0x10743a44065858e 0x19ec49283488193 0x103c0028078836b) (w 0x1c9c10080d90e86 0x4401583b50242 0xc24299834107c6 0x6e6407814f111e)) (q (w 0x11c3dd850107e9 0xd5c6d541cf876a 0x165c0e7848f06ea 0x3641a08570839f) (w 0x7c60a783b50c62 0x4941a082130021 0x36c2478b15125e 0x20440f8876b0dae))) (q (q (w 0x53c28a8457039e 0xf7c01581210a66 0x6e600381b9076a 0x772081c0570205) (w 0x40c45841dd8372 0x34c342840f03e3 0x115c2af802b076a 0x440ee807b0a2a)) (q (w 0x1ee00381b90682 0x3640a78e110a59 0x2ec07f87690c62 0x1fdc299825b0a2a) (w 0xed41ef807b101e 0x18bc5b341b9800e 0x145405d80fb15de 0xed405387e10a66))))))))) (q (q (q (q (q (q (q (q (w 0xafc06c870483bb 0xd5c3fc863104b6 0x22443fc422f8612 0x8be11784571b56) (w 0x190c023848f0086 0xed41ef85330a2a 0x11c0f8848a848f 0x14541178457091e)) (q (w 0x7741238533029e 0x1c1da83df00f6 0x15c15441b98372 0x3fc3b48375052e) (w 0x123c0fd85150176 0x96c5628643008e 0xed440787f7110e 0x3ee05d80fa83bb))) (q (q (w 0x1d5464682f50085 0x1fcc2b587f9095a 0x1ac447280fb0fc2 0x145422b89e50d6e) (w 0x76a0f8c48f03f6 0x190c008822f8abe 0x7741da81f1008e 0x1ee003807b0372)) (q (w 0x16dc27d886702d1 0xac03d84c70fa6 0x73a03dc007076a 0x53c28a882708ae) (w 0x2094314853307be 0x4842de807b000e 0x347c3ce41b980f6 0x2f142db84250c86)))) (q (q (q (w 0xed401581b9098e 0x9da03dc00700f6 0x131c52983ff1a3e 0x4846bd807a8373) (w 0x7761ba804680f7 0x1920f8c9e5101d 0x59a032c85f0f62 0x18740158b530fbe)) (q (w 0x22c15f8194848f 0x2e40ad426385fe 0x25041098125024e 0xa2616683aa84cf) (w 0x99a163c6b70691 0x23941a883550606 0xd0400882c70cfa 0x91c28a81c50512))) (q (q (w 0x217a0e2c05f098a 0xe1c3d84267870e 0x223a0e2c267038a 0x29425c8d7912ce) (w 0x59c6fe8407055e 0xac5ca8b531afe 0x10040d342678fee 0x1af2144c0f71b1e)) (q (w 0xac262828909f6 0x25c5e68660855f 0x19d407289450186 0x30e12d8353026a) (w 0x1c9a163c6b70979 0x8d611a82cd87c6 0x239435680bf058d 0x181c11f8545113a))))) (q (q (q (q (w 0x21ac2b482350c1e 0xaec44780bb0f7a 0x30a11ac7f7056e 0xaec11a813501c2) (w 0x223c18487f70f7a 0x1da4157888f12ce 0x99c28a80bb01fe 0x1fdc2b18b7b04b6)) (q (w 0x131426f880f1102 0x8d6003807b038a 0x2832133c38505b9 0x1a1c0f885c90602) (w 0x37a433c86b10de6 0x99c28a80bb01f6 0xac262834f03ca 0x6ac05f41f1814e))) (q (q (w 0xd54133851519f6 0x1bc433e8665124a 0x21c2e484c10de6 0x2dec0f888110b2e) (w 0x202405387e10e32 0x71426288030f2e 0x21e11a800700f6 0x1d5414484fb0f29)) (q (w 0x6ae01584c5060e 0x25c5e380171919 0x7340e9889d02e2 0x36c1a989e90cea) (w 0xd44028062802f 0x2f1c64682ed0172 0x1adc33e88e50c2a 0xa243aa80db0692)))) (q (q (q (w 0x1fac01587950102 0x6ac27d82bf0f26 0xafc3f8856316f6 0x71404382630a2a) (w 0x1c03d84c5046a 0x115c05d849e8103 0x6d41a840978fe2 0x131413185150356)) (q (w 0x3ee07d86268357 0x98c28a84570356 0x20404b8b7b098a 0x71404382630a2a) (w 0x1ec2628235000e 0x1c0e287ce8103 0x3ec3fc41ab80f6 0x6ac07dc457074e))) (q (q (w 0x21c13185150102 0x1ec0e284c5046a 0x156c4434081800e 0x156c34240879102) (w 0x13ec04382bf012e 0x34d46ed89ab0a2a 0x13140e280811b4e 0x35ec003802b00f6)) (q (w 0x158c0f640818242 0x35e40ca41ab903e 0x2b020cac7e3104a 0x71605d845701b6) (w 0x209c2cb8d7904a1 0x115c0e287590512 0x13ec3ce81950a2a 0x6ac3f1825b16f6)))))) (q (q (q (q (q (w 0x1fec003802b098a 0x20403d881f104a 0x207c44281211af6 0x2a72040c07b0102) (w 0xac20282471a62 0x17e03d805e832b 0x716183831f0e99 0x114406d810f0e99)) (q (w 0x263411241ed85fe 0x38c20f8c4ad068e 0x123c25d86b70cfa 0x364560422588a2) (w 0xc24112806f046b 0x7b43b481f1111e 0x10142288a9d014a 0x48431a82ff070a))) (q (q (w 0x7b63fb8007101e 0x1a4c29b83f7157d 0x14440b8860f00b6 0x5c250849d047e) (w 0x24bc15d81cd03a6 0x1de42b1825904ae 0xc1c07f8bc70272 0x263200bc0bb01b6)) (q (w 0x1acc66086bd0712 0x17fc2568ce7068e 0x3643bc41cd8056 0xffc11384890392) (w 0xe2427e81a70aee 0x1acc35e8075033a 0xc245bd83df06ea 0x5c3b481cd111e)))) (q (q (q (w 0x15a40f685150176 0x1ef443584710242 0x1fdc03d8881101e 0x17c04380070056) (w 0x20403d81211b16 0xc1c18f874680bf 0x124093408781b6 0x34341a486b711ca)) (q (w 0x145403d834116f6 0x17c0408007032a 0x65403d8418832b 0x39320cac1211af6) (w 0x129c57b85ad0132 0xf7c02183db034e 0x147c0f94099800e 0x27943ff8a5d0d6e))) (q (q (w 0xa0c13741cd8612 0xfd43b785950862 0x13f401c850107fe 0xe240ce83df078a) (w 0x1d54359879500ea 0x2dec0e6848f0946 0x25943fc808b0a2a 0x3f43f087eb0fe2)) (q (w 0x114411a41cd8056 0x1ba0e9c0a505fe 0x101454e81d3032e 0x5044f241ed85fe) (w 0xc3a0a0c0bb08ae 0x12220f8c48901b2 0xc3c06c81f3882a 0x14540a0848f08ae))))) (q (q (q (q (w 0x2640e682bf03da 0x20402f819500f6 0x197414e4099800e 0x2ed424781850976) (w 0x2940e9839d00de 0x101422882bf153a 0x369a037c2ff01fa 0x7360ca809900f6)) (q (w 0x376c3ea84090fb5 0x73415f8141091e 0x1ec037851508ae 0x1c040805f032a) (w 0xf8c55d405f8132 0x17e0a3805e80df 0x26602f807b0355 0x656003808103d9))) (q (q (w 0x23945e380910eb1 0x7c424789e50d6e 0x145422b80bb082a 0x2042ad8821032a) (w 0x1ec40f88250ff6 0x1c02f80990fc6 0x156c1f18244800f 0x17c40f80071576)) (q (w 0x3362003c07b0242 0x11e202fc4cb0682 0x206400805518b2 0x24d4040810d1055) (w 0x1f8438c879f0cea 0x200c3cb880f00be 0x245c1da83a51002 0x4b2048c0070996)))) (q (q (q (w 0x387204cc497060e 0x2f2c01c837907a6 0xda40bf8917076a 0x195428a410d8996) (w 0x1fa404c8755021a 0xe944fc81c90fee 0x17c2658917076a 0x215c04c876880bf)) (q (w 0xbbc46886750f3e 0xf4c225410d80aa 0x48c23d80a507d6 0x14543378613163e) (w 0x7240748dff05de 0xda40bf83a513f2 0x4b612d84cb122e 0x4b442b821d02c9))) (q (q (w 0x24402f825b021a 0x245c0e483a5076a 0x1c2658cd913f2 0x17c0038d5280bf) (w 0x43600386ee8123 0x92402f80071b39 0x208a0cac05f000e 0x3a420e8d9b01d2)) (q (w 0x17c003810d1aae 0x69a0cac091032a 0x208c0d5c0d914b2 0x92415f80970a2a) (w 0x1b6429182ee812f 0x117c26841cd8cd6 0x1bac1aa85c90b8e 0x17dc2ca81cd0cee))))))) (q (q (q (q (q (q (w 0xc0c1828995095a 0xafc12d84230602 0x2d220e6c5610f5a 0x12b41f580bb08ae) (w 0x6ac4d28d8f0a2a 0x25c2b081cd01b2 0x1141a08249057e 0x15a400384cb0242)) (q (w 0x17c0488195021a 0x17c0038d6080bf 0x56c42586068123 0xff401c409781d2) (w 0x20545e584490cd2 0x3a4064410d9136 0x1144086419589ae 0x145405281950466))) (q (q (w 0x96c15f86891572 0x226c2f58341146a 0x132c55684d701d2 0x17c00380911aee) (w 0x43611e87dc8123 0xdec28a8d6b1189 0xa5c4fa89cb0962 0xac069806d0d76)) (q (w 0x18542194195876a 0x1b40ca82970d3e 0x228c11941ab81a6 0x96c15f81ab0aba) (w 0x358444d8341146a 0x1c04884cb1aee 0x2abc28a409180be 0x17c04885548357)))) (q (q (q (w 0x56c303405f800e 0x25a4419811e8123 0x19d433b88d1126a 0x3454296415b8612) (w 0x215c2d180e90682 0x31c42f441cd901e 0x19dc468896905da 0x3640d541d38cea)) (q (w 0x123c023848b00a2 0x234430986f90bd2 0xd043fb834b0cde 0x7240e98c251856) (w 0xed429785390a76 0x15941848011039a 0x21ac43c880f111e 0x6ae28d80070996))) (q (q (w 0x1ac445a86a10b8d 0x12542f1853b097a 0x1f2c24a8229187a 0x165c24a83410e32) (w 0x73640385650022 0xac26d80510f31 0x17846b4843a83a7 0x14546b780bb1c9e)) (q (w 0x1d5a0f8c7190fc2 0x1440e98c731822 0xed41a087e103e2 0x159400881cd1002) (w 0x1c40888070b2e 0x1d3a0e6c05f0356 0x441a087f9083a 0x1c43d8d2b0aca))))) (q (q (q (q (w 0x7c60e6805f0356 0xddc28a868b106d 0xc6184851b0062 0x7a448182cb02c1) (w 0x56c4e287eb006a 0x211435c85bb0d4e 0xc242cb80e9092a 0x19d42728930843b)) (q (w 0x1fa415f8dd701be 0x8961848597109e 0x89410ec98b0439 0x146c00381f10062) (w 0xc60e6805f0356 0x28841ab80d90845 0x1440b4840709b6 0xac15f80fb0a2a))) (q (q (w 0x3641b1864e81f7 0x1794381861505da 0x3ec3fc8cd70612 0x14e429d83410392) (w 0x2ee402283b50a5e 0x132c0d581cd0062 0x360a018c05f000e 0x87426b40fb800e)) (q (w 0x14f40038d7701f6 0x1c2658d611b9a 0xc6018851b00be 0x17e003805f1a9e) (w 0x3ee00380310ddd 0xe5405b87d700c9 0x271433b80e501c2 0x16ec06f83a712ce)))) (q (q (q (w 0x92412d82bf1bae 0xc2407d85971b3a 0x1c0188d5300be 0x17e29d89c28063) (w 0x372a032c3411469 0x33641da8817025a 0x1c2658d95122e 0x381401888270ff6)) (q (w 0x1d6206fc0070062 0x12dc06d83b506c6 0x365470287fb01b2 0x2d6207dc031000e) (w 0x2a7c2f180b7006a 0x1be4091812505de 0x26f44728615163e 0xd624a86df0dba))) (q (q (w 0x2a7c01d82c302c1 0x185449a8b8905de 0xc2c35b86ad0cca 0x125412d825d061a) (w 0xd42c084eb097a 0x1f8c12d847707e2 0x20643cd84950682 0x442b085970ff6)) (q (w 0x178a01ac81d0aca 0xbbc24788d10df2 0xd043f1825b16d2 0x14e429781c90a76) (w 0x3ec01a8817076a 0x37c2cb87fb0996 0x15940088d95104a 0xc60038031103a)))))) (q (q (q (q (q (w 0x48a01acb0306a1 0x1e7c33a889d186e 0x43c00a403b8fc2 0x1e5c4018737198a) (w 0x2c9c0d340b7901e 0x114454b40df8992 0x33a07dc0571b02 0x37c1ed817f0362)) (q (w 0x5fc4168038821f 0x37c03383db06fe 0x20e02c8082825b 0x12c20d5c8150021) (w 0x120c31641b18762 0x41a0e6c3091152 0xbb46128c2b0112 0x22743358675023e))) (q (q (w 0x22607483090c5a 0x49402b80c70381 0x3a443581cd0112 0x226148880f10ae) (w 0x31e26a84d30bc9 0x16bc0b282430c09 0x152083c3410fc2 0xd0401d8107029e)) (q (w 0x358440780311892 0x201c2b280111aa6 0x200c415403b800e 0x441a087e10f2e) (w 0x183440788070aca 0x1d43cc41079002 0xac51087430816 0x446a980d9020e)))) (q (q (q (w 0x1f82083c8070aca 0xd0438c8107016e 0xc440385650022 0x165410d40b7800e) (w 0x42463981c1938a 0x47438b805106ae 0x7361da802b1022 0x4840e683230a29)) (q (w 0x1c6408380b71002 0x4401d83410fc2 0x201c6b08d530aca 0xee0188007101e) (w 0x2de05280570259 0xde4083c5ad1401 0x7361218dd3034e 0x1fda0f8c5af1982))) (q (q (w 0x53c42b80e9038a 0xd046c281f10ed2 0x35dc37785650022 0x27920e2c879111e) (w 0x287c35683011286 0xf8c38f41f1913a 0x145407481f103a2 0x15940878543109e)) (q (w 0x360c1a0801119e2 0x125c0198dbe821f 0x43c6bc41d1860e 0x7c600380310076) (w 0x16bc0b282431931 0x876074805514ea 0x74638881d10ea9 0x2de09180b70249))))) (q (q (q (q (w 0x19d41a8858706a9 0x7c410e80b7113a 0xc401d810f01be 0x2b4a05bc0071892) (w 0x1fa40e885af039a 0xf8c28d820b057e 0x1e4c0418710839b 0x2ec05980b90cfa)) (q (w 0x2b0454b86b709aa 0x73422b83491186 0xec087821d07c6 0x14540038c490062) (w 0x1bec3994083816e 0x2dc28a80831aae 0xc401d810f0242 0x43c0908347000e))) (q (q (w 0x20e00380310076 0x2de477855d1329 0x19c4f9895f0b61 0xbb402b82550392) (w 0x2274468812505d6 0xd441b08675014a 0xea42b786e4839b 0x7c642d87ad10ea)) (q (w 0x1c8c22f86f7127d 0x1ad425f84910926 0xd540f8855d097a 0x227445a86750d5a) (w 0x32b20f8c2bf0c5e 0x19c1bf803906f2 0x48c09280a500ae 0x2dc2aa835d03e2)))) (q (q (q (w 0x7341808303060a 0x28d415f80e90aaa 0x1b241b884e280cf 0x71409080670a2a) (w 0x3a40038a350062 0x43c04184d70076 0x1c018803b038a 0x1fe4695882e80cf)) (q (w 0x21ec2b280110682 0x9d2033c00700ce 0xfac120408381b2 0x339c5a485c904de) (w 0x123c6aa86f30d66 0x115c0a081391bd2 0x18d415f85150df6 0x13240908d9d0492))) (q (q (w 0x13240228c4903ca 0xec0e2802b029e 0x2de0188067000e 0x256c0ca837100c9) (w 0x1b5428a83490d5a 0x71405b889b0aaa 0xc403380070076 0x2de3a5810880cb)) (q (w 0xac090811d0e2e 0x1a1c1728aae821f 0x19941a087f9057e 0xd2435b867d11ca) (w 0x2224008810f0a2a 0x21ec6a7855d0aca 0x1c0e2806700ca 0x23c2032c03b0062)))))))) (q (q (q (q (q (w 0x22424187f70cee 0xec0328309000e 0x1d32033c8570062 0xc24241862d14f2) (w 0x19c28a885701d2 0x19e01d80650062 0x1fa424a84831b7d 0x102044c309057e)) (q (w 0x1394278803508be 0x2274093829d00b6 0x19ec4928675128a 0x309433b8969018e) (w 0xf8c38d8d1d0612 0x120c3f487a7109e 0xc240448c250cee 0xd468e8360806b))) (q (q (w 0x22461286770906 0x4403383410612 0x1c01d80651536 0x19da01ac0310242) (w 0xd0451a8dd70906 0x19454d80110612 0x35dc26b81210076 0xd60188007006a)) (q (w 0x1d0c20580750d79 0x2da020c02b1442 0x19e0158121023a 0x7a42f4860f017d) (w 0x1ab429a8c2b0a76 0xadc0e489690cea 0x1de4316889d0576 0x145405d8aaf06c2)))) (q (q (q (w 0x3641a087f700ce 0x15941da80110082 0x21ac3de88790dde 0x20c1b040418612) (w 0x1d602b874280cf 0x8b415f848f0381 0x1c5c02880fd19be 0x2bba041c3b50056)) (q (w 0xbb2044c12301b2 0x195c0f4800101ca 0x2cc05c825f11f6 0x1854615800d0112) (w 0xd2435b867d11ca 0xb243f5879312ca 0x146c18482cb057e 0x6d46124001876a))) (q (q (w 0xd0404185150002 0xd402083090416 0x1c018803b00ca 0x104c06c82008003) (w 0xed41f183df0e3e 0xc2400080110aca 0x1c01d8065006a 0x115c37d80668003)) (q (w 0x18d46eb82bf0a2a 0x42648d9d0492 0xc2400381210082 0xc401a803b00ca) (w 0x1443a58bdc8003 0x24941a485150e2e 0xd0451a8dd70cf6 0xc403285dd0076))))) (q (q (q (q (w 0xac6bb85551136 0x601a80070002 0x29439c84611581 0x209425b8025025a) (w 0x360008031000e 0x1f8c006804b0a29 0x1fec2b280110682 0x205c003881d104a)) (q (w 0x276a006c001104e 0xd043f180259bd6 0x20743fd85650022 0x4003800d102e) (w 0x365400080071c0a 0x1e72006c0070002 0x28c60389dd0436 0x2f143a183b50056))) (q (q (w 0xfac0d287e2806b 0x343c46e85150236 0x69c35a864119be 0x27d406c837b006a) (w 0x48401583b50e86 0x1c0008031178a 0x1c0008d95001a 0x484683400198ae)) (q (w 0xaec11d8354801b 0x16e409d85de8063 0xee0c685aa806b 0x321a020c4651819) (w 0xc2415a859500be 0x1fe452486970152 0xfac575404b8116 0x13f422380a5030a)))) (q (w 0x17e28683831802 0x152c2eb81130f1d 0x265c52c83f90862 0x10c01c81330b66) (w 0x2ce6198b9d00cb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,579425761895389503612182053009),(3,1117019714067316767),(5,1058472920454709362),(6,1035883993750577183),(7,657604719695413264),(8,1425454),(9,36225357568351563639451569706118668313),(10,20106601902529836385319151595296096281),(11,10414448153371271224838439786769940970523383291933),(14,14362787926),(15,12618090910408166268950),(16,1728663),(18,475406757375044666953547644959),(19,1058472920454586482),(20,106113476518027),(21,1794187),(22,139104395567159),(23,118208171581585),(24,11806425149669825126432),(25,567608602161276513951392656056229189337105),(26,9335174026811630346354),(27,1414163272303001611),(28,14228750536),(29,9335174024612539981938),(30,8154429269950375125018),(31,8117400657879807271056),(32,9298280541962410467443),(33,139103053766856),(34,1035952173807517870),(35,1058466873409618054),(36,1085496164733935631),(37,41875732783973080379444531103772622880),(38,1747451637243011144),(39,16108011567),(40,1058466323385147527),(41,8633729306720517627951),(42,981886983817388059),(47,616563963000163946005651013687),(48,127006076248153),(49,13903901385238838151036934),(50,42041886268587288869232917222859997370),(51,53339715396476692565238625656933441558),(53,15704342561),(54,1080960127635415152),(55,132504037343265),(56,6490995069910369124448569723273248),(58,129207314366479),(61,9150643533478849101855),(62,2535600816706494298560097637646368),(63,1121530463137489065),(64,104580127014836858540998687),(65,22655962938327235055481165543272972361773244448800),(66,1179681),(67,70726071449965848208597021),(68,708167898612742388566385221654),(69,14564114486),(70,71946777714161043026866710741162213408),(71,1139544860841803964),(72,2028387053007461865898507810070534),(74,1080944732324888602),(75,4421711386238358975924283461820422),(76,3357640723525651480605),(79,247603725516224686323537100806),(80,131952066846832),(81,581898015011903361951812608114),(83,1117019713663868986),(84,9187564043225642967215),(88,276895188119542529707702894009510433681369394770706466),(89,42041886268590916015644663581161029818),(95,123323420671525002588905504),(96,41377089686916921811170006811160076314),(97,86062534449152447851824828839845156601116689093091346),(98,131953878057007),(100,4868077921126657614109582341431322),(101,76171477279255118197964914),(102,16174809121),(103,16174973132),(104,1121516168412733555),(105,131956093378672),(106,129207382007942),(107,33),(111,9335137997465526657138),(117,14942272559708702466054),(118,9335174030109896605854),(119,27506087995559712257204246),(120,1139547608681250930),(122,707150362641645626),(124,131951999467550),(125,7932744040661003788314),(127,2398342469450127876118),(129,698136563229655071),(131,9335137998014611366002),(133,777502515040927716826748805144),(134,508957339790278673),(136,127006882013353),(138,1044962122311000233),(139,185595547247970299060228542903490760356664652327026719),(140,139104933028081),(142,8892389109851388878962),(143,94905288935630121780789279),(149,76171514199764863985320051),(150,76473450457214945166737522),(152,1139547609419415733),(153,9335174027361318961352),(154,284745856294081232413839851546),(155,8855491097759551512599),(156,26296534919090934823247901),(157,136903762043084),(158,284745856257174233466464870422),(159,37783174906860529969782809),(161,16711606407),(162,8671010155020405497970),(164,594277112176903336191989309471),(165,1139547610090717298),(166,126450682830881),(167,139104396075227),(168,4868318102953192130084776423186457),(169,12886081569),(170,4766938253766190357717882698653718),(171,8671010164365583343730),(172,21468236370836890776054145883736311190898688073750),(173,794795288396242611798003900447),(176,262473513392659557448776220682),(177,42041866001037801465948845914758438944),(178,5132046387853694033956232042569760),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,1085496717511073962),(184,14905419600110310195234),(185,95117554827398),(186,9298275986130812846194),(189,76473745650166570851860680),(190,4868318102952823195203302232162335),(191,1139543212648243404),(192,1121520566324584562),(193,194620672491619),(200,252553672137058329290067755014),(201,1302574),(203,1810649),(205,644063127373340698),(207,131957100085276),(208,127008022577175),(209,9664208929),(210,26297162157928485549760538),(211,1974484),(213,118207567421486),(215,224307486441571),(216,9335110967620082966728),(217,995313111915511830),(218,176479737143328),(220,71032915284526946693070962),(221,75264524664630714949877934),(225,1393949039022681677936019624959045249339228186),(227,3514711),(231,23021271439979847018216264801579726970014325735456),(232,247751485985290460980488118819149406535706),(233,71032472544639935008972858),(234,2332739577330310879197648960995359),(236,1085496717980688557),(237,614090801749844775826272550943),(238,8670956114025980862598),(239,1062978719373975691),(240,160949132097927575430135726094),(241,837765199746654346),(245,2332739577330310856679650824142879),(246,8523382168577357643807),(247,623997044324473749823011897524),(249,1085488471173447794),(250,14228750535),(251,5132063720829809632165550032658547),(252,1139543212648358103),(253,15503958231),(254,1058470170803470504),(255,1139547610627752038),(257,136354877866031),(258,96716463893623736394522639),(259,9335137998015013798062),(260,71636972226331059042861204),(262,6369444173129812637842476311650351),(271,23112760260770772661238221772779503024629979996192),(272,126458199326809),(279,74962256072953258880270367),(280,136904902713450),(292,128658296979510),(293,9335174000970690699378),(294,8080493645739030790198),(295,9335174030106943537182),(297,29232854128485828233783320460177899056432838877216),(304,86864572981278),(306,102816485367922),(308,34760011924705551143452694),(309,100617327632498),(310,284755831075917288663650066470),(311,837769598330101906),(312,131954280759343),(315,71032915243979706371031154),(317,114859759342597481028821024),(318,846816880043695580120248672326),(322,139102986346675),(323,128655343173679),(325,4422025862299828705672540457263126),(326,2332702436106670095721047907311638),(327,1058466322378612893),(330,4125806661722910743014263376384913609589063714),(331,129207314751630),(337,1121514519010951282),(338,1139547610761887925),(339,61356343022191452939870230),(340,3394592752968856231950),(341,2332739578539273610330769465819168),(342,20871577632),(344,1135043459901522009),(345,1572897),(348,123617129618052973334986786),(352,139104932995288),(358,136355616063504),(359,2028399433919380983149711151349784),(360,2398324453952576544793),(361,139104932995265),(363,9335174026812368273522),(364,1121528811319795827),(367,11806208971939372072977),(369,24898142240),(371,950361788171845811),(377,8523377664980147126387),(379,4612095881731566403616),(380,9187577556224219463794),(381,235851149991961),(382,1139547611298889960),(383,15503917271),(391,3247018800379179819034),(392,55312968343251016309014559),(397,1139539913509339336),(398,864738961506164759),(400,12618284562992717029406),(402,1666451723256750181),(404,1805998431794724936),(407,1062978719843885228),(414,864793393640194081),(418,15705055338),(420,193522167373856),(422,1139547609687883890),(427,1135012671697158205),(428,2398324455051618361358),(429,117659959279639),(431,1135012669817847841),(432,19647258430245742634549270),(433,1085487920276807834),(434,94909347827387610566189106),(435,990912328974901402),(436,132506923581645),(437,1824012830304206920),(438,1058456975187476648),(442,121510733349021),(444,139103053611165),(459,5111707018196643132216373019934742),(464,39881261899389527615064919489227513878),(465,9335174019114646044786),(467,309521584070535900715809177632),(468,123616834470152191827386402),(473,136127570041059605016476238961535510323222),(475,284754017687187867269845041178),(478,8707845090874372104222),(479,136904701657289),(481,37783396492987540009582624),(482,13758939278),(483,37783396492985339039973405),(486,111829918476949987696984103),(487,589389831027239135962893374267281216110614),(488,16926990841650492131721241),(490,2398324453952106733582),(499,75264524664630714949877933),(505,8338910223695174844530),(509,118211795902578),(513,117112149532786),(514,120410953375858),(516,626464155262989642046372241440),(517,120410684416114),(519,8080637785666051260531),(521,120410080870554),(523,1551068840138166533254669449387408707064089491974581133344),(529,299616248522722925113529073690),(532,215421213946507966182945185807),(539,76473745654662473360932978),(543,26297162157928486757777430),(545,98968060395688),(557,9335137998014611202205),(558,75264524660127112369651826),(566,819754099772031030),(567,136354006196424),(569,9335174029561348718773),(574,4612095881731566329887),(575,7708093146764150929878369727389722),(597,299609298158612430018610200607),(599,139104395960477),(600,1139531116342493384),(601,623994622155652312844783050778),(603,8043645209524696244251),(608,4464634533977927385120),(610,15705333875),(611,129208120270962),(612,15705358563),(613,15436898419),(619,131956832157786),(620,4612231017210124369952),(624,968373987120660504),(627,37782289566727782803955729),(628,10505725098022843752266862011004689251791003705370),(632,15089702383366206349318),(634,71032952232041246404968562),(637,127008761045127),(639,106113476214814),(641,284753715345052498620337020950),(642,931039717331005828323848421453),(649,1531950),(650,14362820694),(651,131954348638238),(652,1117024664621220008),(654,126035128862779262621941786),(660,8117553798961654112403),(661,16643727447),(665,1085496718316495063),(667,1837523629521952844),(670,1135039063265132763),(672,26217079568659766978847567880934142224057002803217),(678,1058458625931321514),(681,4462635250374772020400477166534800),(682,16108044518),(683,9298244509318241452204),(684,1135039063399170220),(691,129207314342035),(694,4612194975766842581024),(697,127008157278374),(700,1121520566727778418),(701,38386042735230309766337391595998986354),(702,121510196510920),(708,9335174025712856965339),(709,309512515282083774287235506198),(710,1040449724912812182),(711,134155586650226),(712,134154512908402),(713,124258908258418),(716,10551929453568162258958),(717,562982392370028573),(720,1121514519010885746),(721,1135043460169924701),(722,9731956782),(723,139104933027954),(724,136905641074802),(727,9335137998011993661554),(731,1058470171944370350),(732,9335174026811630264434),(734,9150449851754555007040),(735,76171514199764863649734771),(736,98967590625448),(742,10670751777),(743,8671010166566418759794),(744,5111746634093797832068130436022303),(749,1139547611097555148),(751,1139547609688113266),(755,1711436585662898236),(757,129207784300683),(758,1585335794418778144),(759,136904768463029),(760,75264635322574959376261330),(765,1121523314097201198),(770,837768498281513018),(775,15089887040847405711394),(776,3449143),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,1040450825364340878),(781,36225357568351563639451569707863506975),(783,3357703770620087754766),(784,37782289566731082144350240),(785,309519769796358256334014242838),(786,30908242691770971038228546022875070486),(788,131954281734208),(789,12618090910408098897945),(792,986399382491603098),(793,9187523502581048852648),(795,277331515939561726010775109666),(796,14794739135668052885538),(798,1765472633694765102),(799,36225803781362845562769507873139916825),(800,1080985420160958606),(801,127007150432391),(802,37361029557394780168056576227783341733437218488351),(803,3187043),(804,19647221500728248306376718),(806,36225235863983168081589208440209874966),(807,9298145413631751454874),(808,8671010164367127068786),(809,9335174029561080512725),(813,129207314743450),(816,93695994163116321102151711),(818,3547447),(819,4243161012903637942294),(820,1080990364205138054),(821,3416379),(824,1693419988129865753),(825,8154447287109207785622),(830,3547457),(831,9187518998432336453766),(832,193522435842080),(833,3219811),(834,1080984316354281584),(835,11806461178467179749408),(836,299616249482075214136364761119),(837,3894532165485191338377676878995488),(840,71335294236808805858263178),(842,126454441230369),(843,1121530463808970968),(844,63145470000320874737934851022581620768),(845,34760011924706101771370518),(846,532513),(849,616562451916671906465533198450),(853,711649014735487006),(857,990912325082046578),(858,1736849),(861,1080944184179867760),(865,127558852329607),(866,343045836265061616675712007246171899125792),(870,1058472919313989746),(871,98967590600871),(872,614090802119094960404421672990),(874,1139539913039601778),(875,66499000662538279307149450),(876,3416435),(877,3449203),(881,3200501320853966764643850474150350518963355670),(886,284753715345052498620269723679),(890,15704399896),(891,11806208971389213605905),(893,8634112154476527411223),(894,130306356625550),(895,8523413693779313803432),(896,37782289566731082144284704),(898,26296202859679909463449626),(902,28790423584),(903,2398346971400487747601),(907,1058466323384975474),(908,9150449853955188408377),(910,5801348568476304855708754510536735),(914,1974477),(920,5801393134317497750423480742182943),(925,4888642616121915793419812939579507),(926,1121528814138777714),(929,129207314366606),(947,15772262570),(952,128657222615129),(960,9298280541963484373107),(970,819735405792378934),(972,837749804301860922),(974,864771402066083904),(975,792358098593123057195991621664),(976,9187564043223227007144),(977,1121528813870096557),(978,1040449722094108817),(980,16108044312),(981,126454440779806),(983,11806208973589243494429),(985,129207314882764),(988,9335174015815440072885),(989,127558852468871),(991,9187582049927437025394),(994,100059182383134),(996,1080963973643952151),(998,8855419042361449373723),(1000,4612095881731566338080),(1004,95668115750942),(1005,138554573144188),(1010,76171477279255116050219122),(1011,37781108803955435071840278),(1014,1581163),(1018,1121528813870301368),(1022,76171514199737919440044079),(1030,1540278906014588953),(1033,72539681540314476992315423),(1037,15435423768),(1048,71032915135853724371771415),(1050,1085496718316478578),(1052,8043744286519219970071),(1053,8670987640871700512906),(1054,136904701567180),(1056,1670871199909281824),(1057,189339732056234169641573471392369667052373440117293088),(1059,131957100593242),(1062,136905372786903),(1076,8458391237142673787398800298926106),(1080,409875946682949654),(1081,8357145113593232685493246939848736),(1083,1139547609016713330),(1093,131957100380224),(1097,1080969473349263407),(1101,16108011694),(1102,3383583),(1103,5111736738430579021288643240517664),(1104,284752808613717738307371589657),(1105,136354877718617),(1108,10551947470165694996502),(1109,1646737),(1111,6420237140058287759494),(1112,71032472414028946530689139),(1114,3449209),(1117,1058473471284658290),(1119,37782916774043986778521632),(1120,544986136809275417),(1122,1540347076943732806),(1123,8486484160886587252763),(1124,2892063),(1128,3383611),(1130,981902926334189683),(1132,27808651527870649867649038),(1133,1139531116610953331),(1134,129207382008018),(1135,1139547610761887858),(1138,3547423),(1141,86441553801713007995387935),(1146,10551947473466041819150),(1148,842271545871089778),(1150,11437526296992653131814),(1151,11806479192865622130736),(1152,74959267578856266007511130),(1154,14430052502),(1155,1288059732078305294),(1163,1139543212648317130),(1164,1134975280180830263),(1167,126456790499358),(1169,1058472916629209118),(1170,3514721),(1173,414366903805804573),(1175,19260997664),(1178,3383643),(1179,284752505349182113926925770781),(1180,2842939),(1181,2580767),(1182,1135012669683376192),(1184,117269494144196338226946082),(1186,3383607),(1188,2629943),(1189,1445686270402805782),(1191,2810167),(1192,1292563883072208918),(1194,3449175),(1196,26599578080260235488083990),(1197,3383639),(1199,139103993176234),(1202,1117010367546597430),(1203,309519768837001462063827255318),(1204,3416445),(1206,1139547609419415666),(1208,981902925864427635),(1213,1139547610090455154),(1215,136350045773854),(1219,1139547610493419634),(1221,37782289463144991374442527),(1223,131957100101662),(1224,8486484121853924925523),(1230,1139547609218121885),(1231,1400667868462891030),(1232,1058470171004756141),(1236,1080983220869267598),(1237,16108044462),(1241,138554573168812),(1242,16107872400),(1246,3383667),(1247,3039553),(1248,616566985867709920896671514656),(1250,37783211921949166198521888),(1251,792356585258722879859044245536),(1258,986399381619105906),(1259,9298275992726473170974),(1260,9150639008432972570679),(1261,4612095878431219376150),(1263,13651153631026661179442),(1265,1135026963468754974),(1267,136343804387383),(1269,126453501255696),(1270,3357703783266283421725),(1272,37783211994004011390222378),(1273,1139528917520367730),(1274,129207314727054),(1277,1666466560019808306),(1278,124259378307186),(1280,1139544862318485724),(1281,11584821018158558404634),(1282,7084369466306188484638),(1287,139104060407989),(1288,11585073225236054728730),(1290,1950089428668399638),(1291,1589803657770450986),(1293,139104597278893),(1294,6715006694484389126170),(1296,129207314825370),(1297,1040455769877454919),(1303,9298280537014675341427),(1306,131956831862838),(1312,16980320444),(1315,13872496536164938293303),(1316,1121528813870317752),(1317,1035883993079472151),(1322,26296534905579585715617823),(1328,15827824379233628250182),(1329,124259109585010),(1331,136905573990569),(1332,6715263390866586460175),(1335,921139219441970303187357958226),(1336,284753715345052498618726211606),(1337,131956630470770),(1338,8043618185727237677083),(1341,27808651491856696322809878),(1343,15503794342),(1344,1099007517198532722),(1346,1121511768218574962),(1350,9335137998015349399721),(1354,19260964896),(1355,396334361475235854),(1357,569518310358178036727345963040),(1358,127008023134358),(1363,12214255649),(1364,9335151511563212128460),(1365,1139544860908757149),(1366,139103993348301),(1367,10551929453568162258970),(1368,106115086336030),(1369,963872585442344983),(1372,16926990841650492131721238),(1373,105563720646689),(1374,11437373169657520209951),(1375,26599578134303431016497166),(1377,1053900591283511351),(1383,75264524660127114651353202),(1384,1581169),(1393,9187564043225643262066),(1395,9298280537015010918515),(1396,111829881506892948957519927),(1397,5050894460773731803735194545209366),(1400,32040297801453765893636102),(1403,1139531116543623282),(1404,1121523315976364201),(1405,1121520564311597170),(1412,1035883993750773815),(1413,1058466873409683661),(1415,19647073926779507122053142),(1416,9298244509318241558704),(1419,1135035763588415581),(1421,98416425255046),(1423,3514715),(1426,127558852821207),(1431,27808651527870649867649046),(1434,8523413684433464967302),(1437,1134975283938926647),(1439,1540278906819895321),(1442,1666466567536140370),(1443,1053900590612209687),(1447,837769598262911122),(1449,127008761372838),(1453,623997044324487282064853745838),(1455,990463861641951598581708914770),(1457,120960977551387),(1462,74962293205216308182843485),(1468,13909362977973501091862),(1469,1425515),(1476,11437499272096421175334),(1479,103375185313602399407587400),(1484,8523377665534265466995),(1489,777500097263769101223275757627),(1490,8117553798412569755763),(1493,1139534962686836850),(1494,1139535513248047272),(1496,1058466873409265803),(1497,47833453682713),(1499,986406529988247702),(1500,1085496717980950733),(1503,1499182),(1505,4612208486017848016928),(1507,1288061931101593622),(1508,127008760782983),(1512,127008761258150),(1513,1139539913039519931),(1516,414348759984717846),(1518,9298240006262598221958),(1520,1139534963089514610),(1523,1121528813870399654),(1524,1053941280395296874),(1526,8855153307995283177584),(1528,12987070844371237863453),(1530,4464634533977860276256),(1531,8633940996796946661425),(1533,8560329705972183711912),(1537,75264524669136513131020501),(1540,26296202859679909463449614),(1542,9298280541962477576307),(1543,86867391995934),(1552,1139539913106604205),(1554,11806479192865622130720),(1555,810742502202261534),(1556,864790096045736000),(1557,11806479192865622065184),(1558,9187564043226314375342),(1560,1139547610493149365),(1561,1139539913509396685),(1562,1139547609688113333),(1567,1139539913106366621),(1568,1058473471284396146),(1569,9335174030110903435433),(1570,7084346957107501006992),(1573,1139539913509134509),(1574,1139539913509036205),(1578,131954281152545),(1583,616566985867709920896671506464),(1586,7969961829223347151006),(1588,1139547610493157490),(1590,14564376787),(1595,8892141388779454971934),(1599,8523364152535352983654),(1600,9187537021625127215218),(1603,1121528814205984944),(1604,1585405621929959456),(1606,10551803340134145040398),(1610,12618482721376321060879),(1611,128658296782878),(1612,981883686357368922),(1613,21542666272),(1617,1121523315976298665),(1618,1139544862318485692),(1620,131951998918686),(1621,9150566947541339070491),(1623,126456051449903),(1624,131953609588783),(1625,128655074705455),(1630,9298240006267967209642),(1636,37783138130469271665631246),(1641,124806650757288),(1643,9150404784419448447030),(1644,626472622171607639805522198643),(1647,990912328974811250),(1648,103367622207080622914215958),(1649,1139547609687761010),(1650,1544798451580813362),(1652,1040418382992457758),(1653,11437499272096421175318),(1656,15705358383),(1658,75264524642109965081100456),(1661,11437373169657520111647),(1664,11806208974138932191257),(1665,1135043456009175133),(1669,138552827412569),(1676,104581233684353502224728123),(1678,981884780364947479),(1681,1121530463808970936),(1685,9298140900131283918875),(1687,708167595791243854139286085654),(1690,1117024664487215319),(1691,1080980472493310064),(1692,837705268711596087),(1694,1058470170803527819),(1697,5111761497232619485844655166455838),(1699,131955757547609),(1700,117660227149882),(1701,2398328957001978265617),(1703,138554170458236),(1705,128658297012282),(1707,128658297274458),(1709,1117012560395837527),(1712,131956831895610),(1716,129207313866835),(1717,1117024663345430617),(1720,1117012562409136157),(1721,981871590654828571),(1722,193519952322577),(1724,136352328237113),(1725,12886196257),(1726,105565598990369),(1731,27649605664),(1734,27808651527885493341773846),(1735,1139531116342124698),(1737,9150449851754554531870),(1738,128658297061440),(1739,1053968766440915078),(1741,15435915288),(1743,126456319918127),(1744,1425511),(1745,15703859224),(1746,138553901154351),(1747,131957100298294),(1749,37783396492987540009615392),(1750,126456722620463),(1751,86441553675610017862246425),(1752,981890282486972449),(1753,309521584070553927759105056800),(1756,9335137963375833579550),(1758,571996609764109550677863374870),(1760,1581102),(1763,8670960626972396986483),(1764,11879669806),(1766,138554573111420),(1767,9335110967620351402099),(1768,16926990787607296603275286),(1771,96718677800160054364004384),(1773,131957100331066),(1774,11807033199941621514272),(1779,1139543212648104124),(1780,8782716688776668839248514517295126),(1781,864726316518465559),(1784,1302631),(1786,15200680102428179562528),(1787,128655745876015),(1789,1080925487582617655),(1791,284753715308100463677694885914),(1792,544971292194054161),(1793,1040450273393491991),(1794,131956831944768),(1795,138553901154417),(1796,16108011679),(1797,1950076232918024206),(1798,284753715308032908034016804895),(1801,864791189852258327),(1802,1558366973212639306),(1808,27506087995559712257204238),(1811,15705358495),(1812,131956831666206),(1813,5801351036498143792124092439855135),(1817,981890277923299383),(1819,9335137998015349252265),(1822,1121528813870227632),(1825,1932094823784398922),(1826,9597673518),(1830,9335151500564605853842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c423281b10275 0x16042c2859507d6 0x2ca05bc4c3098a 0x642059cc330276) (w 0x25a063c1ad02be 0x6643674097861a 0x384063829e81fb 0x222063c25b19d6)) (q (w 0x118c63f40899192 0x173a087c4df05fe 0x1fb43f84113866e 0xfac5c7411b866a) (w 0x18c4510868d071e 0x2e406c84f10eaa 0x256c0938125191a 0xd2435b86ad11ca))) (q (q (w 0x145426f811b076a 0xcd44b287f70f26 0x12c41e387f88173 0x934084809b0eaa) (w 0x27d43a182970712 0x2e402b811b076a 0x48419a87f712ca 0x1fb41a2409b8056)) (q (w 0x2afc6b484ba8173 0x227435680b90a56 0x26c28a80bb0b32 0x3640d980468237) (w 0xed44fa87430712 0x2ec08d80570172 0x123204dc5150136 0x16041f584c306ca)))) (q (q (q (w 0x2e208dc3b50b06 0x202204dc09b0226 0x115c04441138fda 0x44c044c3b50692) (w 0x145419a87e10176 0x1bfa04dc09b101e 0x2d4c59281bf066e 0x44e19a809b098a)) (q (w 0xe7c4fa81030825 0x11441c28113076a 0x26c0f6809b05fe 0x40e54a85988137) (w 0x24946ba411388ae 0x39406380630cc6 0x267c14f406381c2 0x29c200dc0190036))) (q (q (w 0xcd44b287e906b6 0x1a2444340c78242 0x18c55740e190a6 0x1bb400d87a7152a) (w 0x6e12d80bb0206 0x6c6ad8457022d 0x31c070855b0abe 0x221a00dc3350a2a)) (q (w 0x215a031c7cd0192 0x31e2c088590b2e 0xbfc0458ad100c5 0x26c26f83350036) (w 0x6c568880a8037 0xcd456887f28037 0x35ac0ac874880c7 0x26ac2af8853110e))))) (q (q (q (q (w 0x145405d81210022 0x8458d85928193 0x2ecc1bd8dbc81c3 0x2ec65580e90e7e) (w 0x18c19b80c881cb 0x18e00d809b066a 0x156c4d4809500d9 0x211c1a2800301d2)) (q (w 0xe1469a84c714e6 0x48419a806305fe 0x1cda001c01b0136 0x131c4188d3502b2) (w 0x20043f08ddb014e 0xcd400d8003101e 0x1892001c09b0242 0xcd44b287e906b6))) (q (q (w 0x1c6a00dc5150242 0x44c02e806387c6 0x334a064c6ed10ae 0xb466c8a8d16da) (w 0x115c1f686c51b1a 0x2dec1a280c91ab6 0x48419a83370022 0x26c001801b0176)) (q (w 0x29c33340c98a2a 0x6c05d80c91002 0x69a00dc09b0a2a 0x32617f8a9d083e) (w 0x165c1628b790ce1 0x215c39f88590207 0x168c24a8b3a8227 0x44c0748a7b1572)))) (q (q (q (w 0x294014873b074a 0x2e40fc81210192 0xcd417f808b04b6 0xa600d80030136) (w 0xbfc1cf846f1539 0xa619b80288227 0x21c439b82c50029 0x203c4008113014a)) (q (w 0x22c01488030f2e 0xcd400d82ff08a2 0xf8c388401b8136 0x131c10387f909ce) (w 0xc0088b7b068a 0x26c3f489650036 0xc3a001c337066a 0xd14263809b01ca))) (q (q (w 0xcdc295801b16f6 0x18fa001c5150006 0x29c05d87370c9a 0xc40788010fc2) (w 0x26c09083350a2a 0x2dec32883448007 0xc19b8029866a 0x85c17740038036)) (q (w 0x36407d8dc68037 0x29fc69b84130796 0x22c40348023136a 0xed42db80d302da) (w 0xac00889ab0abe 0x2222034c3370047 0x188c3168d8d10d2 0x26e05d88eb07da)))))) (q (q (q (q (q (w 0x34408784510335 0x202c04d851505fe 0x157c3f987cd10a6 0xcd403483370022) (w 0x347470540698006 0x2a5c25f80e90d6e 0x3966a483968137 0x1e043d985bf11b9)) (q (w 0xcdc5ad40fb8e4a 0x44e1698335098a 0x45e3f486230ff1 0x1674177809705d1) (w 0x8540c5818710b2 0x1984574858102be 0x1b64308811704b6 0x34bc316862f0cd6))) (q (q (w 0x48419a851506b6 0xe5a04bc3e305a6 0x145404b8d4906b6 0x445fd84c3109a) (w 0xcd4089833701f6 0xb6428382d30242 0x26aa034c00300d2 0x25e19b8a730b6e)) (q (w 0x1fcc060c7cd0181 0xcd4008855f0052 0xcdc0018069012e 0x2dec22e82308053) (w 0xa40348337066a 0x1aa001c0d70006 0x6c094402996f6 0x198c32f86130cd6)))) (q (q (q (w 0x6e45dc80388037 0x12940234069898e 0x145437e80511366 0x184c0928aaf00ae) (w 0x14e40e482ef0cde 0xed4265825b0a5e 0x44e01e88dc812f 0x45e00183371135)) (q (w 0x27d401c80a30719 0x16dc46340a3852e 0x49626580110aca 0xc00880ab1035) (w 0x19ac5014129866e 0x48c00d862d053e 0x2e412d81250252 0x6e00183370022))) (q (q (w 0x2ec05584e10a29 0x1c5c4634125866a 0x4a606c80030aca 0x15c245848f0551) (w 0x231c0a0c743076a 0x36409485150aca 0xcdc00d80030022 0x101408941298172)) (q (w 0x56615181a68227 0x1ab40c3c8a30bd9 0x44c4278123113a 0x494094856502b2) (w 0x2e400d83370022 0x1132089c003022e 0x41a096c12d07ae 0x4b401081a7007a))))) (q (q (q (q (w 0x1594089887b02fe 0xcdc008812907b6 0x6c08b80b90006 0x22439e8878820f) (w 0xb4c4ed87fc8227 0x116c43d4129866a 0x123c24b84950ec2 0x213c09488790956)) (q (w 0x159408385150226 0x45c001801b024a 0x32bc19b80110172 0xc19a83370022) (w 0x41e19b8da08037 0xcdc00885650d29 0x6e00d80030242 0x6c0018107100d))) (q (q (w 0x2f45788ae88007 0x41e0c3884e8037 0x44e1d683cb19bd 0x53c08bc0030a2d) (w 0x247a090c3390172 0x26f408d41258006 0xd2435b86ad0c2a 0x3ec28a878b13ae)) (q (w 0x1dd412d81250a66 0xc27f8003022e 0x46e19c81210172 0xaaa090c543065d) (w 0x2eb428a83bd08ae 0x132c26f8a8d03f2 0x146c3be876d0242 0xc169878b0a86)))) (q (q (q (w 0xc08b802d09fe 0x294081872c822f 0x115c03e40c98192 0x1dd43b680c90a2a) (w 0x32628d80030efa 0x213428a8c0f0555 0x247c26f80c90f16 0x1e3428d877d0eda)) (q (w 0x278c27f80030a2e 0x2e4001811b022e 0xc19a8ab10672 0x4041dd840e8173) (w 0x2ba406340c98012 0x34408740c784b6 0x40e27d86ba8203 0x45e4bd82e70295))) (q (q (w 0x46e3a7862b10b1 0x165c5c483cd0b8d 0xac36b412184b6 0x75c0084125876a) (w 0x52e0ce80108253 0x22ba03cc20b00f1 0x82c0f141878416 0x6461058346831b)) (q (w 0x420cac2230021 0x82c4d5407780ee 0x66e4d080108333 0x2fea0cec20b159d) (w 0x82c61641ad8416 0x7061058b348363 0x33d20e2cc770021 0x320400841cd8416))))))) (q (q (q (q (q (q (w 0x78e1058cd883af 0x22c20f2c20b0b6d 0x82c10341f18416 0x81e1058b5a8403) (w 0x4210bcde90021 0x82c622421b9946 0x88e6268010843b 0x42112c5eb0021)) (q (w 0x82c0dd4115822a 0x89e10586fe8377 0x20ea114c20b0af5 0x144008422d8416) (w 0x2a6054801080a3 0x1f62118c4fb0021 0x82c32842338416 0x1161058044846b))) (q (q (w 0x13d20efc1df0021 0x82c348423b8416 0x90671b8010847f 0x173a121c20b04a5) (w 0x82c01442458416 0x1b603680108053 0x7da011c20b0045 0x25c00841f78416)) (q (w 0x1261058048812f 0x42081c1030021 0x12c008420b8c86 0x74e0e980108097) (w 0x2e2008c0830021 0xce40018dc104c2 0x130c57484c68007 0x116417f801c8107)))) (q (q (q (w 0x471440b988a2 0x3ac0b842478006 0x63c0c4830501d7 0x2e2417482ef04e6) (w 0x5944a288d1038a 0x2643cf87510cea 0x53c1f1877d1576 0x96c3bb877f0eda)) (q (w 0x245c29883a50392 0x1e2c3ba84cb03c6 0xc0008d930f06 0x26612385430522) (w 0x5962d781c502c9 0x35cc24b83070065 0xf8c38581650ea2 0x1bc3cf86770aca))) (q (q (w 0x1dd428d814f0efa 0x91c04c80030eee 0xc00087830f16 0x72429d89f08067) (w 0x2661da85390a5e 0xc244f180d71389 0x132c4eb80990f1a 0x1dd43c6830904b6)) (q (w 0xa446c980330eee 0x720b2c0030002 0x249400881718692 0x1e2c612867b0aca) (w 0x1ddc3ba83091b26 0x1e0c03780030002 0x1cb2008c0030002 0x1e2c00889e31182))))) (q (q (q (q (w 0x1ddc3ba878d0612 0x59400180010f0e 0xa443c180330aba 0x3812008c0030002) (w 0x382400840338006 0x5940f1819282cb 0x420c4c0110996 0x256c462418f8326)) (q (w 0x27d435684b106f6 0x115c1da8349052e 0xc6d641c580e6 0x27cc0d341e3831e) (w 0x4b4052829b04aa 0xa440b883db02fe 0x19d44a282bf0312 0x78c3cf867b124a))) (q (q (w 0x4b60c7820302ca 0x59409683e30345 0x1a74019412d83c6 0x466f8801082e3) (w 0xafc3b581b50f5d 0x2642f3884e82ff 0x132c12d85970242 0x364247847e8133)) (q (w 0x47438b8cdf0ec2 0xd2400e8107076a 0x22d449285650132 0x251446889bd12d2) (w 0x19d433b86790cf6 0x36946cf8dd70612 0x5940968291031e 0x78a04cc1e3057e)))) (q (q (q (w 0x21e204cc0990d3a 0x38aa008c0990022 0x65429c40998006 0xe406883b5052e) (w 0x132c556813b0ca6 0x36403a88c681a3 0x2d8a03ac7051812 0x88c1da8097095a)) (q (w 0x1b8c09140978996 0x25c463884f1322 0x34400e80bb0ec2 0x5f2083c2910022) (w 0x41c2ae8765012e 0x358412d80bb01fe 0xa4400880d1003a 0xfa40108904812f))) (q (q (w 0x3a401e83cb0d6a 0x1b5401a82a309ae 0x8600880971ac2 0x11c46f8e450df9) (w 0xd61da84ad15ee 0xd8424783010699 0xd426b88c71b1a 0x1d8412a887707d6)) (q (w 0x3584008813900ea 0xf2c2dc40358176 0xd65848034807b 0xc043d987cd06c1) (w 0x30203ac34d0bbe 0x4e43b28075095a 0xa4400e80bb1ac2 0x15746fd8011007a)))))) (q (q (q (q (q (w 0x25c010801d006a 0x35ec01982911c52 0x1dda010c1930006 0x64201ac0030132) (w 0x13c010403d8006 0xd60c980348043 0x24203ac1930ee9 0x1984557801902be)) (q (w 0xed40ee40198b32 0x12542b681348123 0xc242ae84d7118e 0x5f470380031c0a) (w 0xc7028e290a7a 0x64c6b084cb0042 0x12542b687d0812f 0x2662ae887b0612))) (q (q (w 0x38a204bc04f012d 0x25c0018e05028e 0x3460018d7c812f 0x25e0278193012d) (w 0x1c5c66f80d90365 0xea405f4107876a 0x1ab415b8c2b0ada 0x48c44e83610cea)) (q (w 0x41c00e814101b2 0x15743d6885b1496 0x692083c3090522 0xdd41bd8b0b07d6) (w 0x28c00e80d90212 0x1443a1829713ea 0x41c069866900da 0x25c07c82910056)))) (q (q (q (w 0x522051c0211b9a 0x373405184d70132 0x846b0803301f2 0x262c4294021812e) (w 0x13c01040338abe 0x25e15e86208043 0x8204ccd470e92 0xc6bd40219c12)) (q (w 0x860b880208147 0x3e655780d90281 0x19ca083caad0bb5 0x49432787990126) (w 0xac1da81d300a2 0x16c04f40939772 0x1bdc483827b0626 0x19f447289691a02))) (q (q (w 0x1adc35780e701c6 0x2ac24a84bd17b2 0xf8c02dc7130e6e 0xc3fd88030f2e) (w 0x24c40087751022 0x4408388070aca 0x132c08380410042 0xe2049c0110042)) (q (w 0x1ecc2978c0d1806 0x27e2658107076a 0x24c00e80bb01ca 0x41c148877507b6) (w 0x24e00880210996 0x14e40b485670891 0xac1da805107f2 0x1d3c15e83d080a3))))) (q (q (q (q (w 0xc413878d1a56 0x125433a887281c7 0x4fc085873f11a2 0xc012881681cf) (w 0xbda012c25b01ce 0x1ddc3be872d057a 0xe402880e3004a 0x41c00180410276)) (q (w 0x841ed809304b6 0x13a2012c4cb0022 0x21ec42c8d2b07da 0x205a020c25b0f1a) (w 0x4fc39f40e38c46 0x23ac49d811e81cf 0x185a073c0e70213 0x14e429883a50a76))) (q (q (w 0x1ddc05d80e28217 0x39e12d80e6823b 0x249433a86f90d31 0x42a090c66f11a2) (w 0x48417481238392 0x39c4f1877d07da 0x27c020811d0612 0xc1ed8025003a)) (q (w 0x132c083851b0522 0x24c12d80110042 0x11444f881c804b 0xc04980250aca) (w 0x4401084cb020e 0x35240578396804b 0x106148801d0e6e 0x1a7c15e80af1429)))) (q (q (q (w 0x1a6a049c11b0e9e 0x1ce4709811b88b2 0x960c98024824b 0x484174820f0fa1) (w 0x213c12d8309092a 0x114403881d10f6 0x132c08380250aca 0x9600880210006)) (q (w 0x2562022cd0b0975 0xc14276860f0a6e 0x1c141b08dd104ae 0x11424989190176) (w 0x227433a86ad0dee 0x216439887291a56 0x21bc3c687c110f6 0x740018811104e))) (q (q (w 0x16c40040458522 0x1e5c40187fb0eea 0x11641d9405b8006 0x212c05d873f1c66) (w 0x4b640b877d0f4e 0x1ddc25b80bb17b1 0x840ac801d0006 0x4d624a82910022)) (q (w 0x1cb415e84590c41 0x7409a835b13b6 0xa440ac873d0326 0x16c09680110042) (w 0x64c1f1873d008a 0x56400e85db0006 0x44010802507b6 0x88404b40458522)))))))) (q (q (q (q (q (q (q (w 0x207439e884f0e8a 0x1143fe8565100e 0x941ed81590bb6 0x4401082910006) (w 0xc06680208023 0x2a6c40e40118022 0x966d280218aca 0x259a022c3011949)) (q (w 0x2af202dc2bd015e 0x1dda04bc3511292 0x2ec3f3412d8326 0x7ec01a801c826b) (w 0x441da820b008e 0x25fc36840358522 0xc008807b0522 0x64c0018d7b0326))) (q (q (w 0x1e7c0da801c8273 0x1841d3878d03f2 0x1dd4148878b140a 0xc008807b0eee) (w 0x87c1958c268293 0x1ddc3c5802d0482 0x1e344bf83a682bf 0xa443c58a0502be)) (q (w 0x6d43cf415f8eee 0x115c1d3878d02cb 0x19cc1b3803882d3 0x6140e4858d02de) (w 0x251446888fd05d2 0x19d405280d91ae6 0xc1c3d7813d0846 0x5a400e815f0ea2)))) (q (q (q (w 0x1ddc148878b140a 0x1ec3ba82b304b6 0x64c09c80030022 0x4e20afc0c50273) (w 0x1c320b4c00304e2 0xd540b8c67b00c2 0x1e920bec0031126 0xbc3b2813d014a)) (q (w 0x4403d8ca902fa 0x57c2af82bf0006 0x288a017c13902d2 0x10e40418a47030a) (w 0x256c4de88b511fa 0x4f633a8679128a 0x191c0c1821104d9 0x1a1c1aa83031282))) (q (q (w 0x137c28d83ed027a 0x1aea09ec2bf04b6 0x4f442980c9038a 0x746b583a71112) (w 0x1ed443180a1005e 0x32a414882bf0abe 0xc008807b0272 0x221a017c16902be)) (q (w 0xbe09c802f0abe 0xbc0afc0030565 0x185410688fe805f 0x5a6184867d0cca) (w 0x1ab433289bd0161 0x17b4185830d0d6e 0x209c40b85971786 0x137c28d81f90a66))))) (q (q (q (q (w 0x2c612d88190f36 0x205c574870d0db9 0x1fec10084c3029e 0x5f600880610006) (w 0x6261da80f306c5 0x1a2c1e388170eb2 0x2c400e817d104e 0x4e428d829100c2)) (q (w 0x1ddc41287fb005e 0x2c6001801100f6 0x7e40a788431001 0x20420bec0030402) (w 0x1c64053817d09b2 0xba2053c003101e 0x160410a8595008a 0x251446889bd11fa))) (q (q (w 0x11612d879f0cea 0x19f458f82431a31 0xfb457486df0dba 0x7e40a7801d10ae) (w 0x2c410084c3008a 0xc09c802f014e 0x1ca2022c2910022 0x1d3c700817d87c6)) (q (w 0xafc17f8451074e 0x4f40c48858831f 0x1f0443782b102fe 0x277a09ec291003a) (w 0x259c0b484350dbe 0x63c00e813d074e 0x96c0088291057e 0x285a09ec1390292)))) (q (q (q (w 0x215c38085ed041e 0xc2417f853308a2 0x62603981f082ff 0xf7c0c489010cb5) (w 0x6a0c7c4710056 0x2d436f88d1006e 0x30944b381690cea 0x22fa00dc30904b6)) (q (w 0xdac30789410a7e 0xde35f86c10c8e 0xdc0c182e3018d 0x115400d82bb056e) (w 0x215c2d182ab08a6 0x223c0bf801d031e 0x52409e87bd10d6 0xa44053825b008a))) (q (q (w 0xbc00884df0a36 0xa7a017c1390162 0xba01bc0bd0316 0x64c491402f81ae) (w 0xbc008800300f6 0x2c0ab8228808b 0x8ea013c4c7004e 0x9bc1b781790a32)) (q (w 0x79413b83f3081a 0x9c263855f0142 0x29e001807b1246 0xbc02284c70402) (w 0x64a022c2910022 0xbc4918291014e 0x29e001801100f6 0x6b40bc826f0fc9)))))) (q (q (q (q (q (w 0x1a406585090816 0x248c0c984c70372 0x2d3a034c00300f6 0x2a042c781ad013a) (w 0x2fd42e585950a02 0x22d46bc8457098e 0x115c24a85ed0d62 0x9c00e8827102e)) (q (w 0xc03d89230326 0x100c137409d80d2 0x16540d68a8102f2 0xafc52385c90a02) (w 0x248c013801d08ae 0x298c148800300f6 0x2c60178011098e 0x19941aa82110531))) (q (q (w 0x95405886f30cfa 0x248c0c984c714c6 0xc008802f00f6 0x29c04e81a7057e) (w 0x1141488011005e 0xbac0e580ea813b 0x2514468803705d2 0xde15d82b71b0e)) (q (w 0x69c531825505ee 0x1ef4435888f0612 0x215c2d1880f104a 0x131c0538069013a) (w 0x1140c98027003a 0xbc001807b1246 0x3102017c2910022 0xa72022c1850a02)))) (q (q (q (w 0xc0664069929e 0xbe053802f00f7 0x24dc3ac84ad1555 0x4414880b3003a) (w 0xbc2da80030ff6 0x12dc6f58ab8813b 0x1fec12d809d014f 0x4c39c409d8006)) (q (w 0x2ab441e87b3003a 0x27415a813108a2 0xc10d82231852 0x4e008802f0522) (w 0xd636f88e50069 0x1c143ac80d91b1d 0x2dc1f5801d126e 0xbc14880350b0a))) (q (q (w 0xc3fd825b0022 0x1fec12d80a70986 0x1ecc2eb409d8006 0x160405b85951b9e) (w 0x96c008802f006a 0xd626180030ff6 0x227435680b9097d 0x205c14887391b5e)) (q (w 0x4c04e82b5006a 0x440c887fb0eee 0xdb2009c2910006 0x16243194035876a) (w 0xd43d9809d986a 0x30cc0c882230436 0xa44001802f0022 0x2c6556883c814f))))) (q (q (q (q (w 0x326205ac011005e 0x186a05bc6051c1a 0x2f600e80031a92 0x1e9c018c0310529) (w 0x3a436c86751096 0x1c1432f8945060a 0x2f412d8ceb012e 0x2ec1d080b704e6)) (q (w 0x146c14880b5003a 0x86c2ee85c309be 0x2de1118011005e 0x1cb41ad84590a05) (w 0x1dd43be80b1003a 0x64400980a7016e 0xa44001802f0022 0xd43d98130814f))) (q (q (w 0x88c10d8c33005e 0xc01780110322 0xfb415340b78522 0x31e3028c9906da) (w 0x114471986ed0179 0x7405d80c70262 0x86c1488003016a 0xad41118011005e)) (q (w 0xad415e80b70e5a 0xa440018191014e 0x17c03240a78026 0x4401780030276) (w 0x334c1c585fa80bf 0x1b5c2948c2102da 0x12a41d881df141e 0x440c8805f0a92)))) (q (q (q (w 0x130c1488003005e 0x14342a5813280cb 0x1ecc04e8633006a 0x4405380651b9e) (w 0xd61488003005e 0x16cc04ec3810071 0xd42fd87b314ce 0x64405380651b9e)) (q (w 0xa44001802f0022 0x30d42be85f0806b 0x1962da813b1732 0x1942a481fb141d) (w 0x2d6008802f00cb 0x16cc50d84210be1 0x257c09d8b990072 0x4401780b78252))) (q (q (w 0x32e1c285fa818f 0x334a075c02f0022 0x2d605a80eb018e 0x17d44ce85270df9) (w 0x3024180805500ae 0x15601780970e0a 0x1bb43af83791555 0x4c42ea84510a1a)) (q (w 0x96c07f8055056a 0x7405d85b5017a 0x4c0538035016a 0xc01780110322) (w 0x385461f40c78522 0x206400808107da 0x20412d89fb00a9 0x130c10b86a90dbe))))))) (q (q (q (q (q (q (w 0x14d41d2801d0176 0x29c05a81290a96 0xc0c88013006a 0x106c2bf40558522) (w 0x255436d8a6f003e 0x18e41f686a50dc2 0x1e5c40188010102 0x3ba040c1e70bba)) (q (w 0xadc0408e3307da 0x14d41d280550576 0x130c2e1854b0252 0xd405a801d0176) (w 0xbc0c88013014e 0x2f202ac2910006 0x1b6414a40818522 0x212c3d383050606))) (q (q (w 0x33ac0aa80970cbe 0x137c28d808104b6 0x7405d85dd0b86 0xdec0d48291016a) (w 0x2f6008802f0bf6 0x20413e825b19c9 0x17542ec859508a2 0x17ec1bd80bd056a)) (q (w 0x31c02a8cd30a1e 0x440c880b5003a 0x4c1488003005e 0x4e01a80a70986) (w 0x19406580b719a5 0x1b740e3832080ab 0x15400e808307da 0xd400987750efa)))) (q (q (q (w 0xbc0088191014e 0xbf2009c2910006 0x150c12087a10b6a 0x6440098507005a) (w 0x4401782910006 0xd600182708027 0xec42fc8bb1047d 0x17a02ac5490952)) (q (w 0xbc00180b30986 0x62435d405f8022 0x324032c55f0142 0x4c0c9805500be) (w 0x351c3e4828c80ab 0x157c40588530e92 0x2c4148801d006a 0xbc00880130326))) (q (q (w 0x4bc179405f80aa 0x64c2af80a10202 0x1d22040c02f0022 0x2ba436e81c7167e) (w 0x157c405885307da 0x64c040801d0986 0xa44009805500be 0x150c08c82fc8027)) (q (w 0x4401780130a0e 0x1560c98d7a8027 0x205a009c15f0025 0x4400187fb0106) (w 0x20618482e880bf 0xbc07d80130a79 0x3e2053c0110026 0x2c60018775067a))))) (q (q (q (q (w 0xac1da818d0a69 0x2c419e892e8167 0x13bc57340b18006 0x82c0ca804713ea) (w 0x15641da87b30a6a 0x440178013014e 0x29e00985590166 0x2d62df812b0909)) (q (w 0xbc00980fb014d 0x65432040a78022 0x14d41ee820b008e 0x26cc00880a70762) (w 0x4c4d980b30026 0x2e9422081108167 0x2d46e4821d1616 0x5bc71e83e50f02))) (q (q (w 0x29c1b983b10166 0x4c008802f0006 0x1ab41598680814f 0x12541f68475126a) (w 0x4c00188111002 0x2d608e88268167 0x1e3442c8d2b1bfd 0x2f6340877c816f)) (q (w 0x2abc3e682370031 0x309461582bb017a 0x184436d8675064a 0x19b44688613124a) (w 0x2dc18482e90cde 0x96c0098003016a 0x64c148801d0166 0x86c0e485c104e6)))) (q (q (q (w 0x44009802f197a 0x75442c4019814e 0x15b406140b78f1a 0x19142c280bf07de) (w 0xadc15d86b70dbe 0x1e9c41c8097079e 0x74429884b0efa 0x2f6184825b0522)) (q (w 0x20c3c3856d1081 0x146c05e8109092a 0x96c148801d09be 0x2d405b83090986) (w 0x96c148801d0a36 0x640c980bf8986 0x2cc00880130006 0x29c148801d074a))) (q (q (w 0x11d449c82e88033 0x3a43bb89e30612 0x30e1f6825b1bfe 0x7ac36e89e31c85) (w 0x72429884c30106 0x36c41af83ed0186 0x640c9825b0a36 0x4c00183a50166)) (q (w 0xa4400e8011014e 0x256c64a85988033 0x12f435b86ad11ca 0x4c02040c38176) (w 0xbc008883d018f 0x185404040c981a2 0x20c0f586df0eee 0x2dc05f8db107da)))))) (q (q (q (q (q (w 0x724064825b0326 0x6429785350986 0xa44001883d003a 0x29c008802f0a36) (w 0x43200cc0130ab2 0x200438984951a72 0xc3fd880b1022 0x4040ca87668103)) (q (w 0x3260018d428107 0x20c05f89b30a5d 0xebc01780110006 0x29c00c83dd0102) (w 0x15c04d40838026 0xa4417f810108a2 0x6ba04dc02f0022 0x21643d380bd0c8a))) (q (q (w 0xa4400e88531096 0x54c0c98082817b 0x6600c800307ba 0x2224429898b0f0d) (w 0xc062855f1042 0xdc00d40838026 0x6e24a830904b6 0x74080807317d9)) (q (w 0x28444488530036 0x157c3da88631042 0xa440018083018a 0xbc00884df0a36) (w 0xde00182b30026 0x31a00cc0a70032 0xbc00c884d014e 0x278c62f40738022)))) (q (q (q (w 0x1a0c0c180b701ce 0x146c00180b50c7a 0x15a4053801309be 0x64017884d003a) (w 0x1cc12d82910022 0xc1f181530326 0x125462f40838032 0x2d604988268143)) (q (w 0x1ce470984950235 0x1cbc00d40c7902e 0x31c02d873f0e82 0x1cc00e825b016a) (w 0x146c1488003109a 0x64053801309be 0x3340418011005e 0x1d6200cc0030032))) (q (q (w 0x96c0a0859b01ee 0xc3fd8827025a 0xed410581730026 0x6e01580110032) (w 0x2ec07b80ff0ed5 0x15b2039c78d0282 0x96c03988bf0612 0x34c247801b0162)) (q (w 0x64c0b98047003a 0x1534105853b107a 0xa4401583b50a6a 0x4a4009802f0022) (w 0x26c064401b8032 0x4441e819307ba 0x1ce00d8013005e 0x72041c0030ff6))))) (q (q (q (q (w 0x205c24a8083024a 0x4c1488003104e 0xe9406140838036 0x1dd400e83ed0166) (w 0x12541ee8193107a 0xa4440888010102 0x6c009802f0022 0x132039c0730137)) (q (w 0x2ec3238b2f08aa 0xfb40c180e90dda 0x21bc42c80b70f1a 0xadc05e404d84b6) (w 0x7412d8109012e 0x42a053c3090522 0x29c3be89e307da 0x4a426f804d0612))) (q (q (w 0x2fc148801d0032 0x1cc04d851b0106 0xc00880130036 0x8c01b401b8326) (w 0x32a2011c0110036 0xdc015802300ca 0x3ec020401b8036 0xbc00d884d0026)) (q (w 0x125417140238022 0xc413881700be 0x10612d8092806f 0x10402d80a10e7d) (w 0xf9c00e8023006e 0x6c07d8547109a 0x4c008802f0522 0x4e00182b30032)))) (q (q (q (w 0x1e641ee81810071 0x14f411882250102 0xbc1df829105ae 0x157c0088013098e) (w 0x66c01c40199016 0x38400581810d46 0x75c118822517ba 0x2e26383bf0a7a)) (q (w 0x4c01782d7006a 0x222200dc2910022 0x2c00d80330abe 0x131c16b853d0032) (w 0x146c6748291005e 0x214a00cc0110026 0x9c42af88890132 0x14f40058027018a))) (q (q (w 0xbc26382d70006 0x6400982910022 0x60411680388033 0x35c00c40098012) (w 0xda42d481f48033 0x6428382f91176 0x440178013098e 0x101c6cb40118522)) (q (w 0x2bc3a340138022 0x6e00885548033 0x8e00880031115 0x263a013c8db02f5) (w 0xc003802f8326 0x1ea2003c0110036 0x15c03b898f06b2 0xce26283bf021e))))))))) (q (q (q (q (q (q (q (q (w 0xc1436c86750061 0x25c32f89450606 0x1ec4561825b157a 0x177426f855b10be) (w 0x1c019801d0b86 0x6c0118ddb04b6 0xc6008898f0522 0x9c4238d470dd9)) (q (w 0xc407f819f06f2 0x13141df898f026e 0x96c0038033003a 0x4400d80231bb6) (w 0x263a003c1930522 0x8c0038193028e 0x34c08140078022 0x42442386f50056))) (q (q (w 0x4019813f003a 0x6c2628291131e 0x376c12d80070fb6 0x64c00180111116) (w 0x1ac2ad8c54800f 0x4400380278006 0x11ca003c0110332 0xa444bd81170502)) (q (w 0x1d2018c0070022 0x20f2019c0030002 0x1dc01ac385078a 0x1060088dda806f) (w 0x4b2026c1930f0d 0x1e2a02fc0030002 0xc00086d100c2 0x6640c982910036)))) (q (q (q (w 0xf7455440658022 0x1bf2039c8ab06f2 0x156c03540758792 0x19462a801100ca) (w 0x11446ba40658006 0x19ec24789250bbe 0x2fa203bc355021a 0x92c287832d0656)) (q (w 0x2fdc03b82b518d2 0xc039855b0e42 0x4401884c90b4e 0x21c0cf4073800e) (w 0x4402080730ab6 0x44017802300ca 0x1f3404a806c805f 0xa8c01d82ff0c32))) (q (q (w 0x1d201dc1930f0e 0x1b446f8aa915ee 0x169c06984ad1c9a 0x1e1c01d80c080db) (w 0xc4264802f0326 0x1ce00380650022 0x11c403680170ec9 0x218c3da804100e6)) (q (w 0x208401d801d10fa 0xbc0c987870006 0x19400880310992 0x64c6bd8291000e) (w 0x5e00881990006 0x1f6a017c1930f19 0x211a018c011002e 0x1e1415e80ab0b16))))) (q (q (q (q (w 0x20f401b87470226 0xc240338c24806f 0x22742b68df48077 0xa44001871d162e) (w 0x19e2ad83090022 0x1dc43a382bd0075 0x7400b80bb00ce 0x6c018855b006e)) (q (w 0x1c02080650046 0x24aa00bc2910022 0xde18484a30ada 0x156c00b819319d1) (w 0x7200bc01b000e 0x54405c803b03da 0xa443a482bd0156 0x6c0118041000e))) (q (q (w 0x5c02680170062 0x9a003c0110332 0x17a003c0070022 0xc008881f0ac6) (w 0x6e2578408802f 0x1d44011cc9b0f5d 0x1e2c64b80610036 0x4414887751b26)) (q (w 0x1c00b80030002 0x64c03740278326 0x1c00180270063 0xee2b18784804f) (w 0x6e44089d90035 0x18400d80230ec5 0x158c40489d91102 0x1c008800319e2)))) (q (q (q (w 0x440148027002e 0x1ee41d14017804e 0x9fc140828501e2 0x1fd200dc97b022e) (w 0x153c62181bd0276 0x141c27c81bb039a 0x9e0c9824e8047 0x16d45c482b51a45)) (q (w 0x86c27c87a1030a 0x106283802d098a 0x354c1568b4719d5 0x158400d82c108a2) (w 0x5c00884c903fe 0xb40138291000e 0x1c00b801119e2 0x36540ff85611586))) (q (q (w 0x6e00b80110006 0x1cdc05780691019 0x198c530873e804f 0x7401380411142) (w 0x65c152854f0276 0x11441cd82b5011e 0x16d42f786971a46 0x4540c2837b0f42)) (q (w 0x131427c802309ee 0x141c01680110522 0x10da013c007002e 0x21dc2b9841f032e) (w 0x2af467d8255030a 0x141c63482b5130e 0xab4148884d003a 0x170c01681931b72)))))) (q (q (q (q (q (w 0x141c013898708a2 0x10600b80070036 0x19d44ad880d1b45 0x84427e835506f6) (w 0x141c63482b5030a 0x136148884d003a 0x6615a80190539 0xd5416f80530e41)) (q (w 0x13400c89450cea 0x740208563103e 0x9c63482b5109a 0xa44001801b0a0e) (w 0x5e00b80070022 0xc00b802900a9 0x64c64b40178022 0x4467880030002))) (q (q (w 0xac0098bb68033 0x28446ab81ab01b2 0x1bec468811f003a 0x64c33a80a5192e) (w 0x33c41488c2512ce 0x365400b8d4f0612 0x446a9825b0006 0xc6ca8ac30027)) (q (w 0x4c15e8d9b0022 0x4e00880031b2a 0x1ac6ca85610299 0x4e00880030026) (w 0x13240038579034d 0x6e00c80110026 0x8e40b080591991 0x95c17681c303d2)))) (q (q (q (w 0x2c5c090811f01d2 0x217c390801b1aae 0x5c6a783090ad2 0x4c0018d951aa6) (w 0x44678801907c6 0xa4c4544013800e 0x19dc316811f184a 0x231c24a851d0242)) (q (w 0x4c2b0801b1aae 0x354c00b8d4f0612 0x6400180111b2a 0x325c0088e268027) (w 0xf8c04280110026 0xa40184013800e 0x400b802e8033 0x5c4612401b8006))) (q (q (w 0x4c1488d930f16 0xcc00d80030002 0x220200dc19300be 0x6c2b1807102e2) (w 0xc00b80110522 0x1c00880190026 0xf4c24340198006 0x3dc21f83eb0037)) (q (w 0x59c1bd87810eb2 0x13dc2cd802b030a 0x96c08e8be70462 0x2ec4138507098a) (w 0xa44426801d0eee 0xbe0a586c2804f 0x1e741ef83750d65 0x36c2a040318056))))) (q (q (q (q (w 0xd5c49e8759178e 0x9c4ed88170062 0x209c3bb87150176 0x4400b80030ff6) (w 0x213400e83e30ad2 0x64283802f0522 0x6a013c013000e 0x6e1ed80cf0802)) (q (w 0x11c401580f50f32 0x13143c0850709ee 0x1c00c80170022 0x148457540318026) (w 0x114424a83ed04d2 0x2ec01883971002 0x5c40488110eea 0x614148884d003a))) (q (q (w 0x131427b837b17ce 0x4c00c85070022 0x2c441044031800e 0x28bc2178c870aae) (w 0x36422886970152 0x184c0e38aaf087a 0x61405d86610cc6 0x131427b837b17ce)) (q (w 0x3dc00d40338a0e 0x1df401586ab0037 0xc4019878d0142 0x9c017884d003a) (w 0x13143c0850709ee 0x1c00b80130032 0x2702017c2910022 0x1c40887570946)))) (q (q (q (w 0x5c1ab80190026 0x2ec07f40318006 0x1caa019c78d0ed6 0x128c62f4041826a) (w 0xcc02d80410ea2 0x5c017803104b6 0x1c00c884d003a 0xbe01382910026)) (q (w 0xce0b6816717cd 0x7bc16d81770aa5 0x5c0038291007e 0xc0ae80190026) (w 0x24945d18c88807f 0xd4433a867b11a2 0xad401f83570062 0x109c215841f1a46))) (q (q (w 0xf6c0d38ae30b52 0xf8c00e8027005e 0x5c1488003109a 0x64c00980070032) (w 0x9c03d8006804f 0x64407981f2804f 0x214424784a30ec6 0x220c0508c5f098a)) (q (w 0xa4103881f1012 0xa4400180270ac6 0x1c00c80170022 0x2efc3b940078026) (w 0x64c0018001000e 0x2efc0038a348023 0x1d5401b87f88027 0x11c14b80910086))))))) (q (q (q (q (q (q (w 0x30ac3fc4017876a 0x1adc3aa867d095a 0x1c4425e823d0c92 0x123c00b80570b4a) (w 0x1fcc1da820b008e 0x30d423640179b4e 0x86c1df822306f2 0x1dcc701828a8033)) (q (w 0xbfc00e87e907da 0x2872013c0070116 0x9c1d283d906f6 0x5c17f8a75003a) (w 0xc3f187e10ee6 0x9e00380130116 0x1b6419484c316bd 0x115422983c10032))) (q (q (w 0x236471081d10c5a 0x15c2d288f50c3e 0x1fac2e185dd004e 0x369c00e83ed14ea) (w 0x22c17f87e90ab6 0x1f8c3f08773002e 0x1fcc00980110006 0x56c6154019800e)) (q (w 0x1fe418484950ada 0x1dcc00b87e90032 0xc3f187e10fe6 0x5e5df8013000e) (w 0x125415580b90e69 0x5e0c980168033 0x5c6d382d70015 0x2efc00380110026)))) (q (q (q (w 0x465df8aa68017 0x27a005c0070016 0xff43ca401387b6 0x276c05288d50892) (w 0x5e04580510fd2 0xfb424a8123076d 0x145400987e914ea 0x1f843fc8309002e)) (q (w 0xe426582250fc6 0x1c2ed808b181a 0x2c001800107b6 0x276a009c0070ee6) (w 0x56439e87e906b6 0x176c3fc87e10026 0xc3b9800107b6 0x4e0c980070016))) (q (q (w 0x2c39285db0095 0x1c3f080030fc6 0x43e240138026 0x1c0018013002f) (w 0x4c00382488027 0x22c160804a8027 0xc3f1800b002e 0x2efc00980070fc2)) (q (w 0x13c005c0070022 0x2c0038cb08023 0xc0008ca88027 0x5e00983430016) (w 0x4013c7ab0015 0x1c65740298006 0xa601483430016 0x14cc3c689e31b65))))) (q (q (q (q (w 0x2802017c92303f2 0x123c1de8751082e 0x58c1f682ab13da 0x8042a1814f0986) (w 0x1e1c030802f0a2a 0x1db428d89230abe 0x1dd43bb800b09be 0xc00080290f16)) (q (w 0x1df424780d48063 0x1e34184807d1b56 0x18401785150062 0x146c491855f0f0e) (w 0x1e2c3ba876d0eee 0xc000800b0052 0x14240e789e2805f 0x1e343dd83091b56))) (q (q (w 0x1e1c018802f00c2 0xa400589230abe 0x1dcc3bb87750f16 0xec0018001000e) (w 0x35ec00180010016 0x157c00540018006 0x4e1a18012805f 0x11c3fc848f1b65)) (q (w 0x2c0c483b5029e 0x43f080030fc6 0x1c3fb802900c2 0x15fc4df89c68063) (w 0x130c2ca83e30602 0x1d541008a0103ee 0xfb424b87f9091e 0xc43f4807d0556)))) (q (q (q (w 0x2c04582ff0a2a 0xc3f1851b09be 0x1fdc01480610f26 0x23435b4031800e) (w 0x1c042f6822b041e 0x8043f487f90612 0x2c01884c7048a 0x1fac3f080030fc6)) (q (w 0x1c3fb802900c2 0xd0c0004017802e 0x158c0054017802e 0xd0c00b80070fe2) (w 0x1c00085cd0002 0x5e01e800a8003 0x1e2014c02f1015 0x11c021829707c2))) (q (q (w 0x61a018c02b076a 0x4041d7895f0cfe 0x18a201bc031107a 0x29c201cc0170006) (w 0x214c6a38749015a 0x1454014802f0f0e 0x50c0058031006e 0xc60088001002e)) (q (w 0x2c015855f0d09 0xf600080170286 0xbc444847d10a5 0xe401e80310016) (w 0xa60058ca90052 0xee441e816b07e5 0x2bec00481fd075e 0x131c1228af9077e)))))) (q (q (q (q (q (w 0x50c00580110052 0xc6bd8001002e 0x25b40cb8ce28013 0x21dc54282a10886) (w 0x662008c5a700fe 0x2a004c00b0012 0x369400540299b3e 0x42658009020e)) (q (w 0xc0f280290042 0x2c67884cb0016 0xbe39285da8043 0x15443d181190bf9) (w 0x13145f38af90d9e 0x3b46188197005e 0xa1c00540318a0e 0x128c00d87628073))) (q (q (w 0x158c40f888318be 0x13dc0b387810072 0x3ec01584c517ce 0x8401885070286) (w 0x400b80090016 0x2acc072401b8006 0xc74071403d8a2a 0x342c259403f904e)) (q (w 0x4426800b1a56 0x2b438780628083 0x10418883090e7e 0x213428a803d007e) (w 0x2400580210062 0x6c0018001002e 0x158c2e888508037 0xbc00440218072)))) (q (q (q (w 0x27f40d340398002 0xc07680390992 0x201cc0090002 0xa201ec0090e7a) (w 0x2c001803d004a 0x2a012c01b0072 0x672012c02519e2 0x16a40d34029906a)) (q (w 0xcc135840b0b22 0x42019c1430056 0x4642680ed18da 0x5c01980030042) (w 0x94005801b0052 0x9c00dc0090002 0x278c07d87848043 0xc43c68c5f0ac6))) (q (q (w 0x2843c640258eee 0x9401980110efa 0x6c3ba87770042 0x2c00b80010006) (w 0x4c004c0a30012 0x4e01780008023 0xa405080fb0fd1 0x2c0098caf0ff2)) (q (w 0x1f8400187e30002 0x2c0038cb3000e 0x1efc69140018022 0xd0c00040039492) (w 0x1c00485cd0012 0x205c67087388003 0x20945f88826800f 0x2e17080008013))))) (q (q (q (q (w 0x2008c3330001 0x23e4000401384ca 0x6e0828000802f 0x2010c33b0001) (w 0xcfc00040258a26 0xc61788000804f 0x2019cbd30001 0x2f84000403993aa)) (q (w 0xfe69e8000807b 0x2020c28f0001 0x76400040439896 0x2e00580148003) (w 0x36aa003c0071049 0x1fe43aa89650946 0x13c01240158fee 0x12e1ea8744808f))) (q (q (w 0x1360558951024d 0x2072027c2d10e89 0x864025400d801a 0x20743c18025009e) (w 0xaf4026404b8022 0x9410882130e8a 0x4440e87830096 0x9465780250aca)) (q (w 0x942b2800c8097 0x12c00880250f56 0xf54108829c801b 0x1d1a025c0ab057a) (w 0x864109881f05a2 0x13600880250ac6 0x782027c1990049 0x158c40f89d9168e)))) (q (q (q (w 0x13402780230022 0xec262800d004a 0x8e0128cb3004a 0x1dea026c55f0049) (w 0x19ec49281f90692 0x1ddc0168db90f3e 0x32a400680230022 0xcc4b8402d804a)) (q (w 0x9401a883d006e 0xde13880248067 0x1d22028c02f0022 0x18442af804b8096) (w 0x7401285990c5e 0x864109881280a7 0xbc02880530abe 0x3401180250066))) (q (q (w 0x442de4033805a 0x7e411780518066 0xb40068023004a 0x8bc01240538066) (w 0x156028802d0066 0x1da406e8d71165d 0x1e7c42b824307da 0x442cc889d0cea)) (q (w 0x25246ee40598176 0x279c10c8213053a 0xafc4a5879e80b7 0x16402e8219059a) (w 0x2ec0288055029e 0xb40198053003a 0xb60068023004a 0x22c01280ed1961)))))))) (q (q (q (q (q (w 0x1fca019c011005a 0x259455f4051809a 0xfb470182ff003a 0x1343f9814f0fd2) (w 0x7401987730046 0xb4045800d05fe 0x1341f187f28047 0xb43b9802314d2)) (q (w 0xf744494023804a 0x9441e874907aa 0x1844025402d9042 0xb400e85990c5e) (w 0x942af882103b6 0xce02d85bc805b 0x15c0068025006a 0x84c4098820806b))) (q (q (w 0xb4012855f0432 0x2a016c011001a 0x223c15e80ab10e2 0x21bc3a7882710b2) (w 0xf0a005c4510f82 0x2ac68e874d092a 0x2c2de89e703c2 0x14cc17f884d08a2)) (q (w 0x34011802d004a 0x6c45a286968017 0x7e1f6801f08a2 0x7c40b8e3303c1) (w 0x1b6405d802501f6 0x166431789550c5a 0x260048758803f 0x78415f8d031b0d)))) (q (q (q (w 0x941ef80410012 0x166444e86ad0176 0x782004c01d003e 0x7c004800713ce) (w 0x2ec2cc862f12aa 0xb4012800b003a 0xd2003c00d0046 0x2602b800d0342)) (q (w 0x31c16883e30e0d 0x2e00e80fb02fa 0x2ec00580330049 0x8641098009003a) (w 0xb4012800700ba 0x1712003c00d0046 0x6c0074009836e 0x27d43a1838907c6))) (q (q (w 0x44003400b8056 0x2c940df8226800f 0x27640f0400f96a6 0x295200dc563103e) (w 0x864109881f13b2 0x7405d801b0ac6 0x942628207001e 0x340038023005a)) (q (w 0x32a401240078022 0x1b1c282400f800e 0xc640db82b90c6e 0x13042f185c504f2) (w 0x128c4b488b51b56 0xd243a886af0d62 0x275c3c5804108ae 0x14cc07d83df0ef6))))) (q (q (q (w 0x1e343bf876d09be 0x146c003800d0046 0x130200dc00f0ad2 0x11444eb878b1b26) (w 0xbfc426801113c6 0x3c0038023001a 0x2e4396400f8036 0x1db426f89e30556)) (q (w 0x1dec28d800d0046 0x1c00d877d001e 0x1e01280070076 0x24167400f80a2) (w 0xc6418b88b517ea 0x2b435884a3062a 0x2241a48755002a 0x1fdc66b89650082))) (w 0x1fac3c980fb07be 0x22c17f801d0ff2 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,132506923581613),(1,75264524642103369219375218),(3,819742001317994528),(4,41875570509840972059747190366326226975),(5,8892389116448726958096),(6,15436529822),(7,1080963976731189280),(8,193),(9,12148170866),(11,98415552807026),(12,314451149507437205782058904788316763471904),(14,14362787926),(16,183),(17,1139510771887005728),(18,46),(19,159),(20,9187564045425672339503),(21,1794187),(23,139104932995307),(24,1548467),(27,16107700288),(28,120410080436338),(30,139103388999794),(31,129207784521867),(33,139103993348269),(34,1058472913676345383),(35,1966310),(36,1085496156211109903),(39,1966314),(69,14564114486),(78,127007821758663),(111,9335137997465526657138),(118,9335174030109896605854),(126,1040430481513177223),(162,8671010155020405497970),(178,626470506329548898538252328992),(186,9298275986130812846194),(203,1810649),(204,16108044335),(211,1974484),(224,8523413684433464639535),(237,614090801749844775826272550943),(240,160949132097927575430135726094),(258,96716463893623736394522639),(281,86869069389854),(282,8671010164367126577199),(381,235851149991961),(383,15503917271),(397,1139539913509339336),(422,1139547609687883890),(429,117659959279639),(436,132506923581645),(505,8338910223695174844530),(509,118211795902578),(532,215421213946507966182945185807),(545,98968060395688),(611,129208120270962),(670,1135039063265132763),(720,1121514519010885746),(818,3547447),(870,1058472919313989746),(1030,1540278906014588953),(1062,136905372786903),(1083,1139547609016713330),(1117,1058473471284658290),(1169,1058472916629209118),(1197,3383639),(1269,126453501255696),(1273,1139528917520367730),(1312,16980320444),(1329,124259109585010),(1415,19647073926779507122053142),(1493,1139534962686836850),(1508,127008760782983),(1512,127008761258150),(1586,7969961829223347151006),(1623,126456051449903),(1624,131953609588783),(1625,128655074705455),(1699,131955757547609),(1701,2398328957001978265617),(1724,136352328237113),(1725,12886196257),(1750,126456722620463),(1758,571996609764109550677863374870),(1779,1139543212648104124),(1787,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2546962 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x137c00480190fd1 0xbfc00e87f90f26 0x3c659851b0116 0x3401180070ee6) (w 0xfa003c021004a 0x35ec00340098772 0x172a003c0270022 0x1994374829d008a)) (q (w 0xdec406869f12b6 0x3622c84c71b7a 0xe045e880fd0381 0x2eac53180430636) (w 0x1c0108025098e 0x110c1c48144801f 0xf40048043002e 0x3e00384c7001e))) (q (q (w 0xc44f94015808e 0xf7c0d38de70033 0x5943c5401b800e 0xf8c4f5401f8ee6) (w 0x746d6801f1a96 0x6c0178d7906b6 0x84012800f002a 0x9200ac04f001f)) (q (w 0x64520401b9bee 0x5417f8007034e 0x3c003801501be 0xd3401888768033) (w 0xe7c2348197083e 0x54003801901da 0x7e007801a802b 0x940f082130851)))) (q (q (q (w 0x8cc01080251966 0x740078025003e 0x6400a8d7906b6 0x3e6bd80070042) (w 0x8401282350331 0x131c29e4015800e 0x78433d82048033 0x1d246a382bd05f6)) (q (w 0x248c01b8cb10abe 0x8400a835b004a 0x560128199000e 0x352c2b183e30e41) (w 0xf7c4268003056a 0x8cc00380250052 0xa4426835b0036 0x1c0108025002a))) (q (q (w 0x9200ac0470007 0x319200fc0031b5a 0x69c1fd85a108c6 0x5600a80070042) (w 0x7841098219161d 0x15943a282bd0047 0xd6c0128233004a 0x5465780070042)) (q (w 0x840128003003e 0x9411a801a8007 0x207a00ac0070042 0x5400e8563001a) (w 0xc4128d79004a 0x1c01087e30156 0x946d687770e72 0xe45e48174801b))))) (q (q (q (w 0x131c00c83b50016 0x272005c02b000e 0x9400b81c114c6 0x110a00ac0070042) (w 0x22ec3668013037e 0x54002838907e6 0x782000c00106d2 0x1d1c3f880490156)) (q (w 0x158c0038021046a 0x8c3f84005804a 0x2009c5630e8e 0x4c263800b0012) (w 0x76c002835b1a96 0x35e400780250abe 0x1c00680210006 0x600380250466))) (q (w 0x1fbc3a280ab0045 0x346bc80250aca 0x601080030002 0x400382330049) (w 0x880271af6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h48 h55 h59 h61 h76 h95 h97 h103 h104
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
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
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1114 82),Z2097,Z3318⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u82 Z1319 82),Z2311,Z3632⟩,⟨Z659,Z1500,Z2647,Z3878⟩,⟨(R u82 Z914 82),(R u103 Z1778 103),(R (R Z2934 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u95 Z1166 95),(R u98 Z2148 98),Z3417⟩,⟨Z492,(R u95 Z1368 95),(R u48 Z2344 48),Z3733⟩,⟨Z724,Z1535,(R u55 Z2712 55),Z3913⟩,⟨Z964,(R u104 (R u98 Z1837 98) 104),Z2989,Z3991⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2198,Z3498⟩,⟨Z554,Z1402,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3774⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1597 95) 127),Z2776,(R Z3932 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z3017,Z4015⟩⟩,⟨⟨⟨Z317,Z4144,Z317,Z317⟩,Z1260,(R u48 Z2242 48),Z3575⟩,⟨Z630,Z1447,Z2598,Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2817 55) 63),Z3955⟩,⟨Z1069,(R u104 (R u103 Z2044 103) 104),Z3196,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2106,Z3324⟩,⟨⟨(R u1 Z420 1),Z4164,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z665,Z1504,Z2679,Z3896⟩,⟨Z926,(R u103 Z1791 103),Z2948,Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u98 Z2157 98),Z3452⟩,⟨Z517,Z1375,Z2363,Z3741⟩,⟨(R (R Z750 u31 31) u47 47),Z1542,Z2733,Z3917⟩,⟨Z970,Z1872,Z2994,Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1223,(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨(R Z559 u76 76),Z1407,(R Z2537 u97 97),Z3810⟩,⟨(R u48 Z790 48),Z1606,Z2787,(R Z3936 u76 76)⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4148,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1274,(R (R Z2271 u76 76) u112 112),Z3589⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u55 Z2606 55),Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),Z2859,Z3959⟩,⟨(R u18 Z1077 18),(R (R u104 Z2063 104) u112 112),(R (R Z3201 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u55 Z1136 55),(R Z2115 u97 97),Z3333⟩,⟨(R u65 Z440 65),Z1341,(R u48 Z2330 48),Z3697⟩,⟨Z695,Z1513,Z2690,Z3901⟩,⟨Z940,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,Z1191,Z2166,Z3465⟩,⟨Z524,(R u95 Z1384 95),Z2375,Z3760⟩,⟨(R Z772 u111 111),Z1548,(R (R Z2748 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨(R u18 Z981 18),Z1886,Z3001,Z4007⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,Z1228,Z2223,Z3543⟩,⟨(R Z563 u76 76),Z1424,(R u34 (R u18 Z2557 18) 34),Z3820⟩,⟨Z794,(R (R Z1629 u31 31) u64 64),Z2794,Z3940⟩,⟨Z1038,(R u98 Z1948 98),Z3117,Z4026⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4152,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1286,Z2276,Z3596⟩,⟨Z646,(R u95 Z1474 95),Z2624,Z3863⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R u104 Z2897 104),Z3963⟩,⟨(R u18 Z1087 18),Z2083,Z3223,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4071,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u55 Z1148 55),(R u34 Z2125 34),Z3359⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2339,Z3718⟩,⟨Z720,Z1520,Z2699,Z3907⟩,⟨Z953,(R u104 (R u98 Z1826 98) 104),Z2969,Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4114,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨Z530,Z1398,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3765⟩,⟨Z780,(R u127 (R u95 Z1589 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3925 u76 76)⟩,⟨Z995,(R u103 Z1894 103),Z3010,Z4011⟩⟩,⟨⟨⟨Z302,Z4132,Z302,Z302⟩,Z1247,(R u48 Z2230 48),Z3560⟩,⟨Z618,Z1438,(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨Z805,(R u95 Z1640 95),Z2805,Z3946⟩,⟨Z1058,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨Z347,Z4156,Z347,Z347⟩,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3616⟩,⟨Z652,(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),Z3967⟩,⟨(R u82 Z1107 82),Z2091,(R (R Z3227 u125 125) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),Z2100,Z3319⟩,⟨⟨(R u1 Z411 1),Z4161,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1322 82),Z2320,Z3637⟩,⟨Z660,Z1501,Z2664,Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,(R (R Z2935 u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u95 Z1169 95),(R u98 Z2151 98),Z3434⟩,⟨(R (R Z509 u66 66) u76 76),Z1370,(R u48 Z2345 48),Z3735⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R u55 Z2713 55),Z3914⟩,⟨Z966,(R u98 Z1839 98),Z2990,Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1215,Z2200,Z3500⟩,⟨Z556,Z1403,Z2488,Z3793⟩,⟨Z785,(R u127 (R u95 Z1598 95) 127),Z2781,(R Z3933 u76 76)⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3071,Z4016⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4145,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1265,Z2252,Z3578⟩,⟨Z631,Z1452,(R u55 Z2600 55),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2821 55) 63),Z3956⟩,⟨Z1070,(R u104 (R u103 Z2047 103) 104),(R (R Z3198 u61 61) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,Z2109,Z3325⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z670,Z1507,Z2680,Z3897⟩,⟨Z934,Z1792,Z2958,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R u98 Z2158 98),Z3460⟩,⟨Z518,(R u95 Z1378 95),Z2364,Z3756⟩,⟨(R u95 Z762 95),Z1545,Z2736,(R Z3918 u76 76)⟩,⟨(R u18 Z971 18),(R Z1875 u39 39),Z2995,Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R Z2220 u123 123),Z3524⟩,⟨(R Z560 u76 76),Z1412,(R Z2538 u97 97),Z3813⟩,⟨Z791,Z1617,Z2788,(R Z3937 u76 76)⟩,⟨Z1025,(R u104 (R u98 Z1942 98) 104),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4149,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1277,(R (R Z2272 u76 76) u112 112),Z3591⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u55 Z2607 55),Z3859⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2860 55),Z3960⟩,⟨(R u18 Z1081 18),Z2064,Z3220,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4065,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u55 Z1139 55),(R Z2116 u97 97),Z3337⟩,⟨(R u65 Z443 65),Z1344,(R u48 Z2331 48),Z3704⟩,⟨Z703,Z1515,Z2691,Z3902⟩,⟨Z948,(R u34 Z1803 34),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4097,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1192,Z2170,Z3467⟩,⟨Z525,(R Z1391 u123 123),(R Z2377 u112 112),Z3762⟩,⟨Z777,(R u127 (R u95 Z1583 95) 127),(R Z2749 u119 119),(R Z3922 u76 76)⟩,⟨(R u18 Z982 18),Z1888,Z3003,Z4008⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,Z1229,(R u48 Z2224 48),Z3546⟩,⟨Z571,Z1427,(R u34 (R u18 Z2560 18) 34),Z3821⟩,⟨(R u48 Z795 48),(R (R Z1630 u31 31) u64 64),Z2795,Z3943⟩,⟨Z1043,(R u104 (R u103 Z1985 103) 104),(R (R Z3118 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4153,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1288,Z2283,Z3613⟩,⟨Z648,(R u95 Z1475 95),Z2630,Z3864⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2898,Z3964⟩,⟨(R u18 Z1089 18),Z2086,(R (R Z3224 u125 125) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4072,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1150 u31 31),(R u34 Z2131 34),Z3385⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2341 48),Z3719⟩,⟨Z721,Z1529,Z2700,Z3908⟩,⟨Z961,(R u98 Z1827 98),Z2971,Z3987⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3493⟩,⟨Z531,Z1399,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3767⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1592 95) 127),Z2753,(R Z3926 u76 76)⟩,⟨(R u82 Z997 82),Z1898,Z3013,Z4012⟩⟩,⟨⟨⟨Z305,Z4141,Z305,Z305⟩,Z1248,Z2233,Z3561⟩,⟨Z621,(R Z1441 u76 76),(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨Z817,Z1643,(R u63 (R u55 Z2808 55) 63),Z3947⟩,⟨Z1059,(R u104 (R u103 Z2040 103) 104),(R Z3123 u128 128),Z4031⟩⟩,⟨⟨⟨(R Z378 u40 40),Z4157,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨Z653,(R u95 Z1485 95),(R Z2643 u119 119),Z3874⟩,⟨(R u82 Z909 82),Z1746,Z2912,Z3970⟩,⟨(R u82 Z1108 82),Z2093,(R Z3228 u125 125),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),Z2102,Z3321⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z663,Z1502,Z2670,Z3881⟩,⟨Z917,(R u103 Z1789 103),(R (R Z2938 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u95 Z1172 95),(R u98 Z2152 98),Z3437⟩,⟨Z512,(R u95 Z1372 95),Z2361,Z3737⟩,⟨(R (R Z748 u31 31) u47 47),Z1539,(R u55 Z2716 55),Z3915⟩,⟨Z967,Z1852,Z2991,Z3996⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1217,Z2211,Z3505⟩,⟨Z557,Z1404,Z2511,Z3794⟩,⟨(R u48 Z786 48),(R u127 (R u95 Z1599 95) 127),Z2782,(R Z3934 u76 76)⟩,⟨(R u82 Z1011 82),(R u104 (R u98 Z1932 98) 104),(R (R Z3092 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4146,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1268,Z2257,Z3579⟩,⟨Z632,Z1453,(R u55 Z2601 55),Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2824 55) 63),Z3957⟩,⟨Z1074,(R u104 Z2053 104),(R (R Z3199 u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1130,(R Z2112 u97 97),Z3327⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z671,Z1509,Z2681,Z3899⟩,⟨Z935,(R Z1796 u97 97),(R (R Z2959 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4091,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1187,(R u98 Z2160 98),Z3462⟩,⟨Z519,(R u95 Z1379 95),Z2365,Z3758⟩,⟨(R u95 Z764 95),Z1546,Z2745,(R Z3919 u76 76)⟩,⟨(R u18 Z972 18),(R u103 Z1880 103),Z2997,Z4005⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,(R (R Z2221 u111 111) u123 123),Z3525⟩,⟨(R Z561 u76 76),Z1413,(R Z2539 u97 97),Z3817⟩,⟨(R u48 Z792 48),(R Z1627 u31 31),Z2789,(R Z3938 u76 76)⟩,⟨Z1032,(R u104 (R u98 Z1943 98) 104),Z3111,Z4023⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4150,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1280,(R (R Z2274 u76 76) u112 112),Z3593⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R u55 Z2613 55),Z3860⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R u55 Z2863 55),Z3961⟩,⟨(R u18 Z1082 18),Z2076,Z3221,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1142 55),Z2117,Z3339⟩,⟨(R u65 Z446 65),Z1349,(R u48 Z2332 48),Z3706⟩,⟨Z718,Z1516,Z2696,Z3903⟩,⟨Z950,(R u34 Z1813 34),Z2965,Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1196,Z2174,Z3488⟩,⟨Z528,Z1394,(R Z2379 u112 112),Z3763⟩,⟨Z778,(R u127 (R u95 Z1586 95) 127),(R (R Z2750 u119 119) u125 125),(R Z3923 u76 76)⟩,⟨(R u18 Z983 18),(R u103 Z1892 103),Z3004,Z4009⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,(R u48 Z2228 48),Z3553⟩,⟨Z588,Z1429,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u48 Z796 48),(R (R Z1631 u31 31) u64 64),Z2802,Z3944⟩,⟨Z1046,(R u104 (R u103 Z1988 103) 104),(R (R Z3119 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4154,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1290 18),(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨Z650,(R u95 Z1476 95),Z2636,Z3866⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R u104 Z2901 104),Z3965⟩,⟨(R u18 Z1094 18),Z2088,(R (R Z3225 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1157 95),(R u34 Z2137 34),Z3399⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2342 48),Z3722⟩,⟨Z722,Z1530,(R u55 Z2703 55),Z3911⟩,⟨Z962,(R u98 Z1828 98),Z2972,Z3988⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3495⟩,⟨Z532,Z1400,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3769⟩,⟨Z782,(R u127 (R u95 Z1594 95) 127),Z2755,(R Z3929 u76 76)⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),Z3015,Z4013⟩⟩,⟨⟨⟨Z308,Z4142,Z308,Z308⟩,Z1256,(R u48 Z2235 48),Z3572⟩,⟨Z622,(R Z1443 u76 76),(R u98 (R u82 Z2587 82) 98),Z3840⟩,⟨(R (R Z828 u76 76) u112 112),(R Z1658 u128 128),(R u63 (R u55 Z2811 55) 63),Z3950⟩,⟨Z1064,(R u104 (R u103 Z2041 103) 104),Z3177,Z4032⟩⟩,⟨⟨⟨(R u104 Z383 104),Z4158,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u18 Z1305 18),Z2307,Z3619⟩,⟨Z654,(R u95 Z1487 95),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z910 82),(R Z1769 u39 39),Z2922,Z3971⟩,⟨(R u82 Z1109 82),Z2094,(R Z3229 u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),Z2103,Z3323⟩,⟨⟨(R u1 Z417 1),Z4163,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),(R Z2324 u111 111),Z3641⟩,⟨Z664,Z1503,Z2678,(R Z3895 u76 76)⟩,⟨Z922,(R u103 Z1790 103),Z2946,Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1178 u119 119),(R u98 Z2154 98),Z3439⟩,⟨Z513,(R u95 Z1373 95),Z2362,Z3739⟩,⟨(R (R Z749 u31 31) u47 47),Z1541,Z2732,Z3916⟩,⟨Z969,Z1861,Z2992,Z3997⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3509⟩,⟨Z558,Z1406,Z2525,Z3800⟩,⟨(R u48 Z787 48),(R u95 Z1600 95),Z2783,(R Z3935 u76 76)⟩,⟨Z1021,(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨Z331,Z4147,Z331,Z331⟩,Z1271,(R Z2270 u112 112),Z3582⟩,⟨Z633,Z1455,Z2604,Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1714 34),(R u55 (R Z2829 u39 39) 55),Z3958⟩,⟨Z1076,(R u104 Z2056 104),(R (R Z3200 u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4063,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u55 Z1133 55),(R Z2114 u97 97),Z3328⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2329,Z3670⟩,⟨Z690,Z1510,Z2682,Z3900⟩,⟨Z937,Z1799,(R (R Z2960 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4093,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1190,(R u98 Z2163 98),Z3463⟩,⟨Z522,Z1381,Z2374,Z3759⟩,⟨(R u95 Z767 95),Z1547,(R (R Z2747 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨(R u18 Z974 18),(R u103 Z1881 103),Z2998,Z4006⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨(R Z562 u76 76),Z1415,(R u34 (R u18 Z2551 18) 34),Z3818⟩,⟨(R u48 Z793 48),(R (R Z1628 u31 31) u64 64),Z2793,(R Z3939 u76 76)⟩,⟨Z1037,(R u104 (R u98 Z1944 98) 104),Z3112,Z4024⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4151,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1282,(R (R Z2275 u76 76) u112 112),Z3595⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),Z2623,Z3861⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R u55 Z2866 55),Z3962⟩,⟨(R u18 Z1083 18),Z2080,Z3222,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u55 Z1145 55),(R u34 Z2119 34),Z3341⟩,⟨(R u65 Z447 65),(R Z1362 u31 31),(R u48 Z2333 48),Z3716⟩,⟨Z719,Z1519,Z2697,Z3904⟩,⟨Z952,(R u34 Z1815 34),Z2966,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2185,Z3489⟩,⟨Z529,Z1395,(R Z2381 u112 112),Z3764⟩,⟨Z779,(R u127 (R u95 Z1588 95) 127),(R Z2751 u125 125),(R Z3924 u76 76)⟩,⟨(R u18 Z985 18),(R u103 Z1893 103),Z3007,Z4010⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,Z1236,(R u48 Z2229 48),Z3559⟩,⟨Z590,Z1433,(R u98 (R u82 Z2577 82) 98),Z3833⟩,⟨(R u48 Z797 48),(R u95 Z1633 95),Z2804,Z3945⟩,⟨Z1053,(R u104 (R u103 Z1991 103) 104),(R (R Z3120 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4155,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3615⟩,⟨Z651,Z1478,(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R u104 Z2904 104),Z3966⟩,⟨(R u82 Z1103 82),Z2089,(R (R Z3226 u125 125) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1160 95),(R u98 Z2145 98),Z3412⟩,⟨(R Z484 u2 2),(R (R Z1367 u31 31) u59 59),(R u48 Z2343 48),Z3724⟩,⟨Z723,Z1533,(R u55 Z2704 55),Z3912⟩,⟨Z963,(R u104 (R u98 Z1836 98) 104),Z2978,Z3989⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1205,(R (R Z2196 u47 47) u59 59),Z3496⟩,⟨Z551,Z1401,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3773⟩,⟨Z783,(R u127 (R u95 Z1595 95) 127),Z2773,(R Z3930 u76 76)⟩,⟨(R u82 Z1000 82),Z1905,Z3016,Z4014⟩⟩,⟨⟨⟨Z314,Z4143,Z314,Z314⟩,Z1259,(R u48 Z2240 48),Z3574⟩,⟨Z628,(R Z1445 u76 76),Z2594,Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2815 55) 63),Z3951⟩,⟨Z1065,(R u104 (R u103 Z2043 103) 104),Z3194,Z4033⟩⟩,⟨⟨⟨(R u104 Z388 104),Z4159,(R u104 Z388 104),(R u104 Z388 104)⟩,(R u82 Z1316 82),Z2309,Z3620⟩,⟨Z657,Z1490,(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u82 Z912 82),(R u103 Z1777 103),(R (R Z2933 u59 59) u61 61),Z3973⟩,⟨(R u82 Z1113 82),Z2096,Z3317,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
