import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2572667 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113259361976336) (lf 155655) (lf 155655)) (lf 12081004712) (lf 127008023044231) (lf 1062978719843958954)) (node (node (lf 43433863553039) (lf 136352327729216) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 12322848423588720623686) (lf 139104933028083)) (node (lf 117108257235091) (lf 133603213598867) (lf 14295916693) (lf 3359007)) (node (lf 6862900449933387776138) (lf 68723570860061) (lf 1024085) (lf 3539287))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 14564335817) (lf 130307900154029)) (node (node (lf 96217938911371) (lf 136354877866086) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510351) (lf 7583965261) (lf 1693419988130136120)) (node (lf 118207768879239) (lf 16443154611) (lf 118761685926086) (lf 3309867)) (node (lf 86441664369572614550798350) (lf 106115557138589) (lf 1585318751787155488) (lf 3178857))) (node (node (node (lf 900812294115631238) (lf 126454441230366) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 12175328519691929477130) (lf 16175145169)) (node (lf 97316510998665) (lf 62126769446957) (lf 1728595) (lf 2072825)) (node (lf 119309428007061) (lf 11511308765289616048152) (lf 66526426767385) (lf 3350935)) (node (lf 18144022437905) (lf 11806208975238779502624) (lf 127558852821190) (lf 3482023))) (node (node (node (lf 13624270987) (lf 1966192) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 630859) (lf 133605898215603)) (node (lf 3422773267) (lf 106114751733905) (lf 133605361377491) (lf 3449251)) (node (lf 87421711769747) (lf 11584834533905444192282) (lf 6107586587) (lf 3162443)) (node (lf 88521357598865) (lf 56630687899719) (lf 132506789404873) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 1324083581899038726) (lf 1646665) (lf 68727060930667)) (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 15906349229) (lf 113813078204559) (lf 139104664576181)) (node (lf 954862087519248530) (lf 3825639475) (lf 1098997070630109332) (lf 3490079)) (node (lf 103914386186389) (lf 68723839311917) (lf 1024029) (lf 3244381))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 14564270217) (lf 1135037413930401964)) (node (node (lf 113810124955783) (lf 138554169589866) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688294) (lf 7583965201) (lf 16712114361)) (node (lf 963857191877664914) (lf 16443220149) (lf 1777753) (lf 3211569)) (node (lf 88521357615247) (lf 9298023808194401697964) (lf 133606435250403) (lf 3359083))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 129207314784459) (lf 1085497268139327664)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 63228026216531) (lf 2040001)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 136903762043081) (lf 3506497)) (node (lf 2214846481) (lf 12953559201) (lf 127008761233574) (lf 3424627))) (node (node (node (lf 24740152582155) (lf 105565599039546) (lf 24740152582155) (lf 24740152582155)) (lf 1417261) (lf 893005) (lf 133605831098546)) (node (lf 12013707411) (lf 8855301943827497287824) (lf 981902380739747986) (lf 3383707)) (node (lf 102814874558611) (lf 103366643826858) (lf 14698561738) (lf 3342667)) (node (lf 106113677893785) (lf 12027664488512367419398) (lf 1117024664621465800) (lf 3408255)))) (node (node (node (node (lf 2617319431) (lf 1245208) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 4899528713) (lf 68727060930605)) (node (node (lf 96216999387275) (lf 128657222615126) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349391) (lf 114363102445710) (lf 1135043461982617780)) (node (lf 47830836387863) (lf 7852204085) (lf 103366625961301253300994070) (lf 3227941)) (node (lf 720662262378037388) (lf 106115557187757) (lf 778319) (lf 3473761))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 50033081294923) (lf 62129722499121)) (node (node (lf 7600770206283894702214) (lf 138555109113976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1450033) (lf 114912858284177) (lf 8389566573)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 5973401625) (lf 3391797)) (node (lf 87971601793174) (lf 4228341807) (lf 1892455) (lf 3539307))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 120410416439435) (lf 63228563054643)) (node (lf 7674638256168252850312) (lf 106114751783081) (lf 12470512451469814947858) (lf 3187075)) (node (lf 32437673631771) (lf 1116998273120764056) (lf 136903761928345) (lf 3195205)) (node (lf 4362346525) (lf 869298094524989600) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 13758980237) (lf 66528306159669)) (node (lf 14161207443) (lf 63225878454323) (lf 5973385299) (lf 3522833)) (node (lf 120409073885339) (lf 102816283967642) (lf 120410617757850) (lf 3490127)) (node (lf 864779649745649808) (lf 127007486189767) (lf 1630362445917470794) (lf 3539327)))) (node (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 126455515504774) (lf 14027399367) (lf 132507057873101)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 11142049619144025096206) (lf 5436465225) (lf 66528305946681)) (node (lf 87421443301523) (lf 93091568025198314593337364) (lf 119311441748167) (lf 3162407)) (node (lf 846764701413179532) (lf 139100906021045) (lf 6376087583) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 102265185058846) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 58829174300683) (lf 1657386792527724592)) (node (lf 82209907429036952849072136) (lf 35737416622097) (lf 1080978823360118984) (lf 16980484285)) (node (lf 101715631349911) (lf 66524816023593) (lf 66526426865689) (lf 3391803)) (node (lf 1318945) (lf 1581121) (lf 1612345848116297766) (lf 3285391))) (node (node (node (lf 11476770955) (lf 1753174) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 1053955576194228362) (lf 1666395090623021106)) (node (lf 5570207763) (lf 132504104607919) (lf 118211795902611) (lf 3285391)) (node (lf 32437673615371) (lf 33539064422427) (lf 1117012018962432152) (lf 3342661)) (node (lf 4362346513) (lf 1745101) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 1171471) (lf 119859653066816) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 1062963875027697804) (lf 66528305913909)) (node (lf 7748434236364146507923) (lf 1378164161628233746) (lf 729173) (lf 3375385)) (node (lf 120407194820747) (lf 35738222026781) (lf 745501) (lf 3359063)) (node (lf 160532187676712) (lf 127007083520135) (lf 130307900137643) (lf 95667175669776))))) (node (node (node (node (node (lf 141838208024582) (lf 119856431841296) (lf 141838208024582) (lf 141838208024582)) (lf 1368103) (lf 963883583378350214) (lf 129758144315562)) (node (node (lf 25840603750411) (lf 138551351017536) (lf 25840603750411) (lf 25840603750411)) (lf 11879686285) (lf 12322848423588720623630) (lf 136905641320661)) (node (lf 99516339658901) (lf 102266662445202) (lf 16443449557) (lf 3408159)) (node (lf 8043492070650799079562) (lf 35738221977629) (lf 696349) (lf 3211609))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 15638077641) (lf 1135039063399416012)) (node (node (lf 113810124955787) (lf 138553901154406) (lf 113810124955787) (lf 113810124955787)) (lf 97318524477583) (lf 5436448785) (lf 1693419987324829752)) (node (lf 118208171532435) (lf 12685090997) (lf 118761685926038) (lf 3359023)) (node (lf 86441664369572614550765582) (lf 106115557073053) (lf 1859683) (lf 3211625))) (node (node (node (lf 1138699) (lf 128653464518686) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 120410416455883) (lf 16175145137)) (node (lf 114910844559501) (lf 35737416572945) (lf 50033618231379) (lf 2072817)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 103972048106303450790821912) (lf 3375425)) (node (lf 35736342749209) (lf 11806208975238511067168) (lf 127558852821158) (lf 3506545))) (node (node (node (lf 11476885643) (lf 1982578) (lf 11476885643) (lf 11476885643)) (lf 837765199746654346) (lf 7315497035) (lf 134156727894226)) (node (lf 5570256915) (lf 132503030800529) (lf 120410953375891) (lf 3482023)) (node (lf 87421711769739) (lf 103916399648939) (lf 6107521051) (lf 3195211)) (node (lf 106113677910169) (lf 56630687948871) (lf 132506789404841) (lf 3416479)))) (node (node (node (node (lf 9799024774) (lf 138548129792016) (lf 9799024774) (lf 9799024774)) (lf 1324114368224616454) (lf 5436416071) (lf 62129722712109)) (node (node (lf 43433863667727) (lf 131955220676686) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 114363102478534) (lf 134706483601589)) (node (lf 1237015) (lf 4094074931) (lf 1761367) (lf 3522847)) (node (lf 103914386186381) (lf 68723839311901) (lf 12839492371139302883356) (lf 3318163))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (lf 7046766601) (lf 15638012041) (lf 1135039063399170220)) (node (node (lf 113811198697607) (lf 133057014022256) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 132505178595533) (lf 16712016089)) (node (lf 963857191877664902) (lf 16443154581) (lf 5973401685) (lf 3162419)) (node (lf 87421577519247) (lf 4362592315) (lf 15705358563) (lf 3391851))) (node (node (node (lf 2885804043) (lf 1425454) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 120410282221707) (lf 1990771)) (node (lf 7674566190327676371080) (lf 106114751783085) (lf 50033618214931) (lf 1974465)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 119311441666201) (lf 3522881)) (node (lf 4362346527) (lf 12953526449) (lf 1908841) (lf 3539315))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 7315496973) (lf 2007157)) (node (lf 14161191059) (lf 8855301943827363070096) (lf 1089988771796639890) (lf 3211529)) (node (lf 120407060603027) (lf 103366643826842) (lf 120410617757850) (lf 3359055)) (node (lf 106113677893777) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 3441023)))) (node (node (node (node (lf 4764803079) (lf 102264782405656) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 5973352521) (lf 13429734148749316948012)) (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 26941189316623) (lf 113813011087502) (lf 2039929)) (node (lf 47830836371475) (lf 4094074901) (lf 12617996333166656897046) (lf 3260709)) (node (lf 846764701413228692) (lf 106115557187741) (lf 778271) (lf 3490145))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 43435877294091) (lf 62129454063665)) (node (lf 7600842263877932630150) (lf 35737416622125) (lf 132505178595473) (lf 1711436585663037500)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 66526426882073) (lf 3211577)) (node (lf 87971601793166) (lf 4228341791) (lf 57731273482279) (lf 3178861))) (node (node (node (lf 5033517067) (lf 1523770) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 129206509461643) (lf 1666395641519816786)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 12470512453668838203410) (lf 3195139)) (node (lf 50029859676187) (lf 1116994424494424216) (lf 1117012018962530504) (lf 3227973)) (node (lf 35736342700049) (lf 178126521466952) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 774704907479523466) (lf 136351925076026) (lf 774704907479523466) (lf 774704907479523466)) (lf 7315267629) (lf 15906513101) (lf 68727329415221)) (node (lf 12013756563) (lf 63225475784723) (lf 696403) (lf 3178773)) (node (lf 102815008776339) (lf 1548349) (lf 745557) (lf 3539279)) (node (lf 864779649745617040) (lf 113812943986823) (lf 1630362445917470762) (lf 83572547584016)))) (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 14564270279) (lf 132507057873069)) (node (node (lf 96217938927759) (lf 138553095848026) (lf 96217938927759) (lf 96217938927759)) (lf 11142112670088899674126) (lf 7583965263) (lf 66527500640313)) (node (lf 118207768879251) (lf 12416622771) (lf 119311441748119) (lf 3211559)) (node (lf 1302559) (lf 103916399599773) (lf 6376054863) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 105563719991326) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 58829979607051) (lf 1657386792259289136)) (node (lf 79724190736521) (lf 62126769446959) (lf 1080978823360118928) (lf 139104597409980)) (node (lf 119307817394327) (lf 66524816023577) (lf 8120901705) (lf 3522875)) (node (lf 18144022470673) (lf 35738356228145) (lf 1612345298024710182) (lf 3375473))) (node (node (node (lf 13624254603) (lf 1785946) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 1053962173263995018) (lf 134706483716307)) (node (lf 1812127763) (lf 132503030849681) (lf 133605361361107) (lf 3293443)) (node (lf 50029859659787) (lf 32439015923739) (lf 1117012018828214424) (lf 3162439)) (node (lf 88521357631641) (lf 14228750536) (lf 13282160193960348811304) (lf 3187075))) (node (node (node (lf 17043571204107) (lf 126456722931776) (lf 17043571204107) (lf 17043571204107)) (lf 12684992683) (lf 1695823) (lf 13724918087124272185396)) (node (lf 46732801122323) (lf 102816485367955) (lf 958549) (lf 3424537)) (node (lf 120409073901723) (lf 68723839311931) (lf 8389353557) (lf 3408215)) (node (lf 1417385) (lf 127008023109831) (lf 129207851638955) (lf 1179664))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 56628003282983) (lf 1035941177416278150) (lf 129207784521898)) (node (node (lf 43432789794827) (lf 119860592590926) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 12322848423588720590862) (lf 136905641320629)) (node (lf 117108525703317) (lf 133052988022930) (lf 14564368533) (lf 3440927)) (node (lf 1286173) (lf 68723839311925) (lf 1024077) (lf 3391835))) (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 14027399305) (lf 1135039063399415980)) (node (node (lf 113811198697611) (lf 131957099724906) (lf 113811198697611) (lf 113811198697611)) (lf 96218744414351) (lf 7583965257) (lf 13872496542763149099064)) (node (lf 118208171532423) (lf 12416622741) (lf 118761685827734) (lf 3457327)) (node (lf 86441664369572064459407374) (lf 139100905971869) (lf 63229100089443) (lf 3309929))) (node (node (node (lf 2885787659) (lf 131951999451166) (lf 2885787659) (lf 2885787659)) (lf 58827831877675) (lf 129206509478091) (lf 132506789224625)) (node (lf 114910844559497) (lf 62126769446953) (lf 63227757764691) (lf 2072769)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 136903762043093) (lf 3440961)) (node (lf 2214846489) (lf 12953559225) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 13624369291) (lf 2031736) (lf 13624369291) (lf 13624369291)) (lf 1053937981860438154) (lf 663629) (lf 134156727894194)) (node (lf 5570453523) (lf 132504104607889) (lf 133605092909203) (lf 3514795)) (node (lf 102815008792731) (lf 103916399583387) (lf 12765570287405265141786) (lf 3244363)) (node (lf 106113677910161) (lf 47834057990151) (lf 136904835915977) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 5973286983) (lf 68726792478765)) (node (node (lf 81605370723237347941498886) (lf 136353267253326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 936862535504150670) (lf 1117027414004367540)) (node (lf 17044108140563) (lf 7852171315) (lf 48934106488855) (lf 3178789)) (node (lf 103914386137229) (lf 95509714816837451367415836) (lf 778331) (lf 3375457))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 96768768655502) (lf 114912858316945) (lf 1121530463204868280)) (node (lf 963857191810515078) (lf 9002857885867424759956) (lf 5973401673) (lf 3277107)) (node (lf 720663361889681550) (lf 4362592303) (lf 16242229475) (lf 3457387))) (node (node (node (lf 5033287691) (lf 105564793733166) (lf 5033287691) (lf 5033287691)) (lf 10994520702001000833034) (lf 129206375243915) (lf 64329148555347)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 63227757748243) (lf 138555110064320)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 136903762043033) (lf 3547567)) (node (lf 2214830105) (lf 12953526433) (lf 66528037642343) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 14027432139) (lf 68727597867123)) (node (lf 10403111059) (lf 1466419) (lf 1089990970819895442) (lf 3211535)) (node (lf 102814874558603) (lf 103366643761306) (lf 14698561690) (lf 3440975)) (node (lf 106113677861009) (lf 12027736550504451858438) (lf 1117024664621220008) (lf 3473791)))) (node (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 95668787273862) (lf 7047094345) (lf 13429788191944845393964)) (node (node (lf 87420906365063) (lf 126458467762266) (lf 87420906365063) (lf 87420906365063)) (lf 25841409253391) (lf 1712209) (lf 66528306077785)) (node (lf 47830836371463) (lf 7852236853) (lf 12617996333166656798742) (lf 3309861)) (node (lf 846764701413228684) (lf 139101174472891) (lf 6376087639) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 58829979639883) (lf 1657386792527921232)) (node (lf 1187857) (lf 35737416622121) (lf 132505178579089) (lf 16980549869)) (node (lf 84122774184073) (lf 66524279119897) (lf 8120901717) (lf 3309881)) (node (lf 87971601760398) (lf 4228243487) (lf 56631493189671) (lf 3244397))) (node (node (node (lf 9597722763) (lf 1572928) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 129207314768011) (lf 1666395641519816754)) (node (lf 1204243) (lf 132503030849705) (lf 120410953392339) (lf 3227907)) (node (lf 32437673615379) (lf 1116998273120665752) (lf 977398781112287384) (lf 3260741)) (node (lf 2214797329) (lf 1679561) (lf 66527500754985) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 14027432077) (lf 68727597867093)) (node (lf 14161240211) (lf 63225878437907) (lf 7852433491) (lf 3277077)) (node (lf 120407194820755) (lf 35738222026805) (lf 745549) (lf 3162451)) (node (lf 864779649611399312) (lf 127008023060679) (lf 1630362445917274154) (lf 85771570872336)))) (node (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 15638012103) (lf 139104127639757)) (node (node (lf 113810124972175) (lf 128658296356966) (lf 113810124972175) (lf 113810124972175)) (lf 11142112670088899641358) (lf 5436465169) (lf 1693419988130267224)) (node (lf 87421443301511) (lf 12685058227) (lf 119311441649815) (lf 3309863)) (node (lf 17044242358287) (lf 139100906021037) (lf 6376054815) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 113260301500446) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 12175256455500821782538) (lf 16175177961)) (node (lf 114908697059465) (lf 62125695688721) (lf 1080978823360086160) (lf 778303)) (node (lf 101715094446217) (lf 66524279021593) (lf 5973286937) (lf 3277117)) (node (lf 35736342749213) (lf 35738222010417) (lf 128108608413863) (lf 3441009))) (node (node (node (lf 10403045515) (lf 1884262) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 1053962173398212746) (lf 134706483716275)) (node (lf 3422740499) (lf 106114751766673) (lf 120410819158163) (lf 3326211)) (node (lf 50031738740763) (lf 11584834534455804051482) (lf 1794139) (lf 3211591)) (node (lf 88521357631633) (lf 1630279) (lf 13282196222757367775272) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 128655746220096) (lf 25840603766799) (lf 25840603766799)) (lf 11611234445) (lf 44535523139655) (lf 13724936101522781667380)) (node (lf 10182981059645553156114) (lf 133603213615283) (lf 14564368595) (lf 3522841)) (node (lf 120409073868947) (lf 68723570860085) (lf 8389353549) (lf 3424599)) (node (lf 1482921) (lf 118211393151111) (lf 129758144512202) (lf 102264245534736))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 1035945575462789254) (lf 1941613)) (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 12684992653) (lf 12322848423038629232654) (lf 139104664576213)) (node (lf 954862087250813074) (lf 1482805) (lf 16443416725) (lf 3473695)) (node (lf 86322065875085) (lf 35738221912093) (lf 630813) (lf 3490139))) (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 15638143177) (lf 1080994218401956012)) (node (node (lf 96217938911367) (lf 136355146301546) (lf 96217938911367) (lf 96217938911367)) (lf 792729753094504590) (lf 5436416017) (lf 16712114393)) (node (lf 711652314142883974) (lf 16443187381) (lf 118211594469526) (lf 3522863)) (node (lf 88521357615255) (lf 139100905906333) (lf 194620672491619) (lf 3342697))) (node (node (node (lf 5033271307) (lf 136350046027806) (lf 5033271307) (lf 5033271307)) (lf 58827831894059) (lf 113813212455051) (lf 16174948529)) (node (lf 114910844690577) (lf 62126769446929) (lf 63227623530515) (lf 2040049)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 119311441764505) (lf 3473729)) (node (lf 35736342749201) (lf 12953559217) (lf 127558852591782) (lf 3391859))) (node (node (node (lf 13624500363) (lf 2064508) (lf 13624500363) (lf 13624500363)) (lf 1053944578930204810) (lf 7315529805) (lf 134156727763122)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 133605361344659) (lf 3547567)) (node (lf 120407194837147) (lf 102816351084699) (lf 120410684874907) (lf 3293515)) (node (lf 88521223381137) (lf 56630151012359) (lf 136904835915945) (lf 3383707)))) (node (node (node (node (lf 1006706695) (lf 95667712540696) (lf 1006706695) (lf 1006706695)) (lf 127005338443943) (lf 7047028807) (lf 68727060930637)) (node (node (lf 87420906365067) (lf 138552290541646) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349415) (lf 114363102478478) (lf 1135041812513849524)) (node (lf 17044108140551) (lf 4094107701) (lf 12617996333166656897094) (lf 3195173)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 778327) (lf 3440993))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 1663051) (lf 62129722695729)) (node (node (lf 6420178585566483398790) (lf 138554572243056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218677297294) (lf 132505178595529) (lf 2072701)) (node (lf 1253401) (lf 1515577) (lf 8120901719) (lf 3309875)) (node (lf 720663361889681550) (lf 4362592287) (lf 16242262243) (lf 3506539))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 10994736881380184383498) (lf 129207314800843) (lf 64329148424243)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 12470404365078758055954) (lf 3162371)) (node (lf 1269787) (lf 1116998273120764072) (lf 136903762026649) (lf 3178821)) (node (lf 2214830097) (lf 12953460897) (lf 62129454243913) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 15906480331) (lf 66528306159701)) (node (lf 12013723795) (lf 32439150206995) (lf 1744981) (lf 3244303)) (node (lf 120407060603019) (lf 846779546229620890) (lf 14698496154) (lf 3457359)) (node (lf 864779649745649816) (lf 118211393167559) (lf 1925227) (lf 3506559)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 126455112851590) (lf 7047159881) (lf 13429788193594314162220)) (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 11142112670088899674150) (lf 5436465229) (lf 66528306077753)) (node (lf 10256777027746147745798) (lf 7852171285) (lf 12617996332616565440534) (lf 3326245)) (node (lf 846763051944411276) (lf 103916399665309) (lf 6376087631) (lf 3539297))) (node (node (node (lf 9740205152083120300038) (lf 1294366) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 50033081278475) (lf 1657386792527921200)) (node (lf 82209907429036952849072140) (lf 62125695688745) (lf 132505178546321) (lf 16980549821)) (node (lf 101715094462613) (lf 35737953443865) (lf 5973385241) (lf 3326265)) (node (lf 87421510402190) (lf 11732417495893935505438) (lf 1612345848116297798) (lf 3342701))) (node (node (node (lf 10403029131) (lf 1687630) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 981897982156300426) (lf 1666395641519685682)) (node (lf 1812111379) (lf 106114751783057) (lf 133605092925651) (lf 3260675)) (node (lf 50029859659795) (lf 1531963) (lf 1117012018962530456) (lf 3293509)) (node (lf 4362346521) (lf 1745097) (lf 66528037642313) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 113262583201856) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234829) (lf 15906480269) (lf 68727597867061)) (node (lf 14161436819) (lf 1378133375302656018) (lf 5704933397) (lf 3211543)) (node (lf 102815008776331) (lf 35738222026797) (lf 1024091) (lf 3277139)) (node (lf 434221) (lf 118210990497927) (lf 1630361895557480490) (lf 86871082516496)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 13490512009) (lf 139104127639725)) (node (node (lf 113811198713999) (lf 131956831289446) (lf 113811198713999) (lf 113811198713999)) (lf 11142112669538808283150) (lf 62127843434513) (lf 1693419988130267192)) (node (lf 118208171548823) (lf 12148170901) (lf 118211661586583) (lf 3162411)) (node (lf 86441664369572614550798358) (lf 139100906021021) (lf 6375989279) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 12175328513094859710474) (lf 16175177937)) (node (lf 114910844559503) (lf 35737416605713) (lf 1080978823225868432) (lf 25636356158)) (node (lf 119307280490633) (lf 11511056563710483300376) (lf 8120901657) (lf 3211583)) (node (lf 2214846493) (lf 11806208975238779568160) (lf 127008828350631) (lf 3457393))) (node (node (node (lf 11476787339) (lf 1917034) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 1679437) (lf 134706483585203)) (node (lf 5570224147) (lf 132503030833297) (lf 133604958691475) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 11584834534455803985946) (lf 6107586635) (lf 3342663)) (node (lf 106113677910173) (lf 47834058006599) (lf 13282196226605859799080) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 131954281152576) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 44535523106831) (lf 13724936103172250435636)) (node (lf 86321931657363) (lf 133602810945683) (lf 16443416787) (lf 3244315)) (node (lf 120409073868939) (lf 68723570860077) (lf 8389353501) (lf 3490135)) (node (lf 1482925) (lf 127007486173319) (lf 129758144512170) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213615e82c71099 0x21343fc82bb0ffd 0x21362c884808ff3 0x1b0c43048b38936) (w 0x22de21083da916b 0x22e62498491088a 0x22ee2498419091d 0x139445ec1210015)) (q (w 0xf6c1f785210a4a 0x18ea45fc453088a 0x1f414d48c18ff2 0x1e6c2db885c9187) (w 0x1fe431d87bb0dd2 0x1e6a462c6c5116a 0x1f9c380479b8fce 0x2172464c743118f))) (q (q (w 0x231443088650b9a 0x97c2478495095a 0x1b0408d800b00be 0xff41fd83dd0d86) (w 0x196c29185a30c06 0xfbc1ed84450bfa 0x231629486b50d0e 0x207a465c7e70e85)) (q (w 0x2ba40fc8ad0a7e 0x12b424748cd80be 0x1d2a468c09f119f 0x234e1e1874b8dce) (w 0x2356432853f1021 0x1f52462c6c1118a 0x23663a288d78fae 0x18ec3ea87d70f79)))) (q (q (q (w 0x17f445f88d491b7 0x14a446285210cb6 0x231634386b50d82 0x196c29084210ab5) (w 0x1ad436085fd0916 0x16a42e048dd8d0e 0xa4272800a91bf 0x109c24885210a4a)) (q (w 0x17c30148e18846 0x4841ed800b088a 0x149c2a588b90236 0x152c1ed48e38a42) (w 0x17f422288bf11cb 0x1a1c35a88e30cb6 0x238e3f38722917f 0xebc34e829b0fa6))) (q (q (w 0x206c406880f0b9a 0x1a942e6884e901f 0x1b8439187d50536 0xf0c3a187450dd2) (w 0x206e1d6884a8e47 0x203c0eb833b0e45 0x218440d87f910ca 0x1e405580990152)) (q (w 0x1e3a391c66b1172 0x1684407c7d50fae 0x72c2c985a0909f 0x1734163863a91cf) (w 0x1ef447388410fee 0xcec35247bd8f1e 0x1a96420880d0b9a 0x21b2474c5cd0d39))))) (q (q (q (q (w 0xdac474889502ba 0x1ba4380819f029e 0x164c1d788e70f1a 0x1b843ea86a50396) (w 0x12c443088650f7a 0x8c092842d092a 0x2c39185250216 0x1b0433584e50cbe)) (q (w 0x231435b86c50d86 0xf6c47085c1089e 0x23742298687088a 0x1ad42ff8241117e) (w 0x3bc014800a8d4b 0x148429386691172 0x237422986870d4a 0x231c3c646a5917e))) (q (q (w 0x218447488648dc3 0x68c38086e90fa6 0x1c060e58593075e 0x1ba637487e50d7d) (w 0x48c42e8701106d 0x42c03c80290016 0x196c29085271172 0x237422986a50b52)) (q (w 0x1b0c360866b117e 0x1f9232dc8c50d0e 0x1afc3c686a58fce 0x1f4a391c5a10e03) (w 0x173447485b70f36 0x218442e88650f7b 0xfec1ee86c30d82 0x1ad42fe85a30cd6)))) (q (q (q (w 0x1f561f783db088a 0x16ec3cfc6e30f3d 0x22fe3de88609173 0x1a1c46287d50cb5) (w 0x94c01582148cb7 0x8cc21182010922 0x1f561f885c90b82 0x85232dc65b10b1)) (q (w 0x1704119820104a6 0x1f4a462c3f10b92 0x237635f86a58d4a 0x113c2b448e191d2) (w 0x23b611985ec91d7 0x124232dc65b10bd 0x11b445b48ef8052 0x1eea478c491116f))) (q (q (w 0x23d63f288f38fce 0x12b447bc4b107b5 0x23e623c83da895b 0x101a223c44707b5) (w 0x16a447dc4931176 0x114c30185fd00be 0x22fc42e48fd800a 0x17f42d188650a5e)) (q (w 0xffc1f983db088a 0x1b0c360866b07ba 0x142c47e800b0d0e 0x1b9c38548bf8d6a) (w 0x2406360886491ff 0x124c248844511ed 0x1f443da48f78132 0x7e430a87111207)))))) (q (q (q (q (q (w 0x18544818752920b 0x974157461587a6 0x12a446d88e89207 0x218446dc5cd058e) (w 0x217429786c30cd6 0x242647187ba920f 0x23dc48089070ff5 0x142c47e800b117e)) (q (w 0x1a1c42f86b50cb6 0x8cc3ea85ec91ef 0x16a42e085c90bfe 0x1b0c36088bf11ee) (w 0x1ad432d885f0d12 0x22fe15d83c28fab 0x17f422288c507b5 0x1ad434486870b52))) (q (q (w 0x2382462c85d000e 0x1b0c29788610cd6 0x1afa462c58f118a 0x1b9c3f847ef8fde) (w 0x1c1a385c70b0d7e 0x219247bc7250f82 0x1242462c6c1118a 0x3b40d948fd87ba)) (q (w 0x5cc1b54907836a 0x97441c490b8602 0x242c4294835906a 0xeb41d783ab106a) (w 0x124241ac6b7118a 0xf743fe809d0962 0x21c429787bd11b6 0x1b0c360886d10e6)))) (q (q (q (w 0x21741d588e08963 0x1ef6432858f0a5e 0x19ac25888610cd6 0x17fc2d186c30d82) (w 0x12c635b83690d6a 0x1b0c36087bd10c1 0xebc46e869c8f7b 0x20e42c785cd0a5e)) (q (w 0x1ef4436887310e2 0x11141b483db0962 0x17fc30185a90cba 0x1b0433587d5106a) (w 0x196c34386b70d86 0x1b1442a885f0d6a 0x12a40ea85a08963 0x1ad609085248cb7))) (q (q (w 0x15b23dec3ab10a5 0x5740d047d582ea 0x23164788492906b 0xa6a460c5cd1181) (w 0x1a6c31d48db848e 0x1eec1e185a111bb 0x171a478c7430f1a 0xc04005490b8426)) (q (w 0x1cae3ed872a921b 0xbe60fc82f90e1a 0xdf633b837d0d65 0x243e20c84210a49) (w 0x7e247bc8f70341 0x22da389c6d90e26 0x23240d1491189fa 0xf4a464c3af0782))))) (q (q (q (q (w 0x80236cc6d90eaa 0x96c00547558686 0x24561cf836a9227 0x245e0d8811f10b1) (w 0x215a48cc0a10015 0x212a056c84b015a 0xd2410049199232 0xf0248dc3a10746)) (q (w 0x1e543c9491d8756 0x1dbe3e0876e923f 0x2a3b8c7950ee1 0x2a490c16b02de) (w 0x1ce2491c16902da 0x58c00547398fc6 0x1d62493c161124b 0x24a638b83d30dbe))) (q (q (w 0x1afa495c3fb0915 0xd243aa47eb8fd6 0x24b6221856e8eab 0x1482472c54711c9) (w 0x1b8c392492f89c2 0x24c6051800a8e4b 0xd7246cc8d90d41 0x3b4096493385da)) (q (w 0x1df63eb877c926b 0x24e628a89378e0a 0x1c9a3bcc7e70ef1 0x14bc43247278dce) (w 0x1e3249ec8591277 0x1f8c3f0493f8ef2 0x1b9637287088fc3 0xf4a384c2cb0401)))) (q (q (q (w 0x1b7c38b49418e9e 0x11442b746df83f2 0x250e08c81b08e2f 0x251e005894582e6) (w 0x7e2384c2d10e11 0x147c249470f8e1e 0x18c1b449498ae2 0x251c429494b86d6)) (q (w 0x21541d680ac928f 0x253e12e8602929b 0x17fa4a8c0f30015 0x1f9c3b549538b52) (w 0x12144abc78d12ab 0x256e3f1878492b3 0xfbc248477b8ef6 0x257e3b7870692bb))) (q (q (w 0x258610785e30b8d 0x12442458061015d 0x25960c4810892c7 0x20ca4b3c4510ad1) (w 0x1f924b4c37b06f2 0x1f9635f83c11196 0xaaa465c31f0211 0x1884300496b84b6)) (q (w 0x148a300c44504a6 0x68a310c54709b2 0x11b425f470b8e16 0x25b624884930842) (w 0x10b24b7c6e30f7d 0xa2430149718bc2 0x11cc315497384f6 0xf5c1ec84be92eb))))))) (q (q (q (q (q (q (w 0x25e63f387a892ef 0xd7a4bdc3ff0921 0xd424bec381048e 0xd4a1a8c35503fa) (w 0xf0a1aac1fb03fe 0x3cc182497f8572 0x1f224c0c36906da 0x11b422d47c98fae)) (q (w 0x18dc47987a89307 0x1f9c3e247a98be6 0x1f9e2c988368f8b 0x6c2498c0a91261) (w 0x1f4c351498582c2 0x26262c88856930f 0xdaa4c5c4950921 0x8024c6c31b0646))) (q (q (w 0x9ec132498f84f2 0x1b3a4c8c36b06e2 0xc38689938fb6 0x90c124899583f2) (w 0x266633786a0932f 0x1f1a4cdc66d108d 0x91c14f47c78fc6 0x14162828108933b)) (q (w 0x21224cfc4290081 0x1b3c001499b9336 0xc424846cf8da2 0x268633686568da3) (w 0xabc156827904cd 0x268e0bd856c84cf 0x2a4d2c4af07b5 0x1b9c39d49a781da)))) (q (q (q (w 0x18c03286048dcf 0x26a622784928e77 0x26ae02f80610c09 0x1d1a3b5c8f30ed5) (w 0x97415546e38dc6 0x1b8e37187be91e7 0x18ea3dfc44f10b5 0x29c00549ad8952)) (q (w 0x26c6281868c935f 0x1eb24d9c17d0ad9 0xa0415547ad8f82 0x8b4155427b84f6) (w 0x1eae3f187aa8f83 0x13aa4dac31d0605 0x12bc24849b789fe 0x26ee19083049373))) (q (q (w 0x4744dec1190015 0x2426484829a937f 0x1dd2498c9311311 0x27063a787758fb6) (w 0x201a3b0c7db0ec1 0xa3415d88510572 0x270e07a800a90a3 0x18e24e2c4e10ae1)) (q (w 0x1f5c3ce49c78c12 0x27261fd84928f3b 0x20a24e5c3ef07b5 0xcc29349cd8702) (w 0xfbc24549cf805e 0x274e0ff82ea93a3 0xc124eac3fd0a4d 0x275e1b8836d063a))))) (q (q (q (q (w 0xb9e17481fb05cd 0x18e2174c7ad0be9 0x264c3a749099212 0x1a423a7c3d30006) (w 0x23c0d949938652 0x24a649481f893b3 0x16824edc41b0805 0x19424949dd8952)) (q (w 0x27863ca87c293bf 0x1ad24f1c4e10a45 0xac00546b591ca 0x113c24549e580ba) (w 0x149c20d852293cf 0x27ae03e87fa93d3 0x4440cf49ed9096 0x16fc2d649ef8b3a))) (q (q (w 0x27ce3f1870293e3 0x1a9635f86a50d41 0x10dc3a749f58cda 0x10642e349f78862) (w 0x19422c44198846 0x1a324fcc56d0ad2 0xefa4fdc3210cbe 0xd6c32c48d991b2)) (q (w 0x17ec1b849fd8bee 0x17c24ffc17b0ae2 0x24fc2d04a018c12 0xecc0cf4a038a2a) (w 0x27cc3c24a0582ba 0x132c261874e8f0b 0xc8419483688987 0x1b8637085a08997)))) (q (q (q (w 0x27ce03f849d0342 0x281e1d98151033d 0x173429f884f0d45 0x28260ee8906909f) (w 0x282e1ed84d508ad 0x199a506c3fb0a4d 0x1f041574a0f8962 0x19402e848e8f83)) (q (w 0x1b743a087689423 0x17f2509c003087e 0x285e2228a158c3a 0x18d23c9c9e10f25) (w 0x6ca4f0c5cf094a 0x8cc10a4a1982ce 0x120250dc5c10b92 0x67a50ec5a112ae))) (q (q (w 0x126c31a46e18dc2 0x24e649c819e943f 0x1afa510c4990b41 0x9fc13147e98fd2) (w 0x1d663ac83d29447 0x1dfa512c7df0d65 0x1b9c3f8477f8f2a 0x28a635f8361144f)) (q (w 0x148a515c4530015 0x122a516c5210062 0x124a517c48f005a 0x27541fe8a318052) (w 0x122c51784069467 0x28de24d8638946b 0x1afa33ec3110cf9 0x17342db48f591ea)))))) (q (q (q (q (q (w 0x1d4e3a983d29473 0x28ee2e180330805 0x172251ec3ff0b91 0xd82476c5c111da) (w 0x1d5c1e94a3f82ba 0x290622485688eaf 0x198c33483210d21 0x291613986149487)) (q (w 0x177a407c80f0d39 0x8862db85bb0442 0x16822efc9c107a5 0x1e543c3495992b2) (w 0x1e560bf85708f0f 0xd761ae8a270d7d 0xb8e17182df0401 0x5944e0c39306d5))) (q (q (w 0x291e1f18480944f 0x2a524c3e31165 0xfec2904a4b81de 0x293e5258522949b) (w 0x1212528c07f0341 0x3a44654a5387ba 0x188608d86209197 0x2812498c9310fcd)) (q (w 0x163c5014a058b32 0x28762c88a1c9407 0x1b824f9c59f13e5 0x1b6c00146e18b26) (w 0x1b7636e80028db7 0xa369c6d30005 0x1b5c00146d58daa 0x1b5e38681f88007)))) (q (q (q (w 0x7e2386c71103f1 0x1cc418c41f98e2a 0xede39f83b68633 0x1afa1e9c75107a5) (w 0x1fb435f47118fe2 0xc663f183188d7f 0x1bc237dc7d70df5 0x1d3437e46f18e9a)) (q (w 0x1c563ed875a8dfb 0x1c7a38cc7db0e31 0x1f743b1471f8fb6 0x1b4e3ee86d28e63) (w 0xf4a387c7dd0e1d 0x1f4436a43d38fba 0x1c363e8870c8dab 0xa39fc7d10ea5))) (q (q (w 0x1e2c3b340038f72 0x1b6e3c586da8e9b 0x1cda3a8c78b0ead 0x1d0436e47378e82) (w 0x1d0627f89fa8dbb 0x27ca3a9c3b112f9 0x67424347578392 0x1df43b785650a2e)) (q (w 0x1fa43f586bf12b6 0x1d8e21a8a468eb7 0x24a23b3c379077d 0x175449444138826) (w 0x3d44c845d58ba6 0x1ba43a1478b8012 0x1f4647a86388f73 0x28d23ebc6e30c71))))) (q (q (q (q (w 0x13fc33447db8886 0x257c0d047dd8cca 0x116a3f6c4870fc7 0x1fc6248848b00c2) (w 0x257e08a81130db9 0xe2436f497d8346 0x27ee4b7863893e7 0xf02274c0f709d1)) (q (w 0x89c36f4a478fae 0x127c3f1848294ab 0x18243e8449f80fe 0x1f8e029843c8fa3) (w 0x295e3f786e5033d 0xefa52cc74b077d 0x9fc3154a5b8f72 0x149252ec5fd0c0a))) (q (q (w 0x23c0054a5f8216 0x1d443d24a61812a 0x1c3c3d185da94c7 0x299e04a81b494cb) (w 0xa041d0c3a10401 0x183c4944a6985c2 0x23d431a4a6b8c22 0x29be304863494db)) (q (w 0x29c636e875f07d5 0x2972539c14f0add 0x3b40934a75889e 0x29e6016852694ef) (w 0x134253dc2810401 0x8a42ed44d18bbe 0x1ede36f87b694fb 0x2a53fc1d7077d)))) (q (q (q (w 0x3c42764a8182c2 0x184a541c5250a42 0x22436e46138f6a 0x2a1e2d48a42950b) (w 0x1a8a544c5a90bf9 0x135c331467d8cfa 0x19f434e4a8b8d0e 0x2a3634486648cfb)) (q (w 0x2a3e23284610901 0x120402680150db9 0x37c2694a91890a 0x1162549c50f0a2a) (w 0x8b41004a9588de 0x1a7453e86a0952f 0x2a661e987a314fb 0x80254dc0f10015))) (q (q (w 0x1e242c543a5874a 0x394267458b8e7e 0x17f2267c6550ca6 0x149a3c4c6190892) (w 0x110254ec4010242 0x2a7e2428481009a 0x18d431d84691489 0x11842f84a458b9a)) (q (w 0x1b7c3d34aa188d2 0x2a9611682149547 0x120a553c3210401 0xc0a554c079085e) (w 0x10742e14aab8642 0xe541b6441d8b92 0x2abe0b8836a955b 0xf0a558c4010a49)))))))) (q (q (q (q (q (q (q (w 0x5b41b64ab38e86 0x48408d800a956b 0x15bc07a84ea956f 0x199c0a789329573) (w 0x1ee448e49338ada 0x85255ec37b1577 0x3dc3c54abf8066 0xe4412b836c8f17)) (q (w 0x2b0e30786349583 0x2b161eb83f51505 0x2b1e17684c10cad 0x15ba564c42f0add) (w 0xe74100445988b2 0xa454d4acb8732 0x26f604789bc959b 0x2b3e54f87611281))) (q (q (w 0x1772568c2f50cad 0x1ac42f84a6394c6 0x2b5628c856a95a7 0x2afe2e18abf0b81) (w 0x2aa62b78aa90365 0x294a56bc0f70609 0x294e0db852500f2 0x15162a4854507b5)) (q (w 0xf6a2a4c5e50b81 0x15a22a8c5510a9e 0xdec1df4ab99572 0x2b6e0b5856c95b3) (w 0x133a56ec37b1239 0x8841f1847d15a6 0x11f62248a148443 0x285636b871f0499)))) (q (q (q (w 0x2b4e3f587c90ca5 0x1a3a56fc5cb0b81 0x139c334468f8652 0x2b8e237856895c3) (w 0x29ba1d0c3a30741 0xbf433343a38936 0x7f41814ae58d0a 0x2ba603680c895cf)) (q (w 0x13a633184e90cc9 0x2bae53a83d91571 0x28d2576c3fb0b81 0x23aa51ac48b0836) (w 0x110c55c4aef89fa 0x2bc622283da9573 0xb26164870f0e51 0x1ca61fe88ef0a49))) (q (q (w 0x2a477c0930925 0x10fa579c0990126 0x23aa57ac9410ec2 0xf6455c4af789fe) (w 0x19ac19786ac9573 0x282449281b295f3 0x282608e800a924b 0x522575c44f15d5)) (q (w 0x2bee2038031004e 0xfaa57ec7930c71 0xfae289850f003a 0xfa257fc7410d75) (w 0x16e41e9801f0eba 0x2c0e1e9875c9603 0x2c1616082c50dbd 0x802583caf30921))))) (q (q (q (q (w 0x1a0c3314b098d0a 0x139c0be85708d07 0x233e22288ce9617 0x27424d2c4ab1349) (w 0x234c3cb44af895e 0xf541ec855291a7 0x2c36213855293a3 0xdc2587c3ef0fe1)) (q (w 0x1cb417b4b118602 0x2c4e12085f68e5b 0x168258ac7510f99 0x12242b54b178f26) (w 0xffc2494b198a4e 0x1a7420a8a989637 0x2c7612585f69533 0x13b258fc4e715b5))) (q (q (w 0x3c45264b2189fa 0x2832591c3fb0a4a 0x23b2592c0f501da 0x1682593c5c1084e) (w 0xfc42a4480f901e 0x1a8c31983c28a93 0x247c46b87430b42 0x2ca63f787eb0dd2)) (q (w 0x143a595c4c90a25 0x173431d4b2d8992 0x236633688d8965f 0x1eba598c90d06d5) (w 0x1b9c1af4b338ee2 0x2cde1c78200966b 0x2bf62548afd13b9 0x2ce617082dd0401)))) (q (q (q (w 0x2cee21382390bd9 0x5c42b68ac706d5 0x1d62388074958f 0x2cf625285d70c75) (w 0x2a6a59fc5a911d9 0x84c2d54a9b805e 0x21725a0c25d055a 0x24f44308ab1165e)) (q (w 0x219c36086c310ca 0x12742d085890a52 0x1d1c4b788571312 0x27725a1c749123e) (w 0x2ac442c893d0b1e 0x173442e83ff12da 0x18ec31687fb10ca 0x12a42c488670d82))) (q (q (w 0x1d2448f874712de 0x219a3a3c7fb1686 0x2d0e361896d8b12 0x7843a38b4590c2) (w 0x198c43147478782 0x13042d1864d168f 0x23a428785b70cd6 0x1b04432893d0b9a)) (q (w 0x21642c7858910ce 0xf741ff83fd10ba 0x1d0c3cd87790922 0x2d0c430874511ae) (w 0x1e6e156884a8c9b 0x2172474c2b10576 0x172c5a1c5cd0b8e 0x16843c8896f0c76)))))) (q (q (q (q (q (w 0x21642c78865127a 0x20444de89249693 0x75c3fd8825106e 0x6e40ec81d10396) (w 0x10dc2618512937b 0x10bc2b8885b0862 0x121424183df07ca 0x16843c689550ef2)) (q (w 0x10de2b6885a8863 0x218436188670aee 0x204429884310936 0x3c4091811910b2) (w 0x23c42b89890016 0x42c03c81ab013a 0x15e442d41ab937a 0x5e45a6c8251697))) (q (q (w 0xc7454b4b4f82c6 0xdc415782ab04f6 0x206c3de825b06da 0x2d464b68824952f) (w 0x21840ee8b538d86 0x127424d87fb16ab 0x2d66270886296af 0x2a5c42b8b570e45)) (q (w 0x15bc03084510366 0xdb44294b5b969e 0x2a5afc37316bb 0xe7c4124b5b96b6) (w 0x2d862bb857910ce 0xaec42589190555 0x246454b4b638562 0x27725b2c00b075a)))) (q (q (q (w 0x218404787fb0e02 0x2d942bb88670d86 0x2d6c42d800b169e 0x20940ee87fa8e03) (w 0x1ba43c6857913ba 0x1b0c43087010366 0x216c5b2857710ce 0x1c060058b4f16b6)) (q (w 0x5e42288949036d 0x16342c7885b10b2 0x218a4a4c9311312 0x25243804a899512) (w 0x15dc43347018016 0x2a5b3c6c116b7 0x1b0c4334b69969e 0x6d408e892496d7))) (q (q (w 0x2c4de898496db 0x20445b6808f012a 0x75c3fd8825106e 0x6e40ec81d10396) (w 0x261602e8a8083b3 0x181c304860310bd 0xf0456e8b5e937b 0x142c49e87009503)) (q (w 0x1f5c5404b5f83b2 0x1b044308867137a 0x2d9415c8b5f0d8e 0x157c21b47d783b2) (w 0x1de424185130982 0x26f431c87bb12aa 0x219c49e8861057a 0x215436286c90d96))))) (q (q (q (q (w 0x166c285849d0fae 0x18402f8857086f 0x46448c800b0146 0x261448b81b10216) (w 0x26f22afc1db00f2 0x1dbc31c8483085e 0x90414d4b5f92de 0x1afc3928b5f16db)) (q (w 0x1c9c5b68a8096df 0x1b2c42a4b6d8e96 0xaf415c886116e3 0x2dd65a4886096e7) (w 0x216a5bbc6c90d96 0x10bc5bcc5770ade 0x21545b687730906 0x2dee0d881b916ee))) (q (q (w 0x20925bec59b0e21 0x214c1c58b7f82ca 0x2df43a58add0782 0x2dbc4304b8183b2) (w 0x2dec5c088550d96 0x6c25bdc59b0a16 0x2ddc0dc81cf16fe 0xeb41d8885510a6)) (q (w 0x7645a44b7f96e6 0x1b0c362886110aa 0x2dfc5bd88670d82 0x212c3fd849d16e6) (w 0x254015802d10ae 0x1e401480a9014e 0x12743eb4b7b8a16 0x24030805f00ba)))) (q (q (q (w 0xa345bd847b0166 0x46440847d7816a 0x2dfe0dc81d30362 0x2e06408855f1049) (w 0x1e45c1cb6d0e21 0x7642c78b73075a 0x12a437488f0970b 0x1b04361886510c2)) (q (w 0x2dcc1d68b8510ce 0x2aea5c2c1d90b1e 0x20944298abb86f2 0x7645c2816102e6) (w 0x215c051800b0b1e 0xeb45bd8b730fae 0x1d2c0e883c08faf 0xde42cd83ad0e22))) (q (q (w 0x21843618b5a970b 0x216c4298b850576 0x5840ba8173104a 0x2e1e2c48824970b) (w 0x6ac0d88b8983ba 0x2e2e5bd86c310ce 0xdcc1bc824116b9 0x1d2c39383c10536)) (q (w 0x209429885a10f2e 0x6c40f081dd1022 0x166c0ec81ab0936 0x2e145c588610576) (w 0x215c5bd808f0016 0x1f5c3fd8079013a 0x199c43141ab875a 0x2d760ec87228faf))))))) (q (q (q (q (q (q (w 0x24f25c2c59b093a 0xe2c4124b8b8d82 0x20443a5855f0782 0xb1c0ec853116fa) (w 0x219c49d86c710c2 0x2dec2858b851716 0x212c04d87fb015a 0x157c5c3493b8356)) (q (w 0x1fec5bd85311022 0x2df60d5884b0136 0x27dc4318b0b10b5 0x10bc06a86750cda) (w 0x1c3c03480b68ceb 0x8a419983bb0d9e 0x1a7435087a10f46 0xf8c1f2867514fa))) (q (q (w 0x235c242848307be 0x1e343c786f112aa 0x127431685a10f2e 0x3541dc88650d9a) (w 0x1ef40b98b7f0b36 0x97442f40698d5e 0x1e443048b5f0777 0x12a416389dd15fa)) (q (w 0x2df403486c710c2 0x2dfc056859b00f2 0x246449d87bd02e6 0x212c04d87fb16f6) (w 0xccc35040698356 0x1b3c0fc89410cf2 0x11ac009822b0db6 0x2cf431d804704ee)))) (q (q (q (w 0x2dc05c84850906 0x1bc44aa896f11ae 0x1e5c3c687910f1e 0x12a416389dd15fa) (w 0x1b0c5c5886510c2 0x2dfc03488670d82 0x1fec49d87bd02e6 0x2b404d80d50b36)) (q (w 0x1e40d5884b1232 0xf4a009cb7b0a16 0xf9436984330b02 0x2554242848307be) (w 0x126c2c789dd0f1a 0x251c408404781aa 0xedc02381b903aa 0x66c05a80b3051a))) (q (q (w 0x1b144338b7b00f2 0x218428586c9127a 0x11ec00988550d96 0x2092023c00906ae) (w 0x20445138431039a 0x251c08580f101de 0x11c3fd81e50362 0x2dec03c800902e6)) (q (w 0x163c28586c9127a 0x215436588610936 0x6c2023c3570026 0x10dc1b6810b0792) (w 0x18402f805d0ff6 0x11c48c800b011e 0x4c42a8b7b00f2 0x20440ea8430808f))))) (q (q (q (q (w 0x6c4085811901e2 0x5845c340698b1e 0x9de0ef8b868357 0x26c3fd81ab00d2) (w 0x214c1d8884b1232 0x219c5bd8079008e 0x142c364893d0d8a 0x215436588610936)) (q (w 0x196c5c040478026 0x2dec374878d0b12 0x1b2449e86c510ce 0x163c36588610a16) (w 0x1a6023801310aa 0x1dbc2bb8aa910b5 0x219c5bd89850d7e 0x218424d858f0d8a))) (q (q (w 0x1fec0f280470d96 0x2e1c009885500d2 0x4c42a86c510ce 0x1b1413b8866808f) (w 0x9de009885500d3 0x9045bb82030531 0x1e5c4de83dd0e4e 0x75432d8afd1406)) (q (w 0x219c08581191022 0x142c364893d0d8a 0x1b2c43084a90b1e 0xdc442943b796e6) (w 0x1ba414c83b10482 0x1e5c3c682030e4e 0x12240ea865b16ee 0x46407783b71022)))) (q (q (q (w 0x2dcc13b81ab0362 0x27400587fb0952 0x11c42b80ad0146 0x1b144338b7b00f2) (w 0x218428586c9127a 0x4c42a858f0d96 0x11e2bb885a8027 0x214a13bca0d09c6)) (q (w 0x253456e8b6d02e6 0x173443286c910aa 0x1e443a5896f0c76 0x11ec25489dd0f2e) (w 0x2d4059827710ba 0x2dcc004828d000e 0x1e400988590246 0x216c0ba8b8284ef))) (q (q (w 0x1b2c42a894d0aee 0x2dcc03c827710c2 0x1c05a80b308f6 0x209213bc009051a) (w 0x6e40e781b102c2 0x5d42718b188533 0x9dc1dbc58d10b6 0xa3405a80b30532)) (q (w 0x21640918009000e 0xcec43242778026 0x2e240d581b08863 0x216409182770ff6) (w 0xc3c0fc41ab8026 0x18e436d82750672 0x14c00f83c10786 0x1214241874b12de)))))) (q (q (q (q (q (w 0x1e5c3c8829b053a 0x23c42d088e312aa 0xaec42b89890936 0x444ca4277875a) (w 0x2e419c830f008a 0x9bc1e083c3016e 0xa6c14e874b0de2 0x2bf44ee88e30f2e)) (q (w 0x12a41d682bb11e2 0x9dc04e87fb076e 0x2194430885503b2 0x219c36086c30d8a) (w 0x48c06a80790356 0x2352008c01310b2 0x217a022c6c903c6 0x87c1038a17132e))) (q (q (w 0xa6c14e8867061e 0x1c9c5b683c10786 0x253437487110e86 0xfbc42e85ad07b6) (w 0x2cc5b9847b1646 0x1c14680790ff6 0x136429280d50012 0x138c42d858d0372)) (q (w 0x6c4022885509ca 0x48c294852301ea 0x2ce008801310b2 0x2de0ee85791049) (w 0x138c0d8885b0166 0x44294852301ea 0x4600988590246 0x2042059c9171021)))) (q (q (q (w 0x14fc529811f823e 0x23c438089550a52 0x1b04361886510c2 0xeb40ec8b7910ce) (w 0x184498801310b2 0x215c24e8b7300ba 0x2c04787fb0146 0x11405941ab8022)) (q (w 0x11636488650a7e 0x2bf432d81b90165 0x26f45af8791008a 0x1b14365886710c2) (w 0x2dcc24e81ab10aa 0x17c02e87fb10ae 0x2c04780a300c2 0x44498801300f2))) (q (q (w 0x18ec2138b42808b 0x78c43288610ab6 0xfb2051c6c90d96 0x219443087151182) (w 0x87c36086c30dae 0xa74433826d061e 0x2de41e083c30536 0x10bc0518855075a)) (q (w 0x2e424284830822 0x1c9c378895512de 0x1e5c3c687910e96 0x1e40d881b90b42) (w 0x340088931051a 0x149427e85290056 0x4c42c80290a4e 0x2a442b849d005a))))) (q (q (q (q (w 0x11404a87fb16e6 0x12741d68b5c8147 0x2e60e788248167 0x247c42985a102ca) (w 0x18ec5b787c30762 0x21945b9849d0b9a 0x219c36588610d92 0x14a405988550d8a)) (q (w 0xb442c80290a4a 0x2a442b80950ff6 0x4c0088931008a 0x50a0d5c0a300f2) (w 0x7f41a483d112ca 0x2cec213855b0bda 0x1b2c0d5885d0b8e 0x6a405988550d92))) (q (q (w 0x1fec29484fd0146 0xb4293852510ae 0x2a404a802b0042 0x4449880450052) (w 0x2d32008c01310b2 0x28e0b0804582ea 0x4442580a71232 0x14a41ee89588153)) (q (w 0x2ce2c885230a4e 0x1fba0d4c25d06e1 0x10d442f81a90f7a 0x1e3448f89550906) (w 0x20940ef88550b22 0x3dc271885b0af2 0x1fec24e82990166 0x6c403c80ad0136)))) (q (q (q (w 0x29c48c81230152 0x4c42c80111096 0x6ae36088668153 0x14fc2bb826f90ca) (w 0x157c40880a90b42 0x138c42d8579104a 0x164424e82990166 0x26c3fd80ad00f2)) (q (w 0x212c05389190246 0x4600988590022 0x2a009c6c910c9 0xaac1568063005e) (w 0x26e1588b731096 0x219449e853f023d 0x2a62d48604814f 0x11941e986eb006d))) (q (q (w 0x168420a84f50456 0x144c35186a10266 0x1de446b86fb123e 0xf0c3a187450e92) (w 0x75c2c788650676 0x209201bc8590a62 0x2b642d85891432 0xdc3608b6710ce)) (q (w 0x340d3810b0022 0x2c08e8811024a 0x219a01bc0ed169e 0x5ec5a640b38716) (w 0x15dc056411f82ca 0xb5c15640ad8022 0x20940b380468457 0x1b14056886684ef))))))))) (q (q (q (q (q (q (q (q (w 0xde0d3803710aa 0x126c056c49110ad 0x20940e68b77092a 0x212c1d8885302ca) (w 0x44365822b10c2 0x215408f87bc8457 0xc440880370456 0x2c092811d005e)) (q (w 0xde07687fb169e 0x33c01180570015 0x215202bc0ed01a2 0x1b14017886111d2) (w 0x209443389250d86 0x47e00885790aee 0xab4115c81b0fdd 0x47a14cc0110562))) (q (q (w 0xd541e8411f834e 0xa1c14c88550d92 0x11d42d08077123e 0x3242c78531039a) (w 0xbc01188591022 0x20940058125023a 0x47c42d8a1902f2 0xdc1588057092a)) (q (w 0x1fec00881a701da 0xd7c12082aa806f 0x1b1c43082bb1096 0x1b9c1df833b10ca) (w 0x20440dc814f0e96 0xde43de82b103c2 0x21540ee882510a6 0x4401b81b503ca)))) (q (q (q (w 0x162413740578ff6 0x25b208fc5a10a7e 0x774412826f8d82 0x1fec0088037036a) (w 0x2d5c32688568533 0x219419d83bf0763 0x204408f84950532 0x6e40ba8b6903c2)) (q (w 0x209442983790f7a 0x6d40f2885503ba 0x1e5c3fd8011006e 0x124a02bc17b00ae) (w 0x21644ea83fd0ace 0x2da402b89890b1e 0x15e008803702ea 0xff429284fd1189))) (q (q (w 0x23a45aa429993aa 0xede0f288550022 0x77441280571695 0x1fec0088037036a) (w 0x6d40ee804480af 0x1163fd8011006e 0x212c30483bb1379 0x6d405b87fa8867)) (q (w 0x215a05bc011006e 0x12541d8443796ae 0x24743a4891f023e 0x216c0bd885306f2) (w 0x20940f08811016e 0x1145b4805703ba 0x6e43fd81e510aa 0x15e0088037036a))))) (q (q (q (q (w 0x26242c7829910b1 0xdc0228b6900ae 0xa645b440378022 0x163c42d885902ea) (w 0x11600889890b1a 0xb1c02bc8d313b9 0x2194430853f0676 0x1b0436187bd1022)) (q (w 0x2094433816503b6 0x11401b85790aee 0xb1c5a24045834e 0x20940fa83790e8e) (w 0x5ec0b388530f7a 0x28c5b4804510b6 0xdc05a8011034e 0xcec02b40458772))) (q (q (w 0x1b0c3de886510c2 0x209443381650d82 0xdc04d85790aee 0x49442c85310b1e) (w 0x241c5b4811d1022 0x15e0088045036a 0x1d24430891f13b9 0xde4433891d0d86)) (q (w 0x5ec41288530b12 0x14c402b885b1432 0x47442c88110b1e 0x241c04d8b69024a) (w 0xdc0088045036a 0x219c2c48276808b 0x11602288550d8a 0x204408e89270171)))) (q (q (q (w 0x1140dc81b503aa 0x6ca01bc011006e 0x116008803700d2 0x216409189490015) (w 0x8ac42a40578b1e 0x163c4ee891f008a 0x204429881b30372 0x6dc0928859023a)) (q (w 0x214a034c011006e 0x219c56e89c70776 0x1a41578b490d82 0x1e5c3c8874b12de) (w 0x6e416384a913ba 0xbc02288550366 0x2044298858f0062 0x6dc0928859023a))) (q (q (w 0x134a034c011006e 0x1bd43ba86d90afa 0x36433680fd0de6 0x1a84208831709ee) (w 0x235c09981310a26 0x1e343c786fd0ef2 0x163c2d08a030f2e 0x1274056409b8a62)) (q (w 0x219419d809b092a 0x218436186c710ce 0x2d40fa818500d2 0x21540d981b90216) (w 0x49442c8031008a 0xdc0db811d1022 0x124421b40698022 0x6cc0db8031092a)))))) (q (q (q (q (q (w 0x1fea04dc011006e 0xdc0d980691712 0x1b0c5ba40a38022 0x26c05188670d82) (w 0x6e403487fb076e 0x494018802f0366 0x1a60088037036e 0x219c5b187b91501)) (q (w 0x29c36386c110c2 0x2a5c4a480670e02 0x6cc0dc81b70012 0x11442a8011006e) (w 0x1f5442d409b80d2 0x6dc07885770147 0x28a056c011006e 0x1fec0ee88250af2))) (q (q (w 0x1b0c4308a030952 0x216429880ad10ce 0x46407881231022 0x6dc085809b0016) (w 0x1a401b81b30372 0x44247849107ba 0x6e405687008137 0x215400880370366)) (q (w 0x2162051c069008a 0x46409188110a62 0x15dc38b885a816f 0x28c05b800b006e) (w 0x1a40088037036e 0xdc02b81b68147 0x1efa02bc0690022 0x170443185af0992)))) (q (q (q (w 0x19ac42e84930cce 0x1a8442783dd0b96 0xcec50185130d46 0x204442c877911ae) (w 0x3bc091878d0f1e 0x1c042d0811901e2 0x1b0c43280a710c2 0x125405188670d82)) (q (w 0x6e40db810b0136 0x215400880370366 0x26e02b8069008a 0x1fbc42d89ff0f79) (w 0x199c2d788630992 0x1a842e5866b0b82 0x1de446b85130d46 0x1e343c7891f07ba))) (q (q (w 0x213c2d08a0310ba 0x2194430833b0936 0x6e408586c10d86 0x15c02288550366) (w 0x3bc078809b10ae 0x216408c8811016e 0x4401b81b70246 0x15c056886680af)) (q (w 0x28e053870080af 0x440d981b9036e 0x11442a803700ae 0x1b8c4e340a780d2) (w 0xb1c42f83c1015b 0x7742b787fb08aa 0x16242bb882510b6 0x6e402b8b650016))))) (q (q (q (q (w 0x215400880370366 0x218424d8069008a 0x26c42b80a70d8e 0x28a04dc0a70356) (w 0x6cc0dc81b70d82 0x11442a8011006e 0x2de2008c05700d2 0xdec429836d00ce)) (q (w 0x26c1b9801110ce 0x215403480570016 0x802008c037008a 0x1161cd8037872e) (w 0x15e0aa81590db9 0x1a61998385077d 0x26e15982b50dad 0x212a051c9cb0a49))) (q (q (w 0xff435a40a784ba 0x55c0ad86da816f 0xacc15a81f88173 0xdb418e837081b3) (w 0x2ce059882481fb 0x209408fc17106d9 0x69e363886082f7 0x76e01582a31549)) (q (w 0x79628184fd0cc5 0xdb20fac0970559 0x27c425422b84ba 0xc5e2d481e484ef) (w 0xc7605280ab0015 0x180a1d8c0a50925 0xaaa1dbc3db08e6 0x85c15743bb8c8e)))) (q (q (q (w 0x79443144118f82 0x11ae0088836886f 0x83c10044d38392 0x13de49f88e689b3) (w 0xaba2afc04d1425 0x192c4f8458d8066 0x19d616387fa8c9b 0x1ad62b780f50ad1)) (q (w 0x170a17fc2ff10c5 0x1dec28746e3841e 0xbf41b446eb8aca 0x17fc23784568de3) (w 0xf5c2ac44578c0a 0x2c5433e45578aae 0x19f6180836a8ab3 0x1bce1cf81690325))) (q (q (w 0x66237ac3af0fdd 0x85a37dc19501ce 0x243457046fd8466 0x1a1433247018016) (w 0x83c154474785fa 0x1e861c88b368ef7 0x1e8e1b680f306d1 0x162442d81711049)) (q (w 0x16640d047bd8aee 0xfc41ed47bf82a6 0x1f5602e800a8f87 0x1242460c1cf1045) (w 0x1d92469c3fd0132 0x2a6c29247658e1a 0x1c9c14d48d58a42 0x1f5601487d491c7))))))) (q (q (q (q (q (q (w 0x198a483cb210a49 0x124248bc6691556 0x244429249199306 0x183435949118922) (w 0x148c20d84048c1b 0x1384334491d8a4e 0x198c1908668924b 0x9b44ca432189c2)) (q (w 0xc84181866884db 0x96c4eb493189c2 0xb1c0568adc9277 0x181451185fc815b) (w 0x48e09181b0928f 0x17224a4c4270b8d 0x443f3494d87f6 0x25660bc81b28fcf))) (q (q (w 0x286a4b2c3f507b5 0x130432c498387f6 0x81c1028994930b 0x26f6123885e9313) (w 0xfa24e5c2bd0ff9 0x1f1c32b43e99606 0x27c639382968caf 0xfec4e489111419)) (q (w 0x13f428c88c49223 0x280e1fd85c693ff 0x1722509c2890c55 0x1492511c02b005a) (w 0x243c5874a2787ea 0xc42e4490f87aa 0x26e61f989b894a7 0x1952540c66d1135)))) (q (q (q (w 0x11bc3024a978b4a 0x22c3fb4aa58bfe 0x1f44004aa98102 0x2002554caa9107a) (w 0x206c42a4aab8936 0x2c0e1da88369037 0x20da587c08b0e15 0x2cde42a8b158396)) (q (w 0x212a30dc61b0bfd 0x126c2414b3d9606 0x17fc509836c9687 0x1b6c3904a13954a) (w 0x5d44a1424d849a 0xaac4f282a88e43 0x20dc1d988529287 0x2d263d1894293cb))) (q (q (w 0x2d561288b4f86da 0x4459e89e50402 0xd0c1a483cb078a 0x2d5e1d78836878b) (w 0x9441004b5d90aa 0xf161e28b5c96bf 0x171a050c0a1135d 0x172220fc42b083e)) (q (w 0x16a42e149af8b52 0xc8e191836896c7 0x2d9611a822f0551 0x26020f0c1e114cd) (w 0x187c2ff4a67873a 0x94413d836c8c3f 0xf1600883c496cf 0x80442e823b0b89))))) (q (q (q (q (w 0x94415283e30b5e 0x138c1b8885904ba 0x10bc2b88b0b01ee 0x1af4242848307ba) (w 0xc8a5b4c98d00f2 0x12a444543238636 0x15e44194b6d893a 0x2aac2d04b6f8aee)) (q (w 0x2062555c6bd13ba 0x213a40cc8990a7e 0x10d42404b738952 0x48e0b081228903) (w 0x226a0b0c4e51239 0x2dbe5b7882d0b12 0x1da5bac3e310ad 0x2dde06480d108ea))) (q (q (w 0x27125bdc0111679 0x2043fd4b7d80c2 0x52c28281428103 0x2094362896c96ff) (w 0x170a5c0c01116ba 0x16244244b838b96 0x5de0bb81b2970b 0x4660b981190359)) (q (w 0x2dec05089451021 0x50c18f82008143 0x5b400580290042 0xb441b687a306d2) (w 0xe4c1e882a10596 0x2e045bd80a116ba 0x20fa050c811078a 0x216a0b9c8490aee)))) (q (q (q (w 0x1b140b881b396b6 0x40c0c98b5d1702 0xf4416582d10402 0x2d745bd83c50726) (w 0x28221e2cb811022 0x59408c81ad02ee 0x2e0440880a1078a 0x46612e84568143)) (q (w 0x18120b2c66910c5 0x2d94100417784ba 0x2d0c59985f4835b 0x3dc1b543c58d7a) (w 0x10d441f817d0ae2 0x210c30483c5085e 0x1e8c12086c51092 0x25540be8b6888af))) (q (q (w 0x168421a878d10b6 0x2194304853f078a 0x115c0e2885f10ce 0xf4405086bd0936) (w 0x97412086c50d92 0x445ae8b7b0f46 0x168c5c143c580f2 0x25e44b785f30c6a)) (q (w 0x1e343c8885d08af 0x1fec32d84a916e6 0x2194304809f0a7e 0x71442f885710ce) (w 0x115c3c849458d7a 0x2dcc32d88410f1a 0x27c3fb81d50952 0x210c41e853f0c12)))))) (q (q (q (q (q (w 0xf144a288471092 0x1b2405086bd054a 0x9041e8832f0d8a 0x21845bd87a304ba) (w 0xf160088b5d0d96 0x115e0b4817d16dd 0xab41178201131a 0x1b243628355078a)) (q (w 0x2840978b7b07a2 0x25b21aac01116ba 0xd541c98825072a 0x218a1aac01116ba) (w 0x182442143958602 0x1b1422b836a878b 0xb44100838f05f6 0x2d745bd83550596))) (q (q (w 0x1ef41b643558022 0x2bf4304885f04ba 0x219c3fd81c50a7e 0xac416b886110ca) (w 0xf4436586c90d8a 0x2d740508b7b0d7a 0xe3c1e584578022 0x2aaa32dc01116ba)) (q (w 0x2ac04b87af123e 0x9042d18b410be6 0x2094563885a8f5f 0x1f4c2c485770f8a) (w 0x1994431866d0d42 0x14fc42f86090f5e 0x219c005825d038a 0x1b144a58b4910c2)))) (q (q (q (w 0x219432d836b0d96 0xcbc1a2831b064e 0x2845bd838f08ae 0xc6e1aa801116ba) (w 0x126c2e3884f10b9 0x96c0058945005a 0x714156824104ba 0x2194117823b16ca)) (q (w 0x1b2c364886106a6 0xcbc5ae812f0d7a 0xd5400880a116f6 0x2e1a050c6af0636) (w 0x2d7405083d10726 0x1b1443340a18022 0x445ae80a1045f 0x2d745bd831b0e12))) (q (q (w 0x28600888370022 0x7d218dc2130559 0xbc1564327841a 0x9fc10043458052) (w 0xb54167820086a7 0xa241428b5486ab 0x196e129861a88af 0x88c18784650825)) (q (w 0x18dc359863504e2 0x1ebe0b7856e8827 0xf5425e47bd88aa 0x173431b44bb8976) (w 0x47a427c2bb097b 0x37417b4945873e 0x1c5436b494b8612 0x12de25b83da931b))))) (q (q (q (q (w 0x29b2504c1710ad9 0x109c2f64a6d8c12 0x2b1e12385f29557 0x2cce213841b11bd) (w 0x2afa5a4c5e70b85 0x2d560fd82530bda 0x1afa5b4c44f091d 0xdb245cc5a51172)) (q (w 0x14cc4084b738722 0x108c2f64b7b90ca 0x224c29f88169703 0x8cc156481796f6) (w 0x18c1dd4b838472 0x116c45d43bb9422 0x96c5254b8787aa 0x1afa5c4c36b06da))) (q (q (w 0x14c14d4b8d8ede 0x1d8435f84410e4a 0x183c2c089410aee 0x12141ef88f50c72) (w 0x126c2c88b8d0906 0x298e1ef8a6280a7 0x2e3624d87d100a5 0x2e3e430849b10ad)) (q (w 0x20925c8c05b00ed 0x22c42b4b9382a2 0x2e5e46f8862972b 0x1d2040c08110ad) (w 0x1654595407580b6 0x78608e81e09657 0x29423b1c5970ec5 0x166441a4a518b3e)))) (q (q (q (w 0x1bd62c986f4906b 0x1f6a531c3e314c5 0x167c24f47db87aa 0x1bae2ca86ea893f) (w 0x25f21d5c3ab1579 0x167c3ad459d8b3a 0x4a4003812a8eb7 0x4ae1d988348253)) (q (w 0x2d0a1d9c5951659 0x2449d45958b22 0x163e2c78b8c906b 0x23213fc27f0c4d) (w 0x20ca377c6d50dde 0x1a44332493b837e 0xa453c46918fba 0x29e6304886692fb))) (q (q (w 0x237e46f85a91475 0x16e251dc5cd10c1 0x113c2b74abd8b4a 0xcc2de86fc965b) (w 0x1bf600889e48b7b 0x10142924b4386ae 0x2e3630485f2880b 0x123c1ee842f0dd5)) (q (w 0x2e6603189428dd7 0x2e6e2e1841d0bd9 0x2e763878733067d 0x98a5cfc6610b59) (w 0x98e2ff85fd00ce 0x2a2eecaa30bb9 0x2a943154aa3814a 0x114c47d4ba18bfe)))))))) (q (q (q (q (q (q (q (w 0x19842b84ba3800a 0x10d42fb4ba58b5e 0x3e427e8148974f 0x9745a740f98202) (w 0x13fe27f85229753 0x18a25d5c2530551 0x27c0664bad88de 0x2ec602e80b0975f)) (q (w 0x22aa19ec33d1251 0x17d25d9c8af0cda 0x97442f86091592 0x2ed60b8836d0482) (w 0x2192389c7130e79 0x1940c1473d8cda 0x1a7a5dbc7a306da 0x2ac58d4bb98b9a))) (q (q (w 0x2eee29f80129637 0x2d3a5dec57f1049 0x13845164bbf879e 0x2eee5dd8b5c9783) (w 0x16843c689791769 0x1fec40884a91776 0x216c1c981eb03d2 0x1af42c48577104a)) (q (w 0x1b2c43080a10372 0x1af659e89e516ba 0x15ba5dac10f0db9 0x11543ca4bbb82e2) (w 0x2f1604b82ae9787 0x24a25e3cb050eb1 0x17413d46778cee 0x17fa5e4c36906e2)))) (q (q (q (w 0x1fda5e5cba1050a 0x10bc2b84bcd857a 0x2f46260856c979f 0x250a5e9c2d10ef5) (w 0xc8c0d64bd582fa 0x2f5e1cc836a835b 0x271603180671389 0x1e8a591cb230015)) (q (w 0x169444a4bd984a2 0x26f64de885297b7 0x21625eec153104d 0x20dc5efc8110222) (w 0x27c64f8871097c3 0x1fb25f1c4e10ad9 0x2d0c35f47ed8b3e 0xa5c025826c97cb))) (q (q (w 0x2d0c1ae4be7853a 0x269e4d3852286bb 0x9843028b9f06e1 0x2a325cfc79502fe) (w 0x95c30f4be985fa 0x25f44e789028c3f 0xa40d84beb89c2 0x2fbe15d83c097db)) (q (w 0x21fa5f8c4770c55 0x2b1a3fcc8510ff2 0x3bc29148518c12 0xf8c24240ef81ee) (w 0x2fce10682ac958f 0x29fa5fac5810ea1 0xe144f94a7f8676 0x2b0e2508ac293e7))))) (q (q (q (q (w 0x2b823e7cb050f9d 0xb4c1004ae18602 0x16043ac4bf7859a 0x1f3c33d4bf98b0a) (w 0x14ec510467b8622 0x28862c28bf48f9f 0x177251ec2131479 0x178c37145dd8452)) (q (w 0x5a417d836a97eb 0x170c5c18b9a97f7 0x2f2612d8bc897fb 0x63a5ffc1690015) (w 0x10c0054c0180d6 0x301626086529807 0x25ea603c4e71365 0x11a430a4c098132))) (q (q (w 0x25ae048896a8c2b 0xaaa605c7ad0be5 0x14ec5354c0d814a 0x11545cf4c0f8a6a) (w 0x30460558266973f 0x2a6a4ecc16313b1 0x113c5174c1388a2 0xf261e48bbe982b)) (q (w 0x2d225dfc1590d9d 0x305e2d48b49841e 0x2f92309c70d0c25 0x1c42386c6091816) (w 0x72c52d4b35966a 0x12845e34a5b8b26 0x13d627a867e978f 0x196233fc155177d)))) (q (q (q (w 0x195227ac65509ea 0x1e640fc85a70ce2 0x21c04186da977f 0x1814031856e97cb) (w 0xf4c3c185429833 0x9e414286029837 0x12d625a84b684f3 0x241225bc06d019d)) (q (w 0x1edc30b4c1d8672 0x307e217848c8f6f 0x16943f487ab0bed 0x308e15d83aa9843) (w 0x362612cb430dd1 0x15dc44c4c2797ca 0x127442b4c299162 0x2ad612d8ab49857))) (q (q (w 0x57a616c90d10c5 0xab20afc6d50dfe 0x2ac18d46d58156 0x1bfe1ee848c8637) (w 0xf0a617c9431095 0x1c4c1c64c318586 0x1c4e05287c0871b 0x2f12619cb671095)) (q (w 0x2ac1574bc584ba 0x200424d8806986b 0x1af44334b6d96da 0x30de2f385c68d7b) (w 0xaaa61cc2fd10c5 0x20da61dc251059a 0x10c44084b95972a 0x30f604581a28863)))))) (q (q (q (q (q (w 0x17f261fc2bb0fc9 0x23d431d4af195e2 0x45c36986f691eb 0x310e1c386de9883) (w 0x295c3bf85610a25 0x17e454a45618fde 0xaec51b45f980ce 0x202c2bb8802946f)) (q (w 0x311628388ca952b 0x311e417838b115d 0x1d62624c05d0305 0x295a625c5870b06) (w 0x55c3a74c4d82ba 0x314637287be989f 0x65216fc2df096d 0x1c0c144b780da))) (q (q (w 0xf40644c53800a 0xefc45f8c4698ab 0x315e4f98bf8988f 0x12da62cc15d10a5) (w 0x1bdc08b43a7874e 0x26c38c820a822f 0x1bde01e8142896f 0x222a62dc2fd06d5)) (q (w 0x2aea445c8890c12 0xa1c0c84abb83a2 0x2b7c50f42878752 0x187457843a987ba) (w 0x13143a74adf87b6 0x31760df882895e3 0x159251fc247147d 0x127a62fc15b0876)))) (q (q (q (w 0x201a0a9c43502a6 0x1fd224fc8370392 0x2e6a630c1bf0392 0x2f344224215842a) (w 0x318446087f6979b 0x272e4e588709183 0x78c050c0a10df9 0x6fc50341e3967a)) (q (w 0x20f40e48800967b 0x90430389089003 0x72c0e288149213 0x72c0eb880c98c3) (w 0x14c4088856083af 0x318e29f88728ac3 0x14fe410853f1161 0x20c2409cc631025))) (q (q (w 0x162444748218b12 0x1624417482b9056 0x2084458482f915e 0x7240ea880c9043) (w 0x1fdc0e287f283ab 0x222c44741d583aa 0x222e10e820a9063 0x156216ec2dd07a1)) (q (w 0x794521455989f6 0x319624d872298c7 0x1492633c5bf0a4d 0x5743fe4c69964e) (w 0x68c0cf807d1006 0x31ae1ec855a8ffb 0x15aa417c49b105d 0xfec6344c6d82de))))) (q (q (q (q (w 0x23be22988ee98d3 0x24aa637cb810921 0x2e045268ac51826 0xfec5768b2711da) (w 0x7ac1e848ed9736 0xfec2924ac58726 0x31c613086049827 0x17344c3c6e9130d)) (q (w 0x31d61fd88c498e7 0x13fe4d884ff0d19 0x1562346c1eb0325 0x23843e984a1094a) (w 0x15662e686e90e46 0x12f247ac5cd11e9 0x202c40288070c12 0x22945d98a969363))) (q (q (w 0x281441648ab9156 0x23dc14d4a07940e 0xe4c0f483d091ef 0xb761c882dc952f) (w 0x2fc2047c08f12b1 0xa343fc428b8516 0x25661cb8bfa8ff3 0xd7a0f1c1e31035)) (q (w 0x2d0c1b0435f9686 0x206e5a188da86c3 0x12022cdc59b158d 0x164c59e44818b2e) (w 0x165e2cc8c5e8b27 0x1f3a2ccc1dd13b1 0xeb44bf45918b22 0x54e0dd81528f9f)))) (q (q (q (w 0x2c3a46dcb431451 0x2d0c59a459f8b3e 0x24ce5a1893292ff 0x198a4eccb430b1d) (w 0x77c50c4a298b52 0x2c3e3658b5c958f 0xeea3eac0ed0fa9 0xeb445f43bb814a)) (q (w 0x28fe5a18a3e917f 0x167a52dc3af14b5 0x22ac44f459f876a 0xf6422c48ab915a) (w 0x241a22cc56d09d6 0x1fd2483c97d005a 0x15aa3fac8030af2 0x6ec3df4b3580c2))) (q (q (w 0x202c44d883300fa 0x47a0ddcb031092 0xc396411f8726 0x1cb635a800a8007) (w 0x104a3dfc3dd14bd 0x8cc476483394d6 0x226e576894d18d2 0x82a476c4e10ad1)) (q (w 0x1c3c17c871b0002 0xa7c138830b043a 0x91c40d8a3f06be 0x1c0c38387390e4a) (w 0x7244ee400182ba 0x297e1ee8a38843b 0x26b62e689ad1361 0x2714155894316f9))))))) (q (q (q (q (q (q (w 0x31840eb883a9287 0x26c624a86fe83af 0x3002535c44f0d69 0x2c5c31d4b3d83ce) (w 0x3fc0f38142962f 0x2ece227894696fb 0xf41d383a50325 0x317441d43a581fe)) (q (w 0x7440e58822874f 0x72c41e41d1874e 0x72c42043a790ee 0x267c0a1484190f6) (w 0xc7c0cb499f828e 0x134606f84d097e3 0x1f3a5fdc3770dbd 0x10123dcc3ad0f72))) (q (q (w 0x247427683d709fa 0x1f3e19c8c30880b 0x20a2600c9a50915 0xbe2414c8830b12) (w 0x3d43344c3184d6 0x13345784c5d81e6 0x251c1ff85ac95e3 0x251e002844f1352)) (q (w 0xab4157823516bd 0x241e003890698bf 0x15a2630c0610921 0xaac4254c698896) (w 0x31a663489f898ef 0x24a24d3c9a70ad9 0x1d4c429460b8c16 0x10423a9c85f104a)))) (q (q (q (w 0x3ac0834c7984b6 0x31f623985fc98f7 0x31fe01680290a49 0x294642b8a510ff5) (w 0x320642b807f0ff5 0xbe2641c1cb10f1 0x2d0c56c42f981ba 0x320e641883e95b3)) (q (w 0x21821e2c3c51089 0x126c44b4c858d96 0xb6c1564c87910a 0x322e19986d69913) (w 0x2094646c1bf106d 0x324621883c2991f 0x2d7a5f7c3ad17dd 0x2ad459842fd85fa))) (q (q (w 0xdb417e836a9663 0x7d610981f485fb 0x2ad655a8bff1661 0x242a598c49b1149) (w 0x83c61b4b5f8802 0x100410985c897ff 0x121421a8b30986f 0x2a5a598c7e7090e)) (q (w 0xdcc5a74a978692 0xe32649c3bf0562 0x324c1e14c95862a 0x325e0e588469927) (w 0x68a0cfc7e7033d 0x1f9c28741a38fce 0x16863f385a08a1f 0x6920d0c7e70341))))) (q (q (q (q (w 0x1f9c28a41a58fce 0x145e3f385168a2b 0x1592289c7e70a25 0x1f9c28845658fce) (w 0x23c63f388f08a23 0x1212241c7e70905 0x1f9c24344858fce 0x23263f388c8890f)) (q (w 0x2772385c7e70e15 0x1f9c4fa49dd8fce 0x1ba63f386e893eb 0x1c42352c7e70d49) (w 0x1f9c3f547118fce 0x1fa63f387e88fd7 0x1afa3f7c7e70fdd 0x1f9c54f46bf8fce))) (q (q (w 0x2a463f38a90953f 0x2a4a46dc7e711b5 0x1f9c52b4a938fce 0x2a3e3f38a8e94af) (w 0x3092567c7e7159d 0x1f9c57e4c258fce 0xfae3f383ea95fb 0x1c8a1d5c7e70755)) (q (w 0x1f9c53647238fce 0x22e63f388b894db 0x203a569c7e715a5 0x1f9c470480f8fce) (w 0xd763f3835c91c3 0x1f42386c7e70e19 0x1f9c61147d18fce 0x1f963f387e49847)))) (q (q (q (w 0x27c2610c7e71841 0x1f9c4bf49f18fce 0x2aee3f38aba92ff 0x30fa2b0c7e70ac1) (w 0x1f9c2ac4c3f8fce 0x23de3f388f68ab3 0x281a639c7e718e5 0x1f9c3fe4a078fce)) (q (w 0x261e3f389868ffb 0x1ee258bc7e7162d 0x1f9c63247b98fce 0x2ca63f38b2898cb) (w 0x24e247ac7e711e9 0x1f9c62649398fce 0x30f63f38c3c989b 0x1fba10ec7e70439))) (q (q (w 0xac10b47e798a2 0x31463bf8514842f 0x13a264cc2d91095 0x28145ee44e99612) (w 0x1fc0d14b09833e 0x9745db860497bb 0x241e01489069937 0x6423dfc7bf0909)) (q (w 0x14f43ac4c9d80d6 0x24c24845378a6e 0x1eec23486388a7b 0x22c2424c9f8942) (w 0x328e23684b89943 0x16820a8c1510341 0x126c652c8c70f1a 0x38c3a74ca7987a)))))) (q (q (q (q (q (w 0x87c136474f89e6 0xa6c06d804f0036 0x1c9c0d181a1053a 0xf0c1e0830f11fe) (w 0x35c0cf426d8e96 0xf4206bc10d0262 0x30c0cc4ca98eaa 0x32b647f87109957)) (q (w 0x2e6233bc5d70ced 0x4fc0694b998012 0x642657c06f0322 0x30fa0b1c06b02c6) (w 0x255c2424c3f875a 0x2fba4abc49b0b42 0x106c4f34cb18716 0x2c0c2b049e78842))) (q (q (w 0x2c0c15e88c28ac3 0x30d455142bd8336 0x246648c84929187 0x1592551c77f0765) (w 0xb544254b038992 0x1e163c285649967 0x32d63b988ff0341 0x260265bc2a91095)) (q (w 0x10c442a43238646 0x21742d2885e9973 0x32f6481884a9977 0x120a1aac3551095) (w 0x1e140954cb5996a 0x1ba45594cbf82ba 0x330603e81a09567 0x21ae5038b0910d5)))) (q (q (q (w 0x144a503c96f0d7d 0x2372088c5330222 0x237635f8ab312de 0x145a584c1c313dd) (w 0x195c3f445178efe 0x15942cb8c4e8caf 0xf7c4ad857d0af6 0x10d43ad87e907ca)) (q (w 0x296438843df8992 0x15c6227857087cb 0x15ee04b803901a1 0x1682174c2e90d7d) (w 0x1e3435183c30c66 0x1c1446388d70e86 0x1c1607f81908b2f 0x2d3a3adc9c315c9))) (q (q (w 0xe4612883910596 0x28924e1c7ad0d7d 0xaa2512c6090dd2 0x86210bc2ab042e) (w 0x110c3e142a98056 0x1f0e256848f0922 0x168252cc25d1925 0x84c61a4c4f8936)) (q (w 0x29961138a649987 0x1242662c7710fdd 0x27424841db83b6 0xba621a82e8813b) (w 0x1324663c4350ac9 0x332642d885710be 0x12c00a82451329 0x1b9452b81a106be))))) (q (q (q (q (w 0x2d0c3f487390fde 0x14ac2968758848b 0x1d8e66287629997 0x1fba532c27114c9) (w 0x2d0c3914ccd98a2 0x9c41898994999f 0x35c0988225001e 0x3e0d181330786)) (q (w 0xefc15f82c31915 0x130c28740d78782 0x128c25389408263 0x2d5c0de87668267) (w 0x3c1df41bd8336 0x8965ae87e8801f 0x17da189c77f0fdd 0xecc42d44a39386))) (q (q (w 0x225c0ae88708ecf 0x265602686ce912f 0x1dea4e1c2bb052d 0x97c3024b5785aa) (w 0x113c60c4cd188a6 0x5f43c5856c9833 0x334e157884a8f17 0x240a66ac44f1175)) (q (w 0x335e12e82ab045a 0x2443bd85ad0231 0x335c12e82d3013e 0x31260798c4899b3) (w 0x121a655c0c71955 0x126c3e844878116 0x21141d1884899b7 0x144a66ec843107a)))) (q (q (q (w 0x2f463f5877d17a2 0x2e424e3c2bb138d 0xeb442a4b9188e2 0x3144670c7ef19bf) (w 0x22bc15d888298a3 0x328e2118ca299c7 0x33960bf816d16dd 0x4aa2ffc25d0bfd)) (q (w 0x182443e4ce7995a 0x18ec31a8ce30576 0xb36166884a99c7 0x177631b84150bb9) (w 0x2842588cb1110c5 0x1af2063cb99018e 0x66c35ecb5d0d8a 0x1242675c46b19d3))) (q (q (w 0x1242676c49308da 0x13042874cef813e 0x33ce1b28bd499e3 0x189c533c1ff14cd) (w 0x110c249427f84fe 0x1682313c0ab07fa 0xf8c6784cf58a5e 0x33de24d8a4499e3)) (q (w 0x7ba282c5050295 0x33e06780cd0072 0x24942708c670b55 0x1a1c26d866683df) (w 0x784047800a8ccf 0xd241e8408f8e42 0xe7c55741e185c2 0x198e34086628e43)))))))))) (q (q (q (q (q (w 0x78230dc2570c35 0xed461e41e183da 0x58e0ee81628d03 0x5420eec3af1611) (w 0x259c63441519686 0x270e1d689c292cf 0x2aea22bc4570bfd 0xed447b4aaf9686)) (q (w 0x1ff61da87fc91ef 0x188a55dcb431899 0x66c2b0427f84fe 0x188e0f38cae8ac3) (w 0x21d6c3ad188d 0xebc13640019686 0x78e14681e284db 0x329a1d7c0091285))) (q (q (w 0x7142b043b5876a 0xa2614486288ac3 0x144a314c0ab17e5 0x2ac6374943927a) (w 0xffc485831b0472 0x2fce25688d29613 0x23522cbc597033d 0x288c1fd800518ea)) (q (w 0x183261ec983129a 0x1842b7460d86fe 0x2f2c1554c4780ba 0xa1e14381928557) (w 0x1dea5e5c39f1569 0x212a371c6e30472 0x338c4304c3b9876 0x94e1298216989b)))) (q (q (q (w 0xc0627283010cd1 0x19a600380090161 0x33da633cc971101 0x682634c53b0a6a) (w 0x247c3f74c6f8dca 0x2aa43fc88f698eb 0x329665281a0992f 0x1f92653cc6510ad)) (q (w 0x7c45bf4caf858e 0x338e2bb888e96ff 0x25a4413838b10e9 0x22166718884904f) (w 0xaba4b4c3e30a1d 0x126c41848c39186 0x1812418c63b0c6e 0xcf21a9c5fd06a6))) (q (q (w 0xcf629c8541066a 0x8fa29cc4510f5d 0x269a2a0c20f05aa 0x23b42708a2d08aa) (w 0x269e2308ace8f5f 0x2dd442e4acf909a 0x12f44324b758a1e 0x2fe2671c86110ba)) (q (w 0x12ba67bc5a10932 0x12be1f789a518c2 0x318604b803915d1 0x17342cd876b0c75) (w 0x1fec0a9885e8b37 0x22020a9c861104a 0x1dae43f887b165e 0x2cbe1f185a51471))))) (q (q (q (q (w 0xc960a583250289 0x31261b68c4906d1 0x2942115c22b1095 0x212a528c7ef0dca) (w 0x316442d477b8ef6 0x33e65c1884a98b3 0x21825d4cba91095 0x335c4254cfb97de)) (q (w 0x12440308b2299fb 0x16da67fc7291256 0x1c0b04b019602 0x8a410f85b882c3) (w 0x34062d48c5c8b73 0xfd459988d50839 0x7945274d038b52 0x21b20f2c4d70fba))) (q (q (w 0x1c8a527c86f0b4a 0x279c1ed4d058a5e 0x2ac42549e795de 0x25f6270897c9a0f) (w 0x316a486c90d0351 0xe3c3784c5b871e 0x17f448486048de3 0xfec22983b09213)) (q (w 0x1aac5934b239646 0x2ccc1ed45c18b82 0x4740d74317862e 0x2fb450c4095812a) (w 0x136c475411d82ce 0x13240ae85649433 0x281e503863a9667 0x118c13a87650879)))) (q (w 0xae403e826c8ecb 0x2fb627e81448573 0x224442181dd1039 0x19542648a8083bb) (w 0x1f4422481d8cb2 0xa2c2fe4807900e 0xae4388407580ea 0xae63bf85128517)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,2140056527769685803014),(7,3568508561317422121716039446288125228463865866),(8,159),(9,1581176),(27,851283145454321821),(34,103916399558813),(35,1785981),(41,2535581006945081608010490848862222),(43,1842004685268148230),(52,96718677800160054565314592),(58,76171182131347187381174413),(64,113259361722383),(71,986376289995923601),(74,5903674260600472608903),(77,1747432393037717551),(78,936862535235395729),(80,1310783),(81,7969961830324536705174),(83,129205167022126),(84,1094503917571096746),(86,309519165923712737481087778833),(89,138548934615101),(91,968387733029593223),(92,1824007878944710662),(99,7637740264971633303691),(103,4219216619733198971018831429992583),(107,960738189015429097558074720273),(108,1819489987075645487),(119,118761685672083),(124,527418073891008798754985894024),(126,102816485294234),(136,12618117929806504124441),(139,14462634676551925514246),(140,71032730812578761746538634),(142,986376289995956359),(143,986394433816969373),(145,968361891486474387),(148,117658348617879),(149,10551947470165694996494),(152,6936809416135599331503817682403334),(153,213310893596689),(168,10551803340134145040398),(169,594281946773462707135102566431),(175,27202970889757340920266758),(176,8966153565948462940307),(177,716158662347989131),(178,124258908258418),(185,138553096126494),(187,1058470170803527855),(189,986391685037899804),(207,10551816850933027127318),(208,10551816850933027127310),(209,10551816850933027094542),(210,10551816850382935736334),(211,2039920),(212,1058448728716075162),(213,2039932),(214,842274846889312426),(217,2064602),(221,708177872841365309530366246959),(222,11806208973589243486237),(232,105563720744993),(234,86871620321313),(235,105563720712225),(236,532513),(237,936862535235543207),(238,708172432527603088907829780506),(240,869298093518168209),(241,10268172335),(242,8966135551550423122054),(247,73450877604221746274427030),(250,1040428282691068039),(252,222104838832168),(266,74962256293718159831400582),(267,1035924683063902376),(270,1585329197147217937),(272,152227352245898735853438927594917670208271500682132747745715937352),(274,27918860446),(277,1058449279075696686),(279,1581180),(290,2170366398229017461856369264246802),(294,17531121683048928624328710),(297,8671005639326553186472),(305,8707921672960638042284),(307,8633913992245169733770),(310,130868618266211813188427790),(311,2039837),(315,113809185431598),(316,129206173704365),(317,103915594293390),(319,8929305125893824938171),(323,623979815102172692073891971220),(324,1135037413930401981),(325,2398355978599809671185),(332,968387729405624455),(340,126455515504783),(341,76171182131347187582713998),(348,1932092624492707862),(350,11142342353119804121105),(356,33851841631294956146851856),(358,97318390079534),(366,7121285486748886106257),(367,72845455256526777952116878),(369,132503232192657),(371,1080969475564880016),(372,3984978655114472964138),(380,4206091864026900660247),(382,8965964399368870363290),(383,99517816004722),(384,1094498968694907027),(393,2809918),(395,1094503917571219660),(396,126034796609696959604080660),(397,1040445325188653191),(398,113811198722191),(400,1094498968963571893),(401,1089974476467544234),(402,7969808679346279465096),(403,792729753027223687),(414,4464512927989814886425),(418,96768768532615),(424,136352328261784),(425,1058470170803470504),(426,132503232192558),(430,32989308665882),(431,1414163272302936090),(432,1414162721943142426),(446,14020088512500382261301),(454,37478951172067865624117276),(456,106115422871725),(458,102816350888050),(464,106115557032093),(465,13577366650333239771215),(466,626446022704158281875865084041),(467,927847086958428193),(468,111229698818183583326920775),(469,562985691509030944),(470,792357796324418850233786949664),(471,8966104026350548803723),(472,932356186829086859),(473,12618090910408166268998),(474,34155401386880458299793430),(475,8670924592677014536362),(477,1085481321395085451),(482,8855491084563197567006),(484,869297544165146785),(489,216059672625224),(495,309519770386672096487546535967),(498,292768064666533920),(500,25995004526041467670028294),(501,846849518089030855946956030024),(514,599232500292500697545736077446),(520,1035924132972314758),(521,63145794036037720617211347521329856569),(524,127007620407462),(526,127008761258150),(527,127007083249801),(536,136349642924089),(537,7453326847636038066222),(539,124259378307186),(547,954876934080757899),(555,1058470169796796589),(556,599233709255209296722970951818),(565,30),(574,1139539913509396685),(576,12322906976431257542726),(577,1504246261309063182),(578,1504246261309030414),(579,12322780866295170981919),(591,1080950781652107297),(593,481939041164967978),(598,116562259992721),(599,8892299034010014261387),(600,1139545412208287850),(602,132505379938449),(603,252559414977468399692252766214),(605,131955422773392),(606,13577348635934797389872),(609,27506272503542194532073478),(613,134702725243050),(615,916177787583101432530488442964),(616,34457559077345613054541847),(617,270353),(620,1040430481714544807),(628,616567590146571189319584022696),(634,921139219441970303187357696050),(635,1544783056068943903),(639,9150688575523980214422),(642,3732409073848838952774638649884808),(647,1540279456911474758),(648,12617969311018801217558),(649,1540279456911474710),(650,1540279456911376406),(651,1932092074401251350),(667,224306345377817),(668,120410416062603),(670,936862535235281035),(671,1135043455740772441),(672,72846340961464289745772680),(674,136903762043084),(676,1121523315976560841),(680,136903761952921),(683,136354006220952),(684,307045703955184262901943222304),(687,32039412254177976394047494),(688,409875398000893977),(690,1558295504352788506),(696,1058466323049865370),(701,62870636662092568835793031),(709,4575197900431021375516),(710,896312544523829383),(711,309519165185838469283072827406),(712,1585333594590093344),(713,1288061931101593622),(714,1504264403250921486),(715,20106865566429159462872138245854150678),(716,87421711687819),(717,299615645461887276137289482254),(718,1012721393541556220450100592650),(719,355810211233259542),(720,193519952724000),(732,1612345298024603689),(734,15637995687),(736,1080990919330308294),(746,36573880323514957748928556),(750,61146921975065661993152149504106299436),(751,186372858675272),(764,130305953980587),(767,1062978719843836079),(768,8670987641972487217325),(773,279807396055062016701030105128),(774,14020088509751536082989),(777,33853944816841031007174696),(778,4575283480919106191404),(781,1085496717980688557),(783,1139539913509134509),(784,118211795427475),(785,537328848756432790100636803217),(787,8080642292017880490119),(788,932341891634372743),(806,124807925784691),(811,522480784197009458),(813,1085496717980590253),(817,1139547611231699154),(819,1139544311086096562),(820,927828394523099279),(826,79172421034033),(827,2535600817311215525832639180537896),(829,297140974715081595626671513649),(830,1094478076094660755),(831,1751932692720738310),(832,10551893420373096783894),(833,1121529913046376658),(838,7121289975503831335057),(839,1135041812513849533),(840,9298276039463032750258),(850,544999332492329016),(858,14698496147),(862,1294399),(863,3473470),(871,213856219643910),(872,936862532081139847),(873,216055242899462),(874,932341891634348167),(875,213308745809960),(876,220457719136328),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,26599319789814406535397398),(881,1040455770481967273),(882,3514655),(883,3547451),(884,3383358),(885,4219253764885110406635521900691482),(887,23575750664013640577925126),(888,1094480824873951402),(889,9334894762398818926739),(890,28723126303),(891,55616823422429918951276689),(893,846764701413171340),(894,1523775),(895,936862535503691847),(896,8966135553747701547142),(898,5903665253401217884300),(900,106114953126063),(901,279240771163570190),(902,4612194984015730008106),(903,216057524879400),(904,3539006),(905,932341341543014539),(906,3187015),(907,120410416038027),(908,3186983),(911,3186987),(912,1139531114798792861),(913,48383880839200),(914,3481903),(915,3547439),(916,972895730972352647),(917,3186995),(918,120410080362630),(920,3219787),(923,3350841),(924,3416379),(925,129207784136843),(926,136347831410803),(927,218258695880776),(928,136355885244595),(931,1121529913046163637),(933,3547457),(934,3318091),(935,3062501829391696347142),(936,222656742391880),(937,94909310753730187271462938),(938,106115288629401),(939,3246982775430384402449),(940,224306009833544),(941,75264598230903135491145862),(944,3187019),(945,32342566113845914806902846),(946,269898132273184108093777444874),(947,12618554794363924963398),(949,911198831170329078187952701488),(951,3481935),(952,3514703),(954,3187027),(956,3383639),(957,1040428282355720238),(958,3449175),(959,3514711),(962,1292583126337929242),(963,3514715),(964,1085496717980950733),(965,1053962721878720659),(969,3023201),(970,986403780672577675),(973,96768164479022),(974,3449191),(975,3481959),(976,106115557187752),(977,103366643761299),(980,34156139382775536758947882),(981,3416427),(982,3481963),(983,1094503916765905111),(987,37480832969660159670714408),(988,292764765259038737),(990,129207314391179),(991,100953275899579284265820174),(992,96218677321870),(993,8523382166934332252302),(994,3383667),(995,3416435),(996,3449203),(999,96718529974004235079254033),(1000,4612194984014522073136),(1002,10403111055),(1003,134154512908402),(1005,8486488679886492393677),(1006,133605831123122),(1008,3416445),(1009,12175256455500821782571),(1010,292768064666468384),(1011,3357586662186302021646),(1012,3407934),(1013,3440702),(1014,195616893917576365164294520846),(1015,3506238),(1016,8634058125577939419334),(1018,119857237590032),(1020,1080969473349263407),(1022,708167595791243854139286085654),(1024,927828394321231905),(1027,8855148803294063091727),(1031,4464634540574997348384),(1033,1116994972370542650),(1035,136353804386393),(1036,1117012564556595289),(1037,11142315338119512449038),(1038,916151799441142539984130727986),(1039,1117024659184681049),(1040,138555109376120),(1043,1135009371148263485),(1044,138551351279680),(1045,138552290803790),(1047,1135039057962344527),(1048,911200040096166714914433204272),(1049,4237642504136466491769222900821201007961079848),(1050,1089973925906169995),(1056,1035933478015516705),(1062,1504246261309063238),(1063,111225640025577860217970735),(1064,109412398870107956040917039),(1077,708167595791297905581151739926),(1090,138553096519758),(1093,1324114368828596230),(1099,8855419042361449373723),(1101,74962330121229603585056975),(1109,7505115550093248009750285254524978),(1113,1504264403250921542),(1114,2072688),(1115,119311240405195),(1116,4243233078742872473638),(1117,113813011112078),(1118,968358042658816138),(1119,11806425149669892284448),(1120,86871888756769),(1121,932341341542989970),(1122,977397681265098894),(1123,3383583),(1124,19647258394216945615552526),(1125,116560246309013),(1126,6420237140058287759494),(1127,1058459725644046478),(1128,932357836364963985),(1129,968388282986668167),(1130,972895730300936330),(1131,3449209),(1132,2535600816705830098665558319235104),(1133,32438948806682),(1134,299615644945346908628552384544),(1135,73450914556265487358607560),(1136,4464634545523806371902),(1137,15975159617400802197518),(1138,119311441690777),(1139,1585315452715278367),(1140,747675611052908593),(1141,129207314825423),(1142,133605361377482),(1143,1058459725174284427),(1144,1020099166546521173416250572832),(1145,1058448728581857422),(1146,4464621029225822404656),(1147,14508844018487257410519054),(1148,8707818080274677825676),(1149,8486466158039661658246),(1150,114363101986887),(1151,3547423),(1152,2072696),(1153,1058448728514674830),(1154,37480722275684918531293224),(1155,1089990971020664967),(1156,4766925866810822756533348409401358),(1157,1044962120431952007),(1158,73450914353572713774268550),(1159,8634058129426230091926),(1160,1040449725315334286),(1161,842269349062525062),(1162,1139513522008596634),(1163,1094498968359354514),(1164,8634058125027579117706),(1165,869298644347756697),(1166,8486470663288824971398),(1167,3514721),(1168,120407060603014),(1169,102814874558598),(1170,1094498968963571890),(1171,87421711769734),(1172,3099395317540793450536),(1173,1040449725382910154),(1174,120410416455834),(1175,1094495120471548102),(1176,8966135553749580988562),(1177,94909679945351480543248443),(1178,963857192078991494),(1179,2810143),(1180,217903743633626957657296551958),(1181,1134992876326101023),(1182,16644751449),(1183,2892119),(1184,213310893555784),(1185,12618689956778504503318),(1186,1139531114798727325),(1187,599234011486632664189098901639),(1188,1040450824424702118),(1189,1378133375638200343),(1190,1040455773166624934),(1191,1062978718233223343),(1192,98416693690502),(1193,1094504467595583658),(1194,3383631),(1195,4169360520860974448654),(1196,102816485187731),(1197,3416411),(1198,968388282987126926),(1199,1842020078430904330),(1200,1085494517078286505),(1201,62871780463815627174445190),(1202,1040449725651321031),(1203,128657559011467),(1204,12618036865563303231567),(1205,842269899086766219),(1206,2064413),(1207,3481969),(1208,72846304000435343800713352),(1209,129206173802669),(1210,1135039063399211180),(1211,131955691233424),(1212,3383659),(1213,1040445877024571527),(1214,1094495120403849351),(1215,32989308600346),(1216,1089974476467503274),(1217,8523413693780991524998),(1218,1666447868322136114),(1219,544992735422562360),(1220,31131758528153741401669642),(1221,113812742193233),(1222,179773641162792),(1223,98967926169768),(1224,8633918497494601515146),(1225,1135043461982617789),(1226,1751941487941246982),(1227,32340684347767820887670790),(1228,13872496542212319518776),(1229,9298275992726473170974),(1230,91277847263391892178780174),(1231,455612715245090992391564951686),(1232,13651153631026661179442),(1233,120410617634975),(1234,132505379938511),(1235,6774587278111916776881606112116806),(1236,1058466322848465038),(1237,129207784038539),(1238,7464550728467797449360258563366960),(1239,1094503917571063974),(1240,932356183070220359),(1241,120410617634963),(1242,103916332540050),(1243,1103514963975757970),(1244,1085481323139809415),(1245,134706416214162),(1246,128655343083563),(1247,87421443301514),(1248,869297544366366874),(1249,11142342363015744405542),(1250,1094495120404078731),(1251,111225787599529898595065903),(1252,1040449725315760270),(1253,8855274904080005603375),(1254,7084252354570109820987),(1255,118211594215559),(1256,136354006221005),(1257,8855301946026721869968),(1258,968389382498336903),(1259,1089973925570625682),(1260,309519165185838467633805385742),(1261,977398780709625990),(1262,1585329197147226129),(1263,932353984919879819),(1264,1657386792527913033),(1265,1094495120471548054),(1266,12483543103),(1267,1058466323519627468),(1268,118211594494102),(1269,79167991570447),(1270,95667175546895),(1271,86441406115155582617075737),(1272,279249568330498086),(1273,1842040971433844776),(1274,4612231017210124419128),(1275,27506161805062804009533446),(1276,1053962723422486732),(1277,1914091971287842864),(1278,7505387856700126030729720984199195),(1279,977399330801049742),(1280,13356005721448725102666),(1281,1044962121573064870),(1282,10551947470165694996502),(1283,508963937866727472),(1284,120410617634973),(1285,64987548258139110620332170),(1286,1040449725517127830),(1287,9335146991469098057834),(1288,114363102093451),(1289,76171182131347188388020378),(1290,17531343052985563827470346),(1291,1139539913509298381),(1292,1094503916765880527),(1293,1040455772025503878),(1294,3246987288378746650656),(1295,1657386792527921231),(1296,27180113992),(1297,127008760782983),(1298,4612208498113751007292),(1299,1040450275608436886),(1300,1099011915513651410),(1301,1058459725509836934),(1302,118761685926023),(1303,114363102478471),(1304,932356186828890247),(1305,968389382498762887),(1306,8486479672687237652682),(1307,13577312604387052888111),(1308,13208413754460270772294),(1309,131949516365927),(1310,1040455772629491847),(1311,94904624852840169098043423),(1312,129207314825421),(1313,9298276039463033012434),(1314,7464233779847732975262145337491528),(1315,279807092827397356973113868320),(1316,12322934004626561294410),(1317,98416425255046),(1318,1040450275608510671),(1319,8634112156672665083962),(1320,7600707110801684815898),(1321,1040455769877831815),(1322,1842029975445053484),(1323,279240771163602966),(1324,792352656434416184639904743456),(1325,35738154893343),(1326,9298240006267967471818),(1327,13208765039629923311714),(1328,87420973490319),(1329,297137346941367964621597106216),(1330,33853797224871844402069553),(1331,1139543759182471338),(1332,869298643810885777),(1333,129207314800787),(1334,4612194984016132833342),(1335,13577366650333239771216),(1336,30830486416546749686562822),(1337,14698496027),(1338,76171182131347190535807180),(1339,711653963477475462),(1340,138546049294443),(1341,103915929870504),(1342,931039717331005828323848421448),(1343,11806461178467314008089),(1345,8929206035155875692742),(1346,15089792453708613804042),(1347,76171477315286115515269330),(1348,1062978720179503218),(1349,1139544311555875029),(1350,1139544311555596466),(1351,183623744069702),(1352,123624987840968476690931730),(1353,846853145309220565352855535686),(1354,138553096011792),(1355,7121285482350571135129),(1356,7626485627525516440342995218866252),(1357,116009685147786),(1358,1040449725516685447),(1359,827043686533867342118183862342),(1360,199018786078797),(1361,15827824379233628250182),(1362,129207784546474),(1363,134702188298408),(1364,927828394320977935),(1365,1117024664621359272),(1366,1139516821147566234),(1367,35738087718941),(1368,1040450275608019079),(1369,292768064398032928),(1370,8965964399368870273158),(1371,118207768879242),(1372,1089991520709894349),(1373,409860003831472150),(1374,13208386729564038815782),(1375,1044962122310992040),(1376,1058452027854921882),(1377,1657393389933232205),(1378,7121285486749087408273),(1379,986394431937814670),(1380,14698102859),(1381,139100906021032),(1382,116008611340426),(1383,826975986097646090927930409030),(1384,13651113095329265180691),(1385,522480785270915134),(1386,8080651303614980612250),(1387,133055068405939),(1388,11806479192865622130720),(1389,120410617389203),(1390,11806479192865622065184),(1391,9335110971468507898056),(1392,1094498968963342483),(1393,130306826453197),(1394,1121529911972421813),(1395,102266595254418),(1396,53199119357155448965939336),(1397,623994928667413969166757707983),(1398,1044962122311327951),(1399,1058466323519676623),(1400,34759827421229969580310534),(1401,113809252556943),(1402,32039633624114613744893962),(1403,1103511116020621519),(1404,1121523865060548665),(1405,569517707961641409315949715604),(1406,4169450597799847788561),(1407,9335169523761154588851),(1408,7261360160768925175141195976376392),(1409,12765664862997775466522),(1410,1842034374364004401),(1411,936862535235289233),(1412,9150666051477992497287),(1413,1094495119531794579),(1414,1117020815256895700),(1415,16174530623),(1416,842266599142613106),(1417,1630397080533745738),(1418,10603733025),(1419,4169432583403485921312),(1420,66196621669722373959630991),(1421,1040445326933483655),(1422,13355924648406880313355),(1423,133605360902291),(1424,1089990971155439762),(1425,71032915271017248731816070),(1426,1040449725315375251),(1427,9150666051479267909830),(1428,36574175403855696391241760),(1429,12618090910408166268950),(1430,129207314800794),(1431,886401642377635721902182555727),(1432,100954161428869262558674958),(1433,104576326557677776622018591),(1434,986403777450991755),(1435,12886196257),(1436,106114953126033),(1437,1117024664621359281),(1438,56825306493165181198278795),(1439,74962367014719950362837190),(1440,68613440138143526198296711),(1441,516155),(1442,917533),(1443,134155586912370),(1444,1121523315976298665),(1445,1785885),(1446,1786012),(1447,846779546095444138),(1448,2064540),(1449,1974428),(1450,614090803705735664516096958635),(1451,1085494515534741673),(1452,120410953375858),(1453,2064475),(1454,12886196287),(1455,1044962121572802695),(1456,12685107291),(1457,1094503917638443174),(1458,101716571013289),(1459,842269349196808334),(1460,1058466322915647630),(1461,1974396),(1462,131955220938833),(1463,16913219740),(1464,1974336),(1465,869297544030929050),(1466,12618608887587232473170),(1467,435806883542358030672054009992),(1468,13557252221),(1469,136349643120727),(1470,55616380669045303061651592),(1471,31905204307911225325734336770589458568),(1472,1117024664621293736),(1473,128104850071694),(1474,138549068546077),(1475,8634058125027780444298),(1476,6936818041062713122950),(1477,16980295769),(1478,13356005721448725102634),(1479,16107814993),(1480,111611974221965),(1481,85765866643483),(1482,113260301246479),(1483,1058473471284658290),(1484,96768768565387),(1485,9150666051479267508390),(1486,2361439975203838165016),(1487,1058472370967634059),(1488,9298240006267967209642),(1489,8671005660219421343883),(1490,8634098664021563957402),(1491,13355924648408021327914),(1492,1058449279075876910),(1493,1058442681200779430),(1494,1135037413930393772),(1495,62871780364736984255660168),(1496,7600770212331275804806),(1497,71032730817082911062605962),(1498,15089576277628300705802),(1499,65893947393870761792094364),(1500,13872496542763753201720),(1501,120410080764061),(1502,10470006875),(1503,8195009592078595304595239553302568),(1504,1094495120471548039),(1505,1058466323049701515),(1506,8670811983992216232071),(1507,34155253821948813988233265),(1508,842270998598623371),(1509,9335146978822566682758),(1510,8855148803289835233310),(1511,120410617364555),(1512,8080367507011749265430),(1513,1040437628540108969),(1514,8080516174183870578843),(1515,1139513522210095258),(1516,846779546028318867),(1517,8486484121854260568154),(1518,86441110967250403264217105),(1519,117657944973335),(1520,117658348617751),(1521,133605361377434),(1522,1823983689688825871),(1523,50179614501320403205255507223513284614),(1524,1139544311555645621),(1525,73450914497709894297575559),(1526,64383085141138172070232200),(1527,11806425149670160719904),(1528,6936791021664173506700),(1529,968390482009923719),(1530,1085494518957334697),(1531,98967926202513),(1532,27381440584),(1533,15089729419809256800296),(1534,74962256293718159898493070),(1535,1121523314097250473),(1536,1085484072322023622),(1537,9798991883),(1538,1666447868389384290),(1539,133605361148051),(1540,1040445877024596103),(1541,1914089222441812010),(1542,932341891634380939),(1543,37783396483989686670753832),(1544,70729798237268071574225031),(1545,1040450275608486038),(1546,1058466322915647623),(1547,9187573052624927580329),(1548,1058470171944542347),(1549,36271058496239748084465688),(1550,2515318405289453831147565816905772),(1551,936862535235256395),(1552,4243233078743140909098),(1553,4612194960923368480800),(1554,3383355),(1555,19646963250823612227272719),(1556,138555109884024),(1557,13825089553),(1558,842271545871089778),(1559,792727003308638254),(1560,34456304550111119189278738),(1561,842268248410013742),(1562,932341341542989959),(1563,1040455773166362759),(1564,102816485367922),(1565,842268247806033966),(1566,8523413693781327339694),(1567,508942496047685664),(1568,3172948079714691530758),(1569,15089729419808786939933),(1570,134702188167317),(1571,14698012811),(1572,65893393987035604224016527),(1573,27381006365),(1574,911200040096166707217247633455),(1575,1585329197147611168),(1576,7083946088905130237974),(1577,981871590655615111),(1578,53198971783200660266270860),(1579,562989540202487848),(1580,119859249930267),(1581,1094480824873951386),(1582,133605830647955),(1583,6899915548466227757198),(1584,435807790716356108556700885127),(1585,9298276039463033053394),(1586,508955141706596384),(1587,1116998271308333089),(1588,911161350079068966706804891727),(1589,1117012018358452376),(1590,986403780672331915),(1591,15827585656013958889486),(1592,1058470170803527819),(1593,4464621029226359275576),(1594,2891838),(1595,96768432914478),(1596,8486344543253510054022),(1597,954879131560116373),(1598,1058470171273437386),(1599,118761685377159),(1600,113259361591311),(1601,981890282486972449),(1602,1581168),(1603,1080983771161509969),(1604,1085463728604979342),(1605,14315218372491477352488),(1606,10603470877),(1607,10604478497),(1608,96723215838813775563456544),(1609,792338148881836433322642178080),(1610,37481017220918218510893084),(1611,39881018525342561399556333858569052186),(1612,132504104607790),(1613,581900130816564151434351984796),(1614,5903665253400882323595),(1615,226506979254320),(1616,12322785372643577421855),(1617,1080992017700995275),(1618,26599319789814406535397390),(1619,927803651551379488),(1620,7121289985950399856793),(1621,7711585796857854591121),(1622,2351166),(1623,4169256928723025002513),(1624,96718677764131256539545629),(1625,132503030800430),(1626,198094285300995596590237564942),(1627,96768433111086),(1628,136352327991353),(1629,128658296430691),(1630,1058448727910498350),(1631,27506087995559712257204238),(1632,86440483710397902728937489),(1633,1040445325121503367),(1634,2744382),(1635,12765628834200420999194),(1636,104580717454789895864901658),(1637,224306345467980),(1638,396364600662540310),(1639,48383880814624),(1640,1058470171138973835),(1641,93469629595694),(1642,1058466322848489614),(1643,1058448728514699406),(1644,73148683038287243408384145),(1645,4612194984014454964272),(1646,911200040096166714917453103134),(1647,12885418031),(1648,28724166703),(1649,13577920662914649129008),(1650,138551015727243),(1651,3357586677029776121870),(1652,516127),(1653,63),(1654,113813212414094),(1655,936862535235526801),(1656,12618523262569463603279),(1657,8080525187430506422427),(1658,1585333595127021600),(1659,15054128499941211496480),(1660,128104447197230),(1661,11806997106822836772896),(1662,1058448728111824942),(1663,8523368657784785199302),(1664,1094503917570711699),(1665,8966176092743297212554),(1666,544983389036855328),(1667,113809051148334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572667,get4 s2572667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x652368c0290da1 0x277443f407180e2 0x14045f6487f8ffe 0x2a0615d8b169123) (w 0x2c5e00280a518f1 0x2dba5f6c0971095 0xaec63b4c798ade 0xaec5594d098562)) (q (w 0x274e0fe89d29a17 0x2a435c806506d9 0x2374391495392a6 0x343615d83b919be) (w 0x288c15686430b85 0x318c5164d0f8426 0x294e0178a5298c7 0x3446511821317f9))) (q (q (w 0x170e2e1823b1735 0x10ae215823d0bd9 0xccc19c869b1065 0x115e22b8ba09067) (w 0x2b642280ad1075 0x21f25cdc6a71451 0x76a689c805058e 0xfec576894d0c8a)) (q (w 0x191667683da83b7 0x26d618189b517e1 0x293426b83fb0c89 0x48e0ef81228c8b) (w 0x1c2415586f10b59 0xaae12e88f305b2 0x18bc3188c0f101d 0x1c8c2528bf885b3)))) (q (q (q (w 0x115e12e84568c63 0x2eca407c1711381 0x12643ac48f39832 0x15d429b87230ae6) (w 0xad419b8ab29767 0x2fc65648594866f 0x55c52b80df0ac9 0x2412607c7ef0f0e)) (q (w 0xa4481446788ce 0xd1c1964905805e 0x19c48c432d8206 0xc441f24d158926) (w 0xc4658289f3144a 0xafc2538a2103f1 0x1ba43a180690f9e 0xab42de84909a2f))) (q (q (w 0x138c3de800a8b7b 0x8e411685c69a33 0x2f161098bc49a37 0x69268ec69707c9) (w 0x14cc62841a582ba 0xbcc26386588a67 0x1ecc3da86cf0e7e 0x89c31786170f6e)) (q (w 0x103c026801904e6 0x1c9c55e829f13e2 0x1f1c35f879f0e22 0x169425184630fd2) (w 0xa8e151884a85e7 0x218c33584e11265 0x1c4437386a513ea 0x19b4512446386f6))))) (q (q (q (q (w 0x12be1eb84ae898f 0xeaa240ccc50901 0x2f72270c2c7038e 0x218a30bc07f0f7e) (w 0x15d44a0462f935e 0x2494431473f8ae6 0x202403f888c8f67 0x1ed665d865480ff)) (q (w 0x307a3dbc9dd0fe9 0x273c15747bf87ba 0x335c5b382008feb 0x1fba492c25d01fa) (w 0x584431493398de 0x6a60d4884a82c3 0x212a499c08b1265 0x74c05640918122))) (q (q (w 0x20ec42487f71072 0x9cc30940ad901a 0x1fdc0e187f29073 0x74c0e3880c8387) (w 0x1a2c51441c38386 0xb3c5d541c7950e 0x1a2e2288c6c83a7 0x218a2bfc57f10b5)) (q (w 0x1a2443146858d0a 0x199633288628d13 0x16ba2d4c5a910c5 0x197443145af8c96) (w 0x198633088628cbb 0x13b2182c64b0609 0x1a1c43144ed8c96 0x12c625888628d0f)))) (q (q (q (w 0x218a26bc4d710c5 0x137c43144db89b6 0x13ae32584ea89bf 0x218a273c4e710c5) (w 0x197c43144e589ca 0x1fce32589b68cbf 0x218a2d6c64b0b59 0x283c43147f79486)) (q (w 0x26be5438862901b 0x218a4dbc64b1505 0x1f744314a0f9516 0x24be49788628fbb) (w 0x218a521cb0b10c5 0x192c5754a83967e 0x2a2e58f8862950f 0x218a498c93110c5))) (q (q (w 0x1d1c43143218642 0x20d632588348e8f 0x218a347c64b0d1d 0x19f443147018e02) (w 0x1a4634888628cfb 0x218a46fc8df10c5 0x2a344314aeb9782 0x2b965728862951b)) (q (w 0x218a48bc91710c5 0x2fac43149c5938a 0x2c7e5f188629617 0x218a59fcbe910c5) (w 0x2a44314ae195c2 0x2d9e60388628153 0x226a5d5cc1710c5 0x192c27f489b8c96)))))) (q (q (q (q (q (w 0x28a6514886289ff 0x241a455c64b1155 0x192c20249078c96 0x251e3258946880b) (w 0x218a1d7c3af10c5 0x2ad44314bc198ba 0x23b64768862956b 0x116217ec2fd10c5)) (q (w 0x192c19144598c96 0x260632589808647 0x218a274c4e910c5 0x192c4dd46638cc6) (w 0x1d6e3ad88629377 0x218a5f1c64b19b1 0x192c55c4b6396c6 0x9fe325827e9573))) (q (q (w 0x2c824ebc64b13ad 0x7bc4314b218c96 0x199e333886283df 0x218a533c64b14cd) (w 0x2f2c43146838d06 0x1ebe3d788629797 0x218a180c30110c5 0x340c431495392a6)) (q (w 0x2fae62d886297d3 0x218a378c6f110c5 0xc5c4314c079a02 0x19163228862862f) (w 0x218a486c90d10c5 0x278c43141e583ca 0x192e3258ad693c7 0x218a56bcc6310c5)))) (q (q (q (w 0x2e6c4314a199432 0x25f64be88629737 0xda20e3c1c710c5 0x16945d348638cc2) (w 0x21ec43c8877182f 0x19f4489836c90ef 0x2ce05988548cfb 0x302a43dc4311565)) (q (w 0x2224605c6bf0b4a 0x17ca443cceb110e 0x1afc3d682e917b6 0x2af62e68abc8be7) (w 0x262a2eec5dd0c71 0x12945e3498b80f2 0x2f6e24d8a1c978f 0x2182628c1bf08d5))) (q (q (w 0xfec5834c5b9652 0x319425488570ff6 0xf546354b07892a 0x318e632886098bb) (w 0x2f1c36f83870fc9 0x219459483390666 0x22d42528c4b0d82 0x14a42d086c510aa)) (q (w 0x31d4412858319d6 0x23c3fd438799d6 0x7340e788371022 0x216c1c381b9037e) (w 0x2152047c8250af2 0x23c5a841cd8d8a 0x73e1898b2a811f 0x3ac083831f06d5))))) (q (q (q (q (w 0x13f404781710326 0x219465c89f4820f 0x2f7c5e843138a52 0x11c42a2438790b2) (w 0x219c63d81910626 0x41c1cf8393072e 0x2845dd8a0909fa 0x14a41c3808f02e2)) (q (w 0x41e04781710142 0x218415885cb0c91 0x131c0e587e50d3a 0xe4c43388550e7a) (w 0x6543e98373073e 0x11bc23886e910be 0x15bc432846d0892 0x28429488e50a9a))) (q (q (w 0xe1e083808f02e2 0x50c433832f13e9 0x154c07f84290de6 0x42c50484fd09d6) (w 0x5c4050852917a2 0x10a64328859011e 0x1c12236c387020e 0x15b42b784eb08e2)) (q (w 0xe1c23685510a9e 0x41e0478171020e 0x6841c3c04d1605 0x102c39f86cf02b6) (w 0x73c08981150e46 0x11b63f787870dca 0x21542a7c577045d 0x1d9c23686f38396)))) (q (q (q (w 0x14a442c87ef0efe 0x32a382c85b106e 0x1bec0cc8af3027e 0x87442b87fb00de) (w 0x2d843618861189e 0x15dc3918867092a 0x23943f7891f0de6 0x28404785290e0a)) (q (w 0x316a09fc85b106e 0x1b1436188551972 0x71429486c110ca 0x4fc5ad80a11022) (w 0x41e41b810710b6 0xdfc35986111909 0x1c8c20a87590dbe 0x8a43ef81c5066a))) (q (q (w 0x14a437487d30d3a 0xbc43048bbe827f 0x1cdc19f81f706fa 0x23842eb87590ea2) (w 0x8a409f86cb10c2 0x27d42c285810d3a 0x215436288670e7a 0x1f7c3e988650a52)) (q (w 0x2843f587c90dd2 0x168c44d8858827f 0x1d642798ad307d6 0xddc38786df0eba) (w 0x18cc42e88570782 0x214c43088e1189e 0x1dfc374878d0e86 0x105429484650fde))))))) (q (q (q (q (q (q (w 0x219434b83390666 0x1acc13986de83ef 0x219c1bd83ab17f2 0xce434b81f70d86) (w 0x1f7c43288530666 0x219a19ac4150dd2 0x175e56c8b29116a 0x2f1c3ac8bfb0781)) (q (w 0x219c3618861094a 0xcd434e866f0cda 0x214c2eb83330672 0x1ba43e9874310ca) (w 0x2aca19ac52908ca 0x1a5c3ac837714aa 0x175e33786711a3a 0x4fc0e5833511cd))) (q (q (w 0x28429486e90f1a 0x4fe0838853106e 0x11aa19acc65034d 0x1ac4df41c5838a) (w 0x732319c1af0196 0x19c6008866f962a 0x163a34bcc511049 0x24d43688857172a)) (q (w 0x21841d0884b0d1a 0x215417282e105ae 0x23944df8859162a 0x6e4050814d0286) (w 0xac434b867110ce 0x2ce43198b3685cb 0x1ac1728103030e 0x6e406580d100de)))) (q (q (q (w 0x25458a40cb8d2e 0x3fc1e8800b10aa 0x1ac0dc818d030e 0x62c2b6418d8d2e) (w 0x13f442a885b07a2 0x26fc1ed8b150aee 0x6340a681430842 0x11d433888670372)) (q (w 0x30e061869700d6 0x215458a8163137d 0x6e40a18cab14d2 0x76442a41638d2e) (w 0x58c0818b3903b3 0x6e406580c30192 0x23b402340cb8d2e 0x52c6518b0d027e))) (q (q (w 0x219c0158029047e 0xf4434b83a10ce2 0xae0dc8b1510aa 0xac005806116f1) (w 0x21541e886c90312 0x12b425a8a61162a 0x19c4433810501fe 0x6e434b80cb017e)) (q (w 0x6443ea81428057 0x1a5c0dc80c30056 0x19c45ad402b8196 0x3c4076856d10b6) (w 0x6e40a180290016 0x1740c840bf8196 0x1a5c0dc80bf00d6 0x2ce459b40bf8196))))) (q (q (q (q (w 0x6e40c680d28187 0x298406180bf0056 0x32c05f810301fe 0xe840cc402b8d2e) (w 0x1a5c0dc8349017f 0x7643aa806d0282 0x2a061c02b0d2e 0x51407f8187012a)) (q (w 0x1ac06181b9137e 0x1d5442a8b150d2e 0x1ae015869700da 0x1a5c58a8599137d) (w 0x3243ea818e812b 0xd0c1a48b390742 0x32e09b86970372 0xac065809510a9))) (q (q (w 0x6d458a409580d6 0x2c52065c1b9012a 0x51407f80cb14c2 0x1a5c06181b9012a) (w 0xadc2c286768197 0x27642c089870d4a 0x219c0dc80a110a6 0x5c40ca40a18ce2)) (q (w 0x24f42bb885b0142 0x318463f884b10b2 0x2194197867110ce 0x9a41a483a10696) (w 0x32403c802b0eaa 0x12b442b84b510c2 0x32c42a8b3901a6 0x514082806b064a)))) (q (q (q (w 0x1a5c06181b9012a 0x2c02e81948143 0x2ce41d080c90142 0x3fc06588550692) (w 0x1ac04a8145064a 0x1a5c0dc802b0186 0x41403883da8057 0x1ae34b81b9031e)) (q (w 0x1ac038c3a103b1 0x40c0c8406b8d2e 0x1a5c0dc806b0402 0x215407f80be80d7) (w 0x249c02e8b150016 0xfc34b81b900d6 0xac05d803d0072 0xf40388696807f))) (q (q (w 0x2cf44df406b8056 0x6e449381af026a 0xfc01580390d2e 0x2ce41e8403f80d6) (w 0x1a5c0dc8103027a 0x1b40608ca880e3 0x2c5442a80710332 0x6e4015806b007e)) (q (w 0x134c3fd402b8d2e 0x714408402b8056 0xdec1f2403f8056 0x1ae429803f10ce) (w 0x1b60858c1317c1 0x1fea038c9670015 0x16a422b409589c2 0x10541148c568143)))))) (q (q (q (q (q (w 0x1f9455986370c72 0x192205dc6e90f76 0x12cc24785bd175a 0x94410b40bf813e) (w 0x339c41b40c183f6 0x31ca061c85310b6 0x106c4a440cb8a5e 0x4160df882c8207)) (q (w 0x311408480eb02c9 0x2c7a075c5070656 0x4d649881099782 0x21843fd82e30199) (w 0x218209bc49b093a 0x215465c8b5d0b2e 0x20dc01f86c50d86 0x14a4085866310ca))) (q (q (w 0x4844d1814f125e 0x4d42b6817f0e02 0x20944b68b590a4e 0x4f609a8b591412) (w 0x215c23881371439 0x14a421b88b707b6 0x2bac1fb83fd004e 0x5fc1ee870112fa)) (q (w 0x23b42b6813d085e 0x2d6401f8321026a 0x484137855a804f 0x11242d584010a4e) (w 0x23b401383d507b2 0x2d64504882515d6 0x25ec24a86e0826f 0x53c2d489f919d2)))) (q (q (q (w 0xed45a2413d8ada 0x113c48288571096 0xfc085813d0b56 0x14a44be88ed004e) (w 0x268c41b8a09104a 0x4f6575813716b2 0x1af44258b950fd9 0xf7442b89f91206)) (q (w 0x4dc09e852713aa 0x10bc01f89a3106e 0x25f42b6814f11da 0x118a09bcb59139e) (w 0x1b2c43388551972 0x219424d88610d86 0x11242a288e5143a 0xf7420088570b56))) (q (q (w 0x2d6401f852713aa 0x14a4476842f004e 0x4dc4298b4315d6 0x49452b8836804f) (w 0xfc09b88531686 0x15b40a780270216 0x99c425402796b2 0x7bc3f68079172a)) (q (w 0xf6c221844910ae 0x1f5c1ee841b0a06 0x20dc4f2852713c6 0x2d9c0ba80ed01e6) (w 0x53c03280270016 0xfc476856d085e 0x1dc4567402796b2 0x333c295852d0fde))))) (q (q (q (q (w 0x9c42c855d007e 0x17bc24d88531686 0x2a4c49b81a0824b 0x15c36e8775010a) (w 0x4545a187591282 0x16045b541378226 0x16442d08465026e 0x9c42c855d007e)) (q (w 0x172c1eb88de827b 0x19ac361869d0fee 0x235c28784c11452 0x4f43c6878f0ef2) (w 0x16a43638865127a 0x4f623d802710b2 0x34142c88497026d 0x157401f8865127a))) (q (q (w 0x1fbc48f802710b2 0x13cc4b441379686 0x9c42c893d026e 0x1b1c5a187ef0efe) (w 0x494430813d10ba 0xfc632412590a6 0x143443088531686 0x4de092802710b2)) (q (w 0x2a9c003865b1435 0x136c3ee8a29122e 0x4dc3c485e107b6 0x16a43178b970466) (w 0x4941ee83e310ba 0x1cb2092c02710b2 0x23c09bca2f0a72 0x12ac09b413d8886)))) (q (q (q (w 0xc4a09bc08f0886 0x5062a288e50d96 0x26f43588c051411 0x28d42178c210be2) (w 0x1fa43e487ab0282 0x23c42e8cbb0fd6 0x4de09b89e710be 0x2a620a2c7a514f9)) (q (w 0x1c8c232858111ae 0x1b1c432873d0fd6 0x2184294803f0b62 0x5d624a872282c7) (w 0xfc4308163026e 0xfc0ba41378a52 0x2b6c00541758a52 0x12a43fd81751812))) (q (q (w 0xf6c27e868b0e46 0x33ac01f8529011e 0x17c4125843c830f 0x61c42e8cbb1816) (w 0xf6c27e8a0910a6 0x217c304855d011e 0x1d843f487ab13ce 0x11942c084a51282)) (q (w 0x33ac294803f0e46 0x1f8c2f8418788f6 0x33ac42e8cbb1816 0x21843b0860910be) (w 0x10242a486c71282 0x6262d7885f10ae 0x279c0c48187034d 0x1eac391846510ae)))))))) (q (q (q (q (q (q (q (w 0x15dc42d85810fd2 0x69a0c3c03f0a52 0x1c8c0c381898936 0x61e0d58529007e) (w 0x63626284fb15a5 0x66620a83e10b6d 0x13342ea860d05ed 0x2b4c32a869d0612)) (q (w 0x1d4439e89f50e5e 0x32ec0c681990b16 0x1194047818510ba 0x235c294803f0e46) (w 0x1f843f587c90f3a 0x63642f88650fd2 0x131c62b830f067d 0x1d4439a87a514fa))) (q (q (w 0x27d434e84150452 0x119429485810e7a 0x13241f5419990ca 0x1b0c0b18866834f) (w 0x14a401f8c6510c2 0x288439e8144835f 0x6d65b5814590ca 0x2bb40cc812f0aad)) (q (w 0x279c2e5885f0b5e 0x15dc39e885b0d3a 0xfc39188570b62 0x21943f588d70a52) (w 0x1a720dfcceb030e 0x162c21484fb03ee 0x1fac46b818510b6 0x215459484a508ca)))) (q (q (q (w 0x1fec2ab81e70d8a 0x219c04787230952 0xfc675886110ca 0x1c540d341c58a52) (w 0x21640e281a78e7e 0x1c8c25287eb0efa 0x21846758529007e 0x766367873e838b)) (q (w 0x68442d810f02b6 0x1e441b89e70e16 0x27440885af01aa 0x239444d8b070922) (w 0x1fec0df81c507f6 0x61c37284a9094a 0x14a43f7872302ea 0x215c675803f0b62))) (q (q (w 0x2760df8b6b10c2 0x445874175835e 0x153c42d417582ea 0x6fe2368766835f) (w 0x9c420a85d71929 0x29fc4c386a5044e 0x23944088cb91922 0x6bc42a81bf10b2)) (q (w 0x1d0c4328011106e 0x61c2bb85750efa 0x33ac3f586e90e46 0x61401f852910b6) (w 0x10542c541bf811e 0xc4c65c8999130e 0x1fac46b808f030a 0xfc294872308ca))))) (q (q (q (q (w 0x13cc56941c590ca 0x32ec0a0858b09f6 0x218442b809d13ce 0x1fec254849d094e) (w 0x239409f81c503d6 0x6fc2ae808f030a 0x14a43918465030e 0x61c09f4141807e)) (q (w 0x2744f3818c83df 0x1fec24e8857013b 0x21642ab81ef03ce 0x6fc2ae808f0282) (w 0x61c294803f0e46 0x157423d809c8283 0x15b204ec187037e 0x21840ba885d19e2))) (q (q (w 0x216404e885718ca 0x1df401f852911ca 0x50404781670fd6 0x2cd4005409d837e) (w 0x77c0d8811d0a36 0x155c0e28123158e 0x61c0a08167013a 0x33ac0df855d011e)) (q (w 0x8a4187838c813b 0x22fc5f78a8104ea 0x1e5c3a5849b146e 0x476627879112de) (w 0x23c0f38011027d 0x1fec091c09d18ba 0x6ac67587230952 0x14a443386c310c2)))) (q (q (q (w 0x16940cc4141807e 0x1ddc2678c5d025e 0x235c34e84150db2 0x1f2422f872310ca) (w 0x15dc39e85810fd6 0x2744285803f0a52 0x1e2451d4167813a 0x168c0b3885f0b4e)) (q (w 0x1b643cc8777099e 0x1f2434e84151442 0x1c8c42d858111ae 0x142c0f185770fd6) (w 0x21944e88c5d0e7a 0x27422f803f0a52 0x329a0b3c1411096 0x15dc42d809d027a))) (q (q (w 0xfc39184950282 0x58c65d413d8a52 0x216c04e85a30f12 0x4f443081410aee) (w 0x58c110885c82eb 0x1e740b3869310be 0x1fa43d587eb0f92 0x1ddc51087a502ea)) (q (w 0x4dc42b84990db2 0x15dc42d884b027a 0xfc29485810e46 0x58e04e845f0282) (w 0x58c224861908f1 0x215c24e87fb00de 0x125409e8861026e 0x14a42bb872310b6)))))) (q (q (q (q (q (w 0x212c04e808f007e 0xcd2037cceb0282 0x11a09bc857007e 0x219c09b88d10886) (w 0x317436481f30d82 0x33ac037809d0a52 0x2743ed8704826f 0x33ac01f8723092a)) (q (w 0x345c1e0413d8a52 0x1b0c3e7886718ae 0x218409e854d10ca 0x127425484a710ae) (w 0x14a437487230e86 0x79c3fd8ceb007e 0x23c09b81e910aa 0x129c0da8860827b))) (q (q (w 0x1fac39188d70952 0x16c4675803f0a52 0x1c8c55c8c2a8283 0x4f40a0854d0e0a) (w 0x14a409b81e70ff6 0x33ac04e808f007e 0x15ec4904107820e 0x1fec16d81e70c46)) (q (w 0x1254632849d10c2 0x4de294803f0e46 0x23c09b8ab910ad 0xf641ea855500de) (w 0x2c0a09ecceb013a 0x740898941132a 0x339c2b9815d0816 0x4f442d8767039e)))) (q (q (q (w 0x1fa4391877d12b6 0xfc29488590fd6 0x20dc675809d08be 0x217a09ec10710a6) (w 0x159446786510946 0x1343fd885706c2 0x57403d80850096 0x1e43f4895b0e72)) (q (w 0x1bba0a0c03f19ce 0x1b743678bb30266 0x15cc087810d0282 0xfc3918ce71576) (w 0x1bc146809d0a52 0x41c429883719d6 0x58e09e854d1022 0x2484313818910ad))) (q (q (w 0x4f4037809d011e 0xfc391816310b6 0x23420b3cceb0a52 0x218463288570886) (w 0x122a0bac03f0d8e 0x127442b844315aa 0x12540b381750ff6 0x4f40b1885b0e46)) (q (w 0x1bc04e803f0a52 0x146458c413d99d6 0x189c245848f1242 0x4fc42b813b0886) (w 0x2744037808f026e 0x1c8c24a809d18ba 0x14a4675803f027a 0x48c2478c8080df))))) (q (q (q (q (w 0x339c03c8723092a 0x216c0838853106e 0x14a4675813d00de 0x303c367408f807e) (w 0x23c3fd842f0266 0x5042b980150246 0x1bc42d8ce71576 0x41c429813d0e46)) (q (w 0x27401f8529106e 0x23e008806f99d6 0x64c18f80e90609 0x318c42b409d86d6) (w 0x132432b4107807e 0x209c4e688828247 0x4de3048c0a8267 0x4ee25784471801))) (q (q (w 0x4f604984ad0919 0x4fe502815d0f09 0x16bc20c84db07b5 0x17244d486d119da) (w 0x1940c841418052 0x29cc52b416380b6 0x145c3f7416799d6 0x61e0f38c9c82eb)) (q (w 0x12fa0c4c6d51095 0xa467686d10d8e 0x13ac1eb812d0062 0x2e0c2f5418d81e2) (w 0x30441a38c5e8333 0x66600281990d5a 0x264413281ff0609 0xeb441441b193ae)))) (q (q (q (w 0x4e41a3828703a2 0x4e636486ad065e 0xd340a681ed1899 0x6c409c85cb0bd6) (w 0x1d2c3dd81991096 0x12cc36087110dd2 0x1fcc1eb8501031a 0xbc0028ceb09d6)) (q (w 0x1b4424a89a90046 0x4a42a884930ace 0x4b4018802919da 0x1f44405413981e2) (w 0x1f60d1807d100e 0x211442483c50175 0x32b403e40bb9076 0x212c3fc80bb10be))) (q (q (w 0x197c1b5407d966e 0x21bc19783730d5a 0x344c1d58ab3195e 0x21f44548805114a) (w 0x5363e888608177 0x33ac0a682b10da9 0x2ec4338495005e 0x108c3648b3700fa)) (q (w 0x1b041ed84ad134a 0x33ac2a8813909b6 0x33b44d481290216 0x124c2b386d1092a) (w 0x3c409680290062 0x2ee682888080fb 0x4a6099882710d1 0x250a099cceb0fdd))))))) (q (q (q (q (q (q (w 0x33ac03e87ef0efe 0x50442c84c10216 0x3c40968031005e 0x1f64f6870a8063) (w 0x144a09cc6cb166d 0x125442c893d09ee 0x130408586c510aa 0x4b436888370d82)) (q (w 0xc601881b301e2 0x12b45f9853d0015 0xc426b851f01e2 0x2f340d289ca8283) (w 0x63631c8860829b 0x53438581c91005 0x1eec372818d179a 0x25cc1b786e90fde))) (q (q (w 0x21820a6c6030c0e 0xac0d1870713f6 0xae41b807919d6 0xac43fc8755047d) (w 0x108c0a682010056 0x1254303847307b6 0x180c330884b0432 0x29402e805f0916)) (q (w 0x2c22989ab0276 0x53603c84d719d6 0x63659185a91435 0x23342298425076d) (w 0xc72057c0af12c6 0x2bc0a6419981e2 0x135c078810b0332 0x147c090818d0282)))) (q (q (q (w 0xaa057c0310a36 0x25d430386c50ff2 0x122c301884b092a 0x114c09d80a500be) (w 0x42c05781ff0016 0x4840a084d701e2 0x124a015c0310a3e 0x3c4090802b1456)) (q (w 0x216a015c0310a3e 0x20dc0ea88531576 0x8fc30f8200815f 0x1b1459f82e706a2) (w 0xda209dc6c1015e 0xb9c1a8823f1596 0x2bc2fd86610d8a 0x42c0d986c10276))) (q (q (w 0x124c01780230282 0x33b41ed8423134a 0x1ca426b851f0052 0x146c078802b024e) (w 0x17ec61a40238062 0xc0c2588664815f 0x1b5436285ef13a6 0x135c39489a5015e)) (q (w 0x124c01781410366 0xc428d851f0052 0xac0938023120a 0x1b0c0d9402381e2) (w 0x49c39489770057 0x147c01189b701e2 0x258a057c0310a36 0x1b0c4bb8491063a))))) (q (q (q (q (w 0x3c405781210366 0x146c28f8023136e 0x3c445e40238062 0x206439140af8062) (w 0x2aec41b413b99d6 0x50608589051026 0x1b1465c8d0b10a9 0x1c8c40f81411096)) (q (w 0x6cc360813b19d6 0x49c46984950966 0x8c01880f1015e 0x147c01188ef007e) (w 0x311c4d440238062 0x8c4d480290016 0x8e018851f01e2 0x4840ea8167106d))) (q (q (w 0x2b3424684ad0016 0x147c26a80f10216 0xfc03e40af8062 0x2bc09e83b1106e) (w 0x135428f810b19d6 0x384001407d8062 0x19644fe8049061a 0x343858a5715a6)) (q (w 0x2c01f885f1976 0x1fa43d587eb0f92 0x3c4260810b19d6 0x114454d894d085e) (w 0x2d6401185af00fa 0x214a03ec8370062 0x3032057c85b027e 0x260c0ed80a51a2a)))) (q (q (q (w 0x345420840e18b5e 0x23540708219014a 0x4864c1821881c3 0x303209dc02f106a) (w 0x4ec05781d105ae 0x19c03281870242 0x25dc0498493085e 0xbc09387f101c2)) (q (w 0x20dc260810b11aa 0xf6401185af01e2 0x146c28f89b70a02 0xaba049c07d0062) (w 0x21aa070c0a51a2a 0x124a090c7fd030e 0x4ee0c8816300aa 0x486675803f0241))) (q (q (w 0x4840a7803f033d 0x38442587ef0dca 0x42c6758005024e 0x26dc28080f1106e) (w 0x24c03e851b0a3e 0x2a049c0230062 0x24c22d80e19462 0x147c4db83d901e2)) (q (w 0x8c018807d0a36 0x116c07880e08127 0x146c28f89b707b2 0x386011807d0062) (w 0x24ea090c16d0275 0x1b140908105177a 0x275a082c1b9166e 0x33ac52b814f00ce)))))) (q (q (q (q (q (w 0x33ac38580790926 0x140404980e1020a 0x146c078810b136e 0x20dc018807d0a3e) (w 0x1c2c58b89ec8127 0x12b429e40e199d6 0x4863308370820b 0x1914033842315da)) (q (w 0x260a093ccff0926 0x14052805f0242 0x1744ef405f824e 0x42c08280e100be) (w 0x24c26b88370a36 0x124202fc0310a3e 0x42c675870b00f2 0xec421780ae81c3))) (q (q (w 0x32b43fe40af8982 0x38425680af1096 0x1f40858ceb00be 0x147c04984d7106e) (w 0x246202fc03f0062 0x147c078800b0052 0xc402f802300fa 0x162444140238022)) (q (w 0x168449f85108063 0x14742a388c480bf 0x1c4404088e280fb 0x1f9427d867a8103) (w 0x304a049ca2507ca 0x1514057ca4d0046 0xc6c323897a81c3 0x5ac0c940f18156)))) (q (q (q (w 0xfec5778c00820b 0x18ba090c44f015e 0x10dc61e41278422 0x23aa09dc5a9015e) (w 0xff4462413d96b2 0x1b0422b413f8156 0x187c37182008283 0x16a4050825d167e)) (q (w 0x53616a82ac8143 0x58e2248a0b0ad9 0x2afa0b3c4e50015 0x5ae18185a903fa) (w 0x5ae0b58ae70bd9 0x61e042815b0341 0x2a120c6c10d1769 0x83c0a6419182ae))) (q (q (w 0xde01b82fc829b 0x29d42278c7d1829 0xacc15a86de8327 0x15bc35a81808333) (w 0x69650783da8303 0x212a0d8c1fb04a5 0x179c5b141bf9756 0x1ffc0e0883a838b)) (q (w 0x212a0e0c1c3102a 0xc5c51341c385a6 0x2ac40b341d587b6 0xac54141678a46) (w 0x2e5c2938b590d56 0x14558840117d2 0x2d5426c826283b7 0x15e464341df8d86))))) (q (q (q (q (w 0x1b0c5aa41e38e46 0x2f6c42b41ef87aa 0x8ec0a181b910c2 0x7bc10085e3047a) (w 0x3a41ee81df16c6 0xc040b2852705fe 0x2c62e852909ca 0x111422686c102ce)) (q (w 0x2a9430e8a89085e 0x16a450781d507aa 0x7944d741df83b6 0x7962d4800909ca) (w 0x5ac34881fd0429 0x7541ea8aa504be 0x2c2d4891709ae 0x148a0b5c1db03ca))) (q (q (w 0x75618b81d509ae 0x2c2378c7102d5 0x7940ea85a90c32 0x242444b416b83b6) (w 0x2db43fc8c971552 0x19c0b58a8883df 0x2a940ed81e50016 0x20da033c5a903aa)) (q (w 0x6dc0668b3703de 0x1b240e2822d0462 0x16a44d5873b0402 0x19944da8b6e82d7) (w 0x1864239816b0d0a 0x24442fe884b0dfa 0x113412f825904c2 0x2439d89ab00b2)))) (q (q (q (w 0x16a40ea8aa50482 0x2e6a02cc1df00ce 0x164005816709ca 0x1660ef81db00ce) (w 0x271458f89510f65 0x76c0ea8aa500b2 0x198429340598b52 0x19e55884010b82)) (q (w 0x337c374874319f5 0x1c44045826c82cf 0x215c15d846b02d7 0x42c48841b790c2) (w 0x55c00c8a70838b 0x295c0ba852d0092 0x12626481cf0e16 0x174c2db840d0d39))) (q (q (w 0x71c3448a2882eb 0xbc200862e838f 0xfec593402f83b6 0xe6c12b8980839f) (w 0x335c5f1866883ab 0x16a40328a1283b7 0x212a054c2610152 0x1e9c2ed41df956a)) (q (w 0x267461389f083cb 0x7be67586bf0e4a 0xa6a0f9cceb0539 0x33ac14b41f799d6) (w 0x856675829e83f7 0xf0210bcceb0785 0x33ac0cf421999d6 0x68e67581a2833f))))))))) (q (q (q (q (q (q (q (q (w 0xefa0d0cceb0341 0x33ac478422199d6 0x8b6675870a8453 0x1d5a119cceb13dd) (w 0x33ac370423b99d6 0x92e67586e8847b 0x1c42129cceb0d49 0x33ac3f5425999d6)) (q (w 0x97e67587e884bb 0x1672131cceb0d7d 0x33ac52b426799d6 0x1a6675806884df) (w 0x1c8a138cceb11b1 0x33ac536428799d6 0xa6e67588b8852f 0x238214ecceb15a5))) (q (q (w 0x33ac029429f99d6 0xab66758be680a7 0x1f9215bcceb0fa1 0x33ac61042d399d6) (w 0xb8e67589f085ab 0x261a172cceb0ab1 0x33ac63242e799d6 0xc266758b2885ff)) (q (w 0x24e2186cceb11e9 0x33ac649431399d6 0xc766758bdc8637 0x3a190cceb1565) (w 0x33ac46e400f99d6 0xcd667587ce8657 0xf7a06bcceb01ad 0x33ac3f3434399d6)))) (q (q (q (w 0xd2e6758a24868f 0xba21a6cceb0945 0x33ac52c42e999d6 0xe86675876286c3) (w 0x2f421d6cceb1969 0x33ac66643b599d6 0xefe6758656876f 0x54a1e0cceb1949)) (q (w 0x33ac528415399d6 0xf7e67583e48787 0x339a1f2cceb148d 0x33ac19b43f799d6) (w 0xa2e675828a866f 0x330220dcceb1a15 0x33ac5d9442199d6 0x10a66758630884b))) (q (q (w 0x336a21bcceb181d 0x33ac179443d99d6 0x11166758a0685e7 0x24ca223cceb1a2d) (w 0x33ac188444999d6 0x113667584808623 0x185a22dcceb1a09 0x33ac263446399d6)) (q (w 0x2ee67580ba88e7 0x20223acceb10f5 0x33ac065408199d6 0x4de67581368197) (w 0x302a061cceb0185 0x33ac2f9448199d6 0x1236675899c8917 0x11b2083cceb020d))))) (q (q (q (q (w 0x33ac035446d99d6 0x24e675809280d7 0x78a0c3cceb030d 0x33ac0b541e399d6) (w 0x6de67581b682d7 0x122091cceb0245 0x9844a9404999d6 0x7560ff81d48947)) (q (w 0x14a253c62d1359 0x23fc12c4053887a 0x8641ac81f6887b 0x1d2c39381a106b3) (w 0x12ae67082590dca 0x272400280630821 0xb4a257c0a508a2 0x12bc2b744b18cea))) (q (q (w 0x2dec02f44af88a2 0x1c242a9832517c2 0x17e42c86c9079e 0x2f840ee819f0159) (w 0x1a9c35488c70296 0xc436682190e86 0x7c446088250252 0x2f7c5bd8312815b)) (q (w 0x1b041a7883716fe 0x274c1818665015a 0x15a455c84c100be 0xf6c25688c10082) (w 0x123c24a83dd1176 0x5fc0b7814f10b2 0x1f040048179025a 0x30645cc82b10776)))) (q (q (q (w 0xec403182af0b7e 0x1405284af11f6 0x2dec1db404188a2 0x21642b4889117c2) (w 0x2f840cf883680bf 0x2b610c8743118e 0xc405685510649 0x74402f86c10252)) (q (w 0x31c0628bf705ae 0xf7402083d912ee 0x4b40bf814f091e 0x20941dd800902f2) (w 0xec45cc82b102de 0x114400280a5095e 0x1962018c4510ade 0x16b401340419976))) (q (q (w 0x1c5c02e8c191746 0x2b65c2882280bf 0xd7c43383790399 0x26f43a9882510a6) (w 0x964373816f029e 0x212c02f871702fe 0xe044bf40318062 0x26f4412885310ce)) (q (w 0x10f40d0405f9096 0x219c5c58286818f 0x125401f88250b12 0x17401889c9091e) (w 0xc6228871702de 0x4a60188a6b0015 0x29920b7c47f0a29 0x296c1908499062a)))))) (q (q (q (q (q (w 0x72c22d825305ce 0x2ae055829882f3 0xb8c3dd85b30c6d 0xce436b419f8496) (w 0x1a416983210712 0x32220eec24b0e86 0x10e458e4097812e 0x3ec177831884a7)) (q (w 0x1c3c1ba83330cf2 0x82438d86d307a6 0x82660a812881f7 0x72e42481cb1105) (w 0x2cea157c2f30901 0x150442542e38d56 0xbce64081a085df 0x9ba181c04d0ddd))) (q (q (w 0x10940c6822d0322 0x216c09986e5030e 0x125c2308482831b 0x1e5a0c8c1330ee2) (w 0x321c242431384da 0x10340ec43159662 0x158c42684830032 0x212a0ecc18702ae)) (q (w 0x241c01743199612 0xd7e2d48abe8643 0x1f6488807d015d 0x72640581c91091) (w 0x123a1bcc47310cd 0x27a41ed4381895a 0xf3e01185208777 0x212a08dc11b02c1)))) (q (q (q (w 0x59c42a443985b6 0x11461368258887b 0x27fc293447f8576 0x22402b44818a4a) (w 0x55e0ab826e892f 0x5e00b80190535 0x6602780510699 0x7ee111821f03f5)) (q (w 0x12be089850d1521 0x212a25ac2cf1095 0x94442543918722 0x12fe5ff884a84a3) (w 0x212a263cd111095 0x1dfc0b7431b8636 0x5be1438133045a 0xbf2264c9251095))) (q (q (w 0x212a01bc0370736 0x11b455140a18142 0x136c341446d8dea 0xd861b0884a899b) (w 0x1dfc1d9840b034d 0x2a4a0d3c133050e 0x2a3c2c084990bbe 0x98c143877d0ede)) (q (w 0x1df412e43b384ba 0x6c616581b089a7 0x6820bbc1771095 0x1b942ba8b030abe) (w 0xf02165c1330f0e 0xddc06b43c1829e 0x45436d86cf03f2 0x1d2c47f83350346))))) (q (q (q (q (w 0x16840aa81590f2e 0x32043fd849d0476 0x14b44d340d790ae 0x29241f1849b0a56) (w 0x8ee297846c8347 0x1242ba895f1995 0xb3c0604049834e 0xb3e25282868183)) (q (w 0xcd642f834310b5 0x3164024838707ed 0x2164099878710a6 0xd0e49e81068093) (w 0xb921c3c2b10431 0xb94432446d8a5e 0x13ae43084d990ba 0xdec04944f3927a))) (q (q (w 0x229c24d83a089ef 0x223444c88ad1142 0x24f406b88648743 0x35e42c885510a6) (w 0x214c42f84f710c1 0xc7440444f790aa 0x116c3728847111a 0x1fc24244fb8266)) (q (w 0x1dc42868847111a 0x4cc27d828708b6 0x13ee092885680ff 0x332a27ec6750431) (w 0x1a404d44af895e 0x1b4c38d820a8a03 0x121a00dc2b50036 0x1d3436d8441003a)))) (q (q (q (w 0x110610a835b177e 0x250421a84370d9d 0x4cc372818710be 0x71603c81c4830f) (w 0xfda281c08f015d 0x1244298abb038a 0x141e3758490838b 0x2fa000c0010255)) (q (w 0x12cc04f82db05be 0x4ae21f8436817f 0x27da16dc02b10c1 0x185450f869515a2) (w 0xf74260844d1166 0x216416085250a46 0x1eec3e380890216 0x14ec29a832b0ee2))) (q (q (w 0xfdc55d845b0a52 0xbfc099824b044a 0x66c35782db0936 0x214c42b8b5b10ca) (w 0x12a411442df90b6 0x2bc42c42c7858e 0x11ec2d881c4889b 0x24f418441c585be)) (q (w 0xfc0e2885a85bf 0xfdc03c807c838b 0x7160e288548a1b 0x116c42c8059030d) (w 0x15d427c88650b22 0xfdc044849b05fe 0x92c3c68abb0216 0x215c0e282db10a6))))))) (q (q (q (q (q (q (w 0x73c057418790b6 0x12942618506839f 0x15d467a852f092a 0xe92261c24b0f1a) (w 0x219c3fd8b7d03ce 0x15dc5a682c70216 0x10c4197824b1576 0xb6c429800b180e)) (q (w 0x61c6688a3d10ca 0x130a1d2c1c50b52 0x12ac043808300f2 0xb7c1d2884b0576) (w 0xb6c43281cf10b2 0xac2d4885302ba 0x10c20e2c187038a 0x2bc29483090a1a))) (q (q (w 0x1d645fd8244839f 0x15d42b984a50226 0xce442f845b1576 0xb7c0aec15d0666) (w 0xb6c43281cf10b2 0x216c42981c5030e 0x11020c3c03f10aa 0x1dc40ac81550036)) (q (w 0x964393822d0266 0x64422482b3056a 0x1b7c29b8cf6838b 0x223a0e7c5850662) (w 0x161430941c5838a 0x19b416dc0690d66 0xad415981c506f6 0x964393874b06b2)))) (q (q (q (w 0xeaa0e2c24b0fbe 0x21c447867f0a02 0x9643a581c50116 0xc262d384ce838b) (w 0x231c3f0874305b5 0xeac43342db8e06 0x99c3cc830886b3 0x1b643ac87510eee)) (q (w 0x16142c881590b02 0x231c3e2891f0342 0x19b456e87430e92 0x215c4328c8110ce) (w 0xe960c3855d0b62 0x23fc3b8852908c5 0x10c612c8133050e 0x11065588d190a45))) (q (q (w 0x35c49e833304e1 0x54408588250882 0xafc16182db063a 0x17bc0c3808f0ff6) (w 0x19b4429837b0c5a 0x1b0c1d2886510ce 0x215c64085ef10a6 0x8943e381c481af)) (q (w 0xc220e2c19b0892 0x1b6429787990eee 0x16442c081451442 0x1f1446b891f0b0a) (w 0x19b43a187450e92 0x1acc61287de84e3 0x2b6411182c904e6 0x19b4138806915ba))))) (q (q (q (q (w 0x15742d8886706f6 0x58c2b742718bde 0x71413841638f7a 0x1b0c43285ef0aba) (w 0x18b406b80b510a6 0x2d642b85b1030e 0x2a3c044898d07d9 0x6f41ba858b0322)) (q (w 0x185450f869b07be 0x1eec3b882c1058a 0x14ec29a832b0e86 0xbfc612813308b6) (w 0x16c443288610936 0x2d40c385ef0aba 0x35e42b86af10a6 0x64634c883310cd))) (q (q (w 0x14d43dd87df00d6 0x218417f8c250a76 0x35c42980b510ca 0x19fc64540b590ae) (w 0x45415a82b302f2 0x22c0b784490956 0x161466540d78a5e 0x5bc137808900ae)) (q (w 0x14bc0b74179845a 0x6f642c84fb10ca 0x35e29782ff01ad 0x16a40c381350379) (w 0xf0205ac857016a 0x6f64a38079092a 0x7162278b1b0251 0x82409481bd0add)))) (q (q (q (w 0x71409088590a5e 0x219405a8187089e 0x212c68688608243 0x82409484951636) (w 0x2d40908865089e 0x301c2b84121830e 0x23cc51e800b09ce 0x2d401881210b52)) (q (w 0x2d601f8855030e 0x2092090c3f912e1 0x1b94292810b0b26 0x127421841bd8266) (w 0x183419c82c8838b 0x219c3368ad900d2 0x5640aa801a84e3 0x22c2cf848d0892))) (q (q (w 0x1f7c3a181c504e2 0xd6412c87270496 0x215c42f886510a6 0x2d431685b10d86) (w 0x116c24e82708037 0x92c3ef874301ae 0x217c432885306b2 0x6c42c86c310ae)) (q (w 0x6e05a85b10c5a 0x6042b780631a11 0x22cc242842f00f2 0x1dc40cd81bd07ba) (w 0xbfc294849b0266 0x11a41d48a8e80c7 0x18c0c2858a8117 0xbfc27c855d0d5e)))))) (q (q (q (q (q (w 0x61456c858a80c7 0x22c0318b510322 0x13e4297822910b2 0x15742c882ff0936) (w 0x1e343a185af030e 0x1dc412587df0f76 0x215c05a88610266 0xfc00d886510a6)) (q (w 0x1d6429a8cf68037 0x2152031c5850b22 0x1c74105401b8036 0xb4c0438be5055a) (w 0x12dc0f7408b8956 0x91c19c83330116 0x51420a869c8117 0x1b0c433866d01af))) (q (q (w 0x18b42d8845b0a5e 0x140c42c824b0fa6 0x143a0a2c01b10ca 0x12442c583dd098a) (w 0x14bc64f8495094a 0x4cc3bf824b08b6 0x2f1c56e8aaf0303 0x1d0c2ae87c309de)) (q (w 0x212a0c2c45b0496 0x61403c809f08fe 0xb7c16383330ff6 0x214c432824b10c2) (w 0x61c0a2889b10b2 0xfc00d80b50b5e 0x15c122401b90aa 0x2b640348bf90672)))) (q (q (q (w 0x1264089811506f6 0x215c42f816f10ce 0x14bc22d824b0e86 0x1b0c05a886510b2) (w 0x6c0c38853004e 0x61c0138342828b 0x51601f81450036 0x5be137814f0769)) (q (w 0x20943fd81e7017d 0x22c2c484471096 0x214c035886706b2 0x116c089811517c2) (w 0x9c42c852f02de 0x1b0c12c872710be 0x6c05a85b10336 0x2fe0a28865030e))) (q (q (w 0x20942778bc7155d 0x2c04f8a8b0f86 0x1fec0458c091096 0x1c9c24a8113022a) (w 0xa1c0b782c70666 0x218412582df04b2 0x2d42d8885310be 0x216429780bf0062)) (q (w 0x61c00d8145004e 0x9ba00dc03f10ca 0x2152045c22d092e 0x122c443401b8036) (w 0xe0c36f8c4a816b 0x51617a8c40817f 0x215c0838c6910c1 0x1abc432818590ba))))) (q (q (q (q (w 0x6c12587bb0d86 0x64608982ca830f 0x194432781751601 0x12c2b288db0ae6) (w 0x1e1c12587d3009a 0x13612e879d0266 0x10dc3768731087d 0x30720dec6ef011a)) (q (w 0x106c427837506ee 0x64402681bd02ce 0x2aec2ba82c7002a 0x316443085cd07ee) (w 0x92c3dd885d10b6 0x13623d88650036 0x2ccc08984610abd 0x1340c34191802a))) (q (q (w 0x214c2f786c30d5e 0x164429a8a44809b 0x215c0dec49b05fe 0x1abc0c241e790ba) (w 0x1eec36188650bde 0x61600d8853184a 0x18d40f7c4950411 0x181c430885d0b9a)) (q (w 0x1eec0c2844f0bfa 0x21942d68853184a 0x13600d86c3009a 0x16dc55083e701f5) (w 0x169416082c504a6 0x217455e832b0b9a 0x61c45a849b05fe 0x215c432859110a6)))) (q (q (q (w 0x1e74125878d036e 0x66c11287ab04ba 0x1bba07dc01b0d86 0x124c021842f086e) (w 0x1e423d828d1232 0x57419d81448087 0x212c20d8a3f0106 0x28e400b83dd0086)) (q (w 0x216c65d80c31576 0x1e740cd885f10ba 0xb1c12c86e704ba 0x3ec429886510c2) (w 0x1b0c00d804d0496 0x14ec55083e8802f 0x12b4143845b09de 0x1d92061c47b092a))) (q (q (w 0x8141a683750106 0x26f40b3847f109e 0x7c0618cef1096 0x32ec55e8a3907ba) (w 0x1eac3dd885f0ff6 0xb1c23d819b044a 0x9743ce885d0496 0x214c43288610036)) (q (w 0x1574361804d01f6 0xce441c4017802e 0x2b64034804d8d66 0x219c336858506f6) (w 0x18b4429886506b2 0x5c12587df0e86 0x5c43340c38bde 0x14ec419869e81f7)))))))) (q (q (q (q (q (q (w 0x1eec3e987df0a6a 0x1734336824b053e 0x21cc438887510da 0xa7c29d8832828b) (w 0x1eec3ef858110c2 0xdec12583df10ba 0xc4005415d8cda 0x21920c2ca6b0326)) (q (w 0x6c0a2886702ba 0x1cba061c0c3002e 0x195407282f71442 0x1e743e4806902ea) (w 0x92c12e874b0fa6 0x293c12c866d053a 0x516439887510da 0x1f7c2c283330099))) (q (q (w 0xdec12583ab07be 0x21740ba8928809b 0xccc19c860d1976 0x1f7c3ce85850b02) (w 0x9741ef804d0fa6 0x2194336837b0496 0x30c0a2862d01f6 0x2fe2026c01b002e)) (q (w 0x22b4188860913c2 0x92c3dd88a1114e 0x57616c88a481f7 0x227c49485a502e9) (w 0x1604139815d08e6 0x19b403486b30b0a 0xeac56c822301f6 0x1f7c3ce886706f6)))) (q (q (q (w 0x92c12e87430fa6 0x5c00d8145009a 0x9d423340178186 0xce41de84bd0c76) (w 0x2152026c5cd0666 0xbc41224017802e 0x30e137835d01ba 0x3ee260811110b1)) (q (w 0x44642c852f09d5 0x31640a78865163e 0x5165b5801b002e 0xf6a0aecb8f19e9) (w 0x215a0c3c4ad12ba 0x64e42d885f198e 0x2172102c9170982 0x1eec3c68861037a))) (q (q (w 0x812104c8570496 0x4cc085878702c2 0xd0c2f785ab04de 0x1b0c00b801b0412) (w 0xbe20b0c14510ca 0x285c0d242058672 0x218442e8a390b46 0x1e7424083dd07de)) (q (w 0x1b940d0807904ba 0x696137810b0266 0x232104c0ab1095 0xf4c27286ed1806) (w 0x14a429a853b0a46 0xf6c22f885d05ca 0x11ec14680ab121e 0x92c163810b002a))))) (q (q (q (q (w 0xddc10288da811b 0x59c4de841b06ea 0x283c430808d1096 0x1b0c00b81a50b56) (w 0x9bc0b0885310ca 0x6c09986e50342 0x1b0c00b8111028a 0x236433801b10ca)) (q (w 0x216442e846d10c1 0x2ae43286c3004e 0x219c00d8017011a 0x313c29487ae8037) (w 0x4460f78cf4811b 0xcec06e804b1881 0xdec56c835d12fe 0x9bc0d0801510a6))) (q (q (w 0x4cc3a186e518b2 0x219400d850b0496 0x25fc0898c308097 0xce462c826f06ba) (w 0x214c1bd835915b2 0x2164125874300d2 0x1abc00b88650096 0x3640ee404b8036)) (q (w 0x1a40418be50d9e 0x143a0a2c24b0e86 0x99c2608bf90816 0x116c1da819d0ada) (w 0x53c0ac8865127a 0x2164099877f0dca 0x6c0258853004e 0x374618404b802e)))) (q (q (q (w 0xd744bf826f0666 0xf7c111804b10ca 0x6c429837b0756 0x23940514017802e) (w 0xfc00b88548037 0x5a025c6c7002f 0x5860d980a38d82 0x103420b8a6f153d)) (q (w 0x6ca0d2c73107a6 0xf9c24341dd8d82 0x2b642e58af883df 0x8161bd82970696) (w 0x9162c08673178d 0x2342948aeb00e1 0x12ba038cb5905fe 0x41c5c781790b0a))) (q (q (w 0x1dc442b885310ce 0x94e42c81798266 0x10241ae814f02c5 0x217c1a0854305e2) (w 0xb043998783039e 0x6941118205104a 0x16241d585850b02 0x1ac4308b8f06f6)) (q (w 0x214c0478867020e 0x1d0c2ae869310ae 0x1dc412587bb0f1a 0x28c129850b0266) (w 0x28e0b080170096 0x216436386c102f1 0x15dc6434163804e 0x13544b241a58b42)))))) (q (q (q (q (w 0x5ba0e7c5230a4a 0x844100416f8a5e 0xb5c5cc856e84a7 0x29cc22442718896) (w 0x2c22582711096 0x73c29187fb09c6 0x23c42b8ab1038a 0x18b40da41c58216)) (q (w 0x16c40e28343127a 0x1e342c887d3035e 0x6d643288570496 0x6d40458063045d) (w 0x215c432824b0f1a 0xd0a045c6c910a6 0x6bc04580270d96 0x262c143408b8d92))) (q (q (w 0x12442d41b5845a 0x7b403d87fa8093 0xcbc20a814715e2 0x142433586a10d3a) (w 0xf6c28784dd0202 0x2c22183dd07e2 0x1e44bd848f0922 0x1ee24a8031011e)) (q (w 0x3fc082891b028d 0x7a4018897b0016 0x206c445848c81ff 0x1fec10e88608203) (w 0x404425809f0d96 0x2094369871b01fe 0x1ec0d0815102b2 0x44424a885f08ca)))) (q (q (q (w 0x1b4024893d08b6 0x66c08581150226 0x1f4c3c6847b0b62 0x1dfc3728853184a) (w 0x216412c87270266 0x2194045808f015e 0xedc1ee81b480f7 0x2bc42c807b127a)) (q (w 0x1ee364808b011e 0x136c1f5840907b5 0x15b43af84430982 0x11ec0a780570ade) (w 0x1624333886680af 0xf6c2b6882501e6 0x110c1f884e71516 0x25ec24784910016))) (q (q (w 0x125402b81a100f2 0x1b942d8845b0a5e 0x6bc01881330efe 0x2194429807b0116) (w 0x2a02bc859022a 0x10bc4258b1b0762 0x13042728cbf0002 0x283442d885f00f2)) (q (w 0xfec01380591222 0x22c2d8810b00ae 0x3162000c85300f6 0x219442c826f02de) (w 0xaf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961924081166047456256023),(1,2140056527769685803014),(7,435608955238943130092068502454892681674762),(8,159),(9,1581176),(11,136352328269855),(12,58830448975883),(13,7933054828629254676630),(17,14161666199),(19,14698602610),(21,1974490),(23,1058472920454586482),(24,14698537099),(27,6899870505871676227698),(31,33),(32,13651644583309428277298),(33,318540521099832605864570109338141866450950),(34,103916399558813),(35,1785981),(36,539806541522481947974293520415),(37,132504037572639),(38,7464233779847732975262144062267449),(41,37783101218974421580374030),(43,9150548933136924008470),(44,1058472920454709362),(47,9298212957728678314010),(49,15054128499943426088992),(51,72544072541012140537995378),(52,11806479223652350337056),(53,138550947881016),(54,8523368653383382794263),(55,14563917939),(56,871575984278289154396748636192),(58,76171182131347187381174413),(61,8523265059044194517023),(62,1040449725315358862),(63,74961001586313288967913504),(64,927820691297132586),(70,871580820129452313877412438048),(71,1777779),(72,79724190720046),(73,309521281802300121991927529504),(74,5313225305308541706271),(75,1085463728604979335),(77,1747432393037717551),(78,6936818032816577265779),(80,8855495628299160141870),(81,62266764097610463937036319),(83,129205167022126),(84,76171182131349937166835826),(85,76473708711634174378655776),(86,138549069578270),(87,127008090284239),(89,138551351279677),(90,579425459663894030720105799722),(91,968387733029593223),(92,1824007878944710662),(93,9150449799522517778464),(95,2656623914128012279837),(96,1085493966584275117),(97,284758550015187177772763308058),(99,17594266632206),(101,544997684231725112),(103,4219216619733198971018831429992583),(107,62478746148994335748295082646071607377),(108,1819489987075645487),(112,1121523315238363340),(117,1103506163989913714),(119,118761685672083),(120,1085494517682266247),(124,527418073891008798754985894024),(125,12618536832744187748377),(126,102816485294234),(129,127008157278374),(131,16107815000),(132,1017933926738583666),(136,106394143082204136831901728),(139,14462634676551925514246),(140,71032730812578761746538634),(141,8486470661086244921458),(142,2515298591900968538362939084898332),(143,986394433816969373),(144,72846304000435343800205447),(145,522480784801194034),(146,71032472413995956953145367),(147,8671010155020405497970),(148,129207314800774),(149,6693457639999320171120349900070922),(152,6936809416135599331503817682403334),(153,428),(154,1017933926738903154),(155,4612203994514123972650),(156,16174530593),(157,8671010164368804790386),(158,1058466323385409650),(159,8006855318471955570823),(160,9187559541825710022831),(162,2535600801592744571832816499810310),(166,1085494515534733454),(169,72544182955744959367077919),(171,409845160357314579),(174,12987588805059911802912),(175,27202970889757340920266758),(176,119859653853215),(177,75263712872758736379445279),(178,124258908258418),(179,8855301882247194730528),(181,2914878324013321682975),(183,8080218887670598983702),(185,138553096126494),(186,113652235457531251960594505),(187,1058470170803527726),(188,76171182000720802249703455),(189,986391685037899804),(192,281777396122780637107519095577854374838300),(194,9298240006267967594703),(195,7933054828629254611086),(196,932341891030114350),(198,981828151623802905),(200,57491443557272826046170042417432158223),(201,12766200861180406939674),(204,1842007985212497967),(207,34156139364758386114945066),(208,1288047087694594062),(209,826978102308211800778841186383),(210,106394327545140724812677152),(211,34760380859587575962779680),(212,1058448728715903022),(213,2039932),(214,842274846889312426),(215,1786049),(216,1058472369222705325),(217,2064602),(219,1080977164629041184),(221,708177872841365309530366246959),(222,7464798281412636652810498506088480),(223,9187537021624724111406),(224,864778000075456545),(225,97318121644078),(227,9150643533480057020530),(228,1134993977180651553),(229,1135012669817847841),(230,2072640),(232,105563720744993),(233,1085496714558021798),(234,1058448728380383347),(235,105563720712225),(236,6775032936828475436124961300013083),(237,4766906060981850556087284066836595),(238,2040026),(239,6936818031165765992494),(240,869298093518168209),(241,8855419053354955046941),(242,15053047625036465766440),(243,7464798313452306868638545169170464),(247,100949106322925775902466055),(249,1360113478899384334),(250,1040428282691068039),(251,1360113478899417102),(252,222104838832168),(253,1360118426701742121),(258,53174170686215824254681170998230212640),(260,968387729405567022),(266,1360112928808026126),(267,1441187618644951072),(268,1441187618913386528),(270,1585329197147217937),(272,1441187618913452064),(274,27918860446),(276,124523824041323385426673696),(277,1058449279075696686),(278,17594266599438),(281,10551929440923711389721),(285,36574249204354884940595231),(286,3246987262537337356310),(290,37783248919046494735573041),(293,413),(294,17531121683048928624328710),(296,102815948431406),(297,1040430481513177223),(300,432),(302,420),(303,416),(305,424),(307,123623216985036756824997898),(310,130868618266211813188427790),(311,17594266632214),(315,113809185431598),(316,129206173704365),(317,103915594293390),(319,8855504637148823773299),(323,5906235424),(324,1135037413930401981),(325,292759816450072593),(332,968387729405624455),(333,517972787932479526),(335,544999334170386520),(337,97317987409966),(340,126455515504783),(341,76170997641370311213834382),(342,6125438744705404038538038238920710),(343,307043890308155370335036063782),(347,563012083009585200),(348,1932092624492707862),(350,11142342353119804121105),(355,15200662114418351669265),(358,97318390079534),(359,62128313147424),(361,35738154827808),(362,517972787932512298),(366,7121285486748886106257),(369,131957033476273),(371,66527433523256),(372,486447589735653418),(375,72846340961464289342849070),(377,10552465430852086784026),(382,6936818041063652671602),(383,62128313196576),(384,1017931725836279922),(385,23576820701271804877070342),(386,98968060182643),(390,544997684231667760),(393,106690101873919229694304270),(394,827016490425869025852934111246),(395,1058472920589369458),(396,9150666051477992169518),(397,96720965417101575888158752),(400,8671010166018608849031),(401,846779546699382899),(402,7969808679346279465096),(403,792729753027223687),(405,36574175408367542557081632),(406,75264635128894884081279129),(410,70730203790885125263843359),(411,292759817054060569),(414,4464512927989814886425),(417,136355549724878),(418,96768768532615),(419,409845160357371918),(421,563013732679901244),(422,58830449360938),(424,136352328261784),(425,1058470170803470504),(426,132503232192558),(431,8671014676762310541426),(432,96722736381093845670412320),(444,9297704011934028619836),(446,14020088512500382261301),(448,954876934013198478),(451,1441249191900184608),(454,37478951172067865624117276),(456,106115422855214),(458,102816350888050),(464,614090803668837668371406192727),(465,13577366650333239771215),(467,927847086958428193),(469,562985691509030944),(470,24181431311140196295327758),(471,8080642274973436698738),(473,309519467528014383525246058528),(477,968390482211733654),(479,63779392602162),(481,927820690223259674),(482,8855491084563197567006),(484,869297544165146785),(487,972895730905170071),(489,216059672625224),(495,35738154893344),(498,34156139261156903793066016),(514,569518312461471699435135221875),(520,1035924132972314758),(521,63145794036037720617211347521329856569),(524,127007620407462),(525,508942495779250208),(526,127008761258150),(527,127007083249801),(528,10551749296938616569873),(530,1837518681048088601),(532,1837537375027920928),(533,136355549880457),(537,7453326847636038066222),(539,409868250168680467),(540,132503030603822),(542,1080969467712102432),(546,62129386946608),(548,355810211233259546),(550,127008090218582),(552,2398292928205026484238),(555,9298240006267967332527),(556,579422134970316159343226077299),(557,66526292607008),(565,30),(566,37481165033591828967514144),(569,4612231017211802509372),(570,1116976274834063392),(574,1139539913509396685),(575,4169256920474808737806),(577,1504246261309063182),(579,12322780866295170981919),(591,1080950781652107297),(593,9335110974215608688754),(595,911200039874400415334211051568),(598,116562259992721),(600,648580473110888480),(602,132503030833198),(605,131955422773392),(607,1121523314097201198),(611,9150666051479267237934),(612,1058448727105191982),(613,134702725243050),(614,1121520566727778418),(616,34457559077345613054541847),(617,343),(619,118211795902578),(620,74961886876889948766273568),(621,120410819158130),(623,117112149532786),(624,4612194960923368349713),(626,118211661160562),(627,120410684416114),(628,616562451916671906465533198450),(630,981901281160478835),(633,74962256289207959778377760),(634,921139219441970303187357696050),(635,594281948101817450320989405216),(637,71032472504107534267965463),(638,11806564787647223922720),(639,9150688560678224183411),(642,3732409073848838952774638649884808),(647,1540279456911474758),(665,58032903845419691739914262),(671,1135043455740772441),(674,136903762043084),(676,1121523315976560841),(688,409875398000893977),(696,1058466323049865370),(703,14630756381),(710,896312544523829383),(714,1504264403250921486),(717,299615645461887276137289482254),(719,355810211233259542),(724,129208120270962),(726,15436898419),(727,15705333875),(732,1612345298024603689),(737,9150666051479267647654),(750,7464223873909382567510261274902572),(764,130305953980587),(767,1062978719843836079),(768,8670987641972487217325),(773,279807396055062016701030105128),(781,1085496717980688557),(783,1139539913509134509),(784,118211795427475),(787,8080642292017880490119),(788,932341891634372743),(805,116010557792371),(806,124807925784691),(814,134705409581170),(816,124808731189362),(818,134155586650226),(820,927828394523099279),(823,16979836961),(824,2072609),(830,6936818041062712983666),(832,10551893420373096783894),(833,1121520566325100658),(834,136905640812658),(835,139104664330354),(838,7121289975503831335057),(839,1135041810500395123),(840,9298276030114096889970),(877,222652312666118),(878,224851335921670),(879,224853617901608),(881,1040455770481967273),(882,3514655),(887,23575750664013640577925126),(888,869297544567799922),(891,55616823422429918951276689),(895,936862535503691847),(900,106114953126063),(902,4612194984015730008106),(905,932341341543014539),(908,3186983),(911,3186987),(912,1139531114798792861),(914,3481903),(915,3547439),(917,3186995),(923,3350841),(925,129207784136843),(926,136347831410803),(928,136355885244595),(931,1121520564580032626),(933,3547457),(935,3062501829391696347142),(938,106115288629401),(940,224306009833544),(941,75262532168530987465097330),(947,12618554794363924963398),(949,911198831170329078187952701488),(951,3481935),(952,3514703),(956,3383639),(957,1040428282355720238),(958,3449175),(959,3514711),(963,3514715),(964,1085496717980950733),(965,1053962721878720659),(969,3023201),(970,986403780672577675),(973,96768164479022),(974,3449191),(975,3481959),(976,106115557187752),(977,103366643761299),(980,34156139382775536758947882),(981,3416427),(982,3481963),(985,1017933926738837618),(986,13651644583309495656498),(987,106393515609144219029667872),(988,292764765259038737),(991,936862531476611143),(992,96218677321870),(995,3416435),(996,3449203),(1003,134154512908402),(1005,8486488679886492393677),(1006,124259109585010),(1018,7933045803835532099719),(1019,9298276030116244635762),(1024,927828394321231905),(1030,9334998371030180708458),(1031,986394433817034909),(1035,136353804386393),(1038,916151799441142539984130727986),(1040,138555109376120),(1045,138552290803790),(1047,1135039057962344527),(1048,911200040096166714914433204272),(1050,842269347921617011),(1056,1035933478015516705),(1063,111225640025577860217970735),(1064,109412398870107956040917039),(1073,8375772172352155369586),(1083,7342801794834034060705374474338346),(1087,106394327428013047157358624),(1090,138553096519758),(1101,74962256293718162583183475),(1109,7505115550093174195750185911320626),(1113,1504264403250921542),(1114,2072688),(1119,11806425149669892284448),(1120,86871888756769),(1121,932341341542989970),(1124,19647258394216945615552526),(1125,116560246309013),(1127,1058459725644046478),(1128,932357836364963985),(1130,972895730300936330),(1133,32438948806682),(1135,71032952232058840738758770),(1138,119311441690777),(1139,1585315452715278367),(1140,747675611052908593),(1141,129207314825423),(1142,120410953302130),(1145,8670987648569691291822),(1147,14508844018487257410519054),(1148,8707818080274677825676),(1150,114363101986887),(1151,3547423),(1152,2072696),(1155,981902925864427635),(1157,1044962120431952007),(1158,71031291772857637833588850),(1159,8634058129426230091926),(1161,842269349062525062),(1162,1139513522008596634),(1164,8634058125027579117706),(1166,8486470663288824971398),(1167,3514721),(1168,120407060603014),(1169,102814874558598),(1173,1040449725382910154),(1174,120410416455834),(1178,963857192078991494),(1182,16644751449),(1186,1139531114798727325),(1189,1378133375638200343),(1190,1040455773166624934),(1191,1062978718233223343),(1194,3383631),(1195,4169360520860974448654),(1196,102816485187731),(1200,1085494517078286505),(1203,128657559011467),(1205,842269899086766219),(1211,131955691233424),(1212,3383659),(1213,1040445877024571527),(1214,986406525491798130),(1215,32989308600346),(1216,846779546363838579),(1218,1666447868322136114),(1220,31131758528153741401669642),(1223,98967926169768),(1225,1135043461982617789),(1227,32340684347767820887670790),(1229,9298275992726473170974),(1231,455612715245090992391564951686),(1232,13651153631026661179442),(1234,132505379938511),(1240,932356183070220359),(1241,120410617634963),(1244,1085481323139809415),(1245,134702188085363),(1246,128655343083563),(1248,869297544366366874),(1249,11142342363015744405542),(1250,986406527370879090),(1251,111225787599529898595065903),(1252,1040449725315760270),(1255,118211594215559),(1256,136354006221005),(1257,1080969475833340048),(1259,842266599142604915),(1261,977398780709625990),(1262,1585329197147226129),(1269,79167991570447),(1273,1842040971433844776),(1280,13356005721448725102666),(1281,1044962121573064870),(1284,120410617634973),(1286,1040449725517127830),(1287,1139534964968824946),(1288,114363102093451),(1289,76171182131347188388020378),(1290,17531343052985563827470346),(1292,1058466323251191922),(1293,1040455772025503878),(1295,1657386792527921231),(1296,27180113992),(1297,127008760782983),(1302,118761685926023),(1303,114363102478471),(1305,968389382498762887),(1308,13208413754460270772294),(1310,1040455772629491847),(1312,129207314825421),(1313,986399381619105906),(1317,98416425255046),(1321,127008760848519),(1326,9298240006267967471818),(1327,13208765039629923311714),(1329,297137346941367964621597106216),(1331,1139513521673158771),(1333,129207314800787),(1339,711653963477475462),(1340,138546049294443),(1341,103915929870504),(1344,34155991723241357808361504),(1347,623994324019996184869802205299),(1349,120407060537458),(1350,1139534962686836850),(1354,138553096011792),(1355,7121285482350571135129),(1358,1040449725516685447),(1362,129207784546474),(1364,927828394320977935),(1365,1117024664621359272),(1366,1139516821147566234),(1371,118207768879242),(1374,108203325485551235583762470),(1375,1044962122310992040),(1376,1058452027854921882),(1377,1657393389933232205),(1378,7121285486749087408273),(1380,14698102859),(1381,139100906021032),(1387,76171477238713925323776114),(1391,9335110971468507898056),(1392,1017933924859535474),(1393,130306826453197),(1394,1121511768487010418),(1396,53199119357155448965939336),(1397,986407080079450226),(1401,113809252556943),(1402,32039633624114613744893962),(1403,1103511116020621519),(1405,569517707961641409315949715604),(1406,4169450597799847788561),(1407,9335169523761154588851),(1410,1842034374364004401),(1413,71032472544640484764606578),(1416,842266599142613106),(1417,1630397080533745738),(1419,1035941726299480203),(1421,1040445326933483655),(1423,120410952908914),(1424,981904029939548275),(1426,1040449725315375251),(1430,129207314800794),(1431,886401642377635721902182555727),(1435,12886196257),(1439,1139534963089514610),(1440,68613440138143526198296711),(1443,134155586912370),(1444,1121523315976298665),(1445,1785885),(1447,846779546095444138),(1448,2064540),(1449,1974428),(1451,1085494515534741673),(1452,120410953375858),(1455,1044962121572802695),(1456,12685107291),(1457,1058473471284396146),(1458,101716571013289),(1459,120409073803378),(1460,1058466322915647630),(1462,131955220938833),(1463,16913219740),(1464,1974336),(1465,869297544030929050),(1466,12618608887587232473170),(1467,435806883542358030672054009992),(1472,1117024664621293736),(1475,8634058125027780444298),(1476,6936818041062713122950),(1477,16980295769),(1478,13356005721448725102634),(1479,16107814993),(1480,111611974221965),(1481,85765866643483),(1482,113260301246479),(1486,2361439975203838165016),(1487,1058472370967634059),(1488,9298240006267967209642),(1490,8634098664021563957402),(1491,13355924648408021327914),(1492,1058449279075876910),(1495,62871780364736984255660168),(1496,7600770212331275804806),(1499,65893947393870761792094364),(1500,13872496542763753201720),(1501,120410080764061),(1502,10470006875),(1504,124255217016946),(1505,1058466323049701515),(1506,8671010148973494280327),(1508,842270998598623371),(1509,9334894770645156020338),(1510,8855148803289835233310),(1511,120410617364555),(1513,1040437628540108969),(1514,8080516174183870578843),(1515,1139513522210095258),(1516,846779546028318867),(1517,4169360520861243195424),(1520,117658348617751),(1522,1823983689688825871),(1525,869297544567668850),(1526,79724190687278),(1528,12323411414226353905678),(1530,1085494518957334697),(1532,27381440584),(1534,74962256293718159898493070),(1540,1040445877024596103),(1546,1058466322915647623),(1547,109412029908202684592807978),(1549,36271058496239748084465688),(1551,936862535235256395),(1553,4612194960923368480800),(1554,3383355),(1556,138555109884024),(1558,842271545871089778),(1559,792727003308638254),(1561,842268248410013742),(1563,1040455773166362759),(1564,102816485367922),(1565,842268247806033966),(1567,508942496047685664),(1568,3172948079714691530758),(1569,15089729419808786939933),(1572,65893393987035604224016527),(1573,27381006365),(1575,1585329197147611168),(1577,981871590655615111),(1578,53198971783200660266270860),(1579,562989540202487848),(1580,119859249930267),(1587,1116998271308333089),(1592,1058470170803527819),(1595,96768432914478),(1596,138552022368410),(1599,118761685377159),(1601,981890282486972449),(1603,1080983771161509969),(1606,10603470877),(1607,10604478497),(1612,132504104607790),(1613,581900130816564151434351984796),(1615,226506979254320),(1616,12322785372643577421855),(1620,7121289985950399856793),(1621,7711585796857854591121),(1624,96718677764131256539545629),(1625,132503030800430),(1627,96768433111086),(1628,136352327991353),(1629,128658296430691),(1630,1058448727910498350),(1633,1040445325121503367),(1636,104580717454789895864901658),(1640,1058470171138973835),(1641,93469629595694),(1642,1058466322848489614),(1646,911200040096166714917453103134),(1648,28724166703),(1649,13577920662914649129008),(1650,138551015727243),(1655,936862535235526801),(1657,8080525187430506422427),(1660,128104447197230),(1662,1058448728111824942),(1667,113809051148334),(1670,4464621016580431929376),(1671,1085494518957334663),(1674,8634058125027579355278),(1677,127006882013353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402b8027035d 0xc5a000c6c900f6 0x292c0b2407b93a2 0x62c654408b8046) (w 0x27e01c80c915d2 0x219a000c03f0001 0x217c43089bd0e1a 0x32600086c51976)) (q (w 0x9bc04c809f17c1 0x7ac2b7814f1242 0x2e4c02f40998336 0x67c21782b10132) (w 0x219c30488510bea 0x32409a885902f2 0x1fec42e825f0f56 0x217c1238861057a))) (q (q (w 0x16ac12c87271096 0x6cc01f86c50002 0x13042b5405f8d8a 0x28041ad842f0cb2) (w 0x53c42e8cbb026e 0x67413384288133 0x21643648057127a 0x217c0ac8099026a)) (q (w 0x1f2409986e510c2 0x16ac12f87ab04ba 0x104202bc8670002 0x4a04fc4930b1a) (w 0x27c42b83a30b9a 0x4dc5008241085e 0x217402f885f1976 0x1eac12587bb10c2)))) (q (q (q (w 0x17e03c800104be 0x10a41118737067d 0x24f467180cb06fa 0x216411986c910ca) (w 0x15c0d0805f026a 0x217c1dc88670c12 0x1f7c3dd886110ba 0x16ac09986e50496)) (q (w 0x1b140d986c50002 0x22542bb88a280af 0x32636e8bf880bf 0x32202bc03f00ad) (w 0x165404488b3081a 0x10bc2278857020e 0x218462c88670ade 0x53c02b81330ee2))) (q (q (w 0x226362815502b2 0x45a065c93d09b1 0x14d419e853b07a6 0x173434e8bb91586) (w 0x3ce36488650e7a 0x3cc2858a8702f1 0x236c4bf80dd06fe 0x6c45d088670482)) (q (w 0x30943e987bb0b5a 0x684430885d002a 0x413781330dca 0x3ce36280570112) (w 0x23ac2fd87f51239 0x3fe09a8b5911da 0x216427d811110c9 0x42c0d0807901fe))))) (q (q (q (q (w 0x4cc137878d0dca 0x407986c90496 0x2260d780570112 0x23cc42b8b9517e1) (w 0x212c0cd814f18b2 0x3fe29d82ce81e7 0x1d6457a84370db9 0x13bc364886501fe)) (q (w 0x15d40c88859030e 0x20c46788f310b6 0x215c3fd8079010e 0x1124210826f0342) (w 0x1b943b8878701e6 0x212c2f785ad0266 0x167a000c8610002 0x3164596885709f6))) (q (q (w 0x44400940f3829e 0x216442b824b0f1a 0x40d78027024a 0x13ca009c0570112) (w 0x4c13741018d82 0x212c02b800101e6 0x28641ed40018112 0xfc000401399aa)) (q (w 0x1442ca40018d96 0x214a02bc0850342 0xf3c00d40018002 0x6e1ed83ef11ca) (w 0x215a042c2bd0ff5 0x23b2044c85b02a6 0x423540f38886 0x69417f88ae8003)))) (q (q (q (w 0x4164428c290a5e 0x14fa08bc5770765 0xd32092c2870b12 0x1f2432c84c1179e) (w 0xb5c425413584ba 0x546109884a828f 0x212a0a9c20d1095 0xa3413241559216)) (q (w 0x5e612d884a82b3 0x212a0c5c2d11095 0x2944254191854a 0x66e150884a814b) (w 0x212a0cec20f1095 0x9ec425419f8c02 0x6be468884a834b 0x2afa0dac7c11095))) (q (q (w 0x258442541c5851a 0x8364a7884a839f 0x212a107cb411095 0xa3450d4213906a) (w 0x8be384884a8447 0x212a119cb4f1095 0x464425424796ca 0x96e5c4884a8233)) (q (w 0x212a132c3451095 0x2f244254267975e 0x9ce585884a84e3 0x212a13dcbd91095) (w 0x2fd442541ad835a 0xa765ea884a852f 0x212a150c3c91095 0xebc42542a58e26)))))) (q (q (q (q (q (w 0xafe17e884a857b 0x212a160cb491095 0x7d442542c3986e 0xb165af884a83eb) (w 0x212a164cc9b1095 0x334442542cb8bfe 0xaa614682a8859f 0x212a168c28d0f15)) (q (w 0x330c42542d796ae 0xb6e679884a85b3 0x212a16fc6271095 0x25ac42542e58c52) (w 0xbd6461884a85e3 0x212a17cc3271095 0x243442542fd8dc6 0xc4658b884a8613))) (q (q (w 0x212a18bc4571095 0x343c42542ab8556 0xc9e5e2884a863b 0x212a19dcbcb1095) (w 0x244c42541d383a6 0xd065fe884a867f 0x212a153c2a71095 0x3044254345947a)) (q (w 0xd6633e884a8183 0x4ea078c0f11095 0x504425413b851a 0x5360a6884a8283) (w 0x212a01bc0371095 0x76c425413f827e 0xd6e5e9884a83b7 0xd7a04bc0971095)))) (q (q (q (w 0x6c4425428d851a 0x10e021884a8363 0x212a1aeccef1095 0x27c425435f9636) (w 0x14a4298844c813f 0x247c01f8c4e86eb 0xdde2e686a30fb2 0x334a1bec11110b1)) (q (w 0x341c005437f8406 0x2d8c11881c48707 0x18da0e2c5a90856 0x137c34143a38576) (w 0x13a40cf83da874b 0x2c0458059074a 0x6140df8345059e 0x148202cc5a90a92))) (q (q (w 0xff416f80230a8a 0x6f444e408b8412 0x1e3445288a71112 0x17720cfc24b0f76) (w 0x8720dfc6090712 0xae409942cf8a52 0x7964f981e48573 0x440008017106d)) (q (w 0x7743608184874b 0xe921d4c5ad074a 0x16e406143af8d82 0x6cc035837b0132) (w 0x215441b83af10ce 0x32ec42f88610002 0x1f243ce885310ba 0xea412f87ab04ba))))) (q (q (q (q (w 0x6bc009406b8022 0x6cc270844f0ff6 0x214c000885500d6 0xebc433883710c2) (w 0x1ac1d2869309ee 0x4e00083af10ce 0x219c00982770129 0x214c4308837075e)) (q (w 0x4e008800110aa 0x1ae227835f0251 0xeac10282450695 0x1d0c360886706f6) (w 0x2184035885f0496 0x20dc0578049011e 0x442a8853011e 0x4c2d883a508f6))) (q (q (w 0x1b0402c40498022 0xebc27b886680b3 0x12402c80010d26 0x4e01f83a50026) (w 0x12648c8b87080d 0x4c000804b106d 0x1eec02640138022 0x12e0b3841b0496)) (q (w 0x6aa02cc4950f7d 0xfc42983a51846 0x4c000885510c2 0x4c36383a48027) (w 0x1ae18781be8027 0x442a80a3106d 0x58c0b040958026 0x4c0008837002e)))) (q (q (q (w 0x2a02000c011012a 0xfc00040138b9a 0xc5a00bc3570003 0x25600085ad039a) (w 0x54c18484550add 0x8040c58cb7053a 0x405383910de2 0x306a04ac09510aa)) (q (w 0x103c113869b14c6 0x4bc2c385830c72 0x126c50f88b305fe 0x218442b8cb9104a) (w 0x1d0c3dd876f06c2 0x41dc824b04c6 0x181c302842f089e 0xc5c4a281d10596))) (q (q (w 0x2541dc80a70b5a 0xdf443240998002 0x68c44940a3827a 0x215c17f808d037a) (w 0x25140e888610146 0x29c2f7855d0d5e 0x92c3dd878d0772 0x217400082630ede)) (q (w 0xee43668099012a 0x290c1c1408d812a 0x29c188844f013e 0x113c0bb85ad0002) (w 0x16b40a040958002 0x215a04cc001011a 0x19842b64095812a 0x2fa04fc0010352))))))) (q (q (q (q (q (q (w 0x8642dc863904ea 0x1d2c3ce87bb06c2 0x1dcc3b689550a5a 0xf8c24d88b317b6) (w 0xdcc43140a38002 0x181c31583e515c6 0xc5c053820d04f2 0x217205fc0010562)) (q (w 0x126c05f842f0146 0x415883170b46 0x2c139885910c2 0xa740b8817d104a) (w 0x2e7c0538095013e 0x1b243608855062e 0x2cdc0008099011a 0x1aea046c08d0d92))) (q (q (w 0x15b4496874104fe 0x40b8839f0e42 0x3e42568266812b 0xb9401e8023067e) (w 0x15b4158832f1972 0xb4c1ef84b10402 0x9441b9839906c6 0x3dc4d940998002)) (q (w 0x26ec35d409f8002 0x264000836b013e 0x944496827f00ee 0x266000809502f2) (w 0x2dc13282b108e9 0x27e683829905be 0x44c163830305a9 0x9bc432885d10be)))) (q (q (q (w 0x27c42c88370342 0x53c0be800b001a 0x11ec0bc824b0132 0x23fc362824110aa) (w 0x2184000808d04b2 0x15b42fc8afe801b 0x5c41cf8bbb0e42 0x2b241a640998002)) (q (w 0x31fc474409f9976 0xbfc24d8529088a 0x173455e820310ae 0x2162051c2630f3e) (w 0x21940518857165e 0x2c42e82630f3e 0x4120809f02fa 0x340cf885510c2))) (q (q (w 0x5e404686c50d5e 0x25404c400d8002 0x234362800d03a2 0x2af413b837e801b) (w 0xb1c42e885f0ff6 0x1e7c125885510c2 0x219436281d104c6 0x8a45828c4a812b)) (q (w 0x27e12580ff0666 0x218442b849b10ca 0x25442a88250636 0x1b14006894503a2) (w 0x4046824b0e86 0x17d42178bba801b 0x4d42d288a30c12 0x5c440782ed1156))))) (q (q (q (q (w 0x9743e482630f5a 0x162445140a38002 0x228409b88b0816f 0x217c0518b50817f) (w 0x219a051c6cd0482 0x30e43080b7026e 0x217205fc0bf1159 0x129a094c867026e)) (q (w 0x334c65b82770562 0x5ea09acabd0406 0x228c239858906e6 0x21840008865026a) (w 0x98c3cf824b0f76 0x47e08f8000826b 0x8b406d80190499 0x9ac15380790342))) (q (q (w 0x20c4101801f0562 0x173455e8a3919ba 0x23fc12587bb0b4a 0x5c131879f04b2) (w 0x208443080c3016e 0x4d408f8825191a 0x23400680a310be 0xdb40b880b2803f)) (q (w 0x217c051837906e6 0x7c43088650002 0x15b2006c08d001a 0x407e83710c96) (w 0x28e360800c803f 0x4a2059c12910c1 0x2de42f88610482 0x2051c0a3011a)))) (q (q (q (w 0x30e400040c385f6 0x4d61c780008253 0x209bc3990001 0x95c0004141872e) (w 0x58e130800082c3 0x2053c0a70001 0x5fc0004177985a 0x5f60be800082f7)) (q (w 0x20b8c1710001 0x5b4000417f86ce 0x62e1c9800082db 0x20b4c1690001) (w 0xdb400041a386d2 0x6f61b780008357 0x20dfc36b0001 0xdc40004203873e))) (q (q (w 0x89e00b824e840b 0x2122c01705ed 0x5e4000424d84a2 0x93e1ca800082f3) (w 0x2128c3630001 0xe74000425584aa 0x9861cd800084af 0x2133c3650001)) (q (w 0x290c00042738996 0x9e6560800084eb 0x2106c20d0001 0x2d84000420f841e) (w 0xa9e4d980008533 0x216acb110001 0x284c00042df8f46 0xbee3ca800085ef)))))) (q (q (q (q (q (w 0x2181c7a10001 0x84c00043098e8e 0xc6e55680008427 0x2119c2330001) (w 0x464000434b96e6 0xd5e00b894a8233 0x21afccbd0001 0x282400043619866)) (q (w 0xd964a2800086c7 0x212dc25b0001 0x10cc00043679786 0xdae5db800086d3) (w 0x21b6c0171429 0x2e7c000436f95ca 0x9c6138800086e3 0x21bdcbd70001))) (q (q (w 0x2cfc000427b84f6 0x6b60d6800086fb 0x21bfc9590001 0xa74000438395c2) (w 0xa861508000853b 0xe321c7cb670001 0x5c0af438d802e 0xe4e565800082bf)) (q (w 0x21cacc3b0001 0x2b1400043979246 0xb7616e80008733 0x20efc1df0001) (w 0x2a5c00042bf857e 0xe765dd80008737 0x21cfcc710001 0x260400043238646)))) (q (q (q (w 0xb261648000874b 0x2115c22b0001 0x1d6c00041a98352 0x11602280008753) (w 0x21d5c9c10001 0x2ea400042cb8596 0xec667e8000875f 0x2168c2d10001)) (q (w 0x9fc00043918722 0xece390800084ff 0x21dac61f0001 0x275c00042db85b6) (w 0xef66728000876f 0x21e0c61b0001 0xbc400043c994ce 0xf3e624800085e3))) (q (q (w 0x2180c3010001 0x2fac00043d38946 0xfa6378800087cf 0xa188c3110001) (w 0xc5c0004003802e 0xaae1558000862f 0x21f5c80f0001 0x3f40004327864e)) (q (w 0xcee19d800081fb 0x219fc33f0001 0x5c08e409d813a 0x3060608000802f) (w 0x208ec3590001 0xdc00040a18142 0xd662648000806f 0x20eac1d50001))))) (q (q (q (q (w 0x2a400041db83b6 0x648a80008153 0x8021f6c42f0739 0x12c443041b5836a) (w 0xfde13b83ef90aa 0x10606e80df0081 0x3f4102864b06c5 0xd840da40dd82e2)) (q (w 0x3745a840df81fa 0x3600680a30d82 0x28e3578b1f0195 0x28c0bf87b30195) (w 0x3443086af0b56 0x8bc17240a3811a 0x62c0ef83e7057e 0x343668b5102e2))) (q (q (w 0x8c2b640a38146 0x110c1ed83f3006a 0x1a9c0a540cb8ade 0x19940f8810b17c2) (w 0x53c0bf817104de 0x13340658171015a 0x8dc0e182350d82 0x341c04582e502a6)) (q (w 0xc2410083830016 0x2342d580a30d92 0x22e0bc824d001a 0x28e3d9817f163d) (w 0xd0a056c1c305f1 0x16ac006808b0146 0x14b462b40cb811a 0x219c42f81070126)))) (q (q (q (w 0x2164364885510c2 0x80410d86930146 0x16ac12686c10612 0x34046808b0196) (w 0x5dc09f8aea8117 0x40401887b3141e 0x3404685ab0d5e 0x42456b800a8197)) (q (w 0x341c06f40dd96b2 0xc45a8800b02e2 0x32c045800d071e 0x1e3403888568197) (w 0x16ac43081090496 0x1c4360834280e3 0x1c6065800d011a 0x372080c00d004d))) (q (q (w 0x2d4206ecb5912ce 0x24c42a4109823e 0x424430886710be 0x42634981ab06e6) (w 0x42409fc17116a1 0x32c03881010686 0xfc006808d0116 0x1c665982e4801b)) (q (w 0x22e100814116a1 0x23642c893d16e9 0x32ec433873d0ca5 0x9743e486c30197) (w 0x29c006856d0982 0x2d44361800c8203 0xf6a080c10102e2 0x341c4d289b90fb6)))))))) (q (q (q (q (q (q (q (w 0x236269808c8213 0x139c26d800b0212 0x5e400681650982 0x29c2d581010f66) (w 0x236260808c8213 0xafc038856d0146 0x5fc128810102ee 0x29c0bc85ab0212)) (q (w 0x86442a4071801a 0x4dc10040a38e96 0x7c0b88b528203 0x962084c071001a) (w 0xb6c1588c990146 0x28e0d1820506e6 0xaf4030808d05f5 0x31dc0a9800b0622))) (q (q (w 0x93c1aa8201196e 0x1c408480a30252 0x1c601f800d0182 0x3603886c70019) (w 0x16b411586b90595 0x12b423880cc80e3 0xf407c8381030e 0xcbc65c8277156e)) (q (w 0x2184100822109fa 0x84c0df837b06e6 0x23612682590e96 0x6bc0cb87b710c1) (w 0x1aec13f846f08ee 0x13fc294824b0f1a 0x30c52580e901de 0x2154109808d04a2)))) (q (q (q (w 0xcfc00680710d8a 0x2e2c4ee87fa811b 0x234024827710c2 0x1c4125878d0426) (w 0xcc48c408d801a 0x30668381890147 0x84c060803f0119 0x1fea046c00d00e2)) (q (w 0x263c0e180ef059e 0x1e3419f80490186 0x2bea024c19b0496 0x216418f87670a52) (w 0x12400383fd060a 0x218441b8373037e 0x11d410b82d3065e 0x4cc3bf874b10aa))) (q (q (w 0x2e1c15882590d8a 0x2340cd891907ba 0x126109800d00e2 0x6e40e882030139) (w 0x252024c6c50092 0x1c402481ab0406 0x126c04f88988093 0x218441288570af2)) (q (w 0x1d2c1b982030442 0x1abc0cf887704b2 0xd0a038c2630f5a 0xcfc12d80f7123a) (w 0x1b141208071037e 0x12410985ad0232 0x2c844e7408d801a 0x1e6c04ac03311aa))))) (q (q (q (q (w 0x2341a18007120e 0x23600680490426 0x13e420b83a11835 0x126c17f84450452) (w 0x4bc4308857193e 0x21dc04682b108ea 0x1eb412586af033e 0x12408c86c504c6)) (q (w 0x90400682130b5a 0x210460b8c82811b 0x904046885f074e 0x46436282630f5a) (w 0x3410985ad0092 0xccc02b836c811b 0x884135886110ae 0x1c442a88370432))) (q (q (w 0xdcc101821b03a2 0x3f40d583c90402 0x1dc4362808d10ca 0x964099874b11fe) (w 0x3410980490232 0xde443040498b5a 0x236059885e80e3 0x16b40248317016d)) (q (w 0x2d453c8860813f 0xdcc0d540b390be 0x217c4328071016b 0x12404f85ad062e) (w 0x27e14c885a8093 0x2de42c852f09b1 0x215416380ad0ff5 0x1b1404f811d057e)))) (q (q (q (w 0x12400688610496 0x340d9803f10ca 0x30600681b28093 0x28e400a83dd0085) (w 0x216c65d81a104de 0x96447f883710ba 0x53c16382630f3e 0x219443080a70496)) (q (w 0x12400686c510aa 0x169452f89188087 0x23fc0d0805f00f2 0xc44131879f04b2) (w 0x217c05f886102e6 0x9040a7800d0086 0xcfa021c0a70092 0x42c05b83010412))) (q (q (w 0x11c05385ab04de 0x1240a7800d106e 0xfc43088650086 0xcc655835c8087) (w 0xbd400589d3063e 0xb240d182df074a 0x1b14188809f075e 0x28a02fc5ad062e)) (q (w 0x8cc17a800b0546 0x17c188809f05be 0x20da02fc043001a 0x6c40da8079018e) (w 0x1daa05bc14f07d2 0x125443082870656 0xbd468380330922 0x68c16f82b102ee)))))) (q (q (q (q (q (w 0x92c04f87bb075e 0x2dc00688650622 0xce024804300be 0x5dc17a8d070145) (w 0x27c051c1a305be 0xc44006805f0066 0x215a019c03f0086 0x67c42e885b182e)) (q (w 0x90405380b30d5e 0xcc00682630f5a 0x17e39d81188087 0x101466980050129) (w 0x68442c810b00f2 0x96447f8cc904de 0xb7c41b81330f0e 0x17c021814f013e))) (q (q (w 0x3402480330b5a 0x1e342f781e68087 0x1abc430824b0f76 0x1e415586cc812b) (w 0x219404a81730342 0x53c006825911fe 0x134204ac0330092 0x64c23685350aea)) (q (w 0x9bc42e810710b6 0x3fc09987870d5e 0xcc4328861106e 0x1240a780950086) (w 0xfc00681b3001a 0x126c0ec82fe8067 0x4cc3b8825911fe 0x30436080328087)))) (q (q (q (w 0xe52006c00d0056 0x95c13d403384ee 0x4400640498402 0xcfc271856c801b) (w 0x2ce1a3885a812b 0xba205bc0fd0401 0x212441e883f078a 0x1c442f40bf9086)) (q (w 0x3061b9807190ca 0x31e11b8231196d 0x96010802506bd 0x93419f80ad0401) (w 0x3be6648858819b 0x1b940d0801504dd 0x5ec00540158266 0x1b1403840f982fa))) (q (q (w 0x12a405d410786e6 0xac40e182190ffe 0x1c205dc19d0f36 0xfdc05d820106f6) (w 0x93412c874b020e 0x16bc006889b10b2 0x2ee0df83730352 0x72a084c3eb191d)) (q (w 0x74463383b308e6 0xdcc05d885f0212 0x2ee0d48861037e 0x41e0d48107037d) (w 0xf74084c93d0ecd 0x1dfc1b983f71a2a 0x16bc44d88590266 0x1dfc08488588233))))) (q (q (q (q (w 0x4640df41098266 0x2092083c1a9020e 0x2cdc08ccc8d0756 0x2ee00680bb020e) (w 0x17142118cf90bd9 0x5441ff8d070922 0xeac1c78b6e820f 0xe1c42a412f8d8a)) (q (w 0x9641fb874b0f36 0x4bc3668393033a 0x1b32097c1bf06e6 0x34097866f0232) (w 0x3405d8319067e 0x466263833e8177 0x6a4097c5af001a 0xd0403c80b282a7))) (q (q (w 0x6741a18095104a 0x341bd80010402 0x54c00385af049a 0x1c40d480bb106e) (w 0xfc0df81a906e6 0xd342178c788003 0xeac348885f0b46 0x2560d486c507ce)) (q (w 0x139406684b110a9 0x1f5c1b9834310c2 0x1b341bd81bf0d6e 0x412080bb012a) (w 0x256273856c8003 0x6102803f0001 0x16bc0068345067d 0x247c08240b3814e)))) (q (q (q (w 0x29c09740bb8266 0xf742b68108819b 0x29c2d7889b0b92 0x30c100819d01ee) (w 0x3412680010166 0xf7418a88568167 0x6741a085c900f2 0x3dc061856d0402)) (q (w 0x16bc126800d019a 0x2cc05381330ee2 0x346c13240b38002 0xc641a180670802) (w 0x9440598177057e 0x19e000800d02f2 0x3f4059c3910401 0x336033800d06b6))) (q (q (w 0x50c42a8be11191 0xfda07bc83703e2 0x19c0d580df06e6 0xf2405b40cd819a) (w 0x1be0378522816f 0x7c05bc0b70365 0x70c334410580ce 0x6743bd830519a6)) (q (w 0x34066810503fa 0x33601f80670002 0xbc41a5837307dd 0x3465b81510016) (w 0x19c0d5828105aa 0x22441b4105819a 0x67417a81c30676 0xb40058061174a))))))) (q (q (q (q (q (q (w 0x37c16a877b1a36 0x41410082fd0142 0x3406680010252 0x8041ad86cd00ce) (w 0x3340008129020a 0xc0a000c00d00ce 0xfc000406786b6 0x25340c88d148003)) (q (w 0x1162044c0a707f6 0x5e4006833f0586 0x22a066c0a70b5e 0x93405385af052e) (w 0x22e000800d0d86 0x416433833510ad 0x22c0df410990b2 0x4be5de885a8117))) (q (q (w 0x804061831d067d 0x3400085af052e 0x22e053808b049a 0x2de00f82d7016d) (w 0x20a1c23b10b1 0x22e045800d016e 0x3c419f838f0055 0xae000800d0116)) (q (w 0x2de361803716a1 0x54e0a6802d039d 0x3404a833f016e 0x23e205bc08b0002) (w 0x178431e864100e6 0xcfc0a882c5012e 0xca43eb84e509ae 0x5e4126800d0282)))) (q (q (q (w 0x192405e82ee82cb 0xf64310828906a2 0xcfc27287d71326 0x178c65981530162) (w 0x1b2c0b28201029a 0x934000800d0d86 0x5e422e808b037e 0xa2432440b1814e)) (q (w 0x54c20183d50832 0x6742f18cb3039e 0x2c45b781410402 0x3436181bf016e) (w 0xac12680a70002 0x5dc0a982be8057 0xac0bc800d04a2 0x2d2a015c0010116))) (q (q (w 0x5440bb80610ade 0xd541308cb7104a 0x3f410280df0402 0x22c01582d70356) (w 0x69a000c00d0002 0x16c442c885b127a 0xae2d7889b08f6 0x16bc083833f02fa)) (q (w 0x22e0068001014e 0x16bc006817d0231 0x1ba058c0a70002 0xb0c19f80ed01ea) (w 0x29c2d78001001a 0x4cc3c380b101de 0x29c000814f0116 0xf0c41b406f807e))))) (q (q (q (q (w 0xd1404bc0970117 0x340be833f02a2 0x29c2d78001029e 0x1b0c03740b180de) (w 0x216c0a18854816f 0x224365883710ca 0x1bc05385af001a 0x5a45b740898162)) (q (w 0x400682c3067e 0x2dc05880a70b5e 0x21640828836817b 0x2c404480b7017a) (w 0x1be0378139014e 0x6845c5821d0ddd 0x1b9448f885b0876 0x20dc0998015069a))) (q (q (w 0x168c5b7847b101a 0x2c945e080f510c2 0xcfc0ef80d502fa 0x99c120814f0632) (w 0x34037800102fe 0xcfc0be81b28113 0x404486c301e2 0x33e45554089801a)) (q (w 0x2c6575897d058a 0x40be833f0686 0x2de037800d0112 0x42c0d080790069) (w 0x2f6099826f0dca 0x1eec03c88e90c75 0x2e9c21a8979075a 0x217c42b885b0936)))) (q (q (q (w 0x168c2e5883710aa 0x3560a884c7058a 0x215c42d843517b5 0x149c29483dd10be) (w 0xcfc07680f50a46 0x9040a7886101aa 0x1b1404480a70002 0x2241a180b7001a)) (q (w 0x5f4058833e81ab 0x1e410740b1801a 0x1ea447f82b10342 0x217c5c686090f62) (w 0x168c2e5883710ce 0x29c12084c7058a 0x3be2bf886681db 0x2c407681df16dd))) (q (q (w 0x4133814f10c2 0x2c606a806f001a 0x2c442c80b70175 0x25a058c08901aa) (w 0x99c0a781df02a2 0x1bc05880890002 0x2c43618b51001a 0x39c07b406f807e)) (q (w 0x91c063800b0562 0x1e402e82770ef6 0xdcc09b81b50402 0x24d41e486c5072e) (w 0x1bc00682d90002 0xbd432684928113 0xb2416f83cf06d6 0x8e45018088812f)))))) (q (q (q (q (q (w 0x4dc100819d0ef6 0x3e41cb80970792 0x1bc000800d05b2 0x2c609a82008113) (w 0x25c04480670d99 0x3416c80f9072e 0x2033c06f0002 0x2f441b408981f2)) (q (w 0x5440128cd3005a 0x40a7800d0112 0x2ec41d8408980de 0x149a04bc77b0386) (w 0x89408587c7130a 0x193441b834304de 0x68c1e782ed06be 0x168c0a786c50726))) (q (q (w 0x25c1cb808900be 0x34000806f00ce 0x1b341c880b0816f 0x40378067012e) (w 0x2f82058c0b7001a 0x9bc0858527133e 0x1b340a382a1106e 0x193431583d909da)) (q (w 0x7fc18f835f041a 0xb7c19183cf06d6 0x2c41d783a50346 0x341cb8097016e) (w 0x22402f806f029e 0xe92033c00100ce 0x25e362820313a6 0x2c61b9818b07dd)))) (q (q (q (w 0x2f441f899b0245 0x25c05881a305da 0x334c016832110b2 0x5446298025185e) (w 0x2240338007064e 0x1bc000814f001a 0x19e16c800a804b 0x5f40bd84c70015)) (q (w 0x942d78001001a 0x5a40b680668113 0x94044802a80cf 0xcac43c402b801a) (w 0x15e40f18c871132 0x2c0b6882510c2 0x804158813705be 0x1e41618c7705fa))) (q (q (w 0x53c66481a110b2 0x4cc3c386e50b5e 0x20dc1e4800d0d8a 0xac044806f0002) (w 0xe5c5b74097804a 0x3466488590586 0x2242d78001029e 0x9401581330f0e)) (q (w 0x19c0064025812e 0x9400086c316a2 0x190c0aa402b80de 0x544033ccd3005a) (w 0x5f40bd829d0016 0x3403780250002 0x941cb8b528113 0xbcc41b40978002))))) (q (q (q (q (w 0xbb440e87cb11fe 0x80442c81410346 0x334c0e988650642 0x25c193815118a6) (w 0x22402f85a30d86 0xb5c000814f0056 0x17e006806f004a 0x2d4204bc1010465)) (q (w 0x10e404540b1872e 0x40a783c9012e 0x34037802505ae 0xb0c08440258056) (w 0x2dbc0b4816d0016 0xac0448025106e 0x4006805f0b5e 0xfa40594025807e))) (q (q (w 0x1b32015c00d06b6 0x6d409481a3026e 0x122019c03304ee 0x1dec617809703fe) (w 0x2f8411e4049801a 0x9c4465899f0a5e 0x12544bb8859126a 0x28444e481b5069e)) (q (w 0x53c032805d054a 0x7c441b886505b2 0x3d435b87d680bb 0x1740bb800b0146) (w 0xcc1cb804913a6 0x1bc16c80f90056 0x400680250142 0x94037802b0d9a)))) (q (q (q (w 0xac02486cc8067 0x126000802500de 0x4a40d1813701dd 0x20940e182cd0402) (w 0x3e40378049072e 0x148202ec0250002 0xf6c53b83f50a96 0x1aec3a086870776)) (q (w 0xa0c1a184bb08f2 0x6941b581a3050a 0x274c669819d0402 0x1745d8802b0092) (w 0x3407c83970066 0x3bc03780250002 0x41cb80f9104a 0xb8c63f83428093))) (q (q (w 0x30bc669802d0b8e 0xcc024800702a2 0xce006806f0002 0x171c1a782e30295) (w 0x840e089d31a36 0x334c5f68029005a 0x5a41cb8c2f02a2 0x401981b9191e)) (q (w 0x1bc012802b001a 0x1b0c14e81b28043 0xae000806f0042 0x1f5c07a83bd0015) (w 0x12d4100812904e6 0x8436182d70056 0x40378025001a 0x5440338c2e804b))))))))) (q (q (q (q (q (q (q (q (w 0x84012800d000e 0x2fa000c00100de 0x2d42010c859020a 0xcfc061837f06f6) (w 0x42d782c10402 0x96053824d001a 0xd1416180cd0041 0x3400086c1000e)) (q (w 0x9405385af0482 0x1c360813e800f 0x1e00081dd0002 0x9840d5401f803e) (w 0xfec25f80218402 0x1e3410c887e804b 0x1d9c3c087790e96 0xf6434786ad0a52))) (q (q (w 0x1224158820d0c56 0x12fc2f3877b07ba 0x9dc1b98045035a 0x1b241ac822b03aa) (w 0x1140d5402b8d82 0x216401585af05fa 0x1c0068001004a 0x1b045b74025803e)) (q (w 0x94015c01f0002 0x802012c00701fa 0xce0ea83b703b6 0xcc2d782fd0041) (w 0x9400f8007001a 0x7e00380fd0056 0x7c00086c10161 0x274c14083a4803f)))) (q (q (q (w 0xb425f86c905d6 0x5446698cb717da 0x8401f801e8043 0x1e0068001000e) (w 0x7e1b986c907dd 0xcfc08e8095013d 0x7c0df4021800e 0x2b40d9856d0cc2)) (q (w 0x93410082c10042 0x3400380010d82 0x276c23c8544803f 0x179c123865d0d5a) (w 0x11431282c1097e 0x1840d586c104c2 0x29404884bb00aa 0x3406f820502ee))) (q (q (w 0x1b040bb806118f2 0x37c10280a10002 0x86003800d003e 0xb465b84bf14f5) (w 0x6ac06f802102a2 0x7e0068001003e 0x4360813f0365 0x2dba00fc03f003e)) (q (w 0xdbc360800b09ce 0x7f401b80fd02f2 0x860038001003e 0x8c01a80c513a5) (w 0xffc683818912f6 0x18241f2402382a2 0x219c42a8861171e 0xafc1b980a110be))))) (q (q (q (q (w 0xac40fa83ee804b 0xdcc0108023004a 0x7f436486c1057e 0x400f836f001a) (w 0xef41d44021800e 0x5c40d940258d82 0xae00080210d82 0x21845c7836907c9)) (q (w 0xb643388550716 0xfe420f81030859 0x1cc23c83db0bca 0xb415881f50976) (w 0x20940c184db0ace 0x140a880230056 0x1b2401080f5004a 0x7c0ff862506de))) (q (q (w 0x1c05080010d82 0x504196400d801a 0x1a140068c8f03ae 0x1c364801f0252) (w 0x4400086c70002 0x2f3404288608003 0x1e13187250102 0x16b40c283ab16dd)) (q (w 0x90404683050d8a 0x62c5b7400d8d8a 0x3a4346401f94d6 0x29ac00f8b6f037e) (w 0x62c09781ba803f 0x2dba010c1330dca 0x840df80e9032e 0x584535801f00ea)))) (q (q (q (w 0x4006808d0b5a 0x215a006c6c50482 0x2ddc24a80790906 0x7e5c8842f01a6) (w 0x86092882f1055 0x4cc3b8801f03da 0x7e01f8c79104a 0x3436282e10076)) (q (w 0xeac0b0820102c6 0x3400381630016 0x23418280010482 0x272011c6c50482) (w 0x904003818b03d6 0xfc01e8020804b 0x1c1708009003e 0x58410088250002))) (q (q (w 0x3401180250482 0x90404680010d8a 0xbda006c6c90d8a 0x7e006831b0b5a) (w 0x861a481ed0ded 0xbb4433873d0f69 0x3418d80c1037a 0x1b2400f825d0f92)) (q (w 0x7e0db8854801b 0x19c421e40238002 0x2172012c00106e6 0x2154015c8650096) (w 0x342f786af005b 0xce01f88610002 0xa9a01ac3730879 0xd40df83050c96)))))) (q (q (q (q (q (w 0x15e41c640358ce2 0x106c10f885b061e 0x1c9442a8c3f1386 0x63c0e8403784c6) (w 0xdc430403b8372 0x564134827d0076 0x6fc18280e90012 0x40198035004a)) (q (w 0x263578241001a 0x16b40c2803f0045 0x2f942be812a8047 0x1b7c0fc80830ed2) (w 0xe241c281f710b6 0x21540b3802b0576 0x11ec43082630e4a 0x8c01f8837003e))) (q (q (w 0x17bc0b082010436 0x234120800d0002 0x59a004c0090482 0x340008855016a) (w 0x6aa004c03f0012 0x1b04004401f8482 0x8e0c280468013 0x9642a847f172a)) (q (w 0xae41b85ad10ce 0xa6c03c80591729 0x11fc4e38a01052a 0x215465d808d10be) (w 0x8943d5885d10ce 0xac41b824b0f76 0x34000800910c2 0x363618009807e)))) (q (q (q (w 0xae14a828f04d9 0x215a019c6cb0011 0x14442d84870ae2 0x81c4c485b50172) (w 0x8540278226806b 0xefc32a84c1006a 0x26c38f872b048a 0x9b406d82b301b2)) (q (w 0x21542f7822d0342 0x4cc3b886e504b2 0x9743e482630e4a 0x123c2178436806b) (w 0x51459684b310b6 0xd403c8087172a 0xa2c3a187fb00d2 0x2154432873d0496))) (q (q (w 0xcc42e883710ce 0xce00680090002 0xc2c35984690e9d 0xa6a001c0e50006) (w 0x640018207003a 0x4cc372822d0342 0x9743e486550fbe 0x1f4c131879f02ea)) (q (w 0x20c06440038496 0x5d40728003010e 0x219439e885f0caa 0x20dc06588671976) (w 0x1f4c3cf87c910ba 0xcc125826304ba 0x2a52006c00d0002 0x32019c4910966))))) (q (q (q (q (w 0x2601f80090d8e 0x183c308833d1739 0xa7c0fd84f10826 0x1cf42e689a11772) (w 0x1b1443386c910ca 0x3f40df824105da 0x1eec18383b9026a 0x1c9412587df0fa6)) (q (w 0x218412e87c904c6 0xde0268900801b 0x10dc4c4403b8d5e 0xe24120842f1386) (w 0xec43380fd14ba 0x27ac59688cf10b6 0x22fc03c8083172a 0x3442a8c3f08fe))) (q (q (w 0x17bc42e883710c2 0x1d0c00483070b5a 0x98c392824b0f76 0x7c046400d8002) (w 0xd3200fc1350d8a 0xa541ee8495183e 0x1e7c55e8a39061a 0xa6a01dc07904c6)) (q (w 0xac24a842f0dfe 0x219c04689c71402 0x2e5401d88650d82 0x215423f82bb00f2) (w 0x218465d885f003e 0x1eb4006885d106e 0x92c13182590f76 0x7da006c0090002)))) (q (q (q (w 0x3200fc2630e4a 0x2cb442d40458d8e 0x1b2c01a8b950aee 0x1cf40008837060e) (w 0x34004804510ce 0xd600686c310ba 0x92412180411311 0x1c9400f81f3045a)) (q (w 0x7e12e87c904c6 0x123c2178b1301f9 0x1e45ca89eb0966 0x217c41b82630f5a) (w 0x32c39e8002808b 0x219c02286c710ca 0x20dc42e825d0f92 0xa6a001c85f1976))) (q (q (w 0x10bc1ee85f70056 0x2154259848f0922 0x1b2c03c8b9513d6 0x1eb412c8307003e) (w 0x32ec41b885d04c6 0x742dd401f90be 0x10400c86db1312 0x4cc372822d0342)) (q (w 0x9743e482630f3e 0xa4415785ba8033 0xacc06c80190526 0x1abc00f86cb10aa) (w 0x20dc65d885f0006 0xd4131879f10ba 0x241838001001a 0x45968b948007))))))) (q (q (q (q (q (q (w 0xe01f80028013 0x1124433802310ad 0x1b2c001814f0b5a 0x11a006c8370002) (w 0x12cc0d0807916d2 0x338442b87fb0dca 0x219c42a84490516 0xc0a78001106e)) (q (w 0x944304019801a 0x400c883710ce 0x30fa006c00d0b5a 0x1b1442a841b006e) (w 0x1abc2f7824b0f76 0x1b0c430800110ba 0xec27a400d801a 0x30fc15d8357061e))) (q (q (w 0x1f241258743117e 0x32ec42a88b504ba 0x112442b885f10ba 0x1045f287cd0e5e) (w 0x68412e87c904de 0x96447f8003029e 0x1abc41b800d0002 0xc3c15640198d8a)) (q (w 0x30fc15d82950b72 0x1d0c430808d117e 0x1e7412c87270496 0x1b1c42e8cbb04ba) (w 0x7e433814510ca 0x18e421789b10b75 0x182450082950522 0x92c3dd8861011a)))) (q (q (q (w 0x97c3d5825d0f3a 0x1e442f885d1976 0x7c42a86cb10ce 0x68402088570032) (w 0x20dc1378449002a 0x96412e88ff0f92 0x4001800d029e 0x423f81cc8007)) (q (w 0x20dc006c6c310c2 0x6046218c4a802b 0xce468684a50476 0xc3c15d86af10ca) (w 0x66000841b187e 0x20dc0008b950019 0x1e400c88b4801b 0x340578859002a))) (q (q (w 0x23c41b88550d82 0x57a006c0030d8a 0x1b942c4804300ae 0x85200ac1330ee2) (w 0xe744124019932e 0x1dcc2ca8589085e 0x1dc400e8ca0803f 0x68406d8133002a)) (q (w 0x2e3c00f88ff0d02 0x11c430800110ae 0x1a40cc401590ce 0x2dc412c874b02d6) (w 0x247c41b886500c6 0x219c42b86c70266 0x20dc0008b95002a 0x5c44124015801a))))) (q (q (q (q (w 0x215423f8cb10012 0x20dc08888650d92 0x9643a58133123e 0x2bc42c80470002) (w 0x219c0478003002a 0x176462b401d801a 0x30fc1d184a500d6 0x1d2c15d89c7117e)) (q (w 0x182412587bb04b2 0x1b40f4809c8047 0x2d441b9816f02e2 0x20dc364807110ca) (w 0x11c04780af10b2 0x21842d8802310aa 0x218400e885f10ce 0xc00a800d0002))) (q (q (w 0x24f406b845a803b 0x1f4c39e886510b2 0x7431686c70496 0x23c4338015015e) (w 0xe00185b1001a 0x3102006c09906c9 0x36c0ad86dd084a 0x30fc3dd806a802b)) (q (w 0x6200ec24b0836 0xad404d87190416 0x8e11382148033 0x8a012c0870289) (w 0xacc04d89890e3e 0xe7a011c72704da 0xfc001402b88a6 0x106c43040038022)))) (q (q (q (w 0x16a41fa8222806b 0x9a01bc0030002 0x178c46f403b8006 0x1fdc0e383d70402) (w 0x632020c5a90782 0x215c0018811004e 0x2021c1d7106e 0x2f8442b88370b3e)) (q (w 0x10e00881d70086 0xfc420e82530445 0x2a343ee83b515be 0x11600180010b52) (w 0x5dc10083ff024d 0x1141be802b076a 0x2152015c0030b52 0x1b0465c80010836))) (q (q (w 0x1160eb86c310c2 0xc07080f30365 0x612023c0450086 0x1e4c47340498b52) (w 0x2a2c005404b938e 0x1fec02584951812 0x18242c48afd104a 0x217c43382bb06ea)) (q (w 0x124018881110c2 0x215441b80010006 0x216a024c043008a 0x441b88110ac2) (w 0x1b1c023804910b2 0x1265ac8a32808f 0x204424a8531050d 0x2c0248859182a)))))) (q (q (q (q (q (w 0xc227803104ea 0x173c51040498086 0xcc41c483a303f2 0xd419b8c3f0f76) (w 0x217c43386090496 0x2154408886110ba 0x11c02280010092 0x1140d940478d8e)) (q (w 0x103c0f24047808e 0x106c19b853307be 0x219440b886705ce 0xec42c8be11022) (w 0x11c65c80450002 0xca024c5b110aa 0x135c2ad403380f2 0x8b40858a0d121e))) (q (q (w 0x106c3dc88610066 0x409d80af07f6 0x20c00740338006 0x205c3a186f911fe) (w 0x92c12c822d1022 0x4024803317c2 0x10c0238cb9008a 0x92007c83710aa)) (q (w 0x2194433822d02ae 0x114000803b10b6 0x8a019c04710aa 0x23fc1c281a102b6) (w 0x4340a2825907be 0x21744328867021e 0xcc013885b1022 0x32e402280010bde)))) (q (q (q (w 0xc023800f10aa 0x16ac06e81b28047 0x11c00780450046 0x38c0a2400f8006) (w 0x8b413782b9010e 0x2f84432881710ce 0x114000800f10b2 0xfc41b804710aa)) (q (w 0x8e362800f8022 0x4f2007c6c9001d 0x9c07d40338006 0x15dc412885b06c6) (w 0x219c12e877d0b12 0x3c41b881110ca 0xd2a007c0030046 0x44007402384aa))) (q (q (w 0xbc1b38176801f 0xc2d48b590f66 0xaec136801e8087 0x218442b8b9510ce) (w 0x1b04000883710aa 0x52c06781f0803f 0x10742e182390972 0x294c511821116c6)) (q (w 0xdf400580770402 0xf4c1c183b508fa 0x16a402181c500f6 0x3400780030002) (w 0x2904472400d8d9a 0xaec5c7859a808b 0x218442b885d172a 0xec42c885510ca))))) (q (q (q (q (w 0x36000801f001a 0x20940b8800908a1 0x218443382bb0b12 0x2641b800110aa) (w 0x21745c584950025 0x28bc42a886510c2 0x24360802b0016 0x113c018803304ea)) (q (w 0x260018001001a 0xf6a006c455073d 0x10401c84db0242 0x12743fd800d0016) (w 0x219442b845b092a 0x1ec1c1878910b2 0x3c00185a90086 0x3600486c70d86))) (q (q (w 0x46c00580451459 0xdc4007800316b2 0x219c1f181168027 0x216442b885d127a) (w 0x3436180030026 0x1f5a006c0090d8e 0x136c57b860302fe 0x28bc4d2863f0ade)) (q (w 0x113c01882750016 0x260018009001a 0x4e360800d8366 0x2c1ed81631549) (w 0xbc1808a0f006e 0x5a00fc0030b52 0x215c42d893d0af2 0x1abc42a80090002)))) (q (q (q (w 0x2184009801f0056 0xb200bc0090366 0x4c00b80010bde 0x2443081b30d5e) (w 0x2601f800d0d86 0x1b0415d801d10cd 0x442f869310c2 0x3642a86c70b62)) (q (w 0x12941d185d118ad 0x24c12582b70f76 0xaec36088670c12 0x217c42a869310c2) (w 0xc42e80010012 0x36004800d0d8e 0xaec5ca831302b9 0xe3c005401390c2))) (q (q (w 0xa2c24a87fb1812 0x216400980311a1a 0x21540008003004e 0x4e430800d10ca) (w 0x2bcc55b84e51419 0xc495807d00c2 0x23f40984017801e 0x1df403c80870106)) (q (w 0x216449e825d08fe 0x129425087fb002e 0x343424a8b8f0952 0x2194430801310b6) (w 0x1b0c000800d10aa 0x9400c826c8027 0x1c9408a811300d2 0x98c12c816f0e86)))))))) (q (q (q (q (q (w 0x219c01388590496 0x442a885f10ca 0x16c400680090006 0x4e00981b30026) (w 0x4c00186af0155 0xf845104017801a 0x9b426080d90a1e 0x2094034802506c6)) (q (w 0x16243bf87430226 0x4cc125816f04b2 0x2194433885d127a 0x5c06e885910aa) (w 0x2400085ab0006 0x5200bc00d0026 0x684116843503de 0x98c3b78b9510ae))) (q (q (w 0x213c29a860a802b 0xce419980ff09b2 0x6c01a886108be 0x142c50780150d86) (w 0x1abc2d5800f0006 0x217442d886510be 0x56000824b0f76 0x5442c846d1169)) (q (w 0x219442e8ce10dca 0x400186af10aa 0x5c00680130012 0xfc41b80170366) (w 0x3636280098022 0xf2c1468b8101a1 0x3c0f6814b0692 0x400186cb038a)))) (q (q (q (w 0xeb442b40138012 0xd4c13c842f029e 0x52c19283490eaa 0x1b2c0e28837001e) (w 0x294c51180131552 0x400480030b52 0x2d1c26d88ca802b 0xf340a480eb0cca)) (q (w 0x24007800303d2 0x23040b0811e802f 0x5c0a580150eaa 0x294c511801316da) (w 0xe0c005807b038a 0x16a405480430d92 0x1b2c006800f0002 0x22009c0030012))) (q (q (w 0xf1c62a40158d92 0xd2c030805b0402 0x271417d83e70356 0x2d6454e800b02f6) (w 0x7b400082d10006 0x80200bc00f0012 0x24001817b07ce 0x840c585048033)) (q (w 0x643aa81e1007a 0x2c0bd83e70046 0x240f68003025a 0x541a14019801e) (w 0x4c00486cb002e 0x2c0bd856c802f 0xb440078b59153a 0x2e00180010026))))) (q (q (q (q (w 0x4e42c8b6d00fd 0x127c40083ed0b29 0x4c46081330ee2 0x5c55480150016) (w 0x2e00480010d96 0x17a200bc003071d 0xa411f814b084e 0x6e00780010552)) (q (w 0xb8400d839916ed 0x1401c87550402 0x16007800903da 0xf9c00280170031) (w 0x5e004800304f2 0x219442e893d06ed 0xb74197885710c2 0x66004800f03da))) (q (q (w 0x9041588b9511ed 0x1409a83e907a2 0x7b400080030eaa 0x6407c8009001e) (w 0x5401d8017029e 0x2436588370016 0x3741a14005807e 0xc00585ab002a)) (q (w 0x24365800d000a 0x24f41f18956800b 0x2aa442b886110ba 0x1401d8859002a) (w 0xe6a00bc00b0002 0x4a40b082010562 0x20041f5811f00a6 0x5c0e488c1093e)))) (q (q (w 0x3c001803b10b2 0x40028aa9001a 0x5e00486cb0012 0x37400286cb0025) (w 0xc00585ab002a 0xe004800d002e 0x47c3658241000d 0x400280031182)) (q (w 0x340d940038012 0xe0088003000b 0x652003c00d16a1 0x62c000815904fa) (w 0x5c408f803103d2 0x24003800f0006 0x1c0018171165a 0xa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h46 h48 h55 h59 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2572667 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3906,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,(R Z2749 u119 119)⟩,⟨⟨Z310,Z4077,Z310,Z310⟩,(R u82 Z1113 82),(R Z1979 u55 55),Z2992⟩,⟨Z489,Z1280,(R u98 Z2152 98),Z3460⟩,⟨Z665,Z1510,(R u48 (R u46 Z2341 46) 48),Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R u98 Z1836 98),Z2789⟩,⟨⟨Z340,Z4156,Z340,Z340⟩,Z1158,(R u48 Z2025 48),(R (R Z3094 u59 59) u64 64)⟩,⟨Z547,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3524⟩,⟨Z748,Z1538,(R (R u48 Z2460 48) u64 64),Z3793⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3975,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R Z1877 u33 33),(R u128 Z2902 128)⟩,⟨Z391,Z1197,Z2064,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z607,(R Z1418 u27 27),Z2243,Z3613⟩,⟨Z782,(R Z1630 u64 64),(R (R Z2641 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4046 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,(R u46 (R u34 Z1910 34) 46),Z2958⟩,⟨(R u1 Z423 1),Z1225,Z2102,Z3333⟩,⟨Z645,(R Z1473 u61 61),(R u46 Z2283 46),Z3661⟩,⟨Z808,Z1754,Z2679,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z938 u17 17) u27 27),Z1799,Z2755⟩,⟨⟨Z318,Z4109,Z318,Z318⟩,(R u82 Z1120 82),Z1997,Z2998⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),(R Z2166 u110 110),Z3465⟩,⟨Z703,Z1515,(R u48 (R u46 Z2345 46) 48),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u98 Z1840 98),(R Z2804 u114 114)⟩,⟨⟨Z344,Z4161,Z344,Z344⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2031 48),(R u128 Z3110 128)⟩,⟨(R Z561 u91 91),(R u82 Z1332 82),Z2223,Z3546⟩,⟨Z752,Z1548,Z2525,Z3801⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,Z1886,(R Z2908 u119 119)⟩,⟨Z400,Z1205,Z2076,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z615,Z1437,Z2257,Z3618⟩,⟨(R u48 Z786 48),(R u128 Z1648 128),(R (R Z2646 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨Z250,Z4050,Z250,Z250⟩,Z1076,(R u46 (R u34 Z1922 34) 46),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z440 65),Z1233,(R Z2112 u97 97),Z3341⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3670⟩,⟨Z815,(R Z1768 u33 33),(R Z2694 u114 114),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z3923 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z953,(R u34 Z1803 34),Z2768⟩,⟨⟨Z329,Z4119,Z329,Z329⟩,Z1132,(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨Z519,(R u18 Z1303 18),Z2192,Z3491⟩,⟨(R Z719 u110 110),Z1528,(R u63 (R u48 Z2390 48) 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z1854,Z2875⟩,⟨⟨Z348,Z4167,Z348,Z348⟩,Z1182,Z2044,(R u46 Z3194 46)⟩,⟨Z588,Z1406,(R u48 Z2230 48),Z3564⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1568 63),Z2594,Z3809⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,Z1893,Z2932⟩,⟨Z404,Z1213,(R Z2088 u33 33),Z3318⟩,⟨Z621,(R Z1443 u91 91),Z2269,Z3633⟩,⟨(R u48 Z793 48),(R Z1653 u95 95),Z2654,Z3854⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z2969⟩,⟨(R u65 Z447 65),Z1242,(R u34 Z2119 34),Z3399⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R Z827 u112 112),Z1778,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z969 u81 81) u91 91),(R u98 Z1826 98),Z2782⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R Z1152 u55 55),(R u48 Z2016 48),Z3087⟩,⟨Z539,Z1311,Z2198,Z3498⟩,⟨(R Z723 u110 110),Z1533,(R u63 Z2398 63),Z3773⟩⟩,⟨⟨⟨Z172,Z3965,Z172,Z172⟩,(R u82 Z1009 82),Z1868,(R (R Z2883 u55 55) u64 64)⟩,⟨Z378,Z1190,(R Z2058 u112 112),(R u128 Z3218 128)⟩,⟨Z597,Z1412,Z2239,Z3591⟩,⟨Z777,Z1606,(R (R Z2616 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4039 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u1 Z415 1),Z1217,Z2094,Z3324⟩,⟨Z632,Z1455,(R Z2274 u112 112),Z3641⟩,⟨(R u48 Z797 48),(R u98 Z1739 98),Z2665,Z3863⟩⟩,⟨⟨⟨Z300,Z4069,Z300,Z300⟩,(R u82 Z1103 82),(R Z1955 u110 110),Z2981⟩,⟨Z455,(R (R Z1259 u17 17) u27 27),(R u46 (R u34 Z2128 34) 46),Z3432⟩,⟨Z659,Z1503,(R u48 (R u46 Z2333 46) 48),Z3716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1782,Z2736,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3908,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z917,(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z314,Z4078,Z314,Z314⟩,(R u82 Z1114 82),(R Z1982 u55 55),Z2994⟩,⟨Z497,(R (R Z1282 u81 81) u91 91),(R u98 Z2157 98),Z3462⟩,⟨Z666,Z1512,(R u48 (R u46 Z2342 46) 48),Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u98 Z1837 98),(R Z2800 u114 114)⟩,⟨⟨Z341,Z4157,Z341,Z341⟩,Z1161,(R u48 Z2026 48),(R (R Z3096 u59 59) u64 64)⟩,⟨Z551,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3536⟩,⟨Z749,Z1540,Z2488,Z3794⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,Z1027,Z1880,(R u128 Z2903 128)⟩,⟨Z395,Z1199,Z2065,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z612,Z1432,Z2247,Z3614⟩,⟨Z783,(R Z1631 u64 64),(R (R Z2642 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4047 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u81 81),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),Z1227,Z2103,Z3335⟩,⟨Z646,Z1478,(R u46 Z2285 46),Z3663⟩,⟨Z809,Z1763,Z2680,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z941 u17 17) u27 27),(R u34 Z1800 34),Z2757⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),Z3001⟩,⟨Z512,(R u18 Z1293 18),Z2170,Z3467⟩,⟨Z705,Z1516,(R u46 Z2354 46),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z986 18),(R u98 Z1841 98),(R Z2805 u114 114)⟩,⟨⟨Z345,Z4162,Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),Z2040,(R u128 Z3114 128)⟩,⟨(R Z563 u91 91),(R u82 Z1334 82),(R u48 Z2224 48),Z3553⟩,⟨Z761,(R u63 Z1557 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3803⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4017 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z1887,Z2912⟩,⟨Z401,Z1210,Z2077,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z616,Z1439,Z2258,Z3619⟩,⟨(R u48 Z787 48),(R u128 Z1650 128),Z2647,Z3841⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u18 Z1077 18),(R u34 Z1924 34),Z2965⟩,⟨(R u65 Z441 65),Z1234,(R Z2114 u97 97),Z3352⟩,⟨Z651,(R (R Z1496 u95 95) u125 125),(R (R Z2324 u110 110) u111 111),Z3680⟩,⟨Z817,(R Z1769 u33 33),(R Z2696 u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,(R u34 Z1810 34),(R Z2776 u50 50)⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,Z1135,(R (R Z2010 u111 111) u119 119),Z3071⟩,⟨Z525,(R u18 Z1305 18),(R Z2193 u59 59),Z3493⟩,⟨(R Z720 u110 110),Z1529,(R u63 (R u48 Z2392 48) 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1856,Z2878⟩,⟨Z349,Z1184,Z2047,(R (R Z3199 u61 61) u64 64)⟩,⟨Z590,Z1407,Z2233,Z3582⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1569 63),Z2598,Z3810⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4034 u27 27) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z1894,(R (R Z2933 u59 59) u61 61)⟩,⟨Z405,Z1214,(R Z2089 u33 33),Z3319⟩,⟨Z622,(R Z1444 u91 91),(R Z2270 u112 112),Z3635⟩,⟨Z794,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3858⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4063,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z2972⟩,⟨(R u65 Z449 65),Z1245,(R u46 (R u34 Z2122 34) 46),Z3412⟩,⟨Z656,Z1500,(R u48 (R u46 Z2330 46) 48),Z3688⟩,⟨(R Z828 u112 112),Z1779,(R (R Z2722 u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1827 98),Z2783⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,(R Z1153 u55 55),(R u48 Z2019 48),Z3091⟩,⟨Z542,(R u82 Z1316 82),Z2200,Z3500⟩,⟨Z724,Z1534,(R u63 Z2399 63),Z3784⟩⟩,⟨⟨⟨Z173,Z3966,Z173,Z173⟩,(R u82 Z1011 82),Z1872,(R (R Z2884 u55 55) u64 64)⟩,⟨Z380,Z1191,(R Z2061 u112 112),(R (R Z3228 u110 110) u125 125)⟩,⟨Z598,Z1413,(R u48 Z2240 48),Z3596⟩,⟨Z779,Z1611,(R (R Z2620 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4040 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,(R Z1903 u97 97),Z2946⟩,⟨(R u1 Z417 1),Z1218,Z2096,Z3325⟩,⟨Z633,Z1464,(R Z2275 u112 112),Z3642⟩,⟨Z804,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2670 u50 50),Z3866⟩⟩,⟨⟨⟨Z302,Z4073,Z302,Z302⟩,(R u82 Z1107 82),Z1958,(R Z2989 u50 50)⟩,⟨Z469,Z1267,(R u46 (R u34 Z2134 34) 46),Z3434⟩,⟨Z660,Z1504,(R u46 Z2335 46),Z3718⟩,⟨(R u82 Z906 82),Z1789,Z2745,(R (R Z3901 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,Z924,(R Z1795 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z315,Z4104,Z315,Z315⟩,(R u82 Z1115 82),(R Z1983 u55 55),Z2995⟩,⟨Z498,(R (R Z1285 u81 81) u91 91),(R u98 Z2158 98),Z3463⟩,⟨Z671,Z1513,(R u48 (R u46 Z2343 46) 48),Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3944 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u98 Z1838 98),(R Z2801 u114 114)⟩,⟨⟨Z342,Z4158,Z342,Z342⟩,Z1167,(R u48 Z2028 48),(R Z3097 u64 64)⟩,⟨Z556,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨Z750,Z1545,Z2499,Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3977,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1032,Z1881,Z2904⟩,⟨Z398,Z1200,Z2067,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z613,Z1433,Z2252,Z3616⟩,⟨(R u48 Z784 48),(R u128 Z1645 128),(R Z2643 u119 119),Z3833⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4048 u27 27) u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u81 81),(R u46 (R u34 Z1916 34) 46),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),Z1228,Z2106,Z3337⟩,⟨Z647,Z1481,(R Z2302 u61 61),Z3665⟩,⟨Z811,Z1764,Z2681,Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z3919,Z88,Z88⟩,Z949,(R u34 Z1801 34),Z2762⟩,⟨⟨Z323,Z4112,Z323,Z323⟩,Z1129,(R Z2006 u111 111),(R Z3015 u114 114)⟩,⟨Z513,(R u18 Z1297 18),Z2179,Z3488⟩,⟨Z714,Z1525,(R u63 (R u48 Z2385 48) 63),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z1850,Z2859⟩,⟨⟨Z346,Z4163,Z346,Z346⟩,(R (R Z1180 u95 95) u119 119),Z2041,(R Z3121 u123 123)⟩,⟨(R Z564 u91 91),Z1337,(R u48 Z2228 48),Z3559⟩,⟨(R Z771 u95 95),(R u63 Z1562 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4019,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1044 u17 17),Z1888,Z2920⟩,⟨Z402,Z1211,Z2080,(R u128 (R Z3316 u112 112) 128)⟩,⟨Z617,Z1440,Z2259,Z3620⟩,⟨(R u48 Z790 48),(R u128 Z1651 128),Z2652,Z3848⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u18 Z1081 18),(R u98 Z1932 98),Z2966⟩,⟨(R u65 Z443 65),Z1235,(R Z2115 u97 97),Z3384⟩,⟨Z652,(R (R Z1497 u95 95) u125 125),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3683⟩,⟨Z820,(R Z1770 u33 33),(R Z2699 u114 114),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z964 u81 81) u91 91),(R u34 Z1811 34),(R Z2778 u50 50)⟩,⟨⟨Z331,Z4127,Z331,Z331⟩,Z1141,Z2011,Z3085⟩,⟨Z530,(R u18 Z1306 18),(R Z2195 u59 59),Z3495⟩,⟨(R Z721 u110 110),Z1530,(R u63 Z2394 63),Z3763⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,(R u82 Z1007 82),Z1866,(R (R Z2880 u55 55) u64 64)⟩,⟨Z353,Z1187,Z2053,(R u128 Z3214 128)⟩,⟨Z593,Z1410,(R u48 Z2235 48),Z3586⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1573 63),Z2610,Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4035 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,Z1898,(R (R Z2934 u59 59) u61 61)⟩,⟨Z406,Z1215,Z2091,Z3321⟩,⟨Z630,(R Z1445 u91 91),(R Z2271 u112 112),Z3637⟩,⟨(R u48 Z795 48),(R u98 Z1735 98),Z2656,Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),(R u98 Z1944 98),Z2977⟩,⟨(R u65 Z450 65),Z1254,(R u34 Z2125 34),Z3417⟩,⟨Z657,Z1501,(R u48 (R u46 Z2331 46) 48),Z3697⟩,⟨(R Z829 u112 112),Z1780,(R (R Z2724 u55 55) u61 61),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z1828 98),Z2787⟩,⟨⟨Z335,Z4153,Z335,Z335⟩,(R Z1154 u55 55),(R u48 Z2020 48),(R (R Z3092 u59 59) u64 64)⟩,⟨Z543,(R u82 Z1319 82),Z2205,Z3505⟩,⟨Z735,Z1535,(R u63 Z2401 63),Z3787⟩⟩,⟨⟨⟨Z184,Z3969,Z184,Z184⟩,(R u82 Z1012 82),(R Z1874 u33 33),(R u128 Z2896 128)⟩,⟨Z386,Z1192,(R Z2062 u112 112),(R u63 Z3246 63)⟩,⟨Z605,Z1414,(R u48 Z2241 48),Z3602⟩,⟨Z780,Z1617,Z2630,Z3828⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4044 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,(R Z1904 u97 97),Z2947⟩,⟨(R u1 Z420 1),Z1222,Z2097,Z3327⟩,⟨Z634,(R Z1470 u61 61),Z2276,Z3644⟩,⟨Z805,Z1746,(R Z2671 u50 50),Z3868⟩⟩,⟨⟨⟨Z308,Z4074,Z308,Z308⟩,(R u82 Z1108 82),Z1959,(R Z2990 u50 50)⟩,⟨(R Z484 u2 2),Z1268,(R u98 Z2145 98),Z3439⟩,⟨Z663,Z1507,(R u46 Z2337 46),Z3719⟩,⟨(R u82 Z907 82),Z1790,(R (R Z2747 u119 119) u125 125),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R Z1796 u97 97),Z2753⟩,⟨⟨Z317,Z4108,Z317,Z317⟩,(R u82 Z1119 82),(R Z1984 u55 55),Z2997⟩,⟨(R Z509 u66 66),Z1288,(R u98 Z2163 98),Z3464⟩,⟨Z702,Z1514,(R u48 (R u46 Z2344 46) 48),Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1839 98),(R Z2802 u114 114)⟩,⟨⟨Z343,Z4160,Z343,Z343⟩,(R Z1176 u95 95),(R u48 Z2029 48),(R u128 Z3109 128)⟩,⟨(R Z559 u91 91),(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z751,Z1546,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3800⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3979,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1038,Z1882,(R u128 Z2905 128)⟩,⟨Z399,Z1202,Z2074,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z614,Z1436,Z2253,Z3617⟩,⟨Z785,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4049 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u81 81),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z437 65),Z1232,Z2109,Z3339⟩,⟨Z648,Z1490,Z2320,Z3668⟩,⟨Z814,Z1765,Z2682,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3922,(R u1 Z89 1),(R u1 Z89 1)⟩,Z950,(R u34 Z1802 34),Z2767⟩,⟨⟨Z328,Z4113,Z328,Z328⟩,Z1130,(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨Z517,(R u18 Z1299 18),(R Z2191 u59 59),Z3489⟩,⟨Z718,Z1527,(R u63 (R u48 Z2388 48) 63),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1852,Z2872⟩,⟨⟨Z347,Z4164,Z347,Z347⟩,(R (R Z1181 u95 95) u119 119),Z2043,Z3177⟩,⟨Z565,Z1394,(R u48 Z2229 48),Z3560⟩,⟨(R Z772 u111 111),(R u63 Z1563 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1048 u17 17),Z1892,Z2922⟩,⟨Z403,Z1212,(R Z2086 u33 33),Z3317⟩,⟨Z618,(R Z1442 u91 91),Z2265,Z3632⟩,⟨(R u48 Z792 48),(R u128 Z1652 128),Z2653,Z3849⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u18 Z1083 18),(R u98 Z1937 98),Z2968⟩,⟨(R u65 Z446 65),Z1241,Z2117,Z3385⟩,⟨Z653,(R Z1498 u125 125),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3684⟩,⟨(R Z826 u112 112),Z1777,Z2700,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z967 u81 81) u91 91),(R u34 Z1813 34),(R Z2779 u50 50)⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,(R Z1151 u55 55),(R u48 Z2013 48),Z3086⟩,⟨(R Z536 u27 27),(R u18 Z1308 18),(R Z2196 u59 59),Z3496⟩,⟨(R Z722 u110 110),Z1532,(R u63 Z2396 63),Z3764⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z3964 u27 27) u91 91),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),Z1867,(R (R Z2881 u55 55) u64 64)⟩,⟨Z377,Z1189,Z2056,(R u128 Z3216 128)⟩,⟨Z594,Z1411,(R u48 Z2236 48),Z3587⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1574 u27 27),(R (R Z2615 u55 55) u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4038 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u1 Z411 1),Z1216,Z2093,Z3323⟩,⟨Z631,Z1447,(R Z2272 u112 112),Z3639⟩,⟨(R u48 Z796 48),(R u98 Z1736 98),Z2664,Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4067,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1095 18),(R u98 Z1950 98),Z2978⟩,⟨(R u65 Z452 65),(R (R Z1256 u17 17) u27 27),(R u34 Z2126 34),Z3424⟩,⟨Z658,Z1502,(R u48 (R u46 Z2332 46) 48),Z3703⟩,⟨(R u18 Z894 18),Z1781,(R (R Z2726 u55 55) u61 61),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u98 Z1829 98),Z2788⟩,⟨⟨Z336,Z4154,Z336,Z336⟩,(R Z1155 u55 55),Z2021,(R (R Z3093 u59 59) u64 64)⟩,⟨Z545,(R u82 Z1322 82),Z2211,Z3517⟩,⟨Z747,Z1536,(R u63 Z2402 63),Z3789⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,Z1021,(R Z1875 u33 33),(R u128 Z2899 128)⟩,⟨Z389,Z1196,(R Z2063 u112 112),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z606,(R Z1415 u27 27),(R u48 Z2242 48),Z3608⟩,⟨(R u48 Z781 48),(R Z1629 u64 64),Z2636,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4045 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,Z1905,Z2948⟩,⟨(R u1 Z421 1),Z1224,Z2100,Z3328⟩,⟨Z643,(R Z1471 u61 61),(R u46 Z2281 46),Z3651⟩,⟨Z806,Z1751,(R Z2673 u50 50),Z3873⟩⟩,⟨⟨⟨Z309,Z4075,Z309,Z309⟩,(R u82 Z1109 82),Z1965,(R Z2991 u50 50)⟩,⟨Z486,Z1271,(R u98 Z2151 98),Z3445⟩,⟨Z664,Z1509,(R u46 Z2339 46),Z3722⟩,⟨(R u82 Z910 82),Z1791,(R (R Z2748 u119 119) u125 125),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
