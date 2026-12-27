import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 155659) (lf 12416524425) (lf 123709085524113) (lf 3408193)) (node (lf 113811198713999) (lf 132504104607889) (lf 121510733455517) (lf 128652524994576)) (node (lf 101715094446217) (lf 68723570860085) (lf 1062978719843958954) (lf 12885426230)) (node (lf 35736342749201) (lf 1663051) (lf 16712106216) (lf 16242221170))) (node (node (lf 13355901063) (lf 1417261) (lf 14698569875) (lf 3211609)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 9298167940976408625308) (lf 86871887822876)) (node (lf 87421711769739) (lf 139100905906333) (lf 9298240007367613317292) (lf 119859250413626)) (node (lf 88521357598865) (lf 7315529805) (lf 139104597278908) (lf 88521357598865))) (node (node (lf 11476787339) (lf 1433647) (lf 1720518) (lf 3457387)) (node (lf 10403111059) (lf 3691307031) (lf 1908965) (lf 105563719991326)) (node (lf 121506840682651) (lf 12953526449) (lf 134706483716307) (lf 138551351017536)) (node (lf 352291) (lf 114912858300615) (lf 3211543) (lf 352291))) (node (node (lf 17043571204103) (lf 62125695688721) (lf 120960977617098) (lf 3506557)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 136904835670185) (lf 13825761358)) (node (lf 1288047087694594070) (lf 1630279) (lf 139104933028021) (lf 128657491050586)) (node (lf 1876141) (lf 53331750363153) (lf 3359023) (lf 1876141)))) (node (node (node (lf 1335431) (lf 58827026571307) (lf 8265082710607389065360) (lf 3547567)) (node (lf 113811198828687) (lf 1466419) (lf 139103322218709) (lf 85772107743256)) (node (lf 828750302635278472) (lf 68723839311901) (lf 110016382146554406048989228) (lf 15033172022)) (node (lf 35736342732825) (lf 129206509478091) (lf 16712007864) (lf 16107044966))) (node (node (lf 110511187435657) (lf 4094042157) (lf 1744981) (lf 3490139)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 1585320401054597152) (lf 105563585773596)) (node (lf 120407060603019) (lf 1581231) (lf 1657386792527724592) (lf 128655343566906)) (node (lf 88521223381137) (lf 14832738507) (lf 3195139) (lf 88521223381137))) (node (node (lf 13624500363) (lf 1360112928808026126) (lf 1622166) (lf 3457393)) (node (lf 14161240211) (lf 66524816023607) (lf 7047274567) (lf 15369224222)) (node (lf 121508719763613) (lf 106115557171361) (lf 134156727894194) (lf 119860592590926)) (node (lf 1466531) (lf 114363102478478) (lf 3359007) (lf 1466531))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 1810525) (lf 85771570872336)) (node (lf 10671562903) (lf 1414163272303001626) (lf 59930565173323) (lf 1335398)) (node (lf 10805829783) (lf 13893165191) (lf 991347) (lf 15369764960)) (node (lf 30239724199943) (lf 132505178595533) (lf 3522863) (lf 30239724199943)))) (node (node (node (lf 89070240874630) (lf 58827831861259) (lf 8855446076609772716176) (lf 3342661)) (node (lf 82209907429036952849072136) (lf 92487031319405306755432466) (lf 139103322218653) (lf 105563317338136)) (node (lf 50029859676187) (lf 139100906021037) (lf 139104127639757) (lf 15704342582)) (node (lf 53330676293661) (lf 120410416439435) (lf 1711436585663037500) (lf 138554169589866))) (node (node (lf 1138699) (lf 11611234445) (lf 7852433429) (lf 3408225)) (node (lf 1812127763) (lf 16443187381) (lf 15101296800) (lf 15369207836)) (node (lf 120409073868939) (lf 1433759) (lf 132506789224625) (lf 119859653066816)) (node (lf 123705863938193) (lf 15906513101) (lf 3326211) (lf 123705863938193))) (node (node (lf 95118293049483) (lf 792729753094504590) (lf 66526963769369) (lf 3309941)) (node (lf 99516339658901) (lf 66524816023577) (lf 13208337187768711561254) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 2007157) (lf 13825261646)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 3522847) (lf 10773348927599370633250))) (node (node (lf 43432789794823) (lf 132504104607919) (lf 68725987057749) (lf 9664118800)) (node (lf 711652314142883974) (lf 12685107371) (lf 1630362445917274154) (lf 16644333688)) (node (lf 1318945) (lf 7047094345) (lf 942135) (lf 133055940280416)) (node (lf 3825541159) (lf 114912858284177) (lf 3359031) (lf 3825541159)))) (node (node (node (lf 9597689991) (lf 129205167055019) (lf 16309199059) (lf 3457359)) (node (lf 97317584773263) (lf 837768498751226002) (lf 8265136760400524181660) (lf 15369175064)) (node (lf 50029859659787) (lf 106115557073053) (lf 139104396091565) (lf 16912449590)) (node (lf 53330676293649) (lf 1053955576194228362) (lf 139104664395965) (lf 53330676293649))) (node (node (lf 9597722763) (lf 15906250925) (lf 16443482325) (lf 3539303)) (node (lf 5570453523) (lf 3825655847) (lf 860261) (lf 138548935098396)) (node (lf 1286173) (lf 1441187618913452064) (lf 132506722107568) (lf 128655746220096)) (node (lf 123708011454617) (lf 1504246261309063238) (lf 3547567) (lf 123708011454617))) (node (node (lf 112711552966797) (lf 35737416622121) (lf 1558296054712647706) (lf 3219847)) (node (lf 1237015) (lf 136901614280857) (lf 62129454243881) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 1745101) (lf 136905641320629) (lf 138552290541646)) (node (lf 1417385) (lf 62127843434513) (lf 3309861) (lf 1417385))) (node (node (lf 113809185431691) (lf 132503030833297) (lf 123709890977997) (lf 119856431841296)) (node (lf 84122774184073) (lf 1548349) (lf 130307900137643) (lf 123156980039726)) (node (lf 53328528793629) (lf 13490512009) (lf 8121131097) (lf 1876070)) (node (lf 15637749927) (lf 132506252353741) (lf 3506491) (lf 15637749927))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637881001) (lf 132505178546321) (lf 3473729)) (node (lf 113810124955787) (lf 7084346957107568115856) (lf 139103053766861) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 129207784521898) (lf 548918)) (node (lf 53328528793617) (lf 58829979639883) (lf 136905574121656) (lf 16644874360))) (node (node (lf 13356032135) (lf 3288703019) (lf 16309182611) (lf 3359067)) (node (lf 7674566190327676371080) (lf 7852204085) (lf 1843297) (lf 10940022812)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 1974385) (lf 123157785346106)) (node (lf 123705863954585) (lf 5436448781) (lf 139104060407996) (lf 123705863954585))) (node (node (lf 13624270987) (lf 1360113478899417126) (lf 14094483606) (lf 3309933)) (node (lf 12013723795) (lf 11437233557518980268054) (lf 1941733) (lf 113260301500446)) (node (lf 86322065875085) (lf 12953526433) (lf 134706483585203) (lf 13825065027)) (node (lf 417827) (lf 114912858300559) (lf 3244315) (lf 417827))) (node (node (lf 43431850270727) (lf 35737416605713) (lf 120960977617050) (lf 3539325)) (node (lf 87421443301523) (lf 864792845361676440) (lf 1080992018976014504) (lf 14631067738)) (node (lf 1288047087694594062) (lf 13893181639) (lf 136905641074869) (lf 131956025983066)) (node (lf 1876149) (lf 62128917192721) (lf 3408175) (lf 1876149)))) (node (node (node (lf 1204363) (lf 58827831877675) (lf 8855378520966094717072) (lf 3178821)) (node (lf 6420178585566483398790) (lf 32439284441139) (lf 123709890928797) (lf 86871619387416)) (node (lf 828750302635262088) (lf 106115557187741) (lf 139104396091627) (lf 827446)) (node (lf 53328528777241) (lf 113813212455051) (lf 136905574121656) (lf 16241279078))) (node (node (lf 110512261243017) (lf 7315365933) (lf 5973385299) (lf 3539291)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 123709890896033) (lf 113260167282716)) (node (lf 120409073885339) (lf 1581215) (lf 1657386792259289136) (lf 136351925076026)) (node (lf 106113677893785) (lf 15906480331) (lf 3219847) (lf 106113677893785))) (node (node (lf 7453250302387237781643) (lf 11879702699) (lf 14094483606) (lf 3482023)) (node (lf 14161436819) (lf 66524279136281) (lf 7047274535) (lf 10604036126)) (node (lf 103914386137229) (lf 106115288670369) (lf 134156727763122) (lf 123159127523406)) (node (lf 1859747) (lf 114363102445710) (lf 3408159) (lf 1859747))) (node (node (lf 25840603750411) (lf 62126769446929) (lf 68725987057755) (lf 86871082516496)) (node (lf 10268893319) (lf 1414163272302936090) (lf 59930564976683) (lf 16107044899)) (node (lf 10671579287) (lf 113263121064070) (lf 991335) (lf 15033221216)) (node (lf 56628540203047) (lf 114912858316945) (lf 3162419) (lf 56628540203047)))) (node (node (node (lf 1543577607) (lf 90068884478223274941366282) (lf 1728595) (lf 3162443)) (node (lf 79724190736521) (lf 133603213615283) (lf 139103053717661) (lf 113259898847256)) (node (lf 50029725442067) (lf 139100906021021) (lf 139104127639725) (lf 16107044918)) (node (lf 35736342700049) (lf 129206509461643) (lf 1711436585662906428) (lf 138555109113976))) (node (node (lf 1006739467) (lf 15906218155) (lf 14832804051) (lf 3490145)) (node (lf 3422740499) (lf 12685058197) (lf 15101198496) (lf 10469818396)) (node (lf 6862900449933387776138) (lf 105565599940766) (lf 132506990739664) (lf 123158187999296)) (node (lf 123708011454621) (lf 14027432077) (lf 3350935) (lf 123708011454621))) (node (node (lf 112710479093899) (lf 1450033) (lf 12691900403601361141784) (lf 3342709)) (node (lf 117108525703317) (lf 94300641405253634983526424) (lf 1908841) (lf 138549069316126)) (node (lf 8117288054694580748428) (lf 1679561) (lf 112434528969722038816768052) (lf 128656685744206)) (node (lf 1384611) (lf 53331750412361) (lf 3178789) (lf 1384611))) (node (node (lf 43433863667727) (lf 132503030849681) (lf 68725987057741) (lf 102264245534736)) (node (lf 1253401) (lf 12550824091) (lf 1630361895557480490) (lf 16912769148)) (node (lf 18144022470681) (lf 7047159881) (lf 843831) (lf 136354475212896)) (node (lf 7046766631) (lf 132506252353743) (lf 3211577) (lf 7046766631)))) (node (node (node (lf 13355786375) (lf 129205167022219) (lf 133605361361107) (lf 3490127)) (node (lf 114910844559503) (lf 1482805) (lf 9298167940976811344028) (lf 10201382936)) (node (lf 50031738740763) (lf 139101174472877) (lf 132507057627309) (lf 105565599039546)) (node (lf 88521357631641) (lf 1053962173263995018) (lf 139104127525053) (lf 88521357631641))) (node (node (lf 11476770955) (lf 15906349229) (lf 14832803989) (lf 3309929)) (node (lf 10134659219) (lf 3825655831) (lf 893029) (lf 10940039198)) (node (lf 85835946946058649289785356) (lf 1441187618913386528) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 123708011454609) (lf 1504246261309063182) (lf 3383707) (lf 123708011454609))) (node (node (lf 918828891648401546) (lf 26941189333009) (lf 1558296054712582170) (lf 3375485)) (node (lf 17044108140563) (lf 106115288604825) (lf 108807751456828358694338600) (lf 12483584058)) (node (lf 1302559) (lf 1876173) (lf 139104664576213) (lf 123159932829786)) (node (lf 1482921) (lf 62128917192781) (lf 3326245) (lf 1482921))) (node (node (lf 87420906365063) (lf 106114751733905) (lf 139103322218715) (lf 123154966773776)) (node (lf 101715094462613) (lf 35738222026805) (lf 129758144512202) (lf 11677777966)) (node (lf 18144022437905) (lf 15638077641) (lf 8121131065) (lf 15705350250)) (node (lf 12416589993) (lf 123709085556881) (lf 3522875) (lf 12416589993))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 132506252353681) (lf 3506497)) (node (lf 113811198697611) (lf 8855301943827497320616) (lf 121510733389981) (lf 136349106503696)) (node (lf 720660063086346376) (lf 68723839311925) (lf 1941613) (lf 13825065014)) (node (lf 53330676293663) (lf 58829979607051) (lf 16712106168) (lf 16913309820))) (node (node (lf 84122371432583) (lf 4094009387) (lf 133605361344659) (lf 3391835)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 1585320401323098144) (lf 10469425180)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1657386792527921232) (lf 15369453626)) (node (lf 123705863954577) (lf 7315628109) (lf 3162371) (lf 123705863954577))) (node (node (lf 11476885643) (lf 1360113478899417102) (lf 1720470) (lf 3375473)) (node (lf 14161207443) (lf 1515577) (lf 2007269) (lf 119857371365406)) (node (lf 103914386186389) (lf 12953460897) (lf 133605898215603) (lf 835651)) (node (lf 1368227) (lf 114363102478534) (lf 3490077) (lf 1368227))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 120960977551514) (lf 3383707)) (node (lf 10268893331) (lf 1531963) (lf 1117020815994978472) (lf 15033720928)) (node (lf 1288047087694561294) (lf 113812943986823) (lf 9298262528114529304756) (lf 136354072559706)) (node (lf 1026919682631073954) (lf 101553310987325458780586000) (lf 3457327) (lf 1026919682631073954)))) (node (node (node (lf 1335435) (lf 58827831894059) (lf 8855446076609906966672) (lf 3195205)) (node (lf 7600842271574514024582) (lf 32439284424723) (lf 139103322218701) (lf 10939990040)) (node (lf 1269787) (lf 139100906021045) (lf 132507057873101) (lf 1876022)) (node (lf 35736342732817) (lf 120410282221707) (lf 2072701) (lf 16643981414))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 7852466261) (lf 3318163)) (node (lf 1204243) (lf 12685090997) (lf 15101296848) (lf 119857237147676)) (node (lf 120407194820747) (lf 1532079) (lf 132507057856721) (lf 138550948364346)) (node (lf 123705863938201) (lf 13758980237) (lf 3227907) (lf 123705863938201))) (node (node (lf 86321394720907) (lf 97318524510351) (lf 53332287332377) (lf 3506545)) (node (lf 15944596496403) (lf 35737953542169) (lf 6913024039) (lf 128653464518686)) (node (lf 121506572181645) (lf 869298094524989600) (lf 1099011914909499570) (lf 13825253454)) (node (lf 434217) (lf 113813011087502) (lf 3473695) (lf 434217))) (node (node (lf 43432789794827) (lf 132503030849709) (lf 53332555816989) (lf 10939924496)) (node (lf 10671546515) (lf 1414162721943142426) (lf 1630362445917470794) (lf 16107462768)) (node (lf 10671546511) (lf 1646665) (lf 991287) (lf 128657893703776)) (node (lf 56628003266567) (lf 123709085573321) (lf 3309875) (lf 56628003266567)))) (node (node (node (lf 1543626759) (lf 90068884532266470469812234) (lf 12470512450370236071954) (lf 3359055)) (node (lf 114908697059469) (lf 133602810945683) (lf 139103053652125) (lf 119856968712216)) (node (lf 50031738724379) (lf 106115557138589) (lf 130307900154029) (lf 16241279030)) (node (lf 53328528744465) (lf 129207314768011) (lf 1711436585126035516) (lf 53328528744465))) (node (node (lf 1812062219) (lf 12685025453) (lf 16443416787) (lf 3514795)) (node (lf 5570224147) (lf 16443220149) (lf 1859683) (lf 128653330300956)) (node (lf 8043492070650799079562) (lf 1581121) (lf 132506990739632) (lf 15369502784)) (node (lf 106113677861009) (lf 15906611405) (lf 3482023) (lf 106113677861009))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 51133398212635) (lf 3252619)) (node (lf 954862087250813074) (lf 106115288703129) (lf 66528037642343) (lf 442403)) (node (lf 8117414157133615939732) (lf 1745097) (lf 139104933028083) (lf 131955220676686)) (node (lf 1417379) (lf 62128917192783) (lf 3195173) (lf 1417379))) (node (node (lf 81605370723237347941498886) (lf 106114751766673) (lf 68725987057693) (lf 105562780467216)) (node (lf 48932092846103) (lf 12550758555) (lf 130307900334283) (lf 11677384750)) (node (lf 18144022470673) (lf 14027399367) (lf 2039929) (lf 138553498501216)) (node (lf 3825606697) (lf 123709085573265) (lf 3359035) (lf 3825606697)))) (node (node (node (lf 10134610055) (lf 6862972516324592599178) (lf 133604958691475) (lf 3342673)) (node (lf 97316510998665) (lf 3825639475) (lf 9298167940976811278492) (lf 136349643374616)) (node (lf 85231410240267290920763402) (lf 139101174472861) (lf 8855504637150434525356) (lf 12482797626)) (node (lf 88521357631633) (lf 1679437) (lf 139104597410012) (lf 88521357631633))) (node (node (lf 13624254603) (lf 15906218125) (lf 1098999269653364884) (lf 3359083)) (node (lf 10403094675) (lf 3691405351) (lf 958565) (lf 10603642910)) (node (lf 85837127663781805736280084) (lf 1441187618644951072) (lf 1990771) (lf 133053792796736)) (node (lf 7084274890716363292816) (lf 1504246261309030414) (lf 3244303) (lf 7084274890716363292816))) (node (node (lf 1171471) (lf 35737416622097) (lf 1558295504352788506) (lf 3391869)) (node (lf 17044108140551) (lf 136902151184553) (lf 136905372803273) (lf 12885426211)) (node (lf 17044242358287) (lf 1876181) (lf 139104664576181) (lf 15369715802)) (node (lf 1876137) (lf 53331750395921) (lf 3244331) (lf 1876137))) (node (node (lf 113809185431687) (lf 132504104607913) (lf 123709890977949) (lf 15369109520)) (node (lf 101715631349911) (lf 35738222026781) (lf 129758144512170) (lf 131953073193006)) (node (lf 35736342749209) (lf 14027399305) (lf 8120901689) (lf 16107044965)) (node (lf 11879653513) (lf 132505178579089) (lf 3350935) (lf 11879653513))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 8855446076609906966728) (lf 3522881)) (node (lf 113811198697607) (lf 8855234388183685070992) (lf 139103053766813) (lf 138548129792016)) (node (lf 828750302635278484) (lf 68723839311917) (lf 68727060930667) (lf 14630469686)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 136905574121656) (lf 15704342630))) (node (node (lf 92919001391241) (lf 7315234859) (lf 1089990970819895442) (lf 3473755)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 1585320401323032608) (lf 102265050841116)) (node (lf 102814874558603) (lf 1581243) (lf 1657386792527921200) (lf 12483084346)) (node (lf 123708011454623) (lf 14027432139) (lf 3187075) (lf 123708011454623))) (node (node (lf 13624369291) (lf 1360113478899384334) (lf 14094483606) (lf 3408241)) (node (lf 12013756563) (lf 35737953558553) (lf 7047274595) (lf 123155906297886)) (node (lf 121506572230797) (lf 106115557171377) (lf 134156727894226) (lf 15704342595)) (node (lf 1400995) (lf 936862535504150670) (lf 3522845) (lf 1400995))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 120410617757850) (lf 83572547584016)) (node (lf 87421443301511) (lf 1414163272303001642) (lf 1925227) (lf 835619)) (node (lf 1288046537603203086) (lf 13490512007) (lf 9298276040562678857908) (lf 138553095848026)) (node (lf 56628003282983) (lf 123709085573325) (lf 3506479) (lf 56628003282983)))) (node (node (node (lf 1335443) (lf 58827026554891) (lf 8855446076609906933904) (lf 3293509)) (node (lf 26939175854093) (lf 92487031301390908245950482) (lf 123709890863261) (lf 10200989720)) (node (lf 32437673631771) (lf 103916399599773) (lf 132507057873069) (lf 835638)) (node (lf 53328528777233) (lf 129207314800843) (lf 1711436585663037532) (lf 16912449638))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 7852499029) (lf 3375457)) (node (lf 1543675923) (lf 12416622741) (lf 123709823778976) (lf 123155772080156)) (node (lf 120409073868947) (lf 1532063) (lf 132507057856689) (lf 113262583201856)) (node (lf 106113677893777) (lf 14832771277) (lf 3293443) (lf 106113677893777))) (node (node (lf 112709673787531) (lf 11745452175) (lf 53332287234073) (lf 3539313)) (node (lf 86321931657363) (lf 35737953443865) (lf 6912794663) (lf 131951999451166)) (node (lf 121508719730837) (lf 680003) (lf 133605831098546) (lf 15369617486)) (node (lf 434221) (lf 1712209) (lf 3490079) (lf 434221))) (node (node (lf 25840603750407) (lf 132503030849705) (lf 68725718605853) (lf 95667175669776)) (node (lf 10671546503) (lf 12685107379) (lf 1630362445917470762) (lf 16241680498)) (node (lf 720663361889681550) (lf 5973352521) (lf 942183) (lf 131956428636256)) (node (lf 92370185240710) (lf 132505178595529) (lf 3326259) (lf 92370185240710)))) (node (node (node (lf 2617434119) (lf 129205167038635) (lf 14698586323) (lf 3408207)) (node (lf 97316511015049) (lf 133603213598867) (lf 9298167940976811344076) (lf 123155503644696)) (node (lf 50029859659795) (lf 139101174472885) (lf 139104396091597) (lf 16643981366)) (node (lf 53330676293657) (lf 981897982156300426) (lf 139104664527037) (lf 53330676293657))) (node (node (lf 2885902347) (lf 11879686285) (lf 14295916693) (lf 3539297)) (node (lf 5570256915) (lf 3825655859) (lf 128658163130530) (lf 131951865233436)) (node (lf 8043618172539877081226) (lf 1441187618913452080) (lf 132506990543024) (lf 12885737536)) (node (lf 123705863905425) (lf 1695823) (lf 3514795) (lf 123705863905425))) (node (node (lf 112710479126669) (lf 26941189365777) (lf 1558296054712647754) (lf 3187075)) (node (lf 954862087519248530) (lf 136902151184565) (lf 62129454243913) (lf 1335350)) (node (lf 8117414157133615939724) (lf 1876169) (lf 136905641320661) (lf 136353267253326)) (node (lf 1482915) (lf 53331750412305) (lf 3227941) (lf 1482915))) (node (node (lf 87420906365067) (lf 132504104607917) (lf 123709890978005) (lf 113259361976336)) (node (lf 88520954929301) (lf 846779546229620890) (lf 130307900334251) (lf 105564793733166)) (node (lf 35736342749213) (lf 15638012103) (lf 8121131113) (lf 835685)) (node (lf 3825541129) (lf 132505178595473) (lf 3391803) (lf 3825541129)))) (node (node (node (lf 13355835527) (lf 8633913990596238000266) (lf 16309248211) (lf 3162451)) (node (lf 114910844559501) (lf 7852171315) (lf 9298154428528259072156) (lf 138548666662936)) (node (lf 87421711769747) (lf 139100905971869) (lf 9298226494919463764140) (lf 113262180548666)) (node (lf 123705863954589) (lf 5436448843) (lf 139104597409980) (lf 123705863954589))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 14161600663) (lf 3391851)) (node (lf 14161191059) (lf 3691405335) (lf 1876195) (lf 102265185058846)) (node (lf 85837127663781805736280076) (lf 12953559217) (lf 7852679219) (lf 136352327729216)) (node (lf 319523) (lf 1504245711217672206) (lf 3522833) (lf 319523))) (node (node (lf 17043571204107) (lf 62126769446959) (lf 121510733373595) (lf 3416479)) (node (lf 30238650343447) (lf 136902151184537) (lf 136905372803241) (lf 12886237248)) (node (lf 10551681742394114621454) (lf 125358554317000) (lf 139104933028053) (lf 14630568026)) (node (lf 1482925) (lf 62128917192777) (lf 3309867) (lf 1482925))) (node (node (lf 113810124972175) (lf 132503030800529) (lf 139103053766869) (lf 9664512016)) (node (lf 101715094462601) (lf 68723839311931) (lf 129758144315562) (lf 12482723894)) (node (lf 53328528793625) (lf 15638012041) (lf 136905641238713) (lf 16108003440)) (node (lf 15637815465) (lf 132506252353737) (lf 3375425) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be23cac41f0881 0x1bda37cc67b04c2 0x19d237bc26104d6 0x19be37b866f04be) (w 0x172237bc3d50771 0x1e5e2ff85c98cca 0x19942ff479982c2 0x1e763cb833a8f37)) (q (w 0x22a3cfc11b02c1 0xfac1e447a18082 0x181a3d2c0810f47 0x1e9e19e86078b72) (w 0x173c19e85b70c09 0x1eae33285e08f53 0x17d23d6c5c90c5d 0xf8c33f45f58cca))) (q (q (w 0x1e6c2f047af8f12 0x1ece1c784608f63 0xf2a3dac41f08c1 0x199432247b7803a) (w 0xfac1f8835e8f73 0x17462dc85d08f77 0xcf23dec54109f5 0x192c2e647bf84be)) (q (w 0x3ac22447c18bca 0x1f1608d81628f87 0x15b438747c7830a 0x15cc3c647c98ad6) (w 0x9123c6c7c90e2e 0x60433d47c9841a 0xa5c00847cb830a 0x195c2f547cd8392)))) (q (q (q (w 0x74414785d30bd7 0x1f4617f83368f9f 0xd7a3e9c3750891 0x1f040b147d587d2) (w 0x1f6615382988faf 0x1f6e11782330b3d 0x14ca3eec5f50bfd 0x15542a547df8a16)) (q (w 0xcec3cb81648fc3 0x1d04185872c8fc7 0xc74189871a8fcb 0xfcc25947e58fca) (w 0x16ac31084528fcf 0x16ae074810488a7 0x1814310c6350c65 0xcec3f5c4a70fd3))) (q (q (w 0x186632586188fdb 0x186a3f7c3ff0965 0x129a2f3c5e70c6a 0x57e0af861b8f5a) (w 0x1fc632e865f0c01 0x18bc3f9c6650c45 0x1fde2db85f88feb 0x172c3fcc65f0bed)) (q (w 0x1fde3fb86288ff7 0x196a371c6e30021 0x1bcc00847fd8fe6 0x1b7e36f80108de7) (w 0x42372c6e50021 0xfb41af46db8db6 0x12c4259848d0912 0x1234244835e8fff))))) (q (q (q (q (w 0x20063f4833a891b 0x91c2f2c5b50bc9 0x178412348038c06 0xf9c1af45e18b76) (w 0x17c633285f0900b 0x1672403c28905d1 0x193a404c4c3098a 0x1c12405c52b0b72)) (q (w 0x42406c7570ada 0x16e42f446d78dae 0x120e241835e901f 0x42a32ec65f0cb9) (w 0x16dc2e7481185be 0x1ccc16487728b6f 0x13142cf45cf8e12 0x15b436848138986))) (q (q (w 0x16cc2ed48158d7a 0x15542c245b383a2 0x205e19786fe8bb7 0x1cfa10cc21909fd) (w 0x1dca40cc7010ada 0x15223b9c7090ada 0x200c19d481b8aaa 0x18563328614903b)) (q (w 0x197c312481f8c5e 0x208e1b183ca9043 0x1732412c5550b01 0x114c30648278c32) (w 0x10c045445386a2 0x1182306c3cb078a 0xbf435c48298722 0x1ea40b2482b85fe)))) (q (q (q (w 0x1b863708010905b 0x20be25f84c50a8d 0x20c612387c102c9 0x1c9c365810f0d65) (w 0x130426285829067 0x20de2da8648906b 0x1abc3ba846f0eb5 0x8bc11d84fe8eeb)) (q (w 0x130c1d88520845f 0x1996332863c9073 0x20ee181820d05d5 0xcf241ec25d0679) (w 0x104050483f9006 0x1ee431e403b8076 0xa0a31ec4ef0a4e 0x1fc419c47b983f6))) (q (q (w 0x210e332865a9083 0xba2422c4c30a3d 0x1692423c3390fba 0xc2e988498cae) (w 0x824107884b83a2 0x213e1298536909b 0xcea428c20d0491 0xa429c2450f62)) (q (w 0x191a2d2c5a70b4a 0x841e545a78cba 0x17dc32f85e290ab 0x215e21984a08bef) (w 0x1a7616382c90d39 0xd7a42cc7dd05d5 0x16e42fd485b87de 0x17ee28285948b73)))))) (q (q (q (q (q (w 0x140a42ec5f50cb5 0x180a42fc0410086 0x16722dac6490b6a 0x11fc24146498a16) (w 0x218610684f08907 0x187a31fc65f0c7d 0x184a30fc60b0cae 0xd441c3860b0cae)) (q (w 0x184e1f984ac870f 0x1a0a32bc38f08cd 0x97c37ec6fd04ba 0x19bc37e48638482) (w 0x219628385948dfb 0x1cfa421c8430b29 0xd8c22442cb8596 0x12b41e084488e7f))) (q (q (w 0x1cfc222835f0866 0x219e20f84668783 0xf22434c5070a51 0x11e41af486b807e) (w 0x21be1b183c490db 0x1392438c3a908c5 0x1396299853703fe 0x213a439c3690895)) (q (w 0x10cc1af484f8a0a 0x1624158856490eb 0x11dc43645658b02 0x21b60b484b288ef) (w 0x162243bc1690961 0xb8a43cc2c509a6 0x80c271487b854e 0x201243ec5810b0a)))) (q (q (q (w 0x202c2f4480587da 0x1a3634680108bd3 0x16ee2dd865b0b29 0xd4400188490c15) (w 0xa2c146884a8c17 0x74e0e980108517 0x12c2146c3ff06bd 0x12da405c4b3075e)) (q (w 0x200425244b7897e 0x126c1ac849c9003 0x127620f84628937 0x1112424c6350c99) (w 0x10e42a3487f883e 0x220e20d84631103 0x1602442c38f0789 0x80c2c2488789c2))) (q (q (w 0x19433842038b02 0x1292445c6f51113 0x21c423347ad8f5a 0x197e32f85ca90e3) (w 0x60417487fb02c5 0x11c1cc488d85fe 0xce21ccc46308c2 0x6c4205488f8612)) (q (w 0xd641aa84ad0962 0x147e1da851e9123 0x16ee22b85bb0c45 0x1892449c50709d9) (w 0x116c3cf86258cbe 0xfe4146465f8236 0xe0c088845a851b 0x14cc11c851e87f3))))) (q (q (q (q (w 0x192c313451f8a72 0x43c0b046418c82 0x199c0ba86888c97 0x29c00c802e912b) (w 0x11ac22d40198156 0x21ae023886a912f 0x18ca44cc07f0795 0x207c1dc46339092)) (q (w 0x184630883509093 0x1bee37d85730de9 0x111244dc52d0b01 0xf1244ec4410042) (w 0xf3244fc3c9003e 0x21ce4398369003a 0x1102450c30305d1 0x14a2451c89d06d6))) (q (q (w 0xec425648a587aa 0x169c2c748a7876a 0x15542ce48a98a4a 0x22b608d82ec9157) (w 0xd42457c11b08b5 0xaac2b3460f8c1e 0x129a458c5470a9e 0x207e03383bb103e)) (q (w 0x18a21a8c61f06a1 0x4c4233461f8c6a 0x188e3cd86228c53 0x167221ec0d30879) (w 0x1241cb447f88fe 0x58a3cdc4fd09f6 0xb1c19e48b380ce 0x12de0e584b6916b)))) (q (q (q (w 0x87a10ec1c70439 0x7140f7421f838e 0x7be0e48298838b 0x147214cc4c50acd) (w 0x1304271451d8986 0x1486261852089c7 0x1bf22b3c1c90fb1 0x70410946fd866a)) (q (w 0x8560e082148427 0x154a26dc4b909b5 0x70c1484553897a 0xa3e0e1828e8523) (w 0x1052284c4bb0a11 0x6e44084415869e 0x1f3e0e187ce8fb3 0x2132408c48b1121))) (q (q (w 0x16bc001484d8382 0x16c62d880028b5f 0xa2d4c5a90005 0x174c0e840038b5a) (w 0x174e2ea81d08b5b 0x7422eac5d703a1 0x18d42e241d18bb2 0x16fe30485be8b8b)) (q (w 0x16a22e3c6090b8d 0x19642e945a98cb2 0xe32a80028ba7 0x16ba2eac6550ba9) (w 0x18b430745af8c5a 0x17662fe85ee8baf 0x422d8c5fd0b61 0x72c00841d783ae))))))) (q (q (q (q (q (q (w 0x71e0e380108397 0x420e4c1c90021 0x1aec00841d583aa 0x17f637480108bdf) (w 0x42304c6ef0021 0x1a8c008460f8dda 0x18d637880108c5b 0x792008c66d0021)) (q (w 0x340f240098012 0x3e00781e4801b 0x22820f2c8210c2d 0x30c2224655822a) (w 0x3400481c88cb3 0x1a8e1d483c88cdb 0x139235dc3b50a6d 0x18940b146e98a2e))) (q (q (w 0x1bbe21988808ddb 0x1bc62a484350a9d 0xf2c1e280430735 0x14e411c88449103) (w 0xc1c2d948918a66 0x16543fe845a9143 0x22de181846f022a 0x14a245cc46f07f1)) (q (w 0x12d42a748bb906e 0x169e2d38590896b 0xa2445ec4130a95 0xa2420984b4917f) (w 0x230642e82ea896b 0x11e425683a70f69 0x230e32e859288f3 0x1162462c6070671)))) (q (q (q (w 0x230c2e548c78ffa 0xe0c2dd48c38606 0x141429b45bb8a0e 0x164a464c2530b2a) (w 0x232e08a88c7918e 0xce2466c619077d 0x8cc29048cf8f2e 0x234e06c844891a3)) (q (w 0x142628485d70c85 0x19742c8422b8456 0x23562af859c8c87 0x161246bc4130889) (w 0x236e16288d98aa2 0xcf446ec5b50a55 0x444237845891bf 0xad615a85a291c3))) (q (q (w 0x5640ab80bd01a9 0x112e00f844a817b 0x1052471c3a909f5 0x3a4222435186a2) (w 0x124c24a835e882b 0x239e209845691cb 0x10f62ad84190879 0x109a474c1970671)) (q (w 0x109e2248441018a 0x23ae1bb83750a65 0x5ba476c0e90891 0x10642a348ef81d2) (w 0xc5400648f18ab6 0xce43f484a491e7 0x4a6094886691eb 0x582475c8eb0881))))) (q (q (q (q (w 0x142c47548f78c36 0x109e1ba842691d7 0x208447048f986aa 0x2ec06b48fb8b96) (w 0xd7a47ec1090216 0x2342240c4850902 0x121627d8503076a 0x84e2ea85dd0425)) (q (w 0x15922eac4dd06bd 0x14ca2b2c35509ba 0x236c19c45dd8a1a 0x1622468c2ff0b26) (w 0xbfc19c48db85be 0x240617f833a91ff 0x2002481c22d0505 0xa342ee480185fe))) (q (q (w 0x210642085928bbb 0x129a482c4250a9d 0xbcc0f749078c66 0x582179c2a7018e) (w 0xddc451490981be 0x24361d7835e9217 0x243e2ac82930a95 0x1262488c4131145)) (q (w 0x1554455859f0626 0x245628c859e9227 0x245e1af85171155 0x87248cc38906bd) (w 0x1edc224491b8466 0x157c43e47b786d2 0x10d41af491d86aa 0x2486289859e923f)))) (q (q (q (w 0xd7a491c37b0b01 0x119246ac48311aa 0x1041e449258902 0x24a61aa8498924f) (w 0xf22495c29d0f9d 0x19442a9492d8702 0xa9421685d78bae 0x19461bb83c4854b)) (q (w 0x151a497c3930791 0x24ce20c89318aae 0xa962ca82a50b1d 0x4be212812f08cd) (w 0x14ca212c3890f45 0xfa442d47a38756 0x24d626e889090b7 0x21ba49bc35f07de))) (q (q (w 0x108c222486f87de 0x1e9e3d386369273 0x7ba49dc1fb0a71 0x1e8c448493d8552) (w 0x98c13387ce8f47 0x21d61d48874927f 0x16224a0c2890a91 0x18cc295494385c2)) (q (w 0xd961b283ca928b 0x251e1b184230881 0x12b24a4c0e50209 0x1edc306494b900a) (w 0x1fdc175494d86c6 0x253e1b184408fef 0x15842c24951883e 0x255621988a292a7)))))) (q (q (q (q (q (w 0x16821a1c3430b11 0xeb402d49578aba 0xeb608a845880b7 0x1b5a400c46b1001) (w 0x13fc388411f823e 0x256e283871092b3 0x1a3a168c2d10e2d 0x1fac480495d81d2)) (q (w 0x11444ae495f88d6 0xc0c2ca495d8e2e 0x258e1b4844892c3 0x21a208fc121023d) (w 0xa8c2c949658b6a 0x2402151c3050672 0x16ba42cc2ff10b2 0xd7a4b3c1170232))) (q (q (w 0x12b44b4c48f0916 0xbec166833892d7 0x1e961c487a485f7 0x1c34007800d0dad) (w 0xcc435e496d8012 0x66412e895e92df 0x25ce04283cc92e3 0x115a4bac3a70735)) (q (w 0x1c344b647f58fea 0x25de18c831512db 0x2ac102837f0031 0x8d411c85a292f3) (w 0x7e60fc81c492f7 0x25f603e80790dad 0x241636b87cd1209 0x25fe14985590a91)))) (q (q (q (w 0x20ea4c0c2350a6d 0x21ac36b4983822a 0xb6c4b649858182 0x4440b1498785aa) (w 0x20ec42e88649313 0x1f41e5485d8606 0x17a4123407d86d2 0xf1443787d48bd3)) (q (w 0x262e1d384088fab 0x24324c6c0c30391 0x243623384650866 0x151c4c7c2ab03dd) (w 0x25d41e549918a9e 0x264e20f854e92eb 0x107c2a382ab0a9d 0x896112884a8557))) (q (q (w 0x107c15581ef0a9d 0x9ac4b28900932b 0xbf40c6833a92cb 0x17de2fb82e6932f) (w 0x246e281891b09f5 0x79e0f681e71095 0x16842cf83b50931 0x15442d3852683db)) (q (w 0x169e2c4858509a6 0x1042425c8350f05 0xf341e48363075e 0x22d612f88b49333) (w 0x11223d8c7b10485 0xd24171499b86ee 0xd262c28203055a 0x24024cec0cb0889))))) (q (q (q (q (w 0xf3c496499f84ba 0x26860f5876a925b 0x12cc4d1c48b1009 0x44c066813c934b) (w 0x44e26e8532819b 0x19b428983110b3d 0x16042b382a70982 0x151c06585850406)) (q (w 0x140a4d3c5550a92 0x19aa4d4c4fd0756 0x19da4d5c06900e6 0x26ae4d586c300ca) (w 0x14ac1f183d50ced 0x26be1ec852a935b 0x19d24d0c9a10e11 0x26c639986c10306))) (q (q (w 0x20b24d9c41f0a8d 0x143c27e49b581be 0x26a4499835e936f 0xa9c3368567042e) (w 0x160426082030b0a 0x26e62a485470196 0x5c405587cb1361 0x1ccc33789ac9377)) (q (w 0x1bf441649ad8e76 0x5942e68837135a 0x15cc36546fd9376 0x26ac37e89ad8d7a) (w 0x12cc055894d0df6 0x266c17180d901fa 0xb14197832d064e 0x26e41bd837f09a6)))) (q (q (q (w 0x26dc27e823d0472 0xa9c3368567042e 0x160426082030b0a 0x1bf62a485470196) (w 0x149c1ea825f0e5d 0xdec2c3494d8a4a 0x1cbc03986c0936f 0x3400486089373)) (q (w 0x7941dd46098f02 0x2400685ee83cb 0x26ee364800f0d92 0x24006800f0dbd) (w 0xec442249bd8e6a 0x1d524dfc5350a72 0x1ae24e0c3d707c6 0x1a524e1c46b08da))) (q (q (w 0x14e24e2c76508a2 0x18541dd49c7851a 0x272e1c183b89393 0x189a4e6c3830775) (w 0x233622b8361119a 0x273e16b82dd0011 0x270c35684750ecd 0x12c4405849e9387)) (q (w 0x27462aa859e9017 0x17ea4e9c5571009 0xed428e45fb8cba 0x22f62a888bc8a3b) (w 0x27561a98355093d 0x16823bac9c30ee9 0x3c228ec59f0a3a 0xd7a4e1c445113a)))))))) (q (q (q (q (q (q (q (w 0x101a1fdc3fb0802 0x275e1d8837b0a5a 0xebc24684830931 0x12ca4ecc43911ca) (w 0x103a4edc171079e 0x1022206c40d06a6 0x7ec29a440f86b2 0x277e1ea84a693bb)) (q (w 0x278615882a70a91 0x19224f1c1bb0965 0x168a15ac50b056a 0x26024ecc59f13b2) (w 0x7ec29d49818a32 0x279614684ac8a77 0x116a4f3c55f0405 0x100c1af49e98706))) (q (q (w 0x91401a82ea8807 0x27ae10687ab0bea 0x18aa4f6c0cb03dd 0xe3c1e449ef901e) (w 0xfd404083c893e3 0x27d6209854e93e7 0x1102064c0c90889 0xdf4016490b9216)) (q (w 0x9f413b89ba805b 0xfcc20289aa93ef 0x151c061898e93f3 0x263e3788419088a) (w 0x27ee16e82d71375 0x24224fec4df137d 0xddc2c4490982e6 0x66436349ff8882)))) (q (q (q (w 0x25b23e5c7cb0cd6 0x1c12500c27d04ee 0x1c12501c71307aa 0x1bd4039888b07d6) (w 0x81c106895887d7 0x14ac327880f048a 0xfac1e783a70762 0x9d420849598dea)) (q (w 0x10e42b184b112da 0x14c4389895906be 0xd14129870d06f6 0x1bfc19586bd0652) (w 0x7fc2698585064e 0x1a92208c3410b12 0x58c086810f02ae 0x8dc295864f0ba2))) (q (q (w 0x19c4143818307c6 0x8de38982531116 0x15644acc56f0e29 0x14aa502c70f12da) (w 0xf8c2348907920e 0x9d433882370306 0xcfc1298713140a 0x1bfc19586bd0652)) (q (w 0x7fc2698585064e 0x12cc38483410b12 0xd7a11bc3450822 0x8dc50084dd0ac6) (w 0xd042c485850e1a 0x15644ac870e846f 0xd4c271433f9402 0x162419f81ff046e))))) (q (q (q (q (w 0x25b211bc3410b0a 0x1e3219fc27504f6 0x3440854237846e 0x104603987048683) (w 0x1af40c184b10e11 0x5424acc32b0ac7 0xd0408282ad02d6 0x39c36b434181a2)) (q (w 0xf402d40e381c6 0x1f2e3e589b080b7 0x19b223fc55b08fd 0xd5c2b2466d801e) (w 0x20be41788b08acb 0x24721a7c34f06a1 0x12f42eb435186ba 0x22c60ec89fc8baf))) (q (q (w 0x79a1a0c19b0681 0x124c21e41e7837e 0xc2de8074887b 0x1bc414c854880eb) (w 0x112e00e844a8533 0x21022dec3fb095d 0x8c0fc46f18612 0x247631084a48047)) (q (w 0x26c63ac83d70d0d 0xe5a4fec383116d 0x130c3cd4a01874e 0x13042618534940b) (w 0x28260c586a8940f 0x282e33d83d90e95 0x21e04380850bdd 0x13f627e89a90a41)))) (q (q (q (w 0x24006800f0c69 0x1ff42c946358f06 0xba506c8e10f07 0x3c0e5402f86fe) (w 0x283e25f8009001a 0x1946271837b0ca1 0x16c2508c41f1139 0xe543144a1381ba)) (q (w 0x285e2af8584942b 0x164a50cc37b0b11 0x219a45ec459117a 0x1612022c0450092) (w 0x3c3464a1b85c6 0x1a640048699001a 0x3c00481c68d33 0x3400486e0943b))) (q (q (w 0x14d2370c74f001e 0x162250fc5830b2e 0x276429b4a2189be 0x288e2af835f0a2e) (w 0x167c28b8a1706bd 0x212c2c484dd1446 0x14bc2c145178aea 0x43c356452f8b3e)) (q (w 0x28960b187c51447 0x8da297c52f0a2d 0x158400786090ae2 0x288429784c50aaa) (w 0x182228bc51704ee 0x283c336881b0ae2 0x15d4425852f801e 0x25b428b83170636)))))) (q (q (q (q (q (w 0x212e28b83170636 0xba4106810f0d69 0x28942e587f905ce 0x160e2aa85829443) (w 0x287a511c11b1445 0x145c425827d09be 0x212e24684b08a2f 0x25b250fc3830cbd)) (q (w 0x289e28c852f8a5e 0x145c16e82d70986 0x28ae2b985fc9453 0x145c16b82dd12da) (w 0xb742b9896c945b 0x243bc851705ae 0x145c16e82d7145a 0x28be2b98778945b))) (q (q (w 0xb744b68a2d001a 0x14d2516c51705ae 0x28b400784c1068e 0x145c16b82dd1452) (w 0x28b400784c50b3e 0x145c16e82d71452 0xd7c219889c868f 0x14d42bf89148b3f)) (q (w 0xd1c18d82770a2e 0x15cc3c543479452 0x1bfc10687108a2f 0x3c00486e48a6b) (w 0x46c350478b801a 0x4443534915822a 0x5ec0bf867a9453 0x9143e087c4945b)))) (q (q (q (w 0x28ce00680109463 0x17f23c5c7690f15 0x1de4006800f0012 0x18260078608946b) (w 0x28c251bc1eb1061 0x8340c18a3980ca 0x28f61bb87949477 0x242a51fc3750f29)) (q (w 0x152c06181c90722 0x28f41af84391422 0x118c438887f10ce 0x97c19d4a41883e) (w 0xb1c0be83389487 0x132c0f984da948b 0x291e039883083e7 0x5540a88057092d))) (q (q (w 0x974032882c9493 0x154c2ec86529497 0x16022ecc29f051e 0x1cea526c4c50982) (w 0x1e1a431c8630cde 0x91c3e4871103d6 0x293e0fd82848f93 0x29c05181fd0509)) (q (w 0xc242378a0c83fb 0x29460d184b2941b 0x29a3fbc7f708b5 0x58a529c23d0472) (w 0x295e08d8a5580ca 0x228251cc20d1471 0x11c430848a1860a 0x15444a04a5988e6))))) (q (q (q (q (w 0x17de2fb82429283 0xf7c29283730951 0x11c41ea838686e7 0x21a41b9846b08e6) (w 0x197441b862110ca 0xcec30086030c0a 0x1340a843738a0e 0x296e23584a6870f)) (q (w 0x247252ec38f113d 0x164c42086610afa 0x15ec2bc88f48afb 0x213c19d45798afa) (w 0xe2427f457b8b2a 0x12ca427c50d0afb 0x5c442048f587ea 0x12c424583fa923b))) (q (q (w 0x9ac4d74a5f8966 0x1654275845a94c3 0x104c2a888c694c7 0x197441088bc918f) (w 0xbac3fd8166917b 0x156416b858494cb 0x296e1f18a5a94cf 0xcea534c3fb0965)) (q (w 0xdbc3054a6b84a6 0xcc21880af002a 0x129425385930746 0x4fc09e816302c2) (w 0x17142db86210cb6 0x11d417485f90bea 0x23da019c303021e 0x271a09ec11b08d6)))) (q (q (q (w 0x15542d0413f89ba 0x10c615b82e88747 0xaf4173460b8672 0xaf63d585f50486) (w 0x1f4415b82b90bed 0xaf617f82bd0bfe 0x16ba2fbc55f10b5 0x14da035c06f00d6)) (q (w 0x1f0412247d18a16 0x11ac08d88bc8f83 0x22ba536c11b100e 0x8e427f48af8706) (w 0xdcc2784a6f845a 0x1994106850713d6 0xbfc12f833b0bfe 0x14e428d85d486e7))) (q (q (w 0xff420145d58a6e 0xb9a201c5d507fb 0xa7c28489eb841a 0xe8421685d7039e) (w 0x17d432e85950b26 0x20042ff860106de 0x11ac17f833b12be 0xa7e02a80a6839f)) (q (w 0x2182284c0730f89 0x132c12348018706 0x29c60db84b090c3 0x295a539c05502b1) (w 0x172a3d6c46b0f5a 0x137c3894a75917a 0x11ac2c94a7792da 0x29ee03287e294f3))))))) (q (q (q (q (q (q (w 0x161228ac51509fd 0xc243554a7d8a82 0x150c2a286fc94ff 0x145610b85148a87) (w 0x1a0a2a2c25d14f5 0x1a0e4e0867707aa 0x1d224e0c06f12cd 0x1294254846b07ae)) (q (w 0x137c13f853894f7 0x104435e4a8187ee 0x1a74168868e8823 0x1a74165869085a3) (w 0x1a7603981648597 0x161250ec00d1439 0x15f2541c56105b2 0xc343c545118a22))) (q (q (w 0x9fc336457d8622 0x1e043044a8584f2 0x97403488528c13 0x1a1416486708f03) (w 0x2a1e45d85cc90a7 0x277a452c25f1149 0x277a544c8a50c66 0x19e24a2c3d5128a)) (q (w 0x1efa545c68708d6 0x111a3f4c9df0fd2 0x17444c4444786d6 0x1c641eb8970951b) (w 0x45435549718ce2 0x7dc2d64a8f8e92 0xe8411541f78b4a 0xa7a115c58f0b26)))) (q (q (q (w 0x1540ab429f84f2 0x1400381349523 0x240078a32826b 0x1400381369467) (w 0x2a4e08d86fe826f 0x55254ac3211521 0x291a0aac0d1063e 0x178254bc2b90576)) (q (w 0x3822f0c5ff0582 0x17fc3054a998b82 0x182e2e585c90ff2 0x2a6e289832113a1) (w 0x28a083c0d1020d 0x170c08e4a9d809a 0x1c4a001c0b70006 0x15642c240b793be))) (q (q (w 0x1d522e1c2d9023b 0x1d5a3aac7530a0e 0x18d254fc7050592 0x42a164c96d0592) (w 0x3c316463581a6 0x183a316c00d0012 0x260068009001e 0x32e2a480cb0acd)) (q (w 0x1f94354460f8a8e 0x2a86188866c8fcb 0x22b2551c1790d51 0x11b41fc48ad841a) (w 0x1ff63fe858e87f3 0x7fc552c22d1439 0x15c42b7870e954f 0x2aa428b87149553))))) (q (q (q (q (w 0x1c56546862a8a2f 0x1a021fcc3f902f2 0x2a3639486cd14ae 0x2aae18d8317141d) (w 0x1d963b2856d0e0d 0x2ab60ef83170a39 0x14da38ac7151171 0x15b439545fb8bf6)) (q (w 0x2a343b0472b8dfe 0x1eb60c187ac9173 0x2a360c2817f0d21 0x2abe0c281970d15) (w 0x2ac634785730d35 0x1d5a004c77f0011 0x199a3abc69308a2 0x1d5c1eb868508a2))) (q (q (w 0x28ca342c4a5094e 0x11443c947578cfa 0x11ac4d844518d3e 0x114234fc4a9094a) (w 0x114634f868508d6 0x1a7e0c181950d15 0x1a7c335817f0ccd 0x1d643aa85948d3f)) (q (w 0x55c21d80d48eff 0x9d41a6479382a2 0x19b440d4275835e 0x8f41cb85009363) (w 0x29ea118c23100b2 0x11445458767138a 0xea402544518d0a 0x9d618c82748a03)))) (q (q (q (w 0x23ca342c3af092d 0x8343c848f38632 0xf5c4e449c58e5a 0xc6c49049c98c5e) (w 0x248611c82868637 0x23ce0d588f30699 0xef2046c08d014d 0x203c30a8247099e)) (q (w 0x26bc519c64f0c8a 0xe5409449af84c2 0x192c3cf86ac8253 0x1f5e3eb824494f7) (w 0xba316c6b10c59 0x224043402f840a 0x2261208862810f 0x1772431c4c11481))) (q (q (w 0xd5409f45dd86b6 0x29060d48a5e827f 0x292a2a2c1810a89 0x5e40194a4b8302) (w 0x70e0e1828a8067 0x100a145c1e10ba9 0xeea201c27903c2 0xd5420745d587ae)) (q (w 0x2a2e1198a1c881f 0x1ae2559c20d0fad 0x5ec3344ab5822a 0x2ae60ba8988956f) (w 0x1a1c3b386b900ca 0x22543454abb8da6 0x22540b98ab6912b 0x1acc08a875e956f)))))) (q (q (q (q (q (w 0x12cc016810a957b 0x234e1b088d2805b 0xf2255fc7f311c1 0xeb2126c4ff049a) (w 0x17d43f982e9117e 0x27e64fc84b2917f 0x1a9c33980651311 0x61c33549898e42)) (q (w 0x225655b88950d42 0x2ade365864b0d65 0x71a4c4c9890d7d 0x71c27e4ac18182) (w 0x2a3455786c089fb 0x2b0e0ca8674955f 0xe1a562c4390a95 0x1ec419d4ac78352))) (q (q (w 0x2b2603c892e8f63 0x1b02561cac30d21 0x10642a54aa39546 0x2b360d481509597) (w 0x2a8c0c881850d41 0x1cdc0c286ca9547 0x2b4601480a2959f 0x249a569c1a9014d)) (q (w 0x1ba41af40498092 0x11ac17f85788dd3 0xd6c1d584e48af3 0x220644083c506a6) (w 0x199e0cc81970ccd 0x1a72493c3f71591 0xa244fa4ad581b2 0x2b2e2ad8aca93eb)))) (q (q (q (w 0x21f256bc0430795 0x10642224ad98aae 0x118256ec80515b7 0x1fc4480438d871a) (w 0x1304261853295bf 0x2b8e1bb836a95c3 0x200e3df825f1005 0xe62497c083125d)) (q (w 0x105c402438d871a 0x105e1b1848c8733 0x6b407e85db13a9 0x1bfc1ec896495cb) (w 0x1c6438287110ce2 0x5c425949658e26 0x24e6076893895cf 0x13f60e581d509f9))) (q (q (w 0x160416285511081 0x21ec2a44ae98b12 0x20d2575c5850406 0x2bb60f181dd05c6) (w 0x1c143388a610e25 0x1ec60f587b095df 0x228a578c1a30961 0x25a42584af38832)) (q (w 0x2bde1ba844095eb 0x11da57cc5b5066d 0x7bc14c4afb947e 0x2bf621984148533) (w 0x41408482af01ad 0x2bfe285879a81af 0x1c4a165c2cb0e01 0x1c6438886a510ba))))) (q (q (q (q (w 0x2ad655a87669603 0x26e439b8a370e01 0x7422449b98d82 0x14243a9401f803e) (w 0x17fc10685c90ec2 0x27f251bc33b10b2 0x1cbc3a089fd8a0e 0x1cec35487310e72)) (q (w 0x1ab44f486b48e77 0x208417583030d56 0x288c53d85cb0ff2 0x1a844fe86ce9607) (w 0x27f636286c30d9a 0x172c32e882b0af5 0x19a22bdc5c90bfe 0x1162582c18102ee))) (q (q (w 0x1e7c3128b078236 0x104c40a87651613 0x266c26e844101b2 0x2b8428f896906ee) (w 0x1d9623481710956 0xe0c03381e513d1 0x1b243bd867d0236 0xa34202875d0e9e)) (q (w 0x1d9425941e5879e 0x1d76245846903ca 0xa3428f84dd0e55 0x1c9639289690916) (w 0x181431084510ee5 0x17ec30044519202 0xb44228833904a6 0x1cda228c81905fe)))) (q (q (q (w 0x1dce38087658ae6 0x115c31586071202 0xf5c4af477b8706 0x2c2e3b687390d02) (w 0xaf2207c40f0d09 0x15cc3af4685841a 0x28ec33b4b0d8e0e 0x1d2c36187530e92)) (q (w 0x1a5c51686c69477 0x15cc3c3469f8d3e 0x66439847878e22 0x6643404a2d8cf2) (w 0x1bec1398674961f 0x1aa436089831166 0x260e48a82531202 0x22cc37d82730cf1))) (q (q (w 0x288c17f857b146e 0x94c36287670e62 0xe0c48a87f6946f 0x1a440b986c09623) (w 0x5f43444b138d52 0x45418187f6962b 0x1c0258cc383162f 0x65c3b94b1b8ae6)) (q (w 0x22bc3674b1d9562 0x15cc49f47638ec6 0x265c17d80cd0caa 0x18ac30385c70b72) (w 0x1a4c33b8413075a 0x68c0d288a30ea2 0x1aac579880b02e2 0x1d3429e846913aa))))))))) (q (q (q (q (q (q (q (q (w 0x3363ac82ff0e92 0x171e4b4819f0fdd 0x19de38285730ea1 0x171c19580cd0e5d) (w 0x1e0433440cd8e9e 0xbfc1c1820d162e 0x12cc20286788cd3 0xeb4311899e8e9f)) (q (w 0x188e33486b50d02 0x1ce4354820d1631 0xbfc3c046238c46 0x1d843988679041a) (w 0x69445184130c46 0x11a4579880b02e2 0x275419886fb019a 0xe0c41587f68c47))) (q (q (w 0x1d9c3a08ab5138a 0x33423486230f22 0x33617283310df6 0x13042028283137d) (w 0x171c25981dd03c2 0xcac19880cd033e 0x14dc26f8902819b 0xea42ee84e509fe)) (q (w 0x12ac0d2835b114e 0x228c219880b093e 0x1306195833113aa 0x78c25f8a4d0531) (w 0x24e406684c10b8e 0x154445f40cd85ca 0xc0c47f88410bfe 0x15444888a0c83c7)))) (q (q (q (w 0x78c1628a9f0b0a 0x5c44fc41e382ee 0x111406c8b0314ca 0x17e430f83ad0826) (w 0xca437d883b041a 0x1d4c18181e30e5e 0x1d2436186ab151e 0x83458841e38eb2)) (q (w 0x14241448a748533 0x1ad403981771442 0xbfc48a82990d9a 0x1dec4598680875b) (w 0x104c1298273135a 0x229c451857b0a6e 0x794405849f02e2 0x78c1d686fb15e6))) (q (q (w 0x33448a846913aa 0x229c4c18536875b 0x794405849f02e2 0x181c2e885b915e6) (w 0xeb439c89e90c56 0x3344ea81e3122a 0x1fec51243ad88d2 0x15ee51180731076)) (q (w 0x127c51b88a70a6d 0x1ab40bb8af303ca 0x78c1d686c50e62 0x79623480cd13aa) (w 0x22e4284883b0d41 0x116431585d10b72 0x5c40dd88a30826 0xb9448a8af31016))))) (q (q (q (q (w 0x1bec23489d503c6 0xeb606681e50652 0x15ec0b881750e9d 0xeb436287610d5a) (w 0x78c0f283290df6 0x79623480cd13aa 0x9cc28f802304a1 0x3643438449080a)) (q (w 0x22cc10386fb00ba 0x2c4414c87c5143e 0x1b4c3c2882b02ee 0x27a431585d10d72) (w 0x278a011c4690f22 0xca437d8abb080a 0x18ac2e880230e82 0x1e443b38ab513d2))) (q (q (w 0x33423481e303ca 0x92c199402393aa 0xea427f8537068a 0x202c24f84ab114e) (w 0x275401188a30866 0x1e62011c0cd05ca 0xb8a0f1ca4501be 0x16042c4826f0ab2)) (q (w 0x25a43c684dd027e 0x79625581ad15c2 0x1fba137c4bf1409 0x123c137896903ca) (w 0xa6640388bc83cb 0x1d7417281e50665 0x1fbc0d98023019a 0x123c3ae826f12d2)))) (q (q (q (w 0x752011c0cd0046 0x21142cf8a5300ee 0x73a066c537076a 0xd5424b41e58af2) (w 0x94c56f426f86a6 0xed42a885370b26 0x10cc25b849715d6 0x11a40b48451088a)) (q (w 0x674207819b05fe 0x8343c043458936 0xd121d6c7610cf2 0xaf433843458046) (w 0xbfc585820d0f02 0x1414421880088a3 0x94c12e85370d02 0x103c1d682ff08a2))) (q (q (w 0x115a1d6c2ff08d2 0x8344f584f3096a 0x19943f985f50706 0x1db43a381e488a3) (w 0x19742c984bd08a2 0x14f448085ff0c02 0xaa41c344b585fe 0x152c0e5816b03de)) (q (w 0x10ec21c86ef088a 0xebc24b859f0866 0x9bc24d8a07019a 0x1a1438340cd9272) (w 0x33412984b50ec2 0x8c2918469075a 0xb9419886fb0cee 0x6642e7416b868a)))))) (q (q (q (q (q (w 0xb142a8858510a6 0x17fc32d83370b26 0xe1e587876c868b 0x114432d88c90689) (w 0xbfc234840f070e 0xb240748106868b 0xb142a8858505a2 0x17fc32d83370b26)) (q (w 0x41c2288786820f 0x334129827f04f2 0x8c24d8469068a 0xb9419886fb0cee) (w 0x41e0b5817105fe 0x33415ec2530579 0x1d84516820d0e0e 0x5ac0b881070eb6))) (q (q (w 0xb9419886fb0046 0x1a44e484a6820f 0x12dc4f0416b87ae 0x9e44de85590b0a) (w 0x126c0ce80cd04fe 0x5ac066c6751032 0xb9419886fb08d2 0x1cc439c83830e66)) (q (w 0x105441088e682d7 0x6542ea86910c2e 0xe0c0b580cd00d2 0x41c39887390e66) (w 0xb9423483310df6 0x19ea066c6770046 0x41e33386970326 0x1c2c38381e50e11)))) (q (q (q (w 0x81c12982bd0e06 0xed41d484ff0a6e 0x228c2198497075e 0x148c29e83310df6) (w 0x5ae066802304de 0x29dc38482d91639 0x81c53782bd0b0a 0x14dc29984e50a82)) (q (w 0xed41d484fb09fe 0x10cc24b835b075e 0x148c19886fb1146 0x5ac066802304de) (w 0x1e3a066c32b0ee6 0x3340b5c7190ae6 0x79631289e8819b 0x129c12985fb0c61))) (q (q (w 0x1b0c33583d712be 0x152a15ec2ff0d8e 0x10cc21c85b9100e 0xed42ca84970cc6) (w 0xa62164c4690a0a 0xa662ff86010bea 0xb2429b82531202 0x11a420782bd0236)) (q (w 0x172428442bd85fe 0x9cc48086fb0bfe 0x255424b434584a6 0xd1429b83af070f) (w 0xeb6011826f101a 0x1d2c3a68743039d 0x94c13983450df6 0x1f7447f41cf8a46))))) (q (q (q (q (w 0x161414482c505d2 0x125c21984390a96 0x15d40e78537075e 0x26b408d82c9075a) (w 0x8c066853d057a 0x3344d641cf85fe 0x1dac2b98708857b 0x73c15e81850593)) (q (w 0x186c45941cf8046 0x208458342bd87ae 0x142445185cb0826 0x73c3b943458df6) (w 0xebc35d41cf961a 0x472207c387075b 0x114613b89f713f6 0x12dc3778497075a))) (q (q (w 0x73c0668023102a 0x12f619486fa896b 0x13ce1d783b509c9 0x18ac2e885090979) (w 0x11a43a5876d13d2 0x28ec37d453d8236 0xeb4129828104e2 0x1bec0398ab28af3)) (q (w 0x94c14082710d02 0x14f42bc82bd075a 0x8da138c11b08d2 0xeb4140867f0ae6) (w 0x60c25b86ef092e 0x15e62b98a348a7b 0x125c138853d0591 0x8c25a84b70dde)))) (q (q (q (w 0xe1a138c1cf019a 0x1b24011826f09e6 0x11442074387819a 0x73c066826f070e) (w 0x8c16440cd8046 0x11a41948344870f 0x16141da87bc868b 0x10cc43a82df092e)) (q (w 0xd140bf88a31562 0x1e3452683870cee 0x9c40e7826f019a 0x47450740238046) (w 0x13ec13e82770696 0x111a066c3b5075a 0x2c32003c0070186 0x159a011c16b0046))) (q (q (w 0x10e42a58585000e 0xbfc3bf40078866 0x25042c9411d8e5e 0x18c44ef41cf85d2) (w 0x9f621181ee84e3 0x21f40cf89230965 0xdec57388fe868b 0x1504242434b858a)) (q (w 0x25941638840870f 0x68c0d285511562 0x1cec405887d02e2 0x2934172846913aa) (w 0x115c1c187868347 0x15442c9865b0fe6 0x264420981a3068a 0x8c23484b70dde))))))) (q (q (q (q (q (q (w 0x1e3452689390cee 0x21d41c341a385ca 0x8c4ea88a310fa 0x103e0d1878d149a) (w 0xe1e22b8381070d 0x110432d84130fe6 0x12cc2a883750b26 0x103c4b4819f068a)) (q (w 0x293401184690346 0xbfc3b941a38f1a 0x2c1a0d1c1a3068b 0x21f420985510f06) (w 0x11a44ea89fd1146 0x27d4583440f949a 0x46c2dc87f305d2 0x47436186630cb6))) (q (q (w 0x16e432d81ce823b 0x46c0e7c62b0fe6 0x159a223c6cf0ec6 0x27fc2a784518186) (w 0x16ec22344b5888a 0x46c0e78b06888f 0x12d420984470d9a 0x12dc2078969023a)) (q (w 0x293401182e508d2 0x283208ec1a30f1a 0x228c43e84130aa2 0x73e52689d50d56) (w 0xd2e2c2834b0b01 0x3641ba8ae70f3d 0x2c1c20984450882 0x198c32d85d10fe6)))) (q (q (q (w 0xd2c207c5510b26 0x46c14c81cf12d2 0x8c234872f0d86 0x73e0d1878d149a) (w 0x245445188c710f9 0x111e526846913aa 0x6c43678a610cd5 0xa6425988370236)) (q (w 0xd2c269837b0c06 0x247425942998b02 0x11044ff8375058a 0xd2c20983868697) (w 0x15442c9865b0fe6 0x29344b484690532 0x12cc0b88b088533 0x242c1bd80d90826))) (q (q (w 0x103c2c0434b9336 0x25a414c86c10696 0x11a408e81cf088e 0x68c3c68a4d0046) (w 0x141c3fe89e8823b 0x4761a2811c8347 0x115c1c184850f0d 0x15042c9865b0fe6)) (q (w 0x21f420984690aa2 0xea41ad878d0046 0x19dc4518433092e 0x4761a2811d04de) (w 0x202a0e7ca4d10f9 0x47214cc9d5000e 0x1fe453643458656 0x9f21c3c5cb0697))))) (q (q (q (q (w 0x16142a3854905ae 0x1adc0d186b484fb 0x245422383030d56 0x1cc37d440f88d2) (w 0x17440b386770652 0x26b4583811b0c56 0x12d43e9841301b2 0x103c0d989690966)) (q (w 0x11a425b827d0aa2 0x1e3408e8a4d05ca 0x12ca207c023068a 0x16044ea837b0366) (w 0x1a9225aca4d10fa 0x1a84584868901be 0xc0c0b881b90826 0x275422382991146))) (q (q (w 0x4741a282e508d2 0x1e4a14cc0230f1a 0x4dc4e782310632 0x108c2a080f1000a) (w 0xdd43e982df0882 0x6cc4b484b31432 0x103c25a85590532 0x474526802305ca)) (q (w 0x2c1a08ec3450f1a 0x4de36187550ffa 0x8c63c485730e25 0x26b408d87870346) (w 0x104c2a084fb026e 0x4de0e785511146 0x4da0d1c5730ce1 0x1c1af83b50752)))) (q (q (q (w 0x11a41a2811d04de 0x1e34526802305ca 0x2c52003c16b161a 0xcc437d402382ee) (w 0x4de10e84fe823b 0x12ca14cc37511d9 0xd162008319836e 0x1fda207c3670f85)) (q (w 0x472223c11505fa 0x5dc36344b584be 0x13ce55187330d5e 0x11144c880c30a9d) (w 0x15ee06789488a7b 0x2baa2cfc3531251 0x266c25b84b315ca 0x1604526848d06f6))) (q (q (w 0x32c48545c78aaa 0x16042ed82e5096e 0x32e003878d0aaa 0x1b0431582fd1189) (w 0x245458484590d42 0xbf4467864a8b9f 0x173c39886ad0d8a 0x12cc06c817102d2)) (q (w 0x11a4246837b1336 0xb142aa8581149a 0x8bc19145cf8bb6 0x167c0f68875055a) (w 0x29342aa82e50b9e 0x8be21984130bb6 0x1ccc3b78a0b11bd 0x8c44a286768b9f)))))) (q (q (q (q (q (w 0x2b0c39945d58b9e 0x2242ea8107820e 0xabc0908151009a 0x269c17181cb063e) (w 0x23b407786fb02d2 0x175621182c50662 0x2c3406c8b091359 0x269c54d8a0e8bf7)) (q (w 0x17ec1648aaf05b2 0x13741bb899b0baa 0x104c117849111ca 0x176c23480cb1216) (w 0x16042698203149a 0x32e003878d0aaa 0x8be3df85b51299 0x12da2eac9d909c9))) (q (q (w 0xb5c507831b8636 0x15542ed820304fa 0x1c17280cb0f1a 0x32e08a88be800f) (w 0x9f635985730d49 0x8c34581890d41 0x29fc3ac40239626 0x1614162888e8bf7)) (q (w 0x181c32d85930aa2 0xc2422b862b0fe6 0x1cb4353871b0706 0x188e390871f0e52) (w 0x186434e88d3077d 0x115c31586270ba2 0x19dc3c380730706 0x202c0b8832f135a)))) (q (q (q (w 0x1bec451841315e6 0x104c3118b0d065a 0x2bcc40581711146 0x126c3c68469000e) (w 0x23ec4c4462393aa 0x1c8439686a70d7e 0xcac0dd86fb064e 0x228c20986230652)) (q (w 0x1c579880b02e2 0x78a311c49b13aa 0x1b0c38285fb0222 0x17ee39786ab0d26) (w 0x1ec2333c7f11485 0x1b0436586bd0612 0x1cc08887d68cd3 0x17ec13e86690cf3))) (q (q (w 0x1ae433c86d284fb 0x207213ec27d0eb2 0x1c1c184807303d6 0x1ab4398875f0d8a) (w 0x6dc13e87490ece 0x29bc12582830df6 0xeb426f820704a6 0x13042ee80cd09fe)) (q (w 0xed452688a310ea 0x25544058171093e 0x126c3c689d50c46 0x3343de81ce819b) (w 0x255443a849f076a 0x1e3452686231146 0xf5c40f40cd93aa 0x9f632c89c28497))))) (q (q (q (q (w 0xa141c4331589 0x115c4f4803500c6 0x18bc30a87f30776 0xe1c183d7094e) (w 0x233201ac1e502c5 0x18e22284490826 0x19cc0cc824b0005 0x125c39183ad04e6)) (q (w 0x1c7438d83830e4a 0x11a436c871f0e52 0x1bbc0668139000e 0x1bfa001c32d096e) (w 0x1c09cc7270ae6 0x25a4146893483cb 0x79224dc48f149a 0x174456a44c1865e))) (q (q (w 0x115c039862b00c6 0x1e1c1c18911135a 0x9bc23486fb0cee 0x1bbc066878d0936) (w 0xe00184c1096e 0x2b3c4d681851635 0x126c00185dd8592 0x12dc37780cd0f1a)) (q (w 0x4e2001cb0d0982 0xc24dc007064e 0x130633388648007 0x277a2fdc0df0d39) (w 0x60c12546238c42 0xeec4ed869c8497 0x18c2e8861901b2 0x115c039862b0c4e)))) (q (q (q (w 0xdd42594659935a 0x9f422081ad0ccf 0xe0c32c84130a9e 0xcb437d832f0f0e) (w 0x29344b48677096e 0x3343c680070272 0x1324567465988d2 0x18bc4e58525094e)) (q (w 0x141c1ea88370c32 0x115c11886270fe6 0x5ac3c389110706 0x11a433b82c9065e) (w 0x196413780070272 0x1c09c83270006 0xea410c4003961a 0xd7424b4007876a))) (q (q (w 0x143c3dc421986b6 0x44c09f85890362 0x293414684dd0fde 0xb1453e89fe827f) (w 0x1eac24285ff067a 0x86c3b98245072e 0xbdc04489ab040e 0x5c40a481410362)) (q (w 0xc3c17b4149891e 0xe5c2908233024e 0x11042a084850f36 0x12cc1bd83750b02) (w 0xcbc37d848f0292 0x122c5268969027e 0x33400181e5065a 0x11045728666827f)))))))) (q (q (q (q (q (q (q (w 0x4fc2a1844504fa 0x7945268969065e 0xc9c06680030f1a 0x1cc4d6413f83ca) (w 0xcf42ff87ab048a 0xabc33b8a4902e2 0x15642c28773058a 0xbc417a8903143a)) (q (w 0x94c19784df040e 0xeb4299851509fe 0xea41da83af0432 0x1e24b80070df6) (w 0x5263c481eb0e25 0x13ec4518541039d 0x65c16387e88433 0x33400382188437))) (q (q (w 0x7941d483b50f1a 0x4fc1378955092e 0x286a001c49b0006 0x10cc21c890f0406) (w 0x10040d284b2800f 0x19c135882c819b 0x1a840c6866a827f 0x1c240c286bc8433)) (q (w 0x204c28585d4830b 0xd6e19681e485eb 0x19b426f853b0b05 0x80a1cbc4b71036) (w 0x86c34c44018aaa 0x15f44b680090dc2 0x1004188830d137a 0xc3418883af072e)))) (q (q (q (w 0x1c0f684990b36 0x15540f2846915da 0x1bec001878d0b8e 0x2a840f6400786b6) (w 0x79425b89551036 0x167c001878d0aaa 0x86e50789b08013 0x176c10182d90011)) (q (w 0x15542e38007149a 0xbda003c0030f1a 0x274407884f7026a 0x12cc572834902d2) (w 0xdec4cd84230a86 0x79424685811216 0x1c4d384bf0aaa 0x14ca004c0030f1a))) (q (q (w 0x80c507413589be 0x25540f6830d0622 0x15540f280090b3e 0xc3c68007134e) (w 0x542003c1e5064e 0x3ec07e81c9024e 0x2bac14b899b081e 0x147425b823d1036)) (q (w 0xc4c2c084dd0bb6 0x57c36740098aaa 0x26e42e78683045e 0x3643e580891356) (w 0x5040a3899b12f2 0x1bec17b832f021a 0xcb414982d9149e 0x269c28984f7141e))))) (q (q (q (q (w 0x221c28284690012 0x275c26985db058a 0x15542c084dd0922 0xc9c189881311ca) (w 0x125424984911226 0xc0f2878d000e 0x1e58282188007 0x245a004c89b0b39)) (q (w 0x9dc14541419012 0x143c5378536828f 0x161443d854a82bf 0x12320b4c5570866) (w 0x1554526858109ba 0x1acc181872683cb 0x5843cf8a288433 0x27941d6849e845f))) (q (q (w 0xa4e0338164847b 0x20b217bc06502c9 0x2a5c12f87bf0bc2 0x211a189c07304be) (w 0xcf21a4c2bf0576 0xe5e416835b8bc2 0x54a245c8d30779 0xcb437d448f809a)) (q (w 0x134c46e83368937 0x97c2c28581058a 0x11342278610866f 0x13de15882e2893f) (w 0xef2290c79702c5 0x1e41e543bd8bce 0xd3e215834e8a4b 0x191425383a50a51)))) (q (q (q (w 0x247a1d2c3db0c5e 0x14ee2c4858509ba 0x58a2c1c99b09c5 0x1f040b2459d821e) (w 0x4e00981f68b8f 0xdc00b81f10449 0x58c12382450162 0xa842e8880f02ca)) (q (w 0x5c01b85b083e3 0x58c12382450162 0x1cc2e487ab0d3a 0xcf40f8833a802f) (w 0x1f4c1af41f18c0e 0x89624884b083ef 0x54a2e7c0791539 0x70a2eac04d0242))) (q (q (w 0x1794456824903d2 0x173412b825b0ff2 0x19452b8a390b96 0xb1c19c41c3841a) (w 0x17864ba83cc83d3 0x11722f3c82108ad 0x3b436f46278702 0x4443f2465981de)) (q (w 0x189422e46678236 0x1db451c86c68c4b 0x137c49d46698cf6 0xb2e16882ca8cd7) (w 0x19b624881b10961 0x19ce0d280cd1095 0x124433cc19f0961 0x1a0648585808cf7)))))) (q (q (q (q (q (w 0x226a341c7ef1095 0x137c4a146878abe 0x46c31287c48d13 0x12b41e783ba8d23) (w 0xd42e684690c32 0x28d21ddc38302c6 0x19ac2b086090ade 0x14cc2c485810a32)) (q (w 0x2b845134609904a 0x14ba335c60909be 0x1a6630484df15c2 0x2604350c9d10a2d) (w 0x1cf2335c66b0d32 0x1f2409c46998ade 0x120e24185a08d57 0x5a4472848d03d9))) (q (q (w 0xab424185170746 0x19ac2b08a830b0a 0x2b8430484dd09be 0x120e3fd82ea82d3) (w 0x1c6c31788bf0d31 0x1ccc1888667094e 0x26f439b87310d52 0xbe43e5858d0d82)) (q (w 0x32c2b787708c13 0x1d6c3b586af0e46 0x181431084a70afa 0x1f2c30483390bfe) (w 0x216c46a855f05f2 0xfa41f783cf149a 0x32e0b483f707e6 0x157e29685970b01)))) (q (q (q (w 0x26f43c587eb0671 0xbe41e780cb0642 0xfcc1fb87cb0abe 0x285c42d40cb82d2) (w 0xcec1298a070abf 0xfdc1f987cb137a 0x7842af457d85f2 0x129c31b86070afa)) (q (w 0xfcc1fb87cb079e 0x15f43b4855e8afb 0x5a41f980cb058a 0x2764343885a8197) (w 0x15f61f788130abf 0x14b6412852d13a1 0x32e0b480cb0af9 0x32c0ee89e710b5))) (q (q (w 0x8bc39040cb82d2 0x15f61568584845f 0x29ec11745978ac2 0x165c2968516845f) (w 0x17da065c1690196 0x11a4004c009098a 0x1fb2065c1690196 0x11a417c819904a6)) (q (w 0x1da4409867d140e 0x162a262c7351012 0x25b2296c4df13ba 0x14b42be85798af2) (w 0x216a2bec59b0b32 0x14b42ed82e315fa 0x16642be81df0b36 0xfdc1f983cf098a))))) (q (q (q (q (w 0x13141f7855f0a2e 0x241e783f707e6 0x1e6a004c1690196 0x19da0b4c4fb074e) (w 0x5f40f144c58012 0x14b623788bc83c7 0x2bd22afc3f70a6d 0x11ac252457d8fde)) (q (w 0x92e1c1824a8b17 0xd6a2cbc0cf02a5 0x77c142435b8576 0x13dc2c4428583b6) (w 0xf8c25344f78b02 0x29c41a2848c8b33 0x77c2b0851c8b37 0x15860d6857c8a3b))) (q (q (w 0x12c22becaef0e01 0x2a3439945f788ee 0x90e12f82428c13 0x12411984f9043d) (w 0x14e429b81f904a2 0x22920fcc07d0792 0x2040fc421f8b6a 0xcea0fcc3f704e6)) (q (w 0x2a1c0b142338a42 0x290a27cc06507c6 0x2044203421f843e 0x1f440ff87de880f) (w 0x16d616389b48a43 0x20c2333c073077d 0x60417b466b80ca 0x1a1e0da80aa85ef)))) (q (q (q (w 0x1196232885708cd 0x119e135879d1165 0x1b2c3b5817f0d35 0x1b1c0be86088d33) (w 0x29e2304caaf0d2e 0x199a34bc33b0fe2 0x23da333c69d104e 0x92a34dc6cb0f5e)) (q (w 0x274c4b5424b88d6 0x21436b46ad8b02 0xe9c1e546b5803a 0x2b5c3ea46b7879a) (w 0x22f430046b990b6 0x130e2618a8a8d77 0xd3235fc5250c19 0x19d2361c27b05b6))) (q (q (w 0x1c35486c102ea 0x19d62aa8546800f 0x1b0a262c3470989 0x6742ea41b5836a) (w 0xe36414838c8bab 0x147a2dac17d0b69 0x2b84272451f95c2 0x1aa61aa8ad889cb)) (q (w 0x84a15ec1830579 0x1435f42138382 0x101e1aa84068d7f 0x13e2360c3d9135d) (w 0xd7435444f984c2 0x4fe0c0813e86bb 0x101a354c0c31339 0x1a4360440786b2))))))) (q (q (q (q (q (q (w 0x19412e82328d83 0xc441868a0e8467 0x16841da89d0861b 0x1b0e3dd807c8b43) (w 0x255a362c1b30961 0x11442a546cd862e 0x1b6637684588da7 0x1f1a35dc6bb0675)) (q (w 0x14ca1c3c2ff070e 0x14340b48537154e 0x37c38341699352 0x68c33f46958d2a) (w 0x108c354854e8347 0x108c14b854e8d53 0x5a60b48afe8dbf 0x8ee1d1823b1155))) (q (q (w 0x1b8608681a91521 0x15ea376c2bb11fd 0x104c470457b8352 0x105e20b84408ddf) (w 0x130e27d84c30a05 0x86a015c02b11f9 0xd5e1ab8a8305c2 0x138c06381db03dd)) (q (w 0x106c21c85870a96 0x12fc240835f08ca 0x1112063c38f090a 0x12420f88671582) (w 0xed41d784ff113e 0xd5a063c38f018e 0xd5e2cf85db1536 0x1bf209ac50d0269)))) (q (q (q (w 0x72c2a744398ab2 0x1114231898d0182 0x1ed420f889d072a 0x940d0810488cb) (w 0x10e621c84c28343 0x129425483d314b1 0x121623284b687a7 0x43417482891326)) (q (w 0x72225fc41f08c6 0x21fc1ca80c31422 0xa24174810d10ce 0x15442a3854b096e) (w 0x107c25f84690b26 0x2ba225fc65d0ff2 0x88c10944fb85fe 0xde17482e7006e))) (q (q (w 0x63e780010425 0xd8c42d8ad710dd 0xb9e46085948427 0x12cc1fd8405080d) (w 0x19f40ba86b0880f 0x1cd22c3c7ff0d92 0x1b2435881770652 0x1224534459f8922)) (q (w 0x5d4316459f8b3e 0x167c19480068c5b 0x18b44dd459f8922 0xc5c16a834c8c5b) (w 0x2254143862d062f 0xac246462d800e 0x12440ed81dd05b6 0xc5c3ab402b8912))))) (q (q (q (q (w 0x1c44a82870c5a 0xc47c84b283bb 0x7740f0848d08f6 0x22542c380070056) (w 0x138a015c59f0922 0x4120eec37b0a62 0x3a0f0c109055e 0x2454353400f83f6)) (q (w 0xa1e51187210222 0x19c2157c18108cd 0x1c1a18bc7010302 0x100410d44679526) (w 0x14a657c85288b0f 0xf241a883631231 0x167e1db84c50796 0x13b2316c8670005))) (q (q (w 0x16121cfc39f0742 0x155c20d854b05e6 0xe3c1f7885b121a 0x2934156821a85e7) (w 0x86e1d185db0802 0x78a0c0c1810465 0x183c2c241e38236 0xe860c486ae855b)) (q (w 0x86a276c34508ed 0x238c57f421b8476 0x7ec51a460f8a16 0x271c448850f0cfb) (w 0xd5414683530226 0x16042ac85890ef2 0x1af22b2c56509ba 0xebc2304317862e)))) (q (q (q (w 0x28fc20f84091316 0x1ec073816e8813 0x354159815681cf 0x7c2159c00b009a) (w 0x1aca230c25d00ca 0x1682353c78f0612 0x1e5c3cf45a18aaa 0x7442a46af91fe)) (q (w 0x1c6e42d88808d93 0x16411f83b502ad 0xe4c02484fe80b3 0x3140608656847f) (w 0x10d41c587d48e3b 0x10d641a84410a76 0x26b439a81770d61 0x13c024804a8d63))) (q (q (w 0x12e03c886b0716 0x109a027c3450bed 0x37416943458006 0x1f3c2d785f30ad2) (w 0x2cc14e81d10ba6 0x170417d80e085a7 0x1c2c2d285a90b5a 0x98c13387030daa)) (q (w 0x714458878c81c3 0x19c128870512c6 0x844169888d00ba 0x1bec2c684e7040e) (w 0x1b5438582ff0466 0x99c12980d90e06 0x154453c41c584c6 0x26542c28709161a)))))) (q (q (q (q (q (w 0x12dc28b878d0ac2 0x2bc347813b0d4a 0x23c07080ad01b6 0x196c0b1805f00c2) (w 0x17d42e285b70bfe 0xb940e282eb0bf2 0xb1438682ff09ce 0x16a41678a9880bf)) (q (w 0xba403080b305a6 0x82c2e485f502c6 0xcec42c85ff0422 0x1b5438582ff00be) (w 0x189c1e4405f8e06 0x264c42d8413161a 0x12dc28b898f0a9e 0x1762030c2890e1a))) (q (q (w 0x10bc13585270aee 0x141c43285910a7e 0x17405980610e26 0x22cc0b182e90e0a) (w 0x17d43f9865d106e 0x17fc30086030b92 0x18617f84e705ca 0xce4135805f0e25)) (q (w 0x17e17f80611202 0x11742a884eb0b21 0x12dc4ca8b0d0a92 0x2b405c84e70a2e) (w 0x16b42f58aa9051e 0x82c144829d04ce 0xbac17489010672 0x1fe4410865d0bfe)))) (q (q (q (w 0x17c0b085cb0b92 0xbfc172870b0daa 0x182c1a4816080bf 0x5ba02fc2ff00be) (w 0x182a030c12100ee 0x1054558408f85fe 0x15cc0bc818b0d96 0x17f411c800e815f)) (q (w 0x12dc09481130a72 0x16041588a110a7a 0x1de424084dd13fe 0x11ec2b2400f883e) (w 0x1282070c77908ee 0x4ee1a9835511d6 0x1c740b6803f0265 0x4ec45189f10cae))) (q (q (w 0x21fc29e84b701c2 0x15cc172800f083e 0x12da007c5170f1a 0x28fc29e88a305e6) (w 0xb9428b841f001e 0x3e3c685730ef2 0x155c070c6d30b09 0x2a92099c44510b6)) (q (w 0xd7c1d6884f026a 0x4d607085570ab2 0x9dc37d86850e6d 0x4ee129857304da) (w 0x7162c284510a99 0xd7c51a813b0759 0x137c0e285570ab2 0x4d43c384b70a3e))))) (q (q (q (q (w 0x111426283630f1e 0xc09983b70882 0x1e342b98779001e 0x1aaa099c51705ca) (w 0x1b2c37d8b0713de 0x94c02e8083010a 0x213c43a83ad0792 0x17f4109804906be)) (q (w 0x108c20c885b0f6e 0x2c3400181330826 0xb9428b8469001e 0x70a007c5730ef2) (w 0x1e1c36586fb0306 0x213c5868083010a 0x1ed41e481a30ed6 0xe2c02584ad0092))) (q (q (w 0x1ddc3a2851707d2 0x126018800f0ae6 0x10642ab80e10889 0x21bc09ac35f0267) (w 0x71422241c38726 0x12dc49b84190aae 0x145c02484c50386 0x1e342b9877905ca)) (q (w 0x251c2fe4049876e 0x4cc42d835f0f6e 0x93410e41c38ef2 0xe24286815f0a6e) (w 0x17f20e2c3e9109e 0x12dc1f4889f0d52 0x1242b981c3038a 0x82e3c6851705ca)))) (q (q (q (w 0x4ec51a85590559 0x1e8c1d584df0a6e 0xd640a0878f0416 0x1e1c00783e906a6) (w 0x15cc0e181c5096e 0x145c172878d0092 0x14e42ac867c8093 0x4ee48586810b12)) (q (w 0x50626f893b0b11 0x1294226844f0bad 0xe7442086050c42 0xd7c5588b1d11d2) (w 0x137416282d905fe 0x299c2c085850e6e 0x50451a829b0ab2 0x107c20c8b0d08d6))) (q (q (w 0x1d143bc856d0276 0x1e3c256876b0092 0x3c2b885170436 0x2c7209dc5730f1a) (w 0x7c2fe41c38656 0x19fc359829f00c2 0xcac39b81990322 0x15cc49c81c301d2)) (q (w 0x19fa105c1710a2e 0x60c16f86b304ea 0x1b2c34c8acf02f2 0x3c256876b0416) (w 0x82e09d85730f1a 0x236c4858419028d 0x2ada0a3c78d0a2e 0x20cc019808f057e)))))))))) (q (q (w 0x1ddc3a282e50d66 0xce2b986cb0dce 0x17413c805515a5 0x23c45981630cfe) (w 0x1cdc01986cb0ea2 0x1e3c1058049028e 0x1dac28b813b0476 0x15cc3c6800f095a)) (w 0x67 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,133605495619790),(3,864778000343892001),(4,1139547611097325760),(6,1026919682631073931),(7,132505982689335),(8,657604719695413264),(9,16616688727486171559200523809223426057),(11,8377647825138995449960361045000223),(12,515043509127709532471063355532),(15,1171591),(17,864778000343957537),(21,626470203729609513507920936993),(22,557128634464950065476003823750),(23,128103306305670),(25,72845455188968928673456154),(26,264946977058585738679398121486),(27,52174349017582079009859655311515041832),(29,6494024117452704669832),(34,133605361016971),(36,132505043165239),(37,936862535705043083),(39,8412728727934975811729),(44,507612242114560930430376452250),(45,111611974123661),(47,309517350985362219609727647761),(48,5903674262249538723979),(49,5534437603311664840718),(53,122406174417886809864421391),(58,1582191371073917348503010435743750),(62,114363102011527),(67,932341339932188702),(68,1080969473349263407),(70,34564106502593652944883161886815764614),(71,86745039536134485736423450),(87,945809251753009181),(91,106394327000142494650777632),(94,544757697290793403921059741836),(99,2810232856632480502714332528292013534480908472),(100,10403102867),(101,9335174030109292626078),(102,123708548309137),(107,64078972100324597892792456),(112,9187577560621192265879),(113,716156463526002742),(115,5903674260600472608903),(131,1008911879848984609),(137,1121528814205796553),(142,1302574),(143,716158662817660982),(148,1094503916765421707),(151,1094495119531794579),(153,136905506857146),(154,9187573048774825148602),(155,71335294236807155785498762),(156,1523770),(157,1085481870948786231),(158,309514329630138465305336471574),(159,34155069282441684479819793),(160,136905372598441),(163,8892267505513148031129),(164,131948911910951),(170,76472675473257231524511897),(175,1085496716772851885),(180,626470506330030860124707995828),(181,2064508),(192,2398346971400487780369),(194,1008893182312103969),(208,5866753748655930482823),(209,1179664),(218,869298093518168209),(225,87421375750177),(226,8892389103253648261258),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,136905574187208),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(238,128107131838632),(240,815239503753166984),(241,27505460743210812892766233),(242,9335174031211086225629),(243,2089335797133173826439968242941962),(244,11806208974138932199449),(246,76473561110659443088392348),(247,102266662445202),(248,71946493676246668789299004826024402958),(249,1621361843598065703),(251,1026937277300441238),(252,1085481322133446801),(254,4868293345967603203088656224075916),(257,16712106153),(261,1085481863365451809),(266,10994736881380184383498),(268,837755300987322429),(269,139104933011676),(271,279807093454649707523289243680),(274,139103321718941),(277,517249969260297448407461202620828797698114),(279,86446239720617418101612566),(280,1966192),(281,19647258389713345988214801),(283,12953460790),(285,1139547611231649965),(286,623994625993192167345644503196),(287,1062978718636040331),(289,11142342363015744405542),(293,37782879903088132489469969),(294,71335294263840300300902575),(311,1135030266232520905),(312,15348200029416728420384),(314,869295894763380881),(318,115460734697624),(321,133605495578802),(322,1080969475833340078),(323,8043618172539943247899),(325,9187564032779745624237),(326,1085492869623087313),(328,11289920815357093109778),(329,10551893412126692392977),(332,114912455286937),(337,114859759342597481028821024),(338,517249969341432039186687935647780430217282),(341,133605831172277),(342,1121530463943147706),(343,34155069282443883503108113),(345,4462655047742850250367179798225035),(346,1139543212648267957),(350,3579082724898160984081),(356,1835104),(357,136352327991353),(360,136349642924089),(371,37782916774041237999403034),(377,616567590700050080421587329231),(378,9335169526511544369340),(379,10551830369978246414353),(390,1139535512979595432),(393,34155069282441135797829663),(395,864777999537848353),(396,123709018022033),(397,1139544861378617517),(411,75264634791069379107192879),(415,869293696008462390),(416,6678437513345541177480),(417,136904768495777),(418,8154442781860648566985),(419,139104932995265),(421,1032515439619671655611281924127),(423,34458075608697675058839570),(424,139104932987093),(427,5132066197314351256866747389124761),(429,19647073926784454924361742),(430,136905507078357),(434,936862535436583047),(441,20771479611373918284407259527203119136),(451,601676641603635984366515249166),(454,1053963273782313099),(459,160949132097932087276167487502),(460,8412728727938398822607),(463,1630361895557537869),(464,8264843959344669401113),(465,1139547611231649980),(466,15200626076826045120544),(477,557105359801759038414996586510),(478,1364634672860545038),(480,8412728721340859244694),(489,8276094665860160089353458796740640),(501,7711662356395339276303),(508,32342344752912628957028366),(509,1026944424327389329),(510,1085492868750647441),(512,139104933011625),(513,1121528812594897041),(515,8412728720788150263953),(516,8966126546549923758224),(518,1080987069898670224),(519,13490135175),(520,927828388281180175),(522,14094164121),(523,9335079445721964495055),(530,1058459725644046478),(536,11584825526706659319834),(538,75264672261088106744578187),(540,9187573052624592257192),(542,1139544310682984601),(547,27808651491859996669722653),(549,14094033031),(552,102266997989527),(553,297135835857880420980431011864),(560,8782530966338704681682979587874833),(562,133606435160283),(563,981886976972283931),(571,1026944424931451080),(572,133605764063437),(575,1139544312226996437),(576,1026942225773822109),(577,1292566082363932698),(578,133605898289371),(581,1504246261308645390),(582,1139536065151606984),(583,66496823744058005491163275),(589,1531950),(590,133605428519066),(591,123314123386405014953541657),(602,87418758242353),(603,1917155),(606,1581102),(607,15385679052588129419323),(608,309519165923766780676683456544),(609,1058470170803470504),(610,139104932995150),(621,13282196222757367775272),(625,131957033337000),(626,1117025214578426056),(630,8412728729038446862481),(633,1008911880251736097),(635,1121523863450353816),(636,279807093454505574191325200401),(637,75264192123261402676158496),(638,9298240006262598221958),(640,66800715464475091397607563),(644,86441553765684210439553055),(648,1139539912234213546),(650,1058458625931436205),(651,242),(654,9335174029561348718773),(656,1139543212648169641),(658,936862535235281035),(660,34156139261156903793131568),(662,1032515441575152628214060523546),(663,9335174022960654942376),(666,1053944571010342955),(669,9187564041576040202424),(670,133605831098554),(673,1121529913650340019),(674,2398346971400487747601),(681,13724918087124272185396),(687,1085497266461343889),(688,1085492869622636697),(689,8117288055237624733713),(691,102266997989522),(700,12081004712),(701,707149264002883720),(702,111230030769548350676860982),(705,131957033074838),(707,9335174031210213441708),(709,12987070831177367224352),(715,66496823744058005826723980),(716,12987016787981905428497),(717,1139536065151049873),(718,10551803340134145040398),(719,76473745627645273374843022),(720,1139547611231527100),(723,75262421235841874316984368),(725,720663361822556296),(728,15089733908562725388294),(729,15089887040847405711394),(730,2398324453952106733582),(732,3547451),(733,309519165923766794971811274812),(734,8412728728488221343889),(735,3547409),(737,136905506594969),(739,14508844018487257410486286),(740,3383583),(743,62871780292669494613074056),(744,3547423),(746,8117283551094550700171),(749,139104933011640),(750,123158188507169),(752,8634058125027579117706),(754,3481903),(755,1878051628255952970),(756,34155991687194967395319822),(759,711649014735487006),(760,3383607),(762,3383611),(765,86441110935733452277014553),(766,80273610948710),(771,3547457),(772,1008911880251703329),(774,62871780463815627174445190),(775,76473450479738995382894798),(776,15052993570294320398402),(777,132506252443855),(778,3383631),(780,3481935),(781,1292586425543950368),(783,3514715),(784,3514721),(785,15827815375333176762400),(786,1292583126337929242),(788,986403780672577675),(790,1094496219311980698),(793,3023201),(794,7859141725703172726920),(798,34156139382775536758947882),(799,3416427),(800,2974043),(801,1878069771875745852),(804,1139544862318485724),(805,10551803340134145040406),(808,1080992017566744744),(810,11585118278274758623261),(811,1058466323049865370),(812,864778549764112448),(814,3416445),(815,27808651491856696322809878),(818,3383659),(819,23879015370789649801011222),(820,38884462527692584542482336373040078880),(821,14508844000472858901004305),(822,139103321694353),(823,864786795631353905),(825,1139536065151099025),(826,1139547611231699154),(827,1687630),(828,123709823377565),(829,139103321710749),(832,136905573941454),(833,1139543212178546848),(835,62871263855890825760309384),(836,136905372278937),(838,684627416971264024),(840,27506087995559712257204238),(842,981868287690530839),(843,309520072249192106574746091552),(844,1008893188150968353),(845,4868169537453908160731639007363094),(846,10551893420373096783894),(847,1008893188151312417),(848,139104932954300),(849,995409880751382670),(851,1134992874849968189),(854,616567590367977160247350984861),(855,309512515282083774287235506198),(856,1031429878388588577),(858,7637740259473471168566),(859,113813212414094),(860,8892357580805170053259),(861,40378910950389088109584995642031472666),(863,7674777888649368551563),(864,4169432591649756012561),(865,1026937277165740167),(866,123709823656093),(868,114363102060679),(870,1139544311153041589),(875,80273610948662),(876,27808651527870649867649038),(877,837749804301860922),(879,133605830910099),(880,66497856833785376866967579),(881,981864992377716826),(882,1008886590141939808),(884,76473708761178723988406472),(886,96718677547955176427749399),(887,12766097227253968789533),(888,37783211921949165929889821),(889,1134987379708313724),(891,12322934001327489499206),(892,8264925050529462878257),(893,1425454),(894,1121530463943221474),(906,309517351944682983435171766286),(909,614091105900283564829848494278),(910,1058466322848080019),(917,16644522042),(927,13893181590),(946,12885426231),(953,1572928),(954,1135030266030686301),(963,1917034),(966,248),(969,465519862336850895076083253388),(970,16309248198),(971,2629919),(975,10551947470165694996502),(976,6420237140058287759494),(978,1058459725644292241),(979,1589806406348177440),(980,1292568830941724704),(981,3383599),(982,309514329630174494103362068497),(983,1080943082252017745),(985,1058466873409683663),(986,133605428519114),(987,13960339591),(989,1026937277300465809),(991,11806425149669892284448),(993,13288808583),(994,10551947470165694996494),(997,1008911880251637793),(998,1094477525801844870),(1001,14027399318),(1003,14508844018487257410519054),(1004,9187491964736656015496),(1005,139104596893867),(1007,1139543212648366288),(1008,1139547611231568050),(1009,19647258394216945615552526),(1011,132506252337312),(1017,3383643),(1018,1589821252104241226),(1020,3416379),(1023,1139536065151492256),(1025,34154552733070276633559054),(1026,1026944424327389391),(1029,9298172442926768193692),(1031,3547439),(1035,10670784566),(1037,1139547611231699122),(1040,3416411),(1041,114363102470286),(1042,139104933011688),(1046,19647110820264355939139598),(1047,9298276039463033012434),(1048,14508844000472858901004302),(1051,3481969),(1052,1135039063399211180),(1054,11806208971939372072977),(1055,19647110820272602746191886),(1056,37783211921949166198521888),(1060,1589814654229102662),(1062,2170465435547780508135207559380998),(1063,1085496716705767594),(1064,11142315338119445266446),(1069,1085492868750647503),(1070,309519165923766777377276010522),(1071,129207784038539),(1072,11142306355109513519118),(1073,133606300934298),(1074,14020088508102268911676),(1075,133605361270938),(1076,13577366650333239574576),(1077,114363102093451),(1078,123709018071191),(1080,120410617782426),(1081,115462614106247),(1082,1026942225236975816),(1083,123709823377559),(1084,16710967353),(1086,1121530463741837512),(1087,16309248150),(1089,1094498968963555482),(1090,1058466322915647686),(1092,648548036309671951),(1093,783705503623798799),(1095,11806479192865420607517),(1097,13356005721448725102666),(1099,12765709902292852490266),(1100,936862535235395729),(1102,1720455),(1103,114363102478471),(1104,123617277192009961460531234),(1105,14094549192),(1107,15906644173),(1108,37783212016548400826384464),(1109,1139547611231781084),(1114,96718234826095207838384153),(1115,4612172457219889520669),(1117,1914091971287842864),(1118,1032515441575152628765896966170),(1121,10588994112040552849437),(1125,309520072064724675183499501597),(1128,940931153109499728499986358304),(1131,1228883),(1132,16711614581),(1133,136904768495769),(1138,1139536064882999453),(1141,1139543212648186057),(1143,720663361889706126),(1144,139104530219221),(1145,564558995374124356240726499467),(1146,123708950970513),(1147,29319845686869884500394006),(1151,11806479192865622130720),(1152,11806479192865622065184),(1154,73450582456301171074187318),(1155,34155991763780352531103776),(1156,10551785325185745502233),(1157,15638085838),(1165,8670987639222433071242),(1168,8855504605810728960144),(1170,8412701696994047139994),(1171,1085496716705276043),(1173,282280554205729115229634494482),(1174,113808983597131),(1175,1058460275534192779),(1176,1121529913046376658),(1177,136905506963669),(1179,623997044324487280414646984908),(1180,16308756627),(1182,103916332540050),(1187,133604555956371),(1189,1026944424864284879),(1191,14094557385),(1192,133605361311945),(1193,139104932528309),(1196,8117436675124839587857),(1197,1053911039865626678),(1198,9150301215920327696438),(1199,309514329630138468605683433504),(1200,14020088505352482938909),(1201,13892763783),(1203,122407096840658888262115334),(1204,1026944424931295389),(1205,1026944424058880157),(1206,98967590600758),(1207,11744493598),(1208,5111523776171343925250159546908719),(1209,932356186829086859),(1211,869298643206905910),(1213,139102986313901),(1214,932325396946477110),(1215,1121529913046163637),(1218,7674777865008324853814),(1219,869296444452053046),(1221,8265082710607321956496),(1222,98416425255046),(1223,133605831123130),(1225,133605831172274),(1226,1094498968963334290),(1228,72543814313632103021019278),(1229,15638012054),(1231,96718677547955175890878481),(1232,123151745146919),(1233,8412728729037776216221),(1234,8412728729037641613469),(1235,1139547611231772898),(1238,1294366),(1241,134156727894235),(1243,1121530461661241528),(1248,1002758937318736161087940681743),(1249,115459325362322),(1251,8892375604000980631728),(1254,12322906976431257542670),(1258,1135028616763613340),(1263,12987016787981905813536),(1266,1085492869623152852),(1269,11585037196439035723823),(1270,116010960453811),(1273,1013423729169260689),(1279,136903292166328),(1280,981899631557959818),(1281,1080977166776803382),(1284,7084252339176946802713),(1286,37783211917454912755327005),(1287,124806650757288),(1288,16309248135),(1289,1012654900665982928595003260938),(1290,1058466323049701515),(1292,136903225057464),(1295,264946977058585753522872246294),(1301,80273610948663),(1303,1876023),(1304,225322920576877649162462814222),(1305,111527207249060129654824974),(1306,98967590600806),(1308,264946673646399610962649014289),(1310,133606300934345),(1311,133605361328329),(1312,1026944420635943057),(1313,11806425149670160719904),(1314,11806208974138932191257),(1315,23878056036510077672480790),(1316,41875225666782005104206695762565955729),(1317,2398328957001978265617),(1319,8855301948225745174700),(1320,123709018071193),(1322,10551749296938616569873),(1325,106390084321065885076029457),(1326,1058466322915647623),(1327,1026944420837302417),(1329,7708172341677700124820318760296474),(1330,18136064199188363872485390),(1331,136905506693301),(1333,1441249191900184608),(1335,129206173704365),(1336,123709823328401),(1337,66497856833787026402869393),(1339,9187527986388124172342),(1340,14020088509750865256508),(1344,1121528812259319953),(1346,8892357563211104788625),(1348,279807093454708262015361998880),(1354,76472675437228434505547921),(1355,23878388113937700028153887),(1357,9335174031210683146397),(1364,115),(1365,1139535513248047272),(1366,9335151511563211907253),(1368,1245208),(1371,86444025976190899132301334),(1372,10551947454772330766350),(1374,981870487519322139),(1375,15237573604870793191453),(1379,56825306493165181198278795),(1380,1058460275534078091),(1381,139104530112690),(1382,56825306493165181198278796),(1383,864777996719628321),(1384,62871558931738411075223692),(1389,16309198998),(1390,8966144564246968131734),(1393,128106930692230),(1400,123709823377561),(1401,133604958650568),(1403,14094573769),(1405,8966144564247773536465),(1406,121510330359961),(1408,5111761502066994175337067939487770),(1411,12765561280206010277919),(1412,27808651527885493341773846),(1414,1785946),(1422,105563317608481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43408d849d1619 0x145c2b986cb0066 0x7c5714033801e 0x2af40cd84fb02de) (w 0x66e0748449021a 0x181c2dc843111fd 0x11ac0cd84590c56 0x105443f8413161a)) (q (w 0x1cdc17f803301d2 0x12b43b58049028e 0x3c09d823b0f1e 0x82c2b985170f1a) (w 0xb8c46c88408067 0x77c19a82ff058e 0x4ec11d878f03b2 0x15cc28b878d001e))) (q (q (w 0x51e0198ab10416 0x51c0cdc32b0e6d 0x1e3c256876b08d6 0x1e34007813b0476) (w 0x14f20a3c5730a2e 0xb9428b841f090a 0x51c5864213801e 0xe040af41478426)) (q (w 0x37c50f865f0f0e 0x2c3423581470d96 0x82c0198ab10426 0x1dac09d823b0f1e) (w 0x3c3c68517095a 0xce2b980490ea2 0x4ee14683ff15e5 0x5aa0a3c35515e5)))) (q (q (q (w 0x46c15e846b0436 0x4ec3b58751001e 0x1240a383fd0346 0x1de401985170f1a) (w 0x2bdc451420b8ae6 0x8760cc819a8427 0x267c39b42398ae6 0x181c198832b0df6)) (q (w 0x11ac11c84a70c6e 0xf3c007821b0f1e 0xff40d1813b0ed6 0x145c3c68049028e) (w 0x82c36587790066 0xbfc0f4400f8ae6 0x7a631b86070336 0xff400784091619))) (q (q (w 0x124019813b028e 0x3e28b85730ef2 0x18b44ef83811091 0x24e407281250d32) (w 0x209425081290bfa 0x242c1b0846906a6 0x1e5450884651146 0x14f41ea84b710fe)) (q (w 0x3c11882e50ea2 0x1dac28b841f0f1a 0x21ac2fe40338ae6 0x1ecc32b871d075e) (w 0x14f44a884b706be 0x107c3bc887f1422 0x145c17280330093 0x31c3d940338ae6))))) (q (q (q (q (w 0x21fc2a584b708a2 0x155c1a881471266 0x3c172803306aa 0xce28b841f0f1a) (w 0x1cdc2e581a7156d 0x1acc10c86f1097e 0xb14234847d02e2 0x27fc3c784650966)) (q (w 0x15442aa84b70426 0x14f4024835f01b2 0x11e41ae844501c2 0xb9428b841f0066) (w 0x15cc3bc878d001e 0x86423788ca8067 0x1b2a024c2e50d66 0x1b1433c8737027e))) (q (q (w 0x3642c085510092 0x28643e9837b058a 0x1d44586800f0462 0x84c209821b0f1e) (w 0xc25683fb0346 0x145c3c681470066 0x78a063c5730ef2 0x1cdc3658ab105fe)) (q (w 0x124362819f035a 0x104c063887d0aa2 0x3c25684b10426 0x86c3c78b0d0ef2) (w 0x1e3428b80330006 0x18448d40c78ae6 0x2c7433f80e90662 0x277c1c081710332)))) (q (q (q (w 0x1e1c3f9862108ae 0x164c2dd865b0cc2 0xb942b9873705fe 0x2c34235800f0462) (w 0x9d451a40e18066 0x2b3c17c82df036a 0x196c4ef8a790d32 0xaf43f9867f0c5e)) (q (w 0x11ac365811b160e 0x150420a41258ed6 0x18844ef80e1163a 0x1cdc17f85930cc2) (w 0x3c11885170ae6 0x15440198b0d08d6 0x3c11881250656 0x86c3c78751161a))) (q (q (w 0x31c3b580330006 0x145c2ac85510ae6 0x7a44ef40e18f1a 0x3542ea81a3032a) (w 0x24e420a85fd1562 0x51c3a8800f0462 0x2c34063876b08d6 0xcc001821b0f1e)) (q (w 0x22743c685590ae6 0x35628b80e10826 0x4f434c88db159d 0x242c06c80d50d96) (w 0x2c340708413088a 0xcc001821b0f1e 0x1dac1ea878d0a2e 0x1d440078231018e)))))) (q (q (q (q (q (w 0x2bc31140d58ae6 0x1242c984130cc2 0x154406a86b30432 0x1d44007823105ca) (w 0x2c34063876b08d6 0xcc001821b0f1e 0x2be2b9878d0a2e 0x161416f832b0d31)) (q (w 0x1bec17f833681ab 0x35439b8acf0662 0x2bc007823107aa 0x86c3c780c70ed6) (w 0x1e3428b80330006 0xda06ac5730ea2 0x290c4328269056e 0xbfc4af83390546))) (q (q (w 0x15cc3bb800f0462 0xde0198b0d08d6 0x2c1c070c32b0d95 0x1cdc2c0890b0826) (w 0x16e43f9865d006e 0x18dc31786310c0e 0x11ac05780d513be 0x1e3c063876b07aa)) (q (w 0x2c3400782310436 0xcc00185730ea2 0x24f2057c5170f1a 0x155433a85490846) (w 0x2c240b686ca818f 0x35606c859f0826 0x266c1bd84b70882 0x73c156846906ee)))) (q (q (q (w 0x3c172821b104a 0xcc58685730ef2 0x1e3428b8555015e 0xd5c0b68698824b) (w 0x266c1bd84b70b3e 0x86c41281cf055a 0x3c17284a3024a 0x2bc01985730ef2)) (q (w 0x4963c685170aaa 0x11a420b80d5096d 0x86c15681710e7e 0xd7440287ff10fa) (w 0x145c2aa81250ed6 0x1de43c6800f05ca 0x2bc0198b0d0ae6 0x1804376879e81ab))) (q (q (w 0x2b3c08d834b011e 0xcc58685170d96 0x3543c7873705fe 0xe4c27e41258ae6) (w 0xdec25b86510f6e 0xab41018581128e 0x3c1728517039e 0x4fe06a80af0f1a)) (q (w 0x3840cac0df0f3d 0x2ac448486ca81c3 0xb7c0d386b3157a 0x174447f87370366) (w 0xb142c786630c0e 0x12cc2c4846902e2 0x2bc01987791296 0x15442b980d50f1e))))) (q (q (q (q (w 0x145c3c6813f0aae 0xb7c0708ab0836b 0x2c343c688ff0e6e 0x15cc06a878f0066) (w 0x1842fe40e1858a 0x6641b480490cfe 0x105439b84490826 0x24e40e182df01d2)) (q (w 0xcc586878d0a2e 0x15cc06a878f015e 0x1260b8813f0aa2 0x12409282df0d31) (w 0x181c3c6858901c2 0x11ac2c786630ba2 0xcc58681b50ed6 0x3543c7813f0aa2))) (q (q (w 0x29243d040498ae6 0x1cdc35683290686 0x299417c82ff0432 0xf2427f805d040e) (w 0x30405d83890236 0x11141af86cb01b2 0x17f421189471272 0x141c3c3823f0f6e)) (q (w 0x8c417280490a0a 0xcc5868779001e 0x15cc06a878f015e 0x145c3c6813f0aae) (w 0xe240ec81368093 0x17f44a3835f09c6 0x1e1c11f83290f6e 0x8c417285050a0e)))) (q (q (q (w 0x1e3c0578779001e 0x145c2ab857301aa 0x38609f878d0092 0xd7c0b3805d0849) (w 0x14f44ff80d9096e 0x1fcc5838413088a 0x198c32d87af0ba2 0x46c070858f1152)) (q (w 0x8c417286cb024a 0x15440578779001e 0x15fc26985170aae 0x11ac09f878d0092) (w 0x3543c78033161a 0x4de19581258ae6 0x1e3411884b50b4d 0x24bc3db85fc82cf))) (q (q (w 0xbfc0b385070f0e 0x49449c81370e6e 0x2bc00782310a2e 0x15fc2b980d50f1e) (w 0x12609f878d0092 0x86455e826b0d75 0x67c0f787370346 0xb9449c81a7034a)) (q (w 0xcc586800f0462 0x11a42ac80d50f1e 0x1de405785571296 0x1243b584b302e2) (w 0x145c09f878d0ae6 0x210415d879e824b 0x3543c782ff011e 0x46c09f85510ae6))))))) (q (q (q (q (q (q (w 0x652047c033161a 0x163c55886630ba2 0x23c39b80e10372 0x11a40b881250d96) (w 0x1243b5894b0966 0x2bc0198b0d0ef2 0x15442b980d50f1e 0x145c3c6813f0aae)) (q (w 0x1fcc2098b068093 0x129c06c862f088a 0x1b2c08d81830d36 0x1eec0d183cf001e) (w 0x124402876b08d6 0x145c3c6813f0aae 0xcc58680af0ef2 0x23e2b980d50f1e))) (q (q (w 0x16e432e80370335 0x129c31b86310c0e 0x20143b5846b079e 0x1e3409f85570092) (w 0x2c3405787790a2e 0x15cc06a878f0066 0x68c047821d011e 0x12440287bb0ed6)) (q (w 0x155c05785730ef2 0xce28b878d027e 0xe8a01bc19d00c1 0x6c452f4049818e) (w 0x2be1c583c8811f 0x31e18885190b45 0x4a06ac14d0215 0xa8c18380b10232)))) (q (q (q (w 0xcec0b281630122 0x17442df865d107a 0x129c31b86310c0e 0x4e032825d08d6) (w 0x29aa048c1b90965 0x141431585370c0e 0x11bc45b811508b6 0x106410940b185fe)) (q (w 0x38630984ad13ca 0x496078801f06c9 0xa4a09bcafb0005 0xab209fc0670916) (w 0x299c2aa85870636 0x65620c851682cf 0x145a0cdc2b30ba9 0xc28b41a58b42))) (q (q (w 0xd7c1b188988363 0x269c28b41b58f76 0x4a609485168387 0x145a0ecc9930a2d) (w 0x19c38241e38696 0x37c55840678ce2 0x5d4241859c83d3 0xf22105c065021e)) (q (w 0x153c28b421987e6 0x8e651f8516843b 0x2ab211dc32b0d79 0x28f423b42518aba) (w 0x101425942638006 0x9b63f0851684cf 0x23d4027800314e1 0xa027c5170007))))) (q (q (q (q (w 0x8c00386b102e2 0x190c30b400389e6 0xba2003c9cd0a0e 0x145a011c11b05fe) (w 0xa5428b4277883e 0xa362ac851684f3 0x145a147c5470a2d 0x1f3428b42938a96)) (q (w 0xa6e2a08516852b 0x145a14fc5550a2d 0x106c28b42a38ab6 0xac620e8516855b) (w 0x145a159c4230a2d 0xa5c28b42b78aae 0xaf64338516852f 0x145a15fc8830a2d))) (q (q (w 0x22ac28b42d3905e 0xb8e23c851685b3 0x145a174c8f10a2d 0x11fc28b42fb887a) (w 0xcde49985168637 0x145a1a1c7950a2d 0x251c28b412f825e 0xd2e4a885168693)) (q (w 0x145a1a8c9950a2d 0x1bf428b42ab8556 0xd5e4bf851686ab 0x145a1acc9050a2d) (w 0x284428b43779036 0xeb64d985168757 0x145a1ffc98f0a2d 0x218c28b4045808a)))) (q (q (q (w 0x105e43f8516882b 0x145a1d1c3a30a2d 0x22f428b44198bb6 0xd761ae85168837) (w 0x145a20ecacb0a2d 0x1ed428b441f95ba 0x109e54d85168847 0x145a217c9390a2d)) (q (w 0x19d428b44318a86 0x113e4128516887b 0x145a0f2c1e50a2d 0x24c428b44518a5a) (w 0x11762c3851688b7 0x145a232c6cd0a2d 0xbcc28b44018802 0x11e636f851685e7))) (q (q (w 0x145a1c3c3870a2d 0x12428b44398872 0x4ee09d85168093 0x145a10dc21b0a2d) (w 0x2b6c28b41338266 0x1026204851688ff 0x145a0a3c1470a2d 0xa0c28b40e181c2)) (q (w 0x4de09b85168507 0x145a0b3c1670a2d 0x94428b4135826a 0x98e131851684a3) (w 0x145a001c0030a2d 0x13b453844858b86 0x127632084f08917 0x261a0dcc1b903d1)))))) (q (q (q (q (q (w 0x1c02251c31d14e6 0x12fe35e84b58656 0x19c226fc1790475 0xc0c40b44eb8b36) (w 0x13c611b834c89db 0xec00384ff0f0d 0x1c1449286d70e0e 0x1eec1d383eb003a)) (q (w 0x2841af83cf0762 0x5140a580d30d0e 0x138453b85510176 0x162410181090216) (w 0xc544bb8719004e 0x5e43528275063a 0xcac17c83290d7a 0x5c438682df069a))) (q (q (w 0xee0b884b0800f 0xd7c05dc0fb0fa5 0x168c1a683b10946 0x1c3423282fb067e) (w 0x1a943478671063a 0x5e40bf81830e02 0x1af401d8709030a 0x1eec1a2403b82e2)) (q (w 0x19c4243849311ca 0x1c240bc81830d4a 0xaa0a2c6bd0e1a 0x5c40a286830b36) (w 0x2fc06b402b8e1a 0xdd41be85ab0886 0x3a433d848d0912 0x1a940c884b4817f)))) (q (q (q (w 0x2fc384829911ca 0xae38681710056 0x1234352818b0e11 0x12fa05fc70d11ca) (w 0x1af206bc17f032e 0x61c0b98671019a 0x35c38484910d4a 0x1c2205fc68f017e)) (q (w 0x6440c680cd89d6 0x5d406641458e1a 0x1c0411d870d02f2 0x51605f80cd828a) (w 0x1c240c18199097d 0x5e60a286a50922 0x15ec030840f0dad 0x38a101c02901d2))) (q (q (w 0x9d60b780a3009a 0x80e386820311c9 0xcfc02a802b0d0d 0xc7427882d5130e) (w 0xa410181850e02 0x239424881790ce2 0x1c3405f81450d4a 0xec343402b82e2)) (q (w 0x261c19f810100aa 0xc7427882d50946 0xac0b881850e02 0x1b5a01dc70d0b36) (w 0x1dc03d811f0b2e 0x2fe4778095812a 0xcc44bd8a4f0211 0xff405f812101c6))))) (q (q (q (q (w 0x2fe195870d01a6 0x38c4b681fb0205 0x5642ea831f0642 0x2fe04a80a1017e) (w 0x5bc08f81430341 0x25405f804d01c6 0x50c07181a0812b 0x28c13a804d023e)) (q (w 0x33c0824095812a 0x1dc03d80e30dae 0x5544b64095812a 0x94013811f152a) (w 0xac0b8803b012a 0xec06686a48077 0x1af433987088077 0x1c3435281730316))) (q (q (w 0x1c2204ac03b0d1e 0xcac38081970cda 0x2fe04a803b0d1e 0x1af40bf82250e11) (w 0xec3478095017e 0x5c42b1403b82e2 0x25601d86710056 0x19ec38440bf8656)) (q (w 0x25405f87010332 0x1c2204ac03b0ce2 0x1a3c35e80bf95e2 0x1a940c38175031e) (w 0xac01d8671012a 0x1a9426f87088057 0x5c4386804e8077 0x1a3c0ba8671012b)))) (q (q (q (w 0x1af4352803b02e6 0x2bf4405403b8656 0x624347848b14e2 0x5c401581770d7a) (w 0x644384818d0ce2 0x1c34352803b0e02 0x33606a84ae8077 0x1c0206ac1710215)) (q (w 0x50c19f8275030a 0x2a406680d501a2 0x33601d81710146 0x1b5c38080e70309) (w 0x52c0a180cf069a 0x42c01d804d02e2 0xfea04fc09f02e2 0x5c4386809f0c6a))) (q (q (w 0x5c4477409f8076 0x48407181088207 0xcfc38081850206 0x28452080d501a2) (w 0x5c438680cd013e 0x1ec36b409f8076 0x1c3c640cd80ee 0x33c06681850e02)) (q (w 0x2904384809f0136 0x1b5a003c70d0076 0x26e01f80c1003a 0x1e0b880070215) (w 0xcfc38084070309 0x7436b804d0156 0x34400381710e1a 0x354067897d019a)))))))) (q (q (q (q (q (q (q (w 0x5c4084809f0076 0x50c07386d6800f 0x5c40718105019e 0x16f204fc03b009a) (w 0x1b5a06ac0d3029a 0x41402680eb01ca 0x5c4386803b01aa 0x261c380809f030a)) (q (w 0x27e003803b00aa 0xec0b8870d14bd 0x39e11a832481ab 0x2841978341159a) (w 0x61407180770242 0xac0b8833501aa 0x1c07d809f0076 0x28404d81508207))) (q (q (w 0xb5416d833f12ee 0x26e07d803b02e2 0x1c0207dca5f0309 0x27c003809b0206) (w 0x14a4537895a8137 0x1bfc09182ff1402 0x614197806102de 0xff41fd896d0e26)) (q (w 0x94c0fd83cf0f76 0x1c6438680a10146 0x27c00382c50056 0x26c08280d303c2) (w 0x3ea015c03b02e2 0x33c386802b019a 0xec0b8809b020a 0xcfc00f80a08057)))) (q (q (q (w 0x27c0f0802b0e02 0x7da00fc1710136 0x1b5c020803f00b2 0x25dc05580a1003e) (w 0x1c0416d8987067e 0x78406980cf0056 0x1c04f809b020a 0x1e01d81710e1a)) (q (w 0x105c06781b102a5 0x1c040c280e9019a 0x7e01d817112ee 0xd7c36b804100b1) (w 0x1c340a880d3019e 0x7a015c03b02e2 0x7e380818500fe 0xae01d802b12ee))) (q (q (w 0x3445668315003d 0x7e01d802b12da 0xfc36b80c10191 0x9c0128029003e) (w 0x29040038093012e 0x23ba00fc03b0e1a 0x25dc3808185023e 0x9c012803b02e2)) (q (w 0x9e04a801f000e 0x5bc07c8ac701c5 0x9401d8171023e 0xae013801f000e) (w 0x61438080ff09e1 0x9c0b880950056 0x1eec351403f800e 0x7c0d8847f06be))))) (q (q (q (q (w 0xa4386803b0902 0xd3200fc03f000e 0x5c40688101067e 0x261c1a640298076) (w 0x7c0ac8055013a 0xac0c287010052 0x5c40038095004e 0x5c44ac40078076)) (q (w 0x2fa00fc0070ce2 0x7c38083170332 0x16aa00fc0070ce2 0x1c244b48a5106fa) (w 0x1c3438083170332 0x1c338803b02e2 0x15ac3874027803e 0x102c1be87d90e2e))) (q (q (w 0xebc0038027081a 0x60c11d4029803e 0xa42b0802b8e12 0x9c00386710076) (w 0xac33840298e1a 0xec38680291346 0x7e013801f000e 0x9c00f80910055)) (q (w 0x25a200fc0070ce2 0x3a425884b30fa6 0xcac38081990e12 0x19c401d81710e1a) (w 0x2ec2784027800e 0x12c4259814f12d2 0x1c2418b801f02e2 0x19c401386bd0306)))) (q (q (q (w 0x1e386803b000e 0x12d200fc70d011d 0x19c40bd86bd0326 0x9e06a80070d1e) (w 0x1a3c01380d70e11 0x25bc37a4027800e 0xae23e81b08053 0x1c34258896907da)) (q (w 0xfe0cf803b8966 0x4fa02cc9a50961 0x1802030c5c90c2a 0x141c48082ff0c86) (w 0x9c2a8829f0e32 0x2460fd84f680ff 0x24e386802b01c1 0x25ac0a084dd09ed))) (q (q (w 0x12c204ac3f30ac2 0x254049402b8056 0xec0d9870d0f1a 0x1c341ae894a8127) (w 0x49204ac78d0126 0x25a4255873f0692 0x6b401f870d012a 0x21e42be40958076)) (q (w 0x1842ff8645067a 0xfc35e80270f1a 0xec0d9870104d6 0x1c4c04a870507b2) (w 0x7e00f86710126 0x1e3435083110e4d 0x3e00785730a32 0x3616a82db0019)))))) (q (q (q (q (q (w 0x4637281830021 0x1cca01dc1970741 0xee558803b1412 0xd440ec80c3082d) (w 0x19c454280a4807f 0x1c341ea83d70e26 0x18442484a680c3 0x21043804061804e)) (q (w 0x3f44e181a709da 0xb4c2c484b3058a 0x7c23d86a50e32 0x10c01e80610e12) (w 0x1b5c1b083790e0a 0x8e41d583430696 0x21c41af84690702 0x105415f8463057a))) (q (q (w 0x15441558277004e 0xfc0ec8297075a 0x1b5c50a870d096e 0xa5c13b84170756) (w 0xd62030c03f03b2 0x18401f81310756 0x1b5c060841680c3 0x108c23180470756)) (q (w 0x23dc35e409384ee 0x1b5c4c2812d079e 0x1c2432b871d021a 0x9c1a58477096e) (w 0x11a403082770e1a 0x105c06c83ab0126 0x1f7c05b8708812b 0x18bc4b0871908f6)))) (q (q (q (w 0x14142e585c90cba 0x1af435284ff0c96 0x4b409480450dfe 0x117c06086d7142a) (w 0xeac0498469004e 0x242c382841701b2 0x11613b80950426 0x1c403685b1093d)) (q (w 0xee41df84a507a2 0x17342e486190c5e 0x277c226822a80db 0x18bc32d84a7094a) (w 0x1e34089871280e3 0x1c6403886150dee 0x1bfc32586a5090e 0x1b434e86f5065a))) (q (q (w 0x9c38186d50e16 0x3641b0809308d2 0xdb4382821309ce 0xe0404a834306d6) (w 0x39434780ad09ea 0x1840e580ed0d7a 0xe544c682930aa2 0xeac20b8045057a)) (q (w 0x230c325406d84ee 0x199c37a832d0dfe 0x7c23d86a50e32 0x1af42a8806d0e12) (w 0x72c4c680ed0526 0x11415e8381072a 0x11a40308277004e 0xd0c1b083ab0126))))) (q (q (q (q (w 0x254382841701b2 0x11425b8060808b 0x18632d88d0808b 0x89c10a406d8c0e) (w 0x24e517870c80e3 0x129a04ac46913bd 0x1eec29240978fea 0x27604986b88137)) (q (w 0xf1a04dc0930135 0x189204fc0790f76 0x54a052c79f0236 0x27a023c03d008e) (w 0x6a4247409f8126 0xf3c1c080968157 0x7401086c9079a 0x25e51586d68043))) (q (q (w 0x3143dd86c30a4a 0x2de0498195087e 0x20c42e688bb0291 0x15cc33f40bb82ca) (w 0x17405d80070306 0x7ac26a85e8800f 0x1af436586cf0da2 0x26b2003c05d000e)) (q (w 0x1f2c0448773105a 0xd7c4db82c505be 0x27427f829b0762 0x18343d0839310be) (w 0x1740ca86fb0116 0x11ac2f340bf8126 0x59437983810b96 0x1b8c008852f0a06)))) (q (q (q (w 0x74c0e581d50dca 0x2fc0438085038e 0x31420980d90f1a 0x17407580b7087e) (w 0x23cc0f640118126 0x360498aab001a 0x22405d80070d8d 0x20e4282800d0f96)) (q (w 0x248437d80bf079e 0x1041e284ff0536 0xe4c42f809d010a 0x440ed81df03ae) (w 0x65406280d900ba 0x1e21f80eb016e 0x1c1e68393012d 0x1e21f80c501d6))) (q (q (w 0x1e32006c46b0041 0x340b54011889e 0x104c1648011161a 0xd7c1bd80b70d3e) (w 0x65421f801d0d6e 0x31400380f10f6e 0x1782003c2770126 0xe41e6400d803a)) (q (w 0x26841f180ba8043 0x1940b5866b0a0e 0x1e1c37d821b04c2 0x68c196878d0462) (w 0x1c06c81270156 0x10fc0ca809d135a 0xe6062800501e2 0x17244d0862f0b31))))))) (q (q (q (q (q (q (w 0x9840b288310eea 0x1e3411880650436 0x26c19686fb0346 0x9dc06c80390083) (w 0x10fc0ca809d135a 0x65404e80408073 0x1dcc2a281a28083 0x21e37d82f90616)) (q (w 0x55c028805b0041 0x86093832d010e 0x10401087bb0b9d 0x36401c80f701f2) (w 0x6544d68277087e 0x24c062800501e2 0x6a456888748043 0x1eec03c809f009a))) (q (q (w 0xdec00840398126 0xf2c1d7835f092e 0x2682008c093032a 0x20c40d182310b32) (w 0xc9c2e480890c5e 0x17404281650df6 0x65404e80390022 0xa7c0e7401188d2)) (q (w 0xe2c1d783c48073 0x36401080110932 0x10fc0ca89ad04ee 0x46062800501e2) (w 0x104c09c8b091619 0x2c32020c4690043 0x1be4334405184ee 0x86c3c6405b8ede)))) (q (q (q (w 0x1bec02d846b02d6 0x16e052838112e6 0x1cac235821b0e59 0xe0404f40878e46) (w 0x14404380a500b6 0x840ca809d0826 0x9dc4d680110082 0x4606c843f000e)) (q (w 0xe2c01e8ad106bd 0x1f2a010c079013e 0x1eec010403d864e 0xcc09c40218126) (w 0x9c010803d0083 0x14078801102e2 0x460ca843f018a 0x10fc062800d012d))) (q (q (w 0x1e008800704ee 0x31400e8a2b0d69 0x461cc83ca801b 0x1c21f800d0bc2) (w 0x24c008400d8126 0xf9c1cd83cc8023 0xc62008c0110796 0x74078808b07ea)) (q (w 0x10fc062800d0022 0xcb436d400d800e 0x5c40db86910116 0xf1437183810966) (w 0x17421f8413110a 0x3400e85ef01e2 0x140a008c0c5000e 0x71c0e580110786))))) (q (q (q (q (w 0x3600680c5003a 0xf2c008c1951009 0x10fc0068007003b 0x24c008400d8126) (w 0x1c006843f0d7e 0x44042801c8023 0x24c21f8007001a 0x20142198877000f)) (q (w 0x21b4003400d8126 0x65404e400d801a 0x7600682c88023 0x861e580431455) (w 0x10fc010819510b5 0x24c00380c501de 0x257426287188043 0x188422b84a908d6))) (q (q (w 0x20f408e403d8c3e 0xfdc338803d0c0a 0xe441e58707079e 0x3bc21f86d70106) (w 0x1c0628413076e 0x8600e80210702 0x10d436b82c70d19 0xb2c077843f0b0a)) (q (w 0x1c0628021058a 0x10fc00886588043 0x25a008c021000e 0x8600380ef018a) (w 0xf6434863314b5 0x68c337844f02d6 0x1e341e787bb06f6 0xd7c19883cb0126)))) (q (q (q (w 0x1e1c5868231032a 0x20c1c883930716 0x74003843f0042 0x1c19580930022) (w 0xf32008c00701d2 0x1c008843f02da 0x21d421b80468023 0x41c01d83f1036a)) (q (w 0xf341e586b70656 0x440b8800d087e 0x24c00380210106 0xf2003c00701d2) (w 0x2c340d1816b07c6 0x3616482310f0e 0x1102008c007129d 0x4f438c401d800e))) (q (q (w 0x9c38487070dfe 0x14040ab40218d7a 0x24c047403b80a6 0x10e049835e807b) (w 0x2012023c0930781 0x24c49b40518126 0x16e049848080a7 0xfea03cc09311c9)) (q (w 0x24c42d40858126 0x22604989c6810f 0x107a047c0930dd1 0x24c1fe409b8126) (w 0x27e049823c813b 0x1582052c0930a75 0x24c3dd40ab8126 0x2ee049845c816f)))))) (q (q (q (q (q (w 0x167a05fc09305e5 0x24c0b440c18126 0x326049871a818b 0x4ea066c0931295) (w 0x24c0b340cf8126 0x34e04980e081a3 0x13a06ac09304c5 0x24c09a404f8126)) (q (w 0x386049813681af 0xce202cc09300b1 0x36447b40939142 0xadc02140e3888a) (w 0x3c62b9874481db 0x38a07bc0d9082d 0x12b2071c469079e 0x3c438140f98362))) (q (q (w 0x3ee1c4804281e3 0x3fe07880db1425 0x86a042c0850959 0x27429b41018362) (w 0x4163d481628207 0x5f42fd87971489 0x4261fb807c820f 0x1662085c48302c1)) (q (w 0x582089c1990f4e 0x47e07881651382 0xad2092c0450e0d 0x2b22062c0c50c1e) (w 0x3942224127816e 0x3941598444825b 0x4de0d68058826b 0x184209dc0f11099)))) (q (q (q (w 0x3c4152413f81e2 0x51607889668287 0xdca0a4c0f103cd 0x3c4035414b81e2) (w 0x536078822a80d7 0x127a0a7c0f103e1 0x3c400b415181e2 0x54e0788452802f)) (q (w 0xf4a03ac0f100e9 0x3c4009415581e2 0x3c607884608027 0xa1a0abc32d03f1) (w 0xd1c004415982b6 0x59e0c184f88013 0x19c2067c3f3019d 0x5a638987090b32))) (q (q (w 0x1120b6c3910579 0x5b409881738082 0x5b625b803e8263 0xfa4286823f0389) (w 0x13241de824682eb 0x5de519852b0996 0x5e60fa82231255 0x160a0bdc1510b15)) (q (w 0x130a0bec44f0802 0x186c3e2417f941e 0x1434021418388d6 0x9e41468292830b) (w 0x6260208026830f 0xeac046418b864e 0x16c25b82390252 0x4cc05e81b1007e))))) (q (q (q (q (w 0x9ec16e834c80b7 0x4a63f98458811b 0x159c0f781db0059 0x3ac21d8283064e) (w 0x38404d805101ca 0x282016c4b30962 0x1772054c0a90766 0x4840cd40e58316)) (q (w 0xae02c802a81d7 0xa4a001c18b0005 0x62e0ca8059856e 0x1bea008c0110e7d) (w 0x55c37d40818102 0x6362d9813e82af 0x3940b8802b0005 0x1b6a001c189065e))) (q (q (w 0xae19786d70066 0x13ec05181ff03b9 0x35c23580570152 0x86c00d83670e32) (w 0xcac38080030892 0x5bc09189630362 0x1e3403d819d01de 0xcbc01982c9161a)) (q (w 0x674077816f0246 0xcbc09c802b00f6 0x1074075401b885e 0x7bc3c980e700f2) (w 0x484005819d050a 0x2e01b80e9009a 0xbc2c4820109ed 0xdec0488a188057)))) (q (q (q (w 0xac05080a30016 0xcac197819d0f1a 0x13403b80050662 0x2e00d803701d2) (w 0x28c13f853109ed 0x2c3c6802b0142 0x1dc002832b033a 0x6c01b80e9009a)) (q (w 0x2e156845a800b 0x92200dc38901d9 0x129a015c1c1037e 0x552017c3d108e6) (w 0xb342d9803782a2 0x72c0ec404d805e 0x90c37540778392 0x11b42234079837e))) (q (q (w 0x246135811280f7 0x532023c389008d 0x28625384a506de 0x10a054c01f0e11) (w 0x23a072c0b71046 0xba404380c906c6 0xd9404740c9896e 0x23ac272408f8546)) (q (w 0x23c0e440e78a16 0x722047c21d051e 0x39a074c21d071a 0x9a400040eb8812) (w 0x2404521829d04ca 0x17243fc85ff0046 0x1abc3cf810b0b96 0x5e2000c11b05fe))))))))) (q (q (q (q (q (q (q (q (w 0xbac47f89010166 0x17243fc85ff0046 0x2ce08d82ff0b96 0x11e04d80470791) (w 0x172c41088d708b1 0xd8c07d409b88d6 0x3ae13b80ea81db 0x11fc07dc73f0085)) (q (w 0x4f4496865e8217 0xac0a7411388d6 0x60c37f4121901e 0x48e38c80670e0e) (w 0x14e428684dd01ad 0x97c0bb413d8a6e 0x9cc04e813c829b 0x5ac033838682a3))) (q (q (w 0x4040a88b0d0066 0x56c1998139028e 0x78c13841518f1a 0x8c40b582ff08d6) (w 0x4e40d8821b0cee 0x5463c68151161a 0x225c31587f300d9 0x19dc0b5838308d6)) (q (w 0x12409c811b0f0e 0x54458684b70362 0x58a024c2c90f1a 0xa7c340406d8906) (w 0x6ac278411b84ee 0x1a920a8c2df12ee 0x9bc00c40a98152 0xffc05e805b016e)))) (q (q (q (w 0xb5c19f896d00aa 0x6bc04684f102a2 0xb9c33882f90f1a 0x11ac2838b0102ce) (w 0x83425b815b0e32 0x1c1c38486fb0f0e 0x66389816d08ce 0x15621e89ed06ed)) (q (w 0x12dc00c82510f1a 0x50c2c540198082 0xf7c1ed865d0c5e 0x6202dc5cb0b92) (w 0x11423340198652 0x2f621280e4811b 0x6c40c1821b02d5 0x1c1c0ad8a030822))) (q (q (w 0x5f40b541518f1a 0x2f204dc78d0136 0x29540b1867100ba 0x1e3409981510136) (w 0x234022870701b2 0x6419487090df6 0x2b44be40bd8082 0xf7c0b48b09069e)) (q (w 0x11ac089858b07b6 0x1c2c0ad87190042 0x8638387130e12 0x5a4564807d0391) (w 0x9b423480e30186 0x26c00380210436 0x114317870702a2 0x2f40b0878d0b92))))) (q (q (q (q (w 0x1043848aa9011a 0xc19486fb0032 0x86020808c8033 0xc041ee83e10319) (w 0x60c12b825b0856 0x28e43d686d900da 0x1bec10686711116 0x1f623586d50e16)) (q (w 0x14141c0849d112d 0x10441fb855f0792 0xe140a4409b80ba 0xbb444b88510172) (w 0xc043fc88210bca 0x1b42e585cd0452 0x26c3e28a310db2 0x1c64235807d0502))) (q (q (w 0x1e3401f83470e0e 0x104387870b0042 0x1e1c19486fb041a 0x8600c815b096e) (w 0xf3c043809d0245 0x8dc1a38133027a 0x6402080450f1a 0x61200cc2c90042)) (q (w 0xc00c402189ba 0x7407d40198272 0xb200ec04306c6 0x640f481b911ea) (w 0x2084377816a805b 0x1e342e580d1088a 0x11c02e87c500db 0xb400f87070d4a)))) (q (q (q (w 0x5cc09c801901b2 0xc0c2378592805b 0x3440e7816b0aa2 0x172c3c6865d0022) (w 0x7c38386a5045e 0x640b9802d0082 0x1b4284402d8272 0x1a9438283290df6)) (q (w 0x3dc020801f0e0e 0xb409c801901b2 0x11bc218841a80db 0x1a9410985cb0606) (w 0x6c4256879f02d6 0x2c34068801f08ce 0x1b40b9878d0066 0xb609c8019005a))) (q (q (w 0x1e32019c0d90215 0xfcc0208237027a 0x3e2036c019005a 0xb400c807d819e) (w 0xb6001806d02e6 0x5ac237885d0979 0x1e1c58680d10d4a 0x1e3402082310272)) (q (w 0x7a036c159005a 0x1b404dc0190082 0x99c00c406d82e6 0x19c1dd40ad80da) (w 0x10438887070e0a 0x1f9c04d8159015a 0xb400c817300da 0xc0c0b540678006)))))) (q (q (q (q (q (w 0x14d43c6820b068e 0x10437f86a50ce2 0x1b401683290df6 0x6403381bb0136) (w 0x64020823a8033 0xb6210812c8033 0x1b04130806910c1 0x1a6120808a80cf)) (q (w 0x1bea036c2410665 0x904306408b849e 0x2b63d286fa8137 0x7f205ec9f30df5) (w 0x93437d40c38482 0x9dc04e80e6819f 0x346285831b01d6 0x3ae10d811b0361))) (q (q (w 0x72036c01900d9 0x3ee0ba80f98266 0x14da08dc3690f85 0x14341f48389019e) (w 0x17d42ff8060819f 0xe1c02e811280c3 0x40c01085388247 0x97c2934021813a)) (q (w 0xd5400d84388207 0x154154851c8037 0x25416c412d86ee 0x87c30285050c42) (w 0x141454440959486 0xbe41d186a108d2 0x11a410d4095812a 0xa9c4a940918122)))) (q (q (q (w 0x5f202ac37700aa 0x3040718139800e 0x1c24022821b08ce 0x10402a84b70d7a) (w 0xb1420c40c18f1a 0x30404086710122 0x1c4c00c87010f1a 0x42a048c0410e12)) (q (w 0x3643188169015a 0x1c1c091846b03c6 0xbfc35e8709008a 0x1c0437f80910e32) (w 0x2c1a056c0410032 0x1fcc03a80230172 0x196c10880150b72 0x219417387c50cc6))) (q (q (w 0x44c235805f0166 0xfc283870708ce 0xedc05684b70e22 0x1c4c38586d51552) (w 0x1c6417f86bd0e12 0x6438086ff0122 0x257c09240158082 0x204338826b07c6)) (q (w 0x1c240488719002a 0x6438086ff0e26 0x56001811d0082 0xe406c80010e31) (w 0x11400880470e0e 0x6389870b09ce 0xe24453808b09fd 0x15bc00880d70002))))) (q (q (q (q (w 0x1bfc00c87010f1a 0xa402080150e1e 0x2f2000c0030082 0x2c3445b86710702) (w 0x1c64283805f02da 0x12dc3c6810f00aa 0x1c4c388801f0d4a 0x400c87010dfe)) (q (w 0x1040148041002a 0x33c07c40018006 0x17a00ac0010f1a 0x19c402a8719011a) (w 0x1c04000878d02ae 0x12dc38886ff0032 0x10401480150082 0x1a941c080b08003))) (q (q (w 0x561f9801f0432 0x2011c2b100b1 0xa603680018006 0x86c24c84270175) (w 0x12543ed83228073 0x4cc01c8511034a 0x1e3414f80190436 0x132c266863c8073)) (q (w 0x129201fc25f0486 0x188432e80478286 0x193432383df07b6 0x116202ac527120e) (w 0x17243f9811f016a 0x166037814500d6 0x18bc32d83a5008d 0x10400c8700808f)))) (q (q (q (w 0x20c093899880bf 0xacc0c3406b8726 0x1be077896280db 0xe4035806d0dad) (w 0x10409980450436 0xe6014878d00de 0xf3c497842f012d 0x1bc01c871912be)) (q (w 0x1c4c12f80450e0e 0x402086ff0e12 0x1c6201cc05f0052 0x1c4c388814b025a) (w 0x1c0437f870b0e12 0x1e3400080410032 0x1e3201cc039096e 0x3ec3c6406b8012))) (q (q (w 0x14c04380ae80eb 0x1844f582890316 0x20c098870708d6 0x20638c82ff0e22) (w 0x1bc040842f0dad 0x1bfc384807500d6 0x402080190e02 0xe63c680390052)) (q (w 0x10bc04b8051125d 0xe4014835d00de 0x440e7406b8f1a 0x1c4c388825f00fe) (w 0x10400c87010dfe 0x6035878d0002 0x1b5c38c80830029 0x1bc21784c50e0e))))))) (q (q (q (q (q (q (w 0x6438086ff008a 0xa43c683b70082 0x600180010072 0x1af4008c0450091) (w 0x402080190e02 0x25438c4015823a 0x97c383878d12be 0x1bfc3828a03008a)) (q (w 0x402080190e02 0x1043894015802a 0x560208709002a 0x19c41ae81b10109) (w 0x1a9417e82af0053 0x7c382878d08ce 0x1c0437f86bd0e26 0x400a80410032))) (q (q (w 0xa201cc11d02e6 0x1eac0b9878d00ce 0x1a9417e8a430bfe 0x1c4c00f87050e1e) (w 0x10400c87010dfe 0x5601c8001002a 0xa613b82130959 0x4200ac0030029)) (q (w 0x17c00080410032 0x40b9807c8023 0x6dc0274039802a 0x1af401c80108093) (w 0xbc01b40118082 0x460018010805f 0x144b84037823a 0x1c043c6801101d6)))) (q (q (q (w 0x438286ff0032 0x1040b987070e12 0xf3c09e4005806e 0x18c448084a704a6) (w 0x195414484510c02 0x4075871900c2 0x1c0417e878d002a 0x1c2423680270032)) (q (w 0x1bfc0b98707022a 0x9e02080050d4a 0xe0c03d85350239 0x5cc38380270e22) (w 0x4438480050d4a 0x1c1437f80190e02 0x1f2002c0410002 0x5cc00a80050002))) (q (q (w 0x2002c2e50003 0x126c0004011864e 0x6610b8000802b 0x2013c2950001) (w 0x1410a40378256 0x10600282908073 0x2027c32f0001 0xbc4000405f85de)) (q (w 0x19e187800080c3 0x2035c12f0001 0xd5c000406f8c52 0x1ee50a800080eb) (w 0x203fc5150001 0x11e40004081861a 0x606380008107 0xcea002c00500e1))))) (q (q (q (q (w 0x7c35287190612 0x27fc45140718e02 0x814271408584ee 0x12cc07e827c8117) (w 0x105c0ec808501c2 0x1b72014c02904ee 0x24a03cc1c100f2 0xbc12a8259009a)) (q (w 0x2362ff862f009b 0x18e039838300c5 0x12e425d81030ef9 0x11d418484c08123) (w 0x256075878c8127 0x23ac27f809d1315 0xa8c14d80610a42 0x432485a3141e))) (q (q (w 0x34406281b1056a 0xb1c38240018a16 0x1a7433b40618d26 0x2b63df85ff0b92) (w 0x2ac400bc017005d 0x97c33b816b0592 0x1efc30286210bfe 0x20dc03c8091135a)) (q (w 0x1efc2ff86030f56 0x182400a80950ee6 0x280c0bb40798462 0x1cc54b82c90e1e) (w 0x18400a823104be 0x1a2c16386bc8123 0x1e43b98091015f 0x13438c40798c12)))) (q (q (q (w 0x13638587090d1e 0xb2455887770119 0xac026857302d6 0x17242f285ff0c5e) (w 0x1cc416869d0b9a 0x97401086708057 0x5a010c01504a6 0xcf409085ff0c6e)) (q (w 0x37c36a870b0042 0x5ac1648ab1028e 0x54039802b0f1a 0x1f8a00bc9ad0cee) (w 0x129401780f51142 0x2c34090846b0c6e 0x1b5438580450042 0xb2455882c7059e))) (q (q (w 0xb4400a807302d6 0x5c0308147015e 0x2543b9860900f2 0x7c44786a4802f) (w 0x354044402f8e32 0x20b4118825301a6 0x17fa026c015015a 0x2c3420986a5157e)) (q (w 0x3dc222801f005e 0x51c02680d903d2 0x19dc00a807302d6 0x26b400b8773012a) (w 0x1a942098a0c809b 0x2c3400f85511216 0x21416385850b12 0xb1404a816b1562)))))) (q (q (q (q (q (w 0x5c3b9804d05a2 0xc3b9804d015e 0x1cc54b8396802f 0xb1c06f802a809b) (w 0x133c0468a468057 0x18634e86670b92 0xe0c03080d900c5 0x1143878b0d08d6)) (q (w 0x2ac401586d50e16 0x543c3816b0592 0x182400b80950cee 0x1a9a015c9ad0ee6) (w 0x41c52581a3007a 0x540f482c70ae6 0x1c1c38a86a4807b 0x1c4438c8045003e))) (q (q (w 0x19dc00a8073007a 0x5c55880950ee6 0x13c4d680030056 0xae0f2821a802f) (w 0x1e3409c827d04d9 0x3b41e5403d802e 0x1c4cd40458792 0x142c27287df01ce)) (q (w 0xbd402f841c800f 0x2400383ef010e 0x2600b803d000f 0x764047844b004d) (w 0x32c064813104ee 0x12dc1748083010e 0x260048017007a 0x1ac27e827710e5)))) (q (q (q (w 0x5c0988009071e 0x9dc04189c2807b 0xf601e805f896e 0x29740eb81d302fd) (w 0xe3c05f815f00d6 0x5c01e805f0262 0x65413e818a807b 0x18621280e500bf)) (q (w 0x16d4525805d0cfe 0x2ac400a8573058e 0x19c402e806080c7 0x1ae00a8a4b105a) (w 0x228431b83a502f5 0x5943f1814f0b92 0x184444407984be 0x2a2030c01500ba))) (q (q (w 0x1843f180790612 0x1b54385806b059e 0x5ac5588b0d00c6 0x912042c01504be) (w 0x1eac08185df000a 0x17fc2658119028a 0x97c19e8803020a 0x12c15984fc8113)) (q (w 0xcc22287b7037a 0xd74028801f1016 0x22407a858b0e12 0x1840a786370c9e) (w 0x37c36a870b0e1e 0x1a540b58ab101ba 0xf4004808501b2 0x8c412f801709ce))))) (q (q (q (q (w 0xce4d680150ee6 0x136c16181cd0081 0x17b431d837103e6 0x47c4348103022e) (w 0x17242f8883702c2 0x22d437385ff0c06 0x2aa406f8573058e 0x106283801504be)) (q (w 0x224c18284550981 0x82426384d903a2 0x58408f803f0206 0x17243d58665106e) (w 0x12e28385ff0c06 0x15402c84d7008d 0x1c240e8846b00f2 0x1c416782cd060e))) (q (q (w 0x2aa4025833d0676 0x1b54283801504be 0x11c4531404b8e16 0x1940ae830507ca) (w 0x20fc09d861d027e 0x132c26c80ff073e 0x40c10784d7098e 0x197441b803f10d2)) (q (w 0x180c3d587f30cca 0x97c19e85ff0c02 0x1e606d80dd0a0e 0x191427784c70205) (w 0xfc2f187ab0c7e 0x1e416782cd0276 0x1c3c02580dd01b6 0x141c02086d50e16)))) (q (q (q (w 0x1e1c0b58ab1161a 0x26b400a8017076e 0x243b982310066 0x28d2019c03d0aea) (w 0x100c4b6403f8806 0x283a020c075066e 0x20c03680230516 0x18c2fe802704a6)) (q (w 0x2a040848573124e 0xb1c52581a307ee 0x8e00a8ab101be 0x12dc03a8337007d) (w 0x292c0d18a810046 0x542b980df058e 0x154c05040239562 0x1c24214865308d6))) (q (q (w 0x96401083051142 0x540358339005e 0x1c2c36a85230aea 0x172c32e84e71552) (w 0x5942e4862f0bfe 0xd244e1402f80c2 0x81c4278043014a 0x5401785c7058a)) (q (w 0xbe02f802100c2 0xe423583070b29 0x7c1228709000a 0x17fc35285df0f56) (w 0xcf408c8111028a 0x48433186d5020a 0x26404f40058e16 0x1c2400f87e7037a)))))))) (q (q (q (q (q (q (w 0x37400280f50b16 0x840908637005e 0x542738061008a 0x2ac40b5805f010e) (w 0xf4011870b161a 0x5c01987730012 0x865408040800b 0x1c4017c17b0e11)) (q (w 0x172416788a10bfe 0x1b5417b8a4b0a8a 0xba01cc25d0e16 0x44407f86a5003e) (w 0xbe38586d50232 0x1f5c15082cf0275 0x36c0178233020a 0x97431b803901ba))) (q (q (w 0x840d1888901e2 0x12dc3888053073a 0x8c36a870b000a 0x540b58ab1161a) (w 0x1dcc019803d0012 0x1e344d6801700be 0x16008804f0006 0x11ac0b0805b11ed)) (q (w 0x20428986a08013 0x1424284010176 0x8e1bf808a802f 0x9dc016807b00ed) (w 0x25b2017c0050756 0xce201809d0282 0x19da00bc0170385 0x543b280398626)))) (q (q (q (w 0x280c0a6403d8462 0x1c0438284110e1e 0x5411882c9007a 0x15ec04b403d935a) (w 0x1414353889f047e 0x15434b83cf0f5e 0x1ddc235825f120e 0x5ac2b98b0d0e6e)) (q (w 0xe2411880150aea 0xfe0028aa9003a 0x19c4352857b0dad 0x1414184889f047e) (w 0x15434b83cf07c6 0x1c04235825f120e 0xfc0b58b0d0e16 0x542ba802f0592))) (q (q (w 0x73c2a88231002e 0x162401184d306a6 0x121403f817f05c2 0x2aa41ae801d0712) (w 0x20b2011c005007a 0x1e3201ec8310572 0x5c00040238046 0x601180070046)) (q (w 0x28d4003c4030345 0x54026857304ba 0xfe00284850d12 0xcc0d183d70025) (w 0x121401f86d50e16 0x2c340b58677028e 0x1400a87730592 0x601780230002))))) (q (q (q (q (w 0x741c980270315 0x143c42784ff0236 0x15e400cc0050032 0x140008689090a) (w 0x63c689ad0046 0x8e00a80390461 0xed40db823f00d1 0x7440580450f6e)) (q (w 0x8c09b8051019a 0x1400b801506ba 0x6c00c8a0e8047 0x34c344807d13aa) (w 0x5c24280230156 0x1dcc000802f000a 0x12cc202835c8033 0x8cc33881b71016))) (q (q (w 0x7c35281110612 0x1dcc00c87070e32 0x1400a802f002e 0x4d400240018002) (w 0x26b4000878c802f 0xa7c1d640018006 0xea42504019896e 0x76401380e900de)) (q (w 0x141d58277005a 0x6600c84b70016 0xe0400e86670ced 0xd0c15e887106c2) (w 0x12dc005801504ee 0x400c803701ee 0x10f409c81008033 0x9401d80968037)))) (q (q (q (w 0x30c05380a3045a 0xf4004805d021a 0x2aa4118825f002e 0x15c00281a9002a) (w 0x57409485fe8013 0x111441f87bf0826 0x2406c82c10576 0x130400e80b705f2)) (q (w 0x11ac33b87770d66 0x1342b985070126 0xb24586800d02d6 0x8c419b825f0f0e) (w 0x12dc00d8773002a 0x2600080190aea 0x3603a800f0175 0x1a9c0888181000d))) (q (q (w 0x68a003c0150d66 0x1cc12580350dc2 0x1400a81b10cee 0x3e0338b0d08d6) (w 0x194011c35b0079 0xa2c20182530346 0x28d4003800f010e 0xb24586816b0ae6)) (q (w 0x1a2419b87730f0e 0x3403a8015000a 0x6400084b70012 0x1eac02c8860800f) (w 0x135c26c804703a2 0x130402a8305060e 0x97c38c846b0a0e 0x15d455487130036)))))) (w 0x54383870b0daa 0x98e1e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15772156062),(1,33),(2,152),(3,75263897277133681569562655),(4,41377089706725171107233740311411032095),(5,136904366055637),(7,4422075377184084268074399628001311),(8,193),(9,170157800778035604002375252347094693044241),(10,46),(11,147),(12,75263897398749570118451231),(13,1139547611030372570),(14,14228775116),(15,15100780598),(16,9187564040476259655734),(17,19647073926784454924427278),(20,9187496485932899090590),(21,139104932995297),(36,15100747921),(39,159),(56,96723363741598956489408544),(58,16711958709),(67,132505379938511),(77,62871780463806830141816879),(101,9335174030109292626078),(120,1072086299564918101250582765585),(128,139104932806862),(161,63140865398124028221031242144504447048),(164,255045873156951779398740230154),(169,36271464338120168576712728),(209,1179664),(269,16980582620),(369,15101288653),(411,16711958741),(508,32342344752912628957028366),(520,927828388281180175),(603,1917155),(709,12987070831177367224352),(740,3383583),(836,136905372278937),(875,80273610948662),(953,1572928),(966,248),(987,13960339591),(1206,98967590600758),(1238,1294366),(1364,115),(1372,10551947454772330766350),(1414,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x1a92006c0cb0201 0x1044382800f07f2 0x1342007c707002a 0xc1408b84e90292) (w 0x10ac2c9845908ae 0x162c0a98143085a 0x18e433183e109a6 0xc41b0862b0c6e)) (q (w 0x26c07880130a66 0x19c41ce851b0dae 0x8400e80870f6e 0xcdc4b68221001e) (w 0x1c6423580170d12 0x1c3c03a8009001a 0x1c243888707096e 0x1c36a870b0e02))) (q (q (w 0x1407980150032 0x26b455485750002 0x6a003c0030f1a 0x1e34015821b08f6) (w 0x260038001096e 0x1600380490009 0x2c171801d0051 0x600084b7000e)) (q (w 0x1a942ff85c91571 0x974011801f00e2 0x40d18b0d00ca 0x2400380050ee6) (w 0xc4d6878d002a 0x11009e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h95 h97 h107 h108 h115
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1010 82),Z2055,Z3615⟩,⟨Z336,Z1228,Z2362,Z3913⟩,⟨Z605,Z1507,(R Z2751 u125 125),(R Z4035 u91 91)⟩,⟨Z785,Z1852,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4148⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u107 Z2103 107),Z3726⟩,⟨Z400,(R u18 Z1299 18),Z2381,Z3940⟩,⟨Z646,Z1546,Z2805,Z4055⟩,⟨Z808,(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128),Z808⟩⟩,⟨⟨(R u65 Z232 65),Z1129,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3806⟩,⟨(R u65 Z443 65),(R u59 Z1361 59),(R u98 (R u82 Z2583 82) 98),Z3966⟩,⟨Z701,(R u95 Z1637 95),Z2946,Z4078⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3424,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z305,Z1192,(R (R Z2323 u111 111) u125 125),Z3878⟩,⟨(R Z536 u43 43),Z1440,Z2693,Z3994⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,Z3004,Z4128⟩,⟨(R u82 Z912 82),Z2029,Z3536,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1027,Z2059,Z3620⟩,⟨Z346,Z1235,Z2367,Z3918⟩,⟨(R Z616 u108 108),Z1516,Z2776,(R Z4041 u91 91)⟩,⟨Z789,Z1881,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4154 u115 115)⟩⟩,⟨⟨Z185,(R u18 Z1087 18),Z2117,Z3739⟩,⟨Z404,(R u82 Z1319 82),(R (R Z2460 u47 47) u64 64),Z3946⟩,⟨Z653,(R u127 (R u95 Z1588 95) 127),(R (R Z2883 u55 55) u64 64),Z4060⟩,⟨Z814,(R u98 Z1936 98),Z3319,Z814⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u55 55),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3829⟩,⟨(R u65 Z450 65),Z1401,(R u59 Z2602 59),Z3974⟩,⟨Z713,Z1644,(R (R Z2960 u123 123) u125 125),Z4104⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2008 u111 111) u119 119),Z3460,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z310,Z1200,Z2329,Z3896⟩,⟨(R u107 Z545 107),(R (R Z1470 u31 31) u61 61),Z2706,(R Z4006 u115 115)⟩,⟨(R u95 Z756 95),(R u107 Z1790 107),(R u63 (R u59 Z3019 59) 63),Z4134⟩,⟨Z934,Z2040,Z3543,Z934⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1043,Z2063,Z3641⟩,⟨Z378,Z1260,Z2371,Z3925⟩,⟨Z622,Z1535,Z2787,(R Z4045 u91 91)⟩,⟨Z793,Z1893,(R (R Z3199 u61 61) u64 64),Z4161⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R u34 Z2137 34),Z3759⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3954⟩,⟨Z664,(R u127 (R u95 Z1599 95) 127),Z2904,Z4069⟩,⟨Z818,(R u98 Z1943 98),Z3327,Z818⟩⟩,⟨⟨Z281,(R Z1178 u119 119),Z2242,Z3848⟩,⟨Z497,Z1413,(R Z2617 u55 55),Z3979⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2965,(R Z4108 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,Z3467,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z318,Z1217,Z2341,(R Z3901 u91 91)⟩,⟨(R Z559 u91 91),(R u95 Z1475 95),(R (R Z2724 u55 55) u61 61),Z4014⟩,⟨Z777,(R u34 Z1811 34),(R u63 (R u59 Z3031 59) 63),Z4138⟩,⟨(R u18 Z972 18),Z2044,Z3572,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1064,(R u107 Z2093 107),Z3684⟩,⟨Z387,(R Z1282 u91 91),Z2377,Z3933⟩,⟨Z633,Z1540,Z2794,(R Z4049 u91 91)⟩,⟨Z797,(R Z1901 u97 97),Z3222,Z797⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1115 82),(R u98 Z2160 98),Z3792⟩,⟨(R u1 Z426 1),(R u59 Z1350 59),(R u34 (R u18 Z2557 18) 34),Z3960⟩,⟨Z671,(R (R Z1629 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z4074⟩,⟨Z822,(R (R Z1979 u47 47) u55 55),Z3339,Z822⟩⟩,⟨⟨Z293,Z1187,(R (R Z2299 u47 47) u61 61),Z3868⟩,⟨Z512,Z1436,Z2654,Z3985⟩,⟨Z723,(R u98 Z1739 98),Z2995,Z4113⟩,⟨(R u82 Z906 82),Z2021,Z3495,(R u82 Z906 82)⟩⟩,⟨⟨Z330,Z1224,Z2357,Z3908⟩,⟨Z593,Z1500,Z2736,Z4025⟩,⟨Z781,(R u98 Z1829 98),(R u59 Z3074 59),(R Z4142 u115 115)⟩,⟨(R u82 Z1000 82),Z2051,Z3595,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1011 82),Z2056,Z3617⟩,⟨Z341,Z1229,Z2363,Z3914⟩,⟨Z612,Z1510,(R (R Z2752 u119 119) u125 125),(R Z4036 u91 91)⟩,⟨Z786,Z1866,(R (R Z3119 u123 123) u128 128),Z4150⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),(R u107 Z2106 107),Z3733⟩,⟨Z401,(R u18 Z1303 18),Z2435,Z3942⟩,⟨Z648,Z1547,Z2859,Z4056⟩,⟨Z810,(R u34 Z1918 34),(R (R Z3227 u125 125) u128 128),Z810⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1151 u31 31) u55 55),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3816⟩,⟨(R u65 Z446 65),(R Z1362 u31 31),(R u98 (R u82 Z2586 82) 98),Z3969⟩,⟨Z702,(R u95 Z1638 95),Z2948,Z4079⟩,⟨(R u18 (R u1 Z838 1) 18),Z1988,Z3445,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z307,Z1196,(R (R Z2325 u111 111) u125 125),Z3879⟩,⟨Z539,(R Z1441 u91 91),(R Z2696 u115 115),Z3998⟩,⟨(R (R Z748 u31 31) u47 47),(R u107 Z1777 107),Z3007,Z4129⟩,⟨(R u82 Z914 82),Z2031,Z3538,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1032,Z2060,Z3632⟩,⟨Z347,Z1236,Z2368,Z3919⟩,⟨(R Z617 u108 108),Z1529,Z2781,(R Z4042 u91 91)⟩,⟨Z790,Z1882,(R (R Z3123 u108 108) u128 128),(R Z4155 u115 115)⟩⟩,⟨⟨Z187,(R u18 Z1094 18),(R u34 Z2119 34),Z3741⟩,⟨Z405,(R u82 Z1323 82),Z2476,Z3949⟩,⟨Z654,(R u127 (R u95 Z1589 95) 127),(R (R Z2884 u55 55) u64 64),Z4063⟩,⟨Z815,(R u98 Z1937 98),Z3320,Z815⟩⟩,⟨⟨Z244,(R u95 Z1157 95),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3830⟩,⟨(R u65 Z452 65),Z1404,(R u59 Z2603 59),(R Z3975 u115 115)⟩,⟨Z714,Z1649,(R (R Z2961 u123 123) u125 125),Z4105⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),Z3462,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z314,Z1202,Z2332,Z3897⟩,⟨(R u107 Z547 107),(R (R Z1471 u31 31) u61 61),Z2710,Z4009⟩,⟨(R u95 Z762 95),(R (R Z1795 u97 97) u115 115),(R u63 (R u59 Z3023 59) 63),(R Z4135 u115 115)⟩,⟨Z935,Z2041,Z3553,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1046,Z2064,Z3661⟩,⟨Z380,Z1268,Z2374,Z3928⟩,⟨Z625,Z1536,Z2788,(R Z4046 u91 91)⟩,⟨Z794,Z1894,(R (R Z3200 u61 61) u64 64),Z4167⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1109 82),(R u98 Z2148 98),Z3762⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3955 u115 115)⟩,⟨Z665,(R u95 (R Z1600 u91 91) 95),(R (R Z2906 u119 119) u128 128),Z4070⟩,⟨Z819,(R u98 Z1944 98),Z3328,Z819⟩⟩,⟨⟨Z282,Z1182,(R Z2247 u43 43),Z3849⟩,⟨Z498,Z1418,Z2647,Z3980⟩,⟨Z719,(R u98 Z1735 98),Z2989,Z4109⟩,⟨(R u82 Z901 82),Z2016,Z3488,(R u82 Z901 82)⟩⟩,⟨⟨Z320,Z1218,Z2343,Z3902⟩,⟨Z565,(R u95 Z1485 95),(R (R Z2726 u55 55) u61 61),Z4016⟩,⟨Z778,(R u34 Z1813 34),(R u63 (R u59 Z3036 59) 63),Z4139⟩,⟨(R u18 Z974 18),Z2045,Z3582,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1069,Z2096,Z3686⟩,⟨Z389,Z1288,Z2378,(R Z3934 u115 115)⟩,⟨Z634,Z1541,Z2795,Z4050⟩,⟨Z804,(R Z1903 u97 97),Z3223,Z804⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),(R u98 Z2161 98),Z3799⟩,⟨(R u65 Z434 65),(R u59 Z1351 59),(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨Z692,(R (R Z1630 u31 31) u64 64),(R Z2911 u128 128),Z4075⟩,⟨Z823,(R (R Z1982 u47 47) u55 55),Z3341,Z823⟩⟩,⟨⟨(R Z296 u66 66),Z1188,(R (R Z2300 u47 47) u61 61),Z3873⟩,⟨Z513,Z1437,Z2671,Z3986⟩,⟨Z724,(R u98 Z1740 98),Z2997,Z4124⟩,⟨(R u82 Z907 82),Z2025,Z3496,(R u82 Z907 82)⟩⟩,⟨⟨Z331,Z1225,Z2358,Z3909⟩,⟨Z594,Z1501,(R (R Z2747 u119 119) u125 125),(R Z4028 u115 115)⟩,⟨Z782,(R u98 Z1837 98),(R u59 Z3075 59),Z4144⟩,⟨(R u82 Z1007 82),Z2052,Z3596,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),Z2057,Z3618⟩,⟨Z342,Z1230,Z2364,Z3916⟩,⟨(R Z613 u108 108),Z1513,Z2753,(R Z4038 u91 91)⟩,⟨Z787,Z1872,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4152⟩⟩,⟨⟨Z172,(R u18 Z1081 18),Z2109,Z3735⟩,⟨Z402,(R u18 Z1306 18),(R (R Z2458 u47 47) u64 64),(R Z3944 u91 91)⟩,⟨Z651,Z1548,(R (R Z2880 u55 55) u64 64),Z4058⟩,⟨Z812,(R u34 Z1922 34),Z3317,Z812⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1153 u31 31) u55 55),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3826⟩,⟨(R u65 Z447 65),Z1394,(R u98 (R u82 Z2587 82) 98),Z3971⟩,⟨Z703,(R u95 Z1640 95),Z2958,(R Z4091 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2005 u111 111) u119 119),Z3456,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z308,Z1197,(R (R Z2326 u111 111) u125 125),Z3881⟩,⟨(R u107 Z542 107),Z1447,(R Z2697 u115 115),Z4000⟩,⟨(R (R Z749 u31 31) u47 47),Z1779,Z3016,Z4131⟩,⟨(R u82 (R Z916 u66 66) 82),Z2033,Z3540,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1038,Z2061,Z3633⟩,⟨Z352,Z1247,Z2369,Z3921⟩,⟨Z618,Z1533,Z2782,(R Z4043 u91 91)⟩,⟨Z791,Z1887,Z3177,(R Z4156 u115 115)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),(R u34 Z2131 34),Z3756⟩,⟨Z406,(R u82 Z1325 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3951⟩,⟨Z659,(R u127 (R u95 Z1594 95) 127),Z2897,Z4064⟩,⟨Z816,(R u98 Z1938 98),Z3321,Z816⟩⟩,⟨⟨Z275,Z1158,Z2236,Z3831⟩,⟨Z460,Z1406,(R u59 Z2609 59),Z3976⟩,⟨Z715,(R Z1658 u128 128),(R Z2962 u123 123),Z4106⟩,⟨(R u18 Z891 18),(R (R Z2010 u111 111) u119 119),Z3464,(R u18 Z891 18)⟩⟩,⟨⟨Z315,Z1212,Z2333,Z3899⟩,⟨(R u107 Z551 107),(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4010⟩,⟨(R u95 Z767 95),Z1799,(R u63 (R u59 Z3025 59) 63),Z4136⟩,⟨Z936,Z2042,Z3560,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1048,(R Z2088 u43 43),Z3680⟩,⟨Z383,Z1271,Z2375,Z3930⟩,⟨Z628,Z1538,Z2789,(R Z4047 u91 91)⟩,⟨Z795,Z1898,(R (R Z3201 u61 61) u64 64),Z795⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1113 82),(R u98 Z2151 98),Z3763⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2488,Z3956⟩,⟨Z666,Z1606,(R (R Z2907 u119 119) u128 128),Z4072⟩,⟨Z820,(R u98 Z1948 98),Z3335,Z820⟩⟩,⟨⟨Z287,Z1184,Z2285,Z3854⟩,⟨(R Z509 u66 66),Z1432,Z2652,(R Z3983 u91 91)⟩,⟨Z720,(R u98 Z1736 98),Z2992,Z4110⟩,⟨(R u82 Z902 82),Z2019,Z3489,(R u82 Z902 82)⟩⟩,⟨⟨Z323,Z1222,Z2345,Z3903⟩,⟨Z575,(R u95 Z1487 95),Z2732,(R Z4017 u91 91)⟩,⟨Z779,(R u98 Z1826 98),Z3071,Z4140⟩,⟨(R u18 Z981 18),Z2046,Z3589,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1070,Z2100,Z3696⟩,⟨Z391,(R u18 Z1290 18),Z2379,Z3938⟩,⟨Z639,Z1542,Z2802,Z4051⟩,⟨Z805,Z1905,(R (R Z3224 u125 125) u128 128),Z805⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R Z2166 u108 108),Z3801⟩,⟨(R u65 Z437 65),(R u59 Z1356 59),(R u34 (R u18 Z2561 18) 34),(R Z3964 u91 91)⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),Z2912,Z4076⟩,⟨Z824,(R (R Z1983 u47 47) u55 55),Z3385,Z824⟩⟩,⟨⟨Z300,Z1190,(R (R Z2302 u47 47) u61 61),Z3874⟩,⟨Z517,Z1438,Z2690,Z3987⟩,⟨Z735,(R u98 Z1742 98),Z2998,Z4126⟩,⟨(R u82 Z909 82),Z2026,Z3521,(R u82 Z909 82)⟩⟩,⟨⟨Z333,Z1226,Z2359,Z3911⟩,⟨Z597,Z1503,(R (R Z2748 u119 119) u125 125),Z4030⟩,⟨Z783,(R u98 Z1838 98),(R u59 Z3081 59),Z4145⟩,⟨(R u82 Z1008 82),Z2053,Z3613,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,Z2058,Z3619⟩,⟨Z345,Z1231,Z2365,Z3917⟩,⟨(R Z614 u108 108),Z1515,Z2755,(R Z4040 u91 91)⟩,⟨Z788,Z1874,(R (R Z3121 u108 108) u123 123),(R Z4153 u115 115)⟩⟩,⟨⟨Z184,(R u18 Z1083 18),(R Z2115 u97 97),Z3738⟩,⟨Z403,(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z3945⟩,⟨Z652,(R u127 (R u95 Z1583 95) 127),(R (R Z2881 u55 55) u64 64),(R Z4059 u115 115)⟩,⟨Z813,(R u98 Z1932 98),Z3318,Z813⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1154 u31 31) u55 55),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3827⟩,⟨(R u65 Z449 65),Z1400,(R u59 Z2596 59),Z3972⟩,⟨Z706,Z1643,(R (R Z2959 u123 123) u125 125),Z4093⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z3458,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z309,Z1199,(R (R Z2328 u111 111) u125 125),Z3895⟩,⟨Z543,(R (R Z1469 u31 31) u61 61),Z2700,(R Z4005 u115 115)⟩,⟨(R (R Z750 u31 31) u47 47),(R u107 Z1781 107),Z3017,Z4132⟩,⟨Z924,Z2039,Z3542,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1039,Z2062,Z3639⟩,⟨Z356,Z1259,Z2370,(R Z3923 u91 91)⟩,⟨Z621,Z1534,Z2783,(R (R Z4044 u91 91) u115 115)⟩,⟨Z792,Z1892,(R (R Z3198 u61 61) u64 64),(R Z4157 u115 115)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),(R u34 Z2134 34),Z3758⟩,⟨(R u1 Z408 1),(R u82 Z1328 82),(R (R Z2483 u108 108) u111 111),Z3952⟩,⟨Z663,(R u127 (R u95 Z1595 95) 127),Z2898,Z4067⟩,⟨Z817,(R u98 Z1942 98),Z3325,Z817⟩⟩,⟨⟨Z277,(R u95 Z1169 95),Z2241,Z3832⟩,⟨Z486,Z1411,(R u59 Z2614 59),Z3977⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4107⟩,⟨(R u18 Z894 18),Z2011,Z3465,(R u18 Z894 18)⟩⟩,⟨⟨Z317,Z1215,Z2339,Z3900⟩,⟨(R u107 Z556 107),(R u95 Z1474 95),(R (R Z2722 u55 55) u61 61),Z4012⟩,⟨(R Z772 u111 111),(R u34 Z1810 34),(R u63 (R u59 Z3029 59) 63),Z4137⟩,⟨(R (R Z967 u91 91) u115 115),Z2043,Z3561,(R (R Z967 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1058,(R u107 Z2091 107),Z3682⟩,⟨Z385,Z1280,Z2376,Z3931⟩,⟨Z631,Z1539,Z2793,(R Z4048 u91 91)⟩,⟨Z796,(R Z1900 u97 97),Z3221,Z796⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1114 82),(R u98 Z2152 98),Z3764⟩,⟨(R u1 Z424 1),(R u59 Z1345 59),(R (R Z2537 u97 97) u115 115),Z3957⟩,⟨Z670,(R (R Z1628 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),(R Z4073 u115 115)⟩,⟨Z821,Z1958,Z3337,Z821⟩⟩,⟨⟨Z288,Z1185,(R (R Z2297 u47 47) u61 61),Z3866⟩,⟨(R Z510 u66 66),Z1433,Z2653,(R Z3984 u91 91)⟩,⟨Z721,(R u98 Z1737 98),Z2994,Z4112⟩,⟨(R u82 Z903 82),Z2020,Z3491,(R u82 Z903 82)⟩⟩,⟨⟨Z328,Z1223,Z2356,Z3906⟩,⟨Z592,(R Z1498 u125 125),Z2733,Z4019⟩,⟨Z780,(R u98 Z1828 98),(R u59 Z3073 59),(R Z4141 u115 115)⟩,⟨(R u18 Z984 18),Z2047,Z3591,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1074,(R u107 Z2102 107),Z3697⟩,⟨Z395,(R u18 Z1297 18),Z2380,Z3939⟩,⟨Z645,Z1545,Z2804,Z4053⟩,⟨Z807,(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),Z807⟩⟩,⟨⟨(R u65 Z231 65),Z1126,(R u107 Z2211 107),Z3803⟩,⟨(R u65 Z441 65),(R u59 Z1357 59),(R u98 (R u82 Z2577 82) 98),Z3965⟩,⟨Z695,(R u95 Z1634 95),(R u59 Z2916 59),Z4077⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1984 u47 47) u55 55),Z3399,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z302,Z1191,Z2311,Z3875⟩,⟨Z518,Z1439,Z2691,Z3988⟩,⟨(R Z746 u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3003,(R Z4127 u115 115)⟩,⟨(R u82 Z910 82),Z2028,Z3524,(R u82 Z910 82)⟩⟩,⟨⟨Z335,Z1227,Z2361,(R Z3912 u115 115)⟩,⟨Z599,Z1504,(R (R Z2750 u119 119) u125 125),(R Z4034 u91 91)⟩,⟨Z784,(R u98 Z1841 98),Z3112,Z4146⟩,⟨(R u82 Z1009 82),Z2054,Z3614,(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
