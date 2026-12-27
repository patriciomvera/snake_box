import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510351) (lf 14564368595) (lf 95668115193886)) (node (lf 113811198697611) (lf 1515577) (lf 127558852821190) (lf 113262180548666)) (node (lf 120409073885339) (lf 35738154893344) (lf 63228563054643) (lf 133057014022256)) (node (lf 1859747) (lf 7315628109) (lf 3195205) (lf 1859747))) (node (node (lf 10134610055) (lf 132503030849681) (lf 66526963769417) (lf 11678277678)) (node (lf 10403094675) (lf 136901614280857) (lf 136905372803273) (lf 131954281152576)) (node (lf 846763051944411276) (lf 1745101) (lf 16712114357) (lf 846763051944411276)) (node (lf 127005338427527) (lf 114363102478534) (lf 3285391) (lf 127005338427527))) (node (node (lf 10403029131) (lf 92487031301390908245950482) (lf 14698561738) (lf 16241279011)) (node (lf 87421443301523) (lf 846779546229620890) (lf 129207784521898) (lf 15033172054)) (node (lf 53328528793617) (lf 7047159881) (lf 136905641238745) (lf 53328528793617)) (node (lf 15637815465) (lf 101553310987325458780586000) (lf 126453501706256) (lf 15637815465))) (node (node (lf 112711552966797) (lf 12416622771) (lf 123709555343520) (lf 136351119769646)) (node (lf 7969822190145161576596) (lf 12685058205) (lf 62129655578672) (lf 128657893703776)) (node (lf 88521223381137) (lf 120410416455883) (lf 3195139) (lf 88521223381137)) (node (lf 4094042157) (lf 132506252353681) (lf 86871887822876) (lf 4094042157)))) (node (node (node (lf 1138823) (lf 1450033) (lf 14564368533) (lf 10603749406)) (node (lf 1187857) (lf 35737953542169) (lf 1908841) (lf 12483076154)) (node (lf 8043618172539877081226) (lf 12953559217) (lf 133605898215603) (lf 8043618172539877081226)) (node (lf 1482915) (lf 15906480331) (lf 3162443) (lf 1482915))) (node (node (lf 13355901063) (lf 106114751733905) (lf 136904298930377) (lf 12483584058)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 1117024664621220008) (lf 14630469699)) (node (lf 10805829783) (lf 56630687948871) (lf 991319) (lf 10805829783)) (node (lf 1384489) (lf 1712209) (lf 83572547584016) (lf 1384489))) (node (node (lf 13624270987) (lf 133603213631667) (lf 53332555817045) (lf 100067235512366)) (node (lf 100615582834823) (lf 35738222026781) (lf 16175177963) (lf 16107044950)) (node (lf 35736342732817) (lf 13490512009) (lf 136905574121688) (lf 35736342732817)) (node (lf 58827026571307) (lf 123709085573321) (lf 136349106503696) (lf 58827026571307))) (node (node (lf 25840603766799) (lf 16443187381) (lf 133606435250403) (lf 113261912113206)) (node (lf 32437673631771) (lf 1581239) (lf 132507057856689) (lf 15435874405)) (node (lf 123708011454621) (lf 129207314800843) (lf 3178789) (lf 123708011454621)) (node (lf 12684992683) (lf 1728595) (lf 105563585773596) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 62125695688745) (lf 396364601467912214) (lf 123155906297886)) (node (lf 114908697059469) (lf 66524816023577) (lf 66528037642313) (lf 133053390143546)) (node (lf 3394471143134332141580) (lf 106115557171361) (lf 133605831098546) (lf 3394471143134332141580)) (node (lf 98967590600866) (lf 15906480269) (lf 3318163) (lf 98967590600866))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 1117015867454554312) (lf 704547)) (node (lf 86321931657363) (lf 32989308665882) (lf 59380809351210) (lf 13825130574)) (node (lf 18144022470681) (lf 127007486173319) (lf 942135) (lf 18144022470681)) (node (lf 3825606697) (lf 62127843434569) (lf 95667175669776) (lf 3825606697))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 1843297) (lf 11677646894)) (node (lf 3246879176145877778452) (lf 12685107381) (lf 15906726061) (lf 14630559834)) (node (lf 53330676293649) (lf 15638143177) (lf 16443613373) (lf 53330676293649)) (node (lf 58827831861259) (lf 123709085573265) (lf 100065759117336) (lf 58827831861259))) (node (node (lf 25840603750407) (lf 1499191) (lf 827491) (lf 12214640694)) (node (lf 32437673615379) (lf 1532079) (lf 132506990739632) (lf 16643981413)) (node (lf 8265006124671624773776) (lf 981897982156300426) (lf 3326245) (lf 8265006124671624773776)) (node (lf 15906349229) (lf 133605361344659) (lf 123155772080156) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 62126769446957) (lf 53332287348809) (lf 131951999451166)) (node (lf 7674638256168252850316) (lf 101717107875993) (lf 132506789404873) (lf 119859653066816)) (node (lf 103914386186381) (lf 811075) (lf 136905641320629) (lf 103914386186381)) (node (lf 127005338443943) (lf 43985767317518) (lf 3309929) (lf 127005338443943))) (node (node (lf 900812294115631238) (lf 1466419) (lf 50583642456090) (lf 15033720928)) (node (lf 954862087250813074) (lf 12685107371) (lf 130307900137643) (lf 131955220676686)) (node (lf 18144022437905) (lf 5436416071) (lf 2039929) (lf 18144022437905)) (node (lf 12416524455) (lf 62128917192781) (lf 113259361976336) (lf 12416524455))) (node (node (lf 86321394720907) (lf 4094074931) (lf 53332220182560) (lf 126455514972206)) (node (lf 119309428007061) (lf 12953559221) (lf 15906480301) (lf 133055537627226)) (node (lf 88521357598865) (lf 58829979639883) (lf 1933500) (lf 88521357598865)) (node (lf 6862972516324592599178) (lf 132505178579089) (lf 123155503644696) (lf 6862972516324592599178))) (node (node (lf 87420906365063) (lf 12416639143) (lf 7047274535) (lf 133053121708086)) (node (lf 87421711769739) (lf 1433759) (lf 1990771) (lf 136354877866086)) (node (lf 811043) (lf 6241755211) (lf 3162419) (lf 811043)) (node (lf 26391433527334) (lf 1744981) (lf 133051376877596) (lf 26391433527334))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 16443416787) (lf 100066161770526)) (node (lf 113810124955783) (lf 35737953558553) (lf 127558852821158) (lf 12482953274)) (node (lf 6862900449933387776138) (lf 35738154827808) (lf 134706483716307) (lf 136355548954736)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 3227973) (lf 10773348927599370633250))) (node (node (lf 11208351879) (lf 106114751766673) (lf 136904298930389) (lf 12214255651)) (node (lf 12013707411) (lf 136902151184553) (lf 136905372803241) (lf 133053792796736)) (node (lf 846764701413179532) (lf 14228750536) (lf 16443416757) (lf 846764701413179532)) (node (lf 127005875298439) (lf 114363102478478) (lf 3252619) (lf 127005875298439))) (node (node (lf 13624254603) (lf 133602945179827) (lf 14698561690) (lf 16241680498)) (node (lf 100615582834835) (lf 1548349) (lf 1941613) (lf 827478)) (node (lf 53330676293663) (lf 14027399367) (lf 136905641238713) (lf 53330676293663)) (node (lf 15637881001) (lf 123709085573325) (lf 128652524994576) (lf 15637881001))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 1859683) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 12684992669) (lf 62129655382064) (lf 131956428636256)) (node (lf 106113677893785) (lf 129206509478091) (lf 3293443) (lf 106113677893785)) (node (lf 3288702989) (lf 8265082710607389065360) (lf 95667980976156) (lf 3288702989)))) (node (node (node (lf 1204359) (lf 35737416622125) (lf 16443416725) (lf 113260301500446)) (node (lf 1771031555610981269512) (lf 66524816023605) (lf 66528037642343) (lf 126456320278586)) (node (lf 1286173) (lf 12953559201) (lf 134156727894226) (lf 1286173)) (node (lf 1417385) (lf 13758980237) (lf 3293515) (lf 1417385))) (node (node (lf 13356032135) (lf 132504104607913) (lf 123709622395033) (lf 12886237248)) (node (lf 14161240211) (lf 9150449853405433594024) (lf 1925227) (lf 15435874371)) (node (lf 10671579287) (lf 47834057990151) (lf 991287) (lf 10671579287)) (node (lf 3288670247) (lf 53331750412365) (lf 85771570872336) (lf 3288670247))) (node (node (lf 11476885643) (lf 133602945163411) (lf 53332555816989) (lf 102266258800686)) (node (lf 711652314142883974) (lf 33539064504349) (lf 132507057873101) (lf 16241279062)) (node (lf 53330676293661) (lf 14564335817) (lf 136905574121656) (lf 53330676293661)) (node (lf 58827831877675) (lf 132505178595529) (lf 85772107743256) (lf 58827831877675))) (node (node (lf 43432789811215) (lf 12685058197) (lf 128658297348258) (lf 12214517814)) (node (lf 50029859676187) (lf 1581231) (lf 132507057660081) (lf 15704342629)) (node (lf 123705863905425) (lf 120410416439435) (lf 3195173) (lf 123705863905425)) (node (lf 15906218155) (lf 50033618231379) (lf 113260167282716) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 35737416622097) (lf 1777753) (lf 10604027934)) (node (lf 88520417992841) (lf 94300641405253634983526424) (lf 66528037642281) (lf 136351925076026)) (node (lf 103914654638235) (lf 869298094524989600) (lf 2007157) (lf 103914654638235)) (node (lf 1368103) (lf 1062963875027697804) (lf 3162467) (lf 1368103))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 1008925627771322520) (lf 1335382)) (node (lf 99516339658901) (lf 32989308600346) (lf 59380809154602) (lf 119860592590926)) (node (lf 18144022470673) (lf 113263121064070) (lf 843863) (lf 18144022470673)) (node (lf 7046897705) (lf 62128917192783) (lf 100065222246416) (lf 7046897705))) (node (node (lf 1155085) (lf 8929061901273685835922) (lf 53332555800657) (lf 119858445107246)) (node (lf 119307280507029) (lf 12685107373) (lf 16175177933) (lf 126458467762266)) (node (lf 88521357631641) (lf 15638012041) (lf 1999084) (lf 88521357631641)) (node (lf 90067113590792198824411146) (lf 132505178595473) (lf 105563317338136) (lf 90067113590792198824411146))) (node (node (lf 43433863667727) (lf 3825655859) (lf 860261) (lf 126456051843126)) (node (lf 32437673615371) (lf 1532063) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 319523) (lf 1053955576194228362) (lf 3162407) (lf 319523)) (node (lf 15906218125) (lf 119860996235410) (lf 126454307012636) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 66526963769431) (lf 133051511095326)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 132506789404841) (lf 123158187999296)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 16443662549) (lf 720662262378037388)) (node (lf 100616656707719) (lf 43985767284750) (lf 3342697) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 63225878454323) (lf 50583642390554) (lf 15435874339)) (node (lf 1237015) (lf 12685107355) (lf 129758144512202) (lf 133054732320846)) (node (lf 35736342749209) (lf 4899528713) (lf 8121032793) (lf 35736342749209)) (node (lf 15637749927) (lf 62127843418129) (lf 9664380944) (lf 15637749927))) (node (node (lf 112709673787531) (lf 4094107701) (lf 15101264080) (lf 128654538260526)) (node (lf 101715631349897) (lf 106115557073053) (lf 1080994218401956012) (lf 136354072559706)) (node (lf 123705863954585) (lf 58829979607051) (lf 16376496316) (lf 123705863954585)) (node (lf 8633859947400709554314) (lf 132506252353737) (lf 131951596797976) (lf 8633859947400709554314))) (node (node (lf 113809185431687) (lf 12282388647) (lf 128108608643271) (lf 136351656640566)) (node (lf 120407194837147) (lf 864793395251757214) (lf 7718330451) (lf 131957099724906)) (node (lf 1368227) (lf 7315497035) (lf 3211577) (lf 1368227)) (node (lf 26391433527310) (lf 6241853525) (lf 136349911810076) (lf 26391433527310))))) (node (node (node (node (lf 548871) (lf 11745452199) (lf 14295916693) (lf 102265185058846)) (node (lf 113811198697607) (lf 66524816023607) (lf 127558852591782) (lf 119859250413626)) (node (lf 8043618172539944263826) (lf 35737886392352) (lf 134706483716275) (lf 136355683172466)) (node (lf 1384611) (lf 7315496973) (lf 3293509) (lf 1384611))) (node (node (lf 13355835527) (lf 132504104607917) (lf 123709622493337) (lf 12215148598)) (node (lf 12013723795) (lf 136902151184537) (lf 136904835670185) (lf 136352327729216)) (node (lf 1302559) (lf 1630279) (lf 991347) (lf 1302559)) (node (lf 6715398561535624495238) (lf 114363102445710) (lf 3187075) (lf 6715398561535624495238))) (node (node (lf 10403045515) (lf 133603213615283) (lf 14698496154) (lf 16643981347)) (node (lf 87421443301511) (lf 35738222026805) (lf 62129722712141) (lf 15435874390)) (node (lf 35736342732825) (lf 14564270279) (lf 136905641107641) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 132505178595533) (lf 131951059927056) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 63229100089443) (lf 105565330604086)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 62129386946608) (lf 133055940280416)) (node (lf 123705863938201) (lf 113813212455051) (lf 3350935) (lf 123705863938201)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 100066027552796) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 62125695688749) (lf 5973401683) (lf 10603905054)) (node (lf 2951695242168969052172) (lf 35737953443865) (lf 62129454243913) (lf 128655343566906)) (node (lf 2213753419977885646860) (lf 12953526449) (lf 134156727894194) (lf 2213753419977885646860)) (node (lf 1482921) (lf 15906513101) (lf 3342667) (lf 1482921))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 136904298930329) (lf 1335363)) (node (lf 14161436819) (lf 1531963) (lf 59930564976683) (lf 15704342595)) (node (lf 720663361889681550) (lf 127007486189767) (lf 942183) (lf 720663361889681550)) (node (lf 3825541159) (lf 62127843434573) (lf 86871082516496) (lf 3825541159))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 53332555767837) (lf 105564793733166)) (node (lf 819738705199775878) (lf 11658617006051033448476) (lf 132507057873069) (lf 16643981398)) (node (lf 35736342700049) (lf 15638077641) (lf 136905573990584) (lf 35736342700049)) (node (lf 32438747488267) (lf 114912858284177) (lf 86871619387416) (lf 32438747488267))) (node (node (lf 43433863553039) (lf 16443220149) (lf 133056343859362) (lf 119858981978166)) (node (lf 32437539397651) (lf 1581215) (lf 132506789224625) (lf 16107044965)) (node (lf 123708011454609) (lf 129206509461643) (lf 3260709) (lf 123708011454609)) (node (lf 12685025453) (lf 133605361361107) (lf 10469687324) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 62126769446959) (lf 53332287348821) (lf 126454441230366)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 108807751456828358694338600) (lf 113262583201856)) (node (lf 86322065875085) (lf 614467) (lf 16712114419) (lf 86322065875085)) (node (lf 56628003282983) (lf 1695823) (lf 3178857) (lf 56628003282983))) (node (node (lf 110511187435657) (lf 8855301943827497320592) (lf 1117012018828214424) (lf 14631067738)) (node (lf 117108525703317) (lf 32438948806682) (lf 58830449360938) (lf 123159127523406)) (node (lf 35736342749213) (lf 126457260597382) (lf 843831) (lf 35736342749213)) (node (lf 7046766601) (lf 53331750412305) (lf 102264245534736) (lf 7046766601))) (node (node (lf 9887797121270329483274) (lf 1482805) (lf 53332488683552) (lf 123156980039726)) (node (lf 119307817394327) (lf 12685107357) (lf 16175177901) (lf 128657491050586)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 16376496316) (lf 88521357631633)) (node (lf 102815948431499) (lf 132506252353741) (lf 113259898847256) (lf 102815948431499))) (node (node (lf 87420906365067) (lf 3825655847) (lf 893029) (lf 128655075131446)) (node (lf 50031738740763) (lf 1499311) (lf 132506990543024) (lf 131956831289446)) (node (lf 352291) (lf 1053962173263995018) (lf 3211559) (lf 352291)) (node (lf 1433647) (lf 133055135768722) (lf 128653330300956) (lf 1433647)))) (node (node (node (lf 11208302727) (lf 132503030849709) (lf 53332287348761) (lf 136350046027806)) (node (lf 1204243) (lf 136901614297241) (lf 136904835915977) (lf 126456722931776)) (node (lf 846764701413228692) (lf 1679561) (lf 16443662517) (lf 846764701413228692)) (node (lf 127005875314855) (lf 43435675926542) (lf 3244397) (lf 127005875314855))) (node (node (lf 1138699) (lf 63225878470707) (lf 50033282596890) (lf 15436374118)) (node (lf 47830836387863) (lf 103916399648939) (lf 129758144512170) (lf 136353267253326)) (node (lf 53328528793625) (lf 5973352521) (lf 66527500640313) (lf 53328528793625)) (node (lf 12416589993) (lf 62128917192777) (lf 119856431841296) (lf 12416589993))) (node (node (lf 95118293082253) (lf 3825639445) (lf 15101264032) (lf 131953073193006)) (node (lf 6789122479188201341064) (lf 12953559213) (lf 1974385) (lf 15033213024)) (node (lf 123705863954577) (lf 99740291179273090748661770) (lf 3162371) (lf 123705863954577)) (node (lf 4094009387) (lf 123709085524113) (lf 133051108442136) (lf 4094009387))) (node (node (lf 113810124972175) (lf 12282388631) (lf 128108608643239) (lf 105565599039546)) (node (lf 120407060603027) (lf 1581121) (lf 7718330419) (lf 133056611369066)) (node (lf 1400995) (lf 6241787981) (lf 3277117) (lf 1400995)) (node (lf 26391433494542) (lf 5973385237) (lf 10603487262) (lf 26391433494542))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745419407) (lf 16443449557) (lf 105563719991326)) (node (lf 6420178585566483398790) (lf 66524279136281) (lf 127008761233574) (lf 123157785346106)) (node (lf 8043618172539944263818) (lf 12953559225) (lf 134706483585203) (lf 8043618172539944263818)) (node (lf 1417379) (lf 14027432139) (lf 3342661) (lf 1417379))) (node (node (lf 11208417415) (lf 132503030833297) (lf 136903762026649) (lf 12482723875)) (node (lf 14161207443) (lf 136901614182553) (lf 1080992019110232232) (lf 704579)) (node (lf 10805829787) (lf 43435608825863) (lf 991335) (lf 10805829787)) (node (lf 8486285992611741450374) (lf 113813011087502) (lf 3219847) (lf 8486285992611741450374))) (node (node (lf 11476787339) (lf 133602810945683) (lf 120410617757850) (lf 16644333688)) (node (lf 100615985504407) (lf 35738222026797) (lf 13429734148748914294828) (lf 15704342614)) (node (lf 53328528777241) (lf 15638012103) (lf 136904835801273) (lf 53328528777241)) (node (lf 1400875) (lf 114912858316945) (lf 133050571571216) (lf 1400875))) (node (node (lf 1171471) (lf 12685090997) (lf 106994141352965631956762658) (lf 12214362166)) (node (lf 1269787) (lf 1581243) (lf 132507057856721) (lf 136354475212896)) (node (lf 123705863938193) (lf 129207314784459) (lf 3293453) (lf 123705863938193)) (node (lf 11879686315) (lf 8855446076609772716176) (lf 102265050841116) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 35737416622121) (lf 5973401671) (lf 119857371365406)) (node (lf 2951695242168969052168) (lf 66524816023593) (lf 62129454243881) (lf 131953878499386)) (node (lf 3394471143134332141588) (lf 12953460897) (lf 134156727763122) (lf 3394471143134332141588)) (node (lf 1482925) (lf 14027432077) (lf 3293521) (lf 1482925))) (node (node (lf 13745036271623) (lf 132504104607889) (lf 136903761928345) (lf 13825761358)) (node (lf 15944596496403) (lf 32989308665898) (lf 59380809351242) (lf 16241279043)) (node (lf 1318945) (lf 113812943986823) (lf 942167) (lf 1318945)) (node (lf 7046766631) (lf 53331750412361) (lf 10939924496) (lf 7046766631))) (node (node (lf 13624500363) (lf 8929061901273753084066) (lf 53332555702301) (lf 113261375242286)) (node (lf 819742003734659206) (lf 12953559227) (lf 15906726093) (lf 123159932829786)) (node (lf 53330676293657) (lf 14027399305) (lf 136904768684216) (lf 53330676293657)) (node (lf 58827831894059) (lf 132506252353743) (lf 95667712540696) (lf 58827831894059))) (node (node (lf 25840603750411) (lf 9002857885867424759956) (lf 133056612294818) (lf 123157516910646)) (node (lf 50031738724379) (lf 1532087) (lf 132506990739664) (lf 16241279077)) (node (lf 7084274890716363292816) (lf 129207314768011) (lf 3309861) (lf 7084274890716363292816)) (node (lf 15906250925) (lf 133604958691475) (lf 119857237147676) (lf 15906250925)))) (node (node (node (lf 2617319431) (lf 62125695688721) (lf 48934106603545) (lf 128653464518686)) (node (lf 7674566190327676371080) (lf 136902151184567) (lf 136905372803303) (lf 12885606464)) (node (lf 103914386186389) (lf 680003) (lf 136905641320661) (lf 103914386186389)) (node (lf 88859811120682653817520134) (lf 44535523139655) (lf 3211625) (lf 88859811120682653817520134))) (node (node (lf 756688309946753158) (lf 8855301943827497287824) (lf 1794139) (lf 15033172003)) (node (lf 117110136316053) (lf 12685107379) (lf 130307900334283) (lf 126457662455886)) (node (lf 53328528793629) (lf 1646665) (lf 712759) (lf 53328528793629)) (node (lf 11879653543) (lf 62127843434513) (lf 105562780467216) (lf 11879653543))) (node (node (lf 9887797121271134789642) (lf 3825639475) (lf 53332488618016) (lf 11677769774)) (node (lf 119307280507017) (lf 106115557138589) (lf 132507057627309) (lf 131956025983066)) (node (lf 123705863954589) (lf 1663051) (lf 1999036) (lf 123705863954589)) (node (lf 129204361715851) (lf 123709085556881) (lf 10201251864) (lf 129204361715851))) (node (node (lf 113809185431691) (lf 12416639155) (lf 1892455) (lf 131953610063926)) (node (lf 87421711769747) (lf 1499295) (lf 132506722107568) (lf 133056342933606)) (node (lf 417827) (lf 1679437) (lf 3162411) (lf 417827)) (node (lf 26941189349391) (lf 133055538421906) (lf 131951865233436) (lf 26941189349391)))) (node (node (node (lf 13355786375) (lf 132503030849705) (lf 66526426882073) (lf 11677319203)) (node (lf 3422724115) (lf 136902151184565) (lf 136904835915945) (lf 128655746220096)) (node (lf 846764701413228684) (lf 1745097) (lf 16712114389) (lf 846764701413228684)) (node (lf 127005875364007) (lf 114912858300615) (lf 3342701) (lf 127005875364007))) (node (node (lf 9597722763) (lf 63225878437907) (lf 120410684874907) (lf 15704809578)) (node (lf 47832447000599) (lf 12550824107) (lf 129758144315562) (lf 14630469718)) (node (lf 35736342749201) (lf 7047094345) (lf 544999333566283832) (lf 35736342749201)) (node (lf 11879653513) (lf 62128917192721) (lf 123154966773776) (lf 11879653513))) (node (node (lf 112710479126669) (lf 4094074901) (lf 15101198496) (lf 133052584837166)) (node (lf 7969714099905612644488) (lf 12953559197) (lf 62129655578704) (lf 126458870415456)) (node (lf 123708011454623) (lf 99740291233316286277107722) (lf 3187075) (lf 123708011454623)) (node (lf 7315234859) (lf 132505178546321) (lf 136349643374616) (lf 7315234859))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 127008828350631) (lf 12482797626)) (node (lf 120407060603019) (lf 35738154893360) (lf 7718199347) (lf 136355146301546)) (node (lf 1466531) (lf 5436448781) (lf 3178821) (lf 1466531)) (node (lf 25841342136334) (lf 6241820693) (lf 10940039198) (lf 25841342136334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1e10b821b0c99 0x1c1c2d882150b6d 0x1c261a583228b63 0x1c2e1d383430745) (w 0xc12386c06903f5 0xb24181470f8426 0x1c4e02380868e23 0x1c5603f83c70745)) (q (w 0x120238bc21b0609 0xda4220471988d2 0x1c760dd84a88e37 0xe94384c3870e11) (w 0xf1c1e683228e3f 0x1c8610a8304879b 0x1c8e36b844b0bed 0x17ba2fbc2c90bed))) (q (q (w 0x1b12392c3010592 0x1b32393c5270a52 0x1c9e39386f90a66 0x1ca633085290ca1) (w 0x1cae29485370cf5 0x1cac366852b0cd5 0x1c7e38f83a68e5b 0x16fa397c1cf03f5)) (q (w 0x1162398c143027e 0x14f427247338836 0x15e229ec30508b2 0x60c12085690b4a) (w 0x15e6130824c8483 0x1cd60f481eb0aa9 0x1c2239bc4c909dd 0x110c22e845f0802)))) (q (q (q (w 0x14542874739888a 0x1cf631980148e77 0x5231ac6350029 0x18e400a462b8c56) (w 0x18a631480148c73 0x15c418d85650b0d 0x1d061e1845e8e7f 0x117421584250646)) (q (w 0x1d161b084448e87 0x416083800f0209 0x1992083c3c30645 0x18323a3c6970a6e) (w 0x523a4c6030a6e 0xa1436646258c4a 0x15aa3a5c6970cd6 0x15ee0c1857b0b4e))) (q (q (w 0x1d3636085290dcd 0xc6a319c6330321 0x14a4349457f8afe 0x14a430e474f8d06) (w 0x10b439647518c1a 0x60c2b285708ea7 0xc6c12e85870acb 0x15c61b5844484bb)) (q (w 0x13ba3aac5150a99 0x1494351475789a6 0x14ac35247598d4a 0x14ac373475b8cca) (w 0x14bc351475d8cde 0x1454286475f8d2e 0x1d8e23484bc8ec3 0x1b123b2c5150a91))))) (q (q (q (q (w 0x13d23b3c6c9092e 0x126c242476989a6 0xe8402480868ed7 0xdac2204087874a) (w 0x1a2c16485f28edb 0x17e416486908edf 0xa4e2bd82928ee3 0x522bdc6210029)) (q (w 0x119430b462f8c5e 0x5ec0d347738c36 0x6dc0dd84f6834f 0x14cc29686ca8eeb) (w 0xd2c1a884f68eef 0x194420d86608ef3 0x1df619883a48ef7 0x7ea3bfc1bd0461))) (q (q (w 0x157400347818412 0xd0c19a455d8abe 0x1e0e01483a48abf 0x157e1d3855f0745) (w 0xc023c2c2090605 0xa142ef47878586 0x73c33042858506 0xf2c19147898d26)) (q (w 0x11b60c0846c8f17 0x12f23c6c369074d 0xb24180478f8992 0x1e4e26485528f23) (w 0x7ea3cac4c309c5 0x9b42a94797842e 0x130c2a947998ab2 0x1e7620183f48f37)))) (q (q (q (w 0x136a3cfc3cb0749 0x130c2ac47a189d6 0x1e9616183028f47 0x116a2c4c5a50b11) (w 0xda422347a7879e 0x1ea628f8556888f 0x1eae32e82130b89 0x1eaa3d6c1f5042a)) (q (w 0xa1c35247ab8b62 0x1ebe19683a4850f 0xc8a3d8c0450745 0x10a419147b3880e) (w 0x1ede1a283228f6b 0xb923dcc1cf0cf9 0x2ac22047bb84c6 0x8dc0c582348f7b))) (q (q (w 0x8de03681fa846b 0x13823dfc12908b9 0x70c25347c18916 0x1efa3e1c5490a9a) (w 0xf2408347bf8802 0x6160c28014820f 0x60a1edc3db0645 0xd2c22e473f8e7e)) (q (w 0xb0c2ac47c588be 0x1f2620385528f8f 0x11623e5c3450665 0xfb422147cd877e) (w 0x1f461b483a08f9f 0x1f4e2a481c30a99 0x1f5632480690b65 0xe240f884b709b5)))))) (q (q (q (q (q (w 0x12de2ab85530a16 0x1f5e0b683d708bd 0x1f661a683430909 0xaca3edc4690a15) (w 0x7c42a947dd81d2 0x1341b947df8aae 0x6423f0c4430882 0x1f4c2a9826703e2)) (q (w 0x59c1f247e38a9a 0xc8418f845b08ba 0x1f9e1d983988fcb 0x7e00f83490075) (w 0x10ea01dc49709ed 0x109419147e981ea 0x108c3da442b8856 0xf6e1ea83da8f6b))) (q (q (w 0x10ee1ac80eb0875 0x11623f5c3590969 0x8c04347ed876a 0x1343d84087874a) (w 0x1fbe26784ba8f63 0x137a124c2490a19 0x137a246c48d077a 0x112c22a47f18766)) (q (w 0x67424d84828fe7 0x1fde1d784588feb 0xc6a3fcc2d50bc5 0x146c28545878b0e) (w 0x19623fec4690ff7 0x53c18047ff8a4e 0x200e27385489003 0x20161d180250741)))) (q (q (q (w 0x1942403c29d0a99 0x1ff4404c6590a66 0xe8440283348ffb 0x20361d984e29017) (w 0x1ff63fe84cf0645 0x1802407c0f50871 0xa742e748118286 0x1ffe3ff86609027)) (q (w 0x153a40ac2770a99 0x205e24f84830372 0x206624f819d0905 0x206e28c82430a19) (w 0xc8c20087e30aad 0x19223f1c4cf0a2a 0x204e29b841d1026 0x1f8e31087e30ff9))) (q (q (w 0xcca2c1c5830635 0x12043fec4830056 0x207e1988486903b 0x1c76240871d090d) (w 0x1ca2410c0f50565 0x16c418147e38fc6 0x209624b85489047 0x1162413c0230749)) (q (w 0x14542a94829829e 0x1102416c7e31057 0x3d415a482f86ce 0x20ce1b1880a9063) (w 0x129a41ac323020e 0x90c28748378376 0x161418d48398a32 0x1ffe41687fe8b0b))))) (q (q (q (q (w 0x192a416c06b0731 0x192e07a80eb0ff2 0x12f425d804f06e1 0x20ee28d85528ff3) (w 0xaf615e81e903b1 0x20f622d85411039 0x12ec02782bd0ab1 0x1ffc3b184690a22)) (q (w 0x13ba310c6210fc6 0xa4418047ff892e 0x11ae0c0846a907f 0x692128c17f04a1) (w 0x60423741a582f6 0x7660be81d888df 0x94a0edc17d03b5 0x5fc127425382fe))) (q (q (w 0x9360bf824c849f 0x1eaa2bcc17f0af1 0x5fc15e47ab85fa 0xd7e18a835e857b) (w 0x12521aec31506b9 0x11d4263449588e6 0x74e0ba81d2898f 0x119a0cbc173032d)) (q (w 0x5dc120417982f2 0x119e2b180068483 0x60a003c561000d 0x15ac0c145618ad2) (w 0x15a62b681828ac7 0xc6a0c1c56f0305 0x16942c9431b8b02 0x15b62d285728ad7)))) (q (q (q (w 0x1a2b7c5a50aed 0x169c2b140078b4e 0xc6e2d3831a8ac7 0x15a22b9c5a30b05) (w 0x16442b345698b42 0x15de2c8858a8acf 0x119a2c0c5910b1d 0x16442c244678b22)) (q (w 0x5ee0bd80148b07 0x520c4c1890029 0x5f400a41818302 0x5fe0bf801482fb) (w 0x520c3c1870029 0x17fc00a45858c5a 0x163e31e80148b17 0x522c8c6430029))) (q (q (w 0x18fc00a45938c8e 0x562d780148b43 0x642006c00d0321 0x4c0c840118022) (w 0x11c418c81788027 0x6461c687a082f3 0x15e22d1c1410fd9 0x121c2a681a3057e)) (q (w 0x14343d383310e3a 0x1004201837102fa 0x13c19183ed07de 0x169e05683f28b4b) (w 0x169c286883d0e51 0xd9c1b183870642 0x12ec31087630b4a 0x169640487e308d2))))))) (q (q (q (q (q (q (w 0x142a2d7c79b09bd 0x340bf45ff88d6 0x169c286462d8022 0x18f626985528b4f) (w 0x142a31fc3611015 0x100c28846438a2a 0x205432446478a1a 0xdd23d0c5370e52)) (q (w 0x1261d283a10092 0xd64231879b095d 0xe543f086530a36 0x1e6e2d283230cb6) (w 0x1e8628787a10ca1 0x4bc185883f0c99 0x7c426d83cf08be 0x19842a985570586))) (q (q (w 0x1e8421287b50b9e 0x1e6c32785a50646 0xc8c3fd83230a36 0x136e0f884da8f37) (w 0x20943d0c5530aae 0x1e6c20084030e52 0x1e6e2d288090646 0xfca3f1c5171049)) (q (w 0x59c22f47ed814e 0x76a40ac3d70ff7 0x342bd483d808e 0x90241fc0110026) (w 0x154158810d015e 0x12bc258835b03a6 0x15bc2b385e302f2 0x15840c181670ad6)))) (q (q (q (w 0x16c438382190512 0xc0c18085370362 0xb0c30f86570c96 0x208a057c64d025e) (w 0x1934057860102ba 0x10b409785cf0616 0xb0c32e845b08be 0x155c26184d3071a)) (q (w 0x194439485151056 0xddc404847709f2 0x2be3cd85a50cb6 0x156424d81ed0461) (w 0x74e26984ef09ea 0x421adc3610745 0x57c2a58103093e 0x44c16c82cf0622))) (q (q (w 0x12bc1cb83c082bf 0x15ac26f81790672 0x60c2b084890b02 0xa2414682190a96) (w 0x104418083030502 0x49405e816f0112 0x49c3004089825e 0x173c0af864d0112)) (q (w 0xfa41f88413085a 0x117c22d82c30226 0x155c32e8441088a 0x134c1c4838d09b2) (w 0x194441585150986 0x195c05786530e52 0x196c27c84510c3e 0xddc40484770b4a))))) (q (q (q (q (w 0x108c3f140898f36 0x44e24b8756815f 0x197a093c0ef0871 0x57e33080890a4a) (w 0x1fe20bcc5830b31 0xa0418242198992 0x1ec4402857a8623 0x99c41f4339887e)) (q (w 0x15342a9855709a2 0x57c211851f0fa6 0x200c26d43778646 0x116c28f85530aae) (w 0x57e191815f0846 0x57a1cbc52f0ca1 0x147c3d0415f86ee 0xf0628f855286ef))) (q (q (w 0x2e221fc26d0ab1 0x136e091811f0142 0x77e25781df098d 0x12be24481930905) (w 0x15ae27a81ed0ab1 0x12022b7c5650b3d 0xd0c27745818932 0xd342784599868e)) (q (w 0x8bc27b45a589ea 0x187e26983228b9f 0x13c2325c4690975 0x67424246578f0a) (w 0x90c28e850c8cb7 0xc8c1f686208e0f 0x132c1b384ba8c43 0x1e162b2859a8eaf)))) (q (q (q (w 0x7123cdc1430601 0x12c26041c58066 0x21061b78823888a 0xd1e24383470905) (w 0xc02421c3b308b1 0xd4439b48458502 0x2ac1fa48478696 0xf6c22f4849888a)) (q (w 0x21361ac83989097 0x6920bcc1790929 0x213e24184810056 0x120c40b854f04f2) (w 0x214e26584ba90a3 0x120242ac4a10645 0xd1440e4857893a 0x109c19148598902))) (q (q (w 0x2124220485b885e 0x2176152854e9093 0x214207ec0fd0885 0xe5c32f4851892e) (w 0x12242a085ae872f 0x148414a854a8b5f 0x1fbe1b387ee90bf 0x218629082d10aad)) (q (w 0x1562431c2950a99 0x20fa432c4d105c6 0xa6c2a748678536 0x13c40de854e90d3) (w 0x57a435c4c90946 0x20fa0afc31f0642 0x218a436c2e105c6 0xfc428848638a32)))))) (q (q (q (q (q (w 0x155c43685e290df 0x7c42ab45e38896 0x19741d985ae90db 0x219c2a545af892e) (w 0x192432c85af10be 0x7c432885370a66 0x1ca428a882b0aae 0x20aa2d7c3970caa)) (q (w 0x1924431883f10da 0x14543e986510a6e 0x16be39483970b5e 0x196628c82450a1d) (w 0x20aa32ec4d50aa9 0xfb4431c32309a6 0x169e2d3850a90cf 0x14542a4834d08b5))) (q (q (w 0xe5c2d780890852 0xd1440545af8e52 0x100438d480b8742 0x21c61b0884890db) (w 0x762439c3630645 0x147c3e1487583d6 0x1dc1d34877863e 0x15fc2c4835c90f3)) (q (w 0x162628f832286bb 0x21c21bbc3770645 0xf0419148718642 0x11e02383a28783) (w 0xce2429c36310a5 0x204432643398156 0x1942326c2e905ee 0x115432686490a6e)))) (q (q (q (w 0x145425b84408c9b 0x121413c854a896f 0xce213cc49d065a 0x193432a4811871a) (w 0x1c641a683a08c9b 0xda43f78621065a 0x145c285462188d2 0x1954409865090f7)) (q (w 0x104c1cb85150a9a 0x1dea330c6610c9a 0x195432686610a72 0x19861b183a08c9b) (w 0x20ca3bdc3c50f15 0xfb4285478b863a 0x211c3e483229027 0x6f427b48338992))) (q (q (w 0x21fe131824c90fb 0x143a440c2630aad 0x20fc2bd851d048e 0x121426a87750046) (w 0x207a123c49909de 0x68c24248838346 0xc8c2bd849d065e 0xdac1b083ed07e2)) (q (w 0x3f2442c4450886 0xcc424240fd87e2 0x209c24248878346 0xc8c19883cb0932) (w 0xdac1b083ed0af6 0x1212444c4450886 0x1141d3488b836e 0x215e1968856911b))))) (q (q (q (q (w 0x152a447c38d0645 0x178c448c49f0536 0x1ca429b85150c92 0xe5c32686550ca2) (w 0xdda2f1c8090ca6 0x221413c84b71022 0x14dc28a882b0c92 0x9e631086510e52)) (q (w 0xd843a283390881 0x178c13c8396896f 0x1daa13cc5af0c9e 0x20fc310c3310346) (w 0x2a4131857b049a 0x1db4221850f0576 0x22241e583388af7 0x15ec1f683f10646))) (q (q (w 0x154c2ab84d509a6 0xdac28182468673 0x12641d083a50902 0x146c25b8323065a) (w 0x9e419c851b0ef6 0xe5c2d7864f0bc6 0x211c02442479012 0x1ca213cc31d068a)) (q (w 0x91c1cb80890852 0x193c0af810708b6 0x1532044c2470b5e 0x14842ab42478a42) (w 0x155c26985888673 0x133c2a943978ab2 0x147c2738552896f 0x140e28f854907b6)))) (q (q (q (w 0x1ed22bdc7ff1015 0x150427745898786 0x1c722d7c4d30aa6 0x29c0bd45e388d2) (w 0xff412e464d804e 0x43c0d881e306fe 0x3dc31241118222 0x6c63e6867681ef)) (q (w 0x14f20f1c2910cf5 0x112c22b425d842a 0xdfe23484c08523 0x116207bc0f901ed) (w 0x86c18143fd883a 0x194e10a83028a7b 0x195616282890601 0x60a38ec3d90ed1))) (q (q (w 0x1892394c20b041e 0x1da600680130022 0x1dae20384010a15 0x1daa404c2f90c05) (w 0x2041d3481188d2 0x211e20083f28103 0xc0a3dec7bd0889 0xb842ab48858f8e)) (q (w 0xc8c20385569113 0x22560cc84829127 0xdd23f6c4010fd9 0xf4422f4897870e) (w 0x2640df801e9133 0xb5c3b44099812e 0x28409141bf85b6 0x7bc2ac40a1823e)))))))) (q (q (q (q (q (q (q (w 0xd4419142d783da 0x91428c850c85b7 0x227619683229137 0x73c25847458e8a) (w 0x227e1e583a08963 0x12d2450c21b09c9 0x99412648a3839e 0xe92452c5110a16)) (q (w 0x6ec0d24897912e 0x1c420d2c481090e 0xd5c25a48a78292 0x130443a84ba9153) (w 0x22ae1a8848490eb 0x22b612882650a95 0x121a457c1cf055d 0x7ea012c023004a))) (q (q (w 0x3ec22248b1842a 0x2400780cc9167 0x22de1ab84b2916b 0xc8a3cfc32f0f3d) (w 0x125c24148b98f9e 0x22f611c82ae9177 0x22aa45fc10708bd 0x84c18148c1865a)) (q (w 0x11742c4845e9187 0x231e1a28334918b 0x922464c42b08c1 0x128427742498a2a) (w 0x12f4268862c9197 0x1f4c2bc8261057e 0xadc2ab48cd8a9a 0x152a467c5150a1a)))) (q (q (q (w 0x2334467857905b6 0x1454286850b015a 0x1344169855485b7 0x1f4c2bc82610c5a) (w 0x1dac16d42618a9a 0x142c05684b704c2 0x1302130c5150a1a 0x228216dc4bd0712)) (q (w 0x1cc2d64579876e 0x1a42dc48a180da 0x16da450c8a10c16 0x233634d86070282) (w 0x233e33685370d7d 0x234634a80730c0d 0x234e008800d0b21 0x4c008800d0c51))) (q (q (w 0x34008858a91ab 0x4c31548d78026 0xb246cc00d0022 0xd1c199402d8662) (w 0x2376234848691b7 0x13da46fc4690905 0x112c2f348e187b6 0x132427848e38d0e)) (q (w 0x117c1c7812291cb 0x23a628a855491cf 0x186a475c42d08b9 0x18343a8852f1056) (w 0xf5c1ee832291db 0x87c10e88d687af 0x15341a8883687bb 0x3fc22248378a96))))) (q (q (q (q (w 0xf8e19083e291df 0x1f02478c76b08b5 0x8b446b47c1842a 0x6dc46b48f3844e) (w 0x23d627784f709aa 0x10fe264843f0f25 0x23b247bc49709e1 0x13542ac48ed89aa)) (q (w 0x23ee1ed845a91f3 0xb0c30388010b99 0x155c14082a3054e 0x1cfa47ec4a30a96) (w 0x7841ff825f06fa 0xc14068845908aa 0xa0c05f814f0602 0xc8c30685cd066e))) (q (q (w 0x18242fe84d310b6 0x2fe30184130c26 0xb542f0814b0cad 0xbbc05f85590586) (w 0x23f428f84a30352 0x2fc1738606817f 0x1ed41ea85ae817f 0x183205fc0bf0c22)) (q (w 0x13dc1d48459083a 0x173447d8611029e 0xa8c15381bd0c0e 0x2fc3e9854f0a3e) (w 0x2fe43088d70946 0x14c42a7829b0c05 0x1f4c25185150c36 0x1484133855681a3)))) (q (q (q (w 0x235c12fc5210a9a 0x73c45440d181a2 0x1854299860c866f 0x181a1ffc49706fb) (w 0x152c14082a31002 0x216c3da85cd0c22 0x155c2a982c309a6 0x18043b984b08bfb)) (q (w 0x120c26183dd0c2a 0x11bc27784f711ea 0x1cdc30b85fd0a2a 0x54422c43dd8c0a) (w 0x104c3e483db0c22 0x13ac2d686070752 0x13ae1ee88f30456 0x181c2fec2a30a95))) (q (q (w 0x1734308851f1052 0x134c42d87b50646 0xea420984eb09e2 0x2fc46b83dd0696) (w 0x152a05fc3ff01a2 0x2fc290855704ce 0xf7c19140bf87fe 0x70c1a884a881a3)) (q (w 0xd1438c43dd8a8e 0x127c24143ff86a2 0x151e0f4855889d7 0xcce199800b07e5) (w 0x235c26887350ec5 0x98428682431032 0x18063a884690a2a 0x184e1e8807f0745)))))) (q (q (q (q (q (w 0x12a230bc2e30ab5 0x107c2ec4657869a 0x1074373441f8836 0x94220fc41f0bbe) (w 0x141e1328507015a 0x1b92093c44b024d 0x18a39ac5dd083a 0x180430d40638722)) (q (w 0xc6c00281968c03 0x12542ca85970ada 0x1842002c473035e 0x165639885ad02a2) (w 0x48a398c51d1111 0x8a402f87690166 0x1cfe184830f0446 0x50409180530119))) (q (q (w 0xe2c1c8857a80a7 0xed433b86690246 0x19bc42d8053077e 0x8943b44053885a) (w 0x2cc0d883918456 0x1f542d9814100a6 0xbac18782090e7e 0x104c17686030612)) (q (w 0x14e216866f10b6 0xe8a0d8c1370fe5 0x1f5404b86690716 0x15ee324806700e6) (w 0x19d439fc4cf0ab1 0x19a23b9c1fb039e 0x1dcc033807306b6 0x179420981b10cda)))) (q (q (q (w 0x10b442d866f00a6 0xbac32483090412 0xb9c33182ed0c06 0x8a400f83a480a7) (w 0x1cc3ea857b0cd2 0xbac324830f00ce 0x1dca00fc2ed0c06 0xbac32483090412)) (q (w 0x14c00f82e70cc6 0x19dc1d98668803f 0xd6e3d483228363 0x14cc339457b8612) (w 0xd441a284850ee7 0x8240fe81930af6 0x7c33582eb0c92 0x2a43be817e86a3))) (q (q (w 0x152c08e826f094e 0x10c19184070812 0xe8c3b483450132 0x8bc1118229074a) (w 0x19c03987d50cd2 0xc24186830f06a2 0xbb430182eb0c92 0x19aa117c01f00a6)) (q (w 0x15042ab426f8ee6 0x121420387b686a3 0x64c13783510a96 0x9be175864903fa) (w 0xe8c04c804300c9 0x1f543348223074a 0x8bc137806700e6 0xc341878209003e))))) (q (q (q (q (w 0x180c17586490612 0x156200fc05305da 0xd2c4498309071a 0x139200fc309003e) (w 0x82427686770752 0xc3400f854f0912 0x16cc1df84e480a7 0x88c33b820900cb)) (q (w 0x8be29083908133 0x9be186801f048d 0x9bc04cc0990ed1 0x14c230866f045e) (w 0x15342a784890382 0x7e186830f003e 0x192029c3910131 0x19dc10480530452))) (q (q (w 0x149433c40538722 0x130c33a876300cb 0x7ec27181c7039e 0x19243ea85b3077e) (w 0x88c11487688133 0x26424586728447 0xe4433b820900a6 0xfe418d40538446)) (q (w 0x65c25f85750e12 0x122c1c280170986 0x23c27184910926 0x117c1d484e5011a) (w 0x71c0e7867508ba 0x14c33781fb03fa 0xc3c10486710cce 0x19dc32482e70cc6)))) (q (q (q (w 0x1f5400f867b0722 0x16cc17582ed0c06 0xe3425f40178446 0x117422f842b070e) (w 0x7ec0e381cf0cea 0x50409c866f0ba2 0x198c1878209002e 0x180c3ea864905ce)) (q (w 0x88c2d982eb05da 0x14e07482b0802f 0x192046c0730cd1 0x19ec18485570a3a) (w 0xc8a00bc01f002e 0xe343d9401f8a46 0x1961a585590aae 0x26606080c50c49))) (q (q (w 0x30618e83210865 0x5a0c8c1ef0321 0x1654466401785d2 0x26606380988447) (w 0x232a114c0130c59 0xd2c13c422f8796 0x9e618a835c84df 0x40a184c31d0c7d)) (q (w 0x2382186c0090016 0x11a43fe430f8442 0xd1c25443518e32 0x13c0ec435d8906) (w 0x7621c2c4bd0976 0x1d8c325804f03ce 0xf2e3c284948723 0x164a136c26d0a95))))))) (q (q (q (q (q (q (w 0x124600680110026 0x157a249c8db090d 0x12ca253c00906da 0x4c0c044a986b2) (w 0x5ea259c00d0022 0xedc35d44ed8026 0x15a42be45238b8e 0xd341a5854e8ad3)) (q (w 0x15f621680ca8af7 0x124a2cac4c309c1 0xa7c259462d833a 0x12ca2fec54b0bfa) (w 0x168231fc2950536 0x1e160098011001a 0x1ede009800d02f9 0x4c008800d0c5d))) (q (q (w 0x152c2a884f08c5f 0x153c03284f68aa3 0x1f5611584a30f93 0x1fce19184d30ab1) (w 0xe5e3e484a1072d 0x13a62aa84e90a95 0xe5a3e4c0e90bdd 0x119425844e989d2)) (q (w 0x200624b884e8ffb 0x4c4698531002d 0x1f5427485150a42 0x22ba1cbc397044a) (w 0xbac41f44e9847a 0x1e3c3c284e90fab 0x5f416788d50586 0x12cc114876111a6)))) (q (q (q (w 0xb740098011001a 0x1da2274c39705b2 0xb6416e84e905d2 0x1a40fe44e9872e) (w 0x222628a854a9053 0x1f22449c3d90645 0x128c2a847c981ea 0x8ae1cb84e90456)) (q (w 0x150c2ab4307860e 0x1f52183c3070456 0x8ac151829f09aa 0x1ff417388d4872f) (w 0xe5c0fa884f0b1e 0x1e143b08591060e 0x441148013001a 0x130c26484d50966))) (q (q (w 0x8ac1518297053e 0x1da429a858e860f 0x8ac14f82a3052e 0x8ac151829f001a) (w 0x8ac14f82a30022 0x8ac151829f0026 0x12cc14b81f51002 0x1f54115829f0546)) (q (w 0xa5e11582a3053e 0x8ac27885430cb9 0xc1c14b82dd044a 0x198c0e78674844b) (w 0x4c00686388457 0x3d42f042978022 0x342c742a381de 0x234a183c0110026))))) (q (q (q (q (w 0x73c38643978026 0x150e1e984f689d3 0x7e22a8c34308b5 0x4ec18047d5838e) (w 0x6bc24a42838506 0x1cc35a447988f2 0x213e03981fc8ffb 0xc8a13cc37904f1)) (q (w 0x14dc365437990ae 0x14c30648cd8a62 0x1eb42d886a091a7 0x235e0de82328f5b) (w 0xbfa194c3290735 0x1fda145c2c50516 0x68440f44218842 0x1fde3a583008343))) (q (q (w 0x7e40fd8019032d 0x138425781f88033 0x207e1a38322895f 0x662b0856d0031) (w 0xea41d987d10d61 0x233423486c491b7 0x1ec3be48f38a6a 0x23f61b487bc91eb)) (q (w 0x20123f3c3570fcd 0xdac1d148ff86d2 0x125c2a5490180ee 0x2416216854c9207) (w 0x13ae234819909d5 0x132c483c363097d 0x242e1e884609213 0x243640a842b08b9)))) (q (q (q (w 0x4d436085bb0bda 0x175c0978143027e 0x191c1f9490f8276 0x2bc1ed49118a22) (w 0x24561e7803a9227 0x245e17082e30c65 0x13da48cc49b11c9 0x1a5a1a7c353069e)) (q (w 0x1d2c3cd43538fee 0x1a5c36085570a2a 0x246e28a87f68f37 0x1d8424b879308d5) (w 0xa043a588890a2a 0x14ac366491d8602 0x155a48fc66b0a2a 0x1e1c34b49218a2a))) (q (q (w 0x2496267846a9247 0x1534415849f10b6 0x1d2c28a87611112 0x1d2e48b89230502) (w 0x155c491c5150e59 0x247c2ab474b8e96 0x19ac2eb82830586 0x249e083845a923f)) (q (w 0x1d2c48fc91f0c19 0x1c4434b474b8d2e 0x1a5a388c6830bda 0x1c54358491d923a) (w 0x122442d87f10712 0x86c444854d0b76 0x99c48e86c906a6 0x130c0f882e50e22)))))) (q (q (q (q (q (w 0xb243cd86c10aa6 0x246c34185ed0d2e 0x1a0c2f686970592 0x17b416487f68e23) (w 0x24143a586970d06 0x154c0f882e504ce 0x18343a587110aae 0x17b434b82c91236)) (q (w 0x117a388c6830e96 0xa0a38ac45d00ca 0x18342f685d70592 0x1a0c3a587110d2e) (w 0x233433545d78cd6 0x1d2e0b287428e23 0x234a2ebc5d70e21 0xb2433586cb047a))) (q (q (w 0xb24029423d8d2e 0x142c24f892480a7 0x1f4c056888910b6 0xb8448b824d054e) (w 0xd4c28a882b0aae 0x1eea388c5d70e22 0x1454415855703e2 0x1c442f6823d06a6)) (q (w 0x18a11ec6830bae 0x474090855b02c2 0x2a4051818f04ca 0x93e129824f001e) (w 0x4840b081f300c5 0x3c05480a3023a 0x15642828507114a 0xb242f6824f0aae)))) (q (q (q (w 0x1a0c2eb823d0586 0x247c34b40638d2e 0x243c33588cd00c6 0x1172031c6970c1a) (w 0x18a051c84b0846 0x1024091406385f2 0x117c21283d683e7 0xb74319423d88ba)) (q (w 0x18e1758062849f 0x2382129c4630961 0x1b143648767015e 0x102626184b086a7) (w 0x574283c3e108bd 0x242c40a87b48baf 0x1e6e29a866a8e23 0x23dc3bc84010c3d))) (q (q (w 0x82410a86c9104a 0x8e4139850f05fe 0x23cc13042738a2a 0x22bc36342ff8cd6) (w 0x1b14335827305fe 0x9ce34180630ca2 0x23323ddc51f0ef5 0x982139c66b04e6)) (q (w 0x9cc39647f188d2 0x1562139c6970f36 0x248446647f78992 0x19ac139872d0586) (w 0x93e16c824e84e7 0x17f2449c83b1125 0x93e16e824f093e 0x118c127840911d1))))) (q (q (q (q (w 0x1b1c28a86c50ec2 0xc7c1908376849f 0x1b1c0e788bc91a7 0x18c32886830fe2) (w 0x1e6c36287f1049e 0x1a0c031865104e6 0x18e33588cd0e5a 0x155a127c0ad0499)) (q (w 0xb0c49042738a36 0x23343968063117b 0x132427a40638cd6 0x1b242dd83e111e7) (w 0x242e10482150426 0x207e234851b103d 0x2e248bc16d1131 0xe34050855b0a42))) (q (q (w 0x10b421188e7071e 0x55c22f845d0f6a 0x28616182c90bda 0x18a1c7c0690f2d) (w 0xbdc031479785ea 0x247617b860c9237 0x21d248dc91b0c19 0x18ca411c3691046)) (q (w 0x204a48fc2950536 0x7bc25f48138a2e 0x135c42a492583ce 0x34226bc4f509ee) (w 0x135e26b80d187b2 0x16ec11682270c65 0x1b610481fb00da 0x215603182f50ca1)))) (q (q (q (w 0xfca48ec1431239 0x1dac125877910ce 0x145428687550a16 0x24a629286ca8ef3) (w 0x1a5a39ec0c30e79 0x13242ac892b8f4a 0x84c495492d8412 0x146c19183d90b76)) (q (w 0x23cc2d285590f26 0x21542648697125a 0x24b60f488f89257 0x1e3c25d804f03b2) (w 0x21540fa892b08da 0x11a4383492b8992 0x24642a38632925f 0x24a426483910ec6))) (q (q (w 0x1b340fa892b087e 0x8543d2439190aa 0x24c642a86971257 0x24c42ac84c30f81) (w 0x1a5c36486cd0d8a 0x207a3e0c39110aa 0xb0c2ac8557099e 0x854319819d0606)) (q (w 0x1f5240fc063125e 0x13441ae87630326 0x854234881f0316 0xe443e089290d92) (w 0xd7636688550d2e 0x15521c8c56f098d 0x1c1c23187a50812 0x155603186830a3a))))))))) (q (q (q (q (q (q (q (q (w 0x12c425a837b098d 0xc0c1638018898f 0xa2c2aa86330352 0x1b3413886310d86) (w 0x18c23b8683039e 0xc0c16188f88517 0xa2e36689290516 0xabc15980ed0481)) (q (w 0x1b0c12a82e10bda 0x1a0c0e7806304e2 0x130c12940ed89f2 0x126c0ce84f10906) (w 0x12641ef84f684a7 0x1474076855687bf 0x18c34182530c66 0x134c28d832281db))) (q (q (w 0x155616185590aae 0x3b426a889309e9 0x16ec49483df0aaa 0x824109820f0416) (w 0x1c9c36386cd0516 0xa2e0e7801881db 0x854145828f0609 0x11dc32982c5058e)) (q (w 0x18c13886cd0d92 0x3b436186310d06 0x1a5c1ae86c70e4e 0x1e9447440ed90aa) (w 0xa2e36287770992 0x16942dd83d90781 0xa2c104821311e6 0x6541c8428b8992)))) (q (q (q (w 0x12c425a81f906f6 0xb1449086cb08ca 0x1b0c18182c3058e 0x1a0c0e784dd0c62) (w 0x18c4228778832b 0xd760ca82090eee 0x167c3658465098d 0xb0c16285651242)) (q (w 0x654107820b06ba 0xa2c363846b039e 0x1a0c31886c30d8a 0x1c2425f419589ba) (w 0x1b448f81c70a9e 0x15643bd86b103da 0x1cdc47285530a3e 0x65424b885f0992))) (q (q (w 0x94c319406d80c6 0xc0c10488f709aa 0x18c24b885f0d06 0x1eec30b42538d8e) (w 0x13543ff8599103a 0x11bc40c84810c66 0xb0c16485ed1242 0x125c42f806d04a6)) (q (w 0x1b60318683032a 0x3b4036892b0d91 0x1afa0cac8550d2e 0x1154224834511b6) (w 0x104c42d85870866 0x152c2a785650a3e 0x138c244848f0772 0x130c26784e1091a))))) (q (q (q (q (w 0xb14490846d070a 0x1a9c48f8303058e 0x1b0434186310d86 0x1dda145c6c500c6) (w 0x1b1414584d111d2 0x1b4364821503ea 0x10cc1a284848517 0x18cc28f885b033a)) (q (w 0x247c42f854b0a9e 0xdec24e835a86f7 0xd6e0318559099e 0xa2c1ad84d10ab1) (w 0x215434b80ed032a 0x1b144908776832b 0x156426184ae8517 0x24ac145892108de))) (q (q (w 0x8540ca86c7039e 0x2154076806d0d92 0x18c48e86970d06 0x21ba036c6970d82) (w 0x22dc42441958496 0x155c2ac851f0986 0xc8c2bd845a8517 0xa043d4873f0f6a)) (q (w 0x242c18183050586 0x1b434b82f50ca2 0x94c362435b80c6 0xc0c10a86c906ba) (w 0x1841c942538d8e 0x148419181070c66 0x1ac442b855b0a3e 0x20641ab83590986)))) (q (q (q (w 0x13f4362843d0962 0x3d415a877709fe 0xb2405085ed0c1a 0x1b2c23782530586) (w 0x1afc036869700c6 0x1a0c3cb8651039e 0x286076835b0d8e 0xa0423589030d91)) (q (w 0xc0c1808253042a 0x1a5c0508515117a 0x1e5c32880ed06b6 0x11ac23b83528143) (w 0x94c104821508de 0xd6c03686970606 0x18c07682f50ca2 0xb0c45e828a80db))) (q (q (w 0xbd432881cf00da 0x1b1c34180630142 0x1172036c0ed06b6 0x5ac11e40a18f6a) (w 0x1b4487891a81db 0x14bc382406d8d2e 0x126c2a1423d8a52 0x1154206843884a7)) (q (w 0xb362b482cc8517 0x9821a9c2130e19 0x7b447b435b8a12 0x127c24241ed83e2) (w 0xdee29b877286bb 0x1742046c08d0c05 0x174a0f1c28503c6 0x1eda142c285050e)))))) (q (q (q (q (q (w 0xa842a642878022 0x14542d342a18a42 0xf0626789068723 0x20321ecc1dd03f5) (w 0x84c11b440d842a 0x10e60ee82cc846f 0x1236227844d0b0d 0xaca145c0f50515)) (q (w 0x17ea0fbc30303ee 0x153a247c5e50a56 0x68c01644af892e 0xb601880c900f6) (w 0x8a2263c05d023d 0x2c08444fd84ca 0x147c2a644ff8012 0x131e17184c68aab))) (q (q (w 0x2ce05982e10239 0x213a2b4c7890dfd 0x15be182827584ea 0x1aea2cfc49b09ed) (w 0x8b412945a58a4a 0x95612a872884a7 0x18c611e89290d99 0x1b12328c0c30b15)) (q (w 0x152a361c37b0f36 0x2352153c2a7093e 0x1bda366c2e305c2 0x1b163bb86c50a5e) (w 0x1c2630e85270c29 0x38621380b501c1 0x35c42d805b0129 0x1c3609b85e881af)))) (q (q (q (w 0x17a239fc1cf1061 0x79c14347738896 0x14b433941e78382 0xb6425947798a62) (w 0x73c3ee42d985ba 0x1b6c295866c85bb 0xb6624f82d88f13 0x1bea3cbc2291221)) (q (w 0x1bca3cdc68f039e 0x14ac34947a98a5a 0x14a435e47b78cc6 0x50c09e85d28f83) (w 0x50c0a785cc8fab 0x4c2598796901b 0x4400686348f2f 0xa5412346358026))) (q (q (w 0x207e2948632848f 0x1b4a3e0c7c10d61 0x1afa369c6bf0a66 0x17b235fc6db0a52) (w 0x1c0a418c5fb0a52 0x21d2422c6c90a52 0x8a43b0485586d2 0x1dac252843290df)) (q (w 0xe12252c8890eaa 0x149c37b43858992 0x14b438246f78a4a 0x1aec1da85c69127) (w 0x1bdc44986f8916f 0x16962d286bc8def 0x1aea37cc52d0de9 0x13b2449c6b70a5a))))) (q (q (q (q (w 0x20da276c011001a 0x238c34248378a2a 0x238e01487ca91b7 0x1302472c02b034d) (w 0x14bc30648f382fa 0x1bcc29986c6920f 0x1bd429986c88d8f 0x17cc29985ec8de7)) (q (w 0x1eb60fa87ac8bdb 0x1cb2366c2d50d99 0x11cc1e542ff85fe 0x11ce0b0890c8797) (w 0x1c3a485c13f1185 0x146c3d0490d827e 0x135e11384d69237 0x23e2148c1370521))) (q (q (w 0x35406b48f985c6 0x35e18f83e281ab 0x17221f1c1eb050d 0x12422e4c5bb0a52) (w 0x1094425481f903e 0xedc194442588ba 0x4c0bd84929097 0x1a1a249c00d0022)) (q (w 0xe220dc6830836 0x85c2e04039869e 0x8041d1434f8dea 0xc0cb4201897e) (w 0x5dc2b182410aea 0x11c423a84b08007 0x78412c81ab0006 0x1cbc39f82b303fe)))) (q (q (q (w 0x1a4a0bbc0f5039e 0x1cc0bb41ab8836 0xdbe1b7844083c3 0x181a194c3b30651) (w 0x129a20dc7d5101a 0x31c328447180ee 0x2c40b080dc818f 0x158e3868606894f)) (q (w 0x1782328c7730d31 0x158c341c14b0286 0x1a540a1860a8ac7 0x1a740a186148deb) (w 0x18ac0a1858a8e1b 0x1dce2b482b28b17 0x1e3a023c04f008d 0x22021c2c385125a))) (q (q (w 0xd24071480d84ca 0xb241594349868a 0x134022855e9103 0xd261a48334923b) (w 0x144248fc26705c9 0xc8a494c0a90156 0xf4c480492d8802 0x1f7c17285569203)) (q (w 0x24ce1b087b49263 0x24d61e1891b020d 0x1f8249bc13b0ba9 0xf3c49a436f86de) (w 0xc841f687e09273 0x24f600483749277 0x199249fc375074d 0x10ec2f34285850a))))))) (q (q (q (q (q (q (w 0x250634286810d1a 0x16ae09f81350b55 0x16e237ac6f50d69 0x250e35a869502a2) (w 0x183e30781350bdd 0x17a42e981310c0d 0x172e09d85ca928b 0x21a24a3c5191049)) (q (w 0x14d433448698946 0x5a422f49498d6e 0x172e09a85ca9297 0x1b5a4a6c2f70cc9) (w 0x1182359c6b30766 0x4d4308494f82d6 0x158e2b1869b0be2 0x1a822f8c22107bd))) (q (q (w 0x5142f045f78bee 0x172e4a285cb0b9a 0x228645087ad03f5 0x2516113822d11a9) (w 0xd724a8c70f0b7d 0xa0439041998332 0x17a421d869e86bb 0x17840a485ac8877)) (q (w 0x1b9c0a1861c92a7 0x19bc0a1860292ab 0x21be259886e92af 0x1c122d5c5ab12a5) (w 0x19ea295c52b0a62 0x14ae29586790a4a 0x14c622d85af0f69 0x140a2d7c8030aa5)))) (q (q (q (w 0x140e29883db0846 0x14c61e789331015 0x200e266892509e9 0x245648a85310f4d) (w 0x1a2c30a87dd0be5 0xf5427387f8924b 0x254e17480629267 0x139427181e50795)) (q (w 0x85413a872092b3 0x256e17c808884eb 0x2224aec0590235 0x11cc2fc495f85e2) (w 0x258628f88248bf3 0x13924b1c2690551 0x44a4b2c54f0912 0x13543ff43d587aa))) (q (q (w 0x147c1cb83db12cf 0xf543da882510d2 0x233433c849710be 0xbdc30d49698d8a) (w 0x25b62c4845c92d7 0x194c4b7c2f50111 0x25ce17486a292e3 0x19e24bac21712dd)) (q (w 0x1dc24bbc8cd05d2 0x25c4466867905de 0x233433c89770d46 0x231409789690e02) (w 0x233417a867892ef 0x22c1dd805692f3 0x65c000802f011e 0x15840c1856d0ace))))) (q (q (q (q (w 0x96c14681fb03ba 0x197c034890d03fa 0x171c10d830312f2 0x5940b386a30bba) (w 0x4bc4bb810b02d2 0x19043778777118a 0x186c4b48701119a 0x23c19d839a805f)) (q (w 0x242c12d828d12b2 0x15e10a80730e2e 0x10b42a784890af1 0x148c02b85dd053a) (w 0x233433c86410b8e 0x1aec4b487010a72 0xd7a02bc61b005e 0x105c256841107d6))) (q (q (w 0xeb424a858709c2 0xcac1cd839d0762 0x166c2b681970002 0x7742b285610b1a) (w 0xc140d6825b03f6 0x1cc05e884f0606 0x96c1494001842a 0xc0c18281e5035a)) (q (w 0x22e10a84e103fa 0xa74216854f0912 0x1abc37780010bba 0x14e446686790c82) (w 0x1aec03989690e02 0x11dc365861b005e 0x4d42fc85dc8003 0x630d80010276)))) (q (q (q (w 0x42e3813f00ad 0x19e44b784770c36 0x233433c8973119a 0xbdc33c40018d8a) (w 0x63188001119a 0x1a8a017c3890645 0x233433c82e9042a 0xe040da817880af)) (q (w 0x138c272808f08ae 0x25ba047c3bf0282 0x171c4ba808f00d2 0x437286af0dde) (w 0x19e414e84af0e02 0x25ba047c6c5119a 0x19e435d80bd80e6 0x1e743b64179919a))) (q (q (w 0x114c4b241b58a9a 0x197c0a1828b00ae 0xbbc17a86a30d22 0x12bc38086e505d2) (w 0x19e40008735053a 0x8f420986c5119a 0xb42c881b50db2 0x1b144668679053a)) (q (w 0x8f439a8415011e 0x14a400086e50832 0xb6209861b0a66 0x4372814312e5) (w 0x2562047c8cd0cf2 0x6bc002825b0772 0x15c0fe808b0e42 0x1bbc4b889790cbe)))))) (q (q (q (q (q (w 0xa7425787010c82 0x1b9417486a3011e 0x1646686790002 0x104c002802d02f1) (w 0x106429485330c36 0x1b143728415083a 0xb611e80010e6a 0xee422b838109c5)) (q (w 0x1c4037855d0afe 0x190435786ef000a 0x12bc3808057013a 0x197c17486a30286) (w 0x233433c829d05ea 0x1b1401680010dca 0x8f439a841d082a 0x1b9429985290832))) (q (q (w 0x1630d84130002 0x1b2a016c0730735 0x25cc33c4005800a 0x3c065406f919a) (w 0x6b40fc40718012 0x23e2aa83228117 0x27646682ef0cf1 0x1b1431884970a85)) (q (w 0x197c10985c70412 0x1b920bcc06f12f2 0x1b120dac00108b2 0x9520eec2090076) (w 0x126c1fc83970b06 0x13dc26a84d30646 0x1abc37784f507be 0x25e432f806f0c82)))) (q (q (q (w 0xea40ee86f70412 0x1aec1d583af116e 0x77600086e5036a 0x1594246872f0599) (w 0xc0c12d80010dca 0x25e432f806f060a 0x79637786af0c82 0x1774382885b0541)) (q (w 0x6a4146828f072e 0xf640f2423d80de 0x1bc1828303047a 0x1bf44bc865f00e6) (w 0xebc26484d509a6 0x437281b50d76 0x221403741e583ba 0x1b9422a81dd03ca))) (q (q (w 0x11bc1bc41dd8002 0x12bc20384c909a6 0xc1414087ff1206 0x6d41d4863100de) (w 0x5e4362861b03ba 0x5e6002861b03ba 0x7120eec4a109ed 0x7160ce849b0532)) (q (w 0x233433c82f702f1 0x1617b800482f3 0xf2a0d9c1b30795 0x130c1cb84e10352) (w 0x19042ab85590a42 0x11dc4bc865f00ae 0x1e8c27041a98e0a 0x73c00c81f9035e))))) (q (q (q (q (w 0x1bbc0d488650dfa 0x197c02b88cd0c82 0xef4348847712f2 0x1c0400086e5036a) (w 0xb1c3b882c302f2 0x1bc04e8691058a 0x66045801880af 0x1c0403780570ca5)) (q (w 0x15e4bc865f02f2 0x15e02b85390c61 0x15c46680050cf1 0x104c22c40058d8a) (w 0x140a1896a80af 0x19e400086e500de 0x3e408d4001919a 0x5ac464400580b2))) (q (q (w 0xd2c1a287d080df 0x27609c85d28117 0xe6a0b5c897074d 0x1ffc3c54179876e) (w 0x6a6117877b0646 0x153c0d7c4a310f9 0x7961ea8322836b 0x143c0f682630f2d)) (q (w 0x121423781b91242 0x7e648184970902 0x124463893d1015 0x78e0f18284845f) (w 0x57411ec3d708bd 0xa1617b867684ab 0xe62147c16708b9 0x57422e40bd817a)))) (q (q (q (w 0xa4e0ab845c82bb 0x11ba14cc3db0ffd 0x128c3b2881710d6 0xcee07a843c8543) (w 0x193a14cc9610531 0x16e44a1821d0e1e 0x135426b829911ee 0xa844b086950c5e)) (q (w 0x12bc14088250a42 0x12cc2698378843b 0x8743bd89670ffe 0x20944b082a10a42) (w 0x162c1798944843b 0x20fc3bf83050962 0xa8646c82810412 0x88400a81510609))) (q (q (w 0xc1c14b84650542 0x1e1446c83970f4e 0x14840098011001a 0x130c26a8281035e) (w 0x13bc2a785490412 0x363b284f70e6e 0xc1c3b0852d072d 0x1354008c4b30452)) (q (w 0x42009c00d0946 0x4c2b5800d0946 0x23a2006c21d04be 0x16ba008c76509ce) (w 0x1fe2009c00d0f76 0x19720d7c4bb070e 0x17542f581450f0e 0x1534140829d0c2e)))))))) (q (q (q (q (q (q (q (w 0x21a4123862f09aa 0x97c28a889284bf 0x2524009821d0d2a 0x120210ec013043a) (w 0x17aa12fc81d0686 0xbcc3064135826a 0xa5e17e890f00da 0xa5c34b82e712a5)) (q (w 0x1b64a9806c852f 0x9a62a282690555 0x2502150c0b10235 0x141424142ab91b6) (w 0xbf60de81b70a96 0xbf42cf80650021 0xaa42a540118c66 0x20043bd8505084e))) (q (q (w 0x914008818b12ce 0x1d9c36486c30582 0xb9c396866b0a6a 0x9b2008c06305e2) (w 0x242c2dd424584ce 0x7b4122863304a6 0x14d43b386c90586 0x11ec2a442458c1a)) (q (w 0x13c22283a7108e 0x226c0ed883d001e 0xbc40c786590a32 0x1524200850e831f) (w 0xa1c1e6849f0a2e 0x75615f81d5008e 0x233439681eb11d1 0x7ae03182b90cd6)))) (q (q (q (w 0x76c0ea83530b75 0x1b0c0e3818f03d6 0x183433588cd0e5a 0x224173869705e6) (w 0x21420c7c06305e2 0x4416088250a0a 0x1cb436186c9048a 0x1a5c179866b119a)) (q (w 0x18c178808905ce 0x248c4664011831e 0x4449585570cd6 0x1a5c1788089052e) (w 0x2332008c06305ce 0x24820c7c66b05fe 0x1cb40c780110576 0x46031866b119a))) (q (q (w 0x34436080570fc5 0xec2dd83a907c2 0x15bc14b82090426 0x4435882750d92) (w 0xbc430686970112 0xa5c03182f305ce 0x19ac466872d0d86 0x15244b1854e8023)) (q (w 0x63e42d875480c7 0xe8c1d283611139 0x21b42a641d5879a 0xc8418f851f06ee) (w 0x7ae0b2842483b7 0xda122c7250d31 0x6e4049801b01b6 0x153c1aa8485074a))))) (q (q (q (q (w 0x10a424e832d08c2 0xde1ac882c8037 0x1a14122860f0d31 0x1b5c07a868e8127) (w 0x9163ea869a81b7 0x6a210ec8330439 0x7a425e41a98996 0xcb444f41e98ab2)) (q (w 0x9d63ca84ba84db 0x117a143c21509c9 0x32439e42bb82ca 0xbf610489188583) (w 0x1eba17fc3a90ef9 0x4fc29e4307879a 0x7bc465823486ab 0x184409d824483df))) (q (q (w 0x211ac41b0bb2 0x59c05042458a5e 0x162443b40a1902a 0x242c2e04379820e) (w 0xe6a1c0c69d0c2a 0x244c4b34397881e 0xeb645f86688737 0x1c4219fc33f0365)) (q (w 0x146448143b182ce 0x2448e43b9852a 0xe9c1c383a48777 0x69c4728826870f) (w 0xef649b860a834f 0x13da1e5c5290d49 0x1ec3cf43d98946 0x7f410a879a87bf)))) (q (q (q (w 0x4cc2db43eb83fe 0x103e2d585e90c0e 0x6a063c0c9018d 0xc8448d401b8792) (w 0x71611681c4882b 0xdba002c1550009 0xe54006436f8eda 0x876112821c801b)) (q (w 0x32183c31f060d 0xf3c499400d844a 0x7e63c981f8882f 0x117a20dc49f08d5) (w 0x10bc412415b82b6 0x12ca212c51510ce 0xb462ab82d305a2 0x116a169c6530111))) (q (q (w 0x10be3d38427926a 0x114e385888f0745 0x118624d87750909 0x119621e85010fd5) (w 0x10ea23dc5330701 0x1a6434d86950ca2 0x120640682288877 0x6bc27a81e709dd)) (q (w 0x48a0f3c2db0996 0x10608481050082 0x8a2084c0450211 0x1d84490882b03e2) (w 0x12364aa86a48907 0x20aa10cc1e70431 0x18420f8c92103e2 0x130c20644958ffa)))))) (q (q (q (q (q (w 0x186403986b8881b 0xfc0848120895b 0x106020811c807f 0x42625d83e30981) (w 0x217208ec36b11dd 0x24bc3f843e390b6 0x1a841d986948977 0x13063da854e897b)) (q (w 0xf62273c3b30d1d 0x206c130421f843e 0xc40ac80de84c3 0x986130810882b3) (w 0x2a605580a90e75 0x1474406892d0a1d 0x12cc32383228157 0x442055c0ab0452))) (q (q (w 0xb542e54111867a 0x40439c42cf859e 0xa3c3e287b28203 0xcf614e890485ab) (w 0x1a1407582a30bcd 0x14543e940eb8f92 0xf6616489708547 0x177a037c3e100dd)) (q (w 0x16ca141c6a50506 0x103a1f0c665027e 0x1a52037c5cb00de 0x44422a43bd877a) (w 0xb24181830108ae 0x7a626881e88223 0x7720d4c3210351 0x11e20eec3230ef6)))) (q (q (q (w 0xd0427244558a76 0xa8c133886e88f3 0x24a2151c9210eaa 0xe0c02a44ef88d2) (w 0x79e3ab81e680ab 0x7c4490824905c9 0x22c19142498e0e 0xd5c3de408b90da)) (q (w 0xa8e0f882a28707 0x14061e883cf0f59 0x1a842e2813f0c31 0xf861f086028a3b) (w 0x2762db81eb0139 0x4ec09f81eb0b51 0xffc191409d813a 0x1ccc35243ff9022))) (q (q (w 0x2e4135811e8a3f 0x13a208fc00f00b2 0xbd433e80890b62 0x237434f85b705de) (w 0x125c35083310346 0x1a94299869d110e 0x222135c2e90a52 0xbd41d3867d066e)) (q (w 0x68c243846305de 0x9ac174807b0662 0x237434f82f70c0e 0x14cc34e81a30662) (w 0xba431586970ebe 0x177c09d861c84d7 0xe341c48804866f 0x9440c785150aa6))))) (q (q (q (q (w 0x21d2128c00b101a 0x94413f44e986c6 0x94614e80c905de 0x15ec2a6840b0645) (w 0x69c1c3885b01c6 0x8c17a829d0192 0x74015819b0346 0x125c443401d84a2)) (q (w 0x122417f84e48047 0x154a015c215110e 0x145444484890b2a 0x2c1358215048a) (w 0x1b417a80890012 0x22f40fb40e385de 0x74044823502ee 0x9ac174827105ea))) (q (q (w 0x14cc29780090016 0xcc446e86fb0d1e 0x1b5c03682450346 0x8c17780db024a) (w 0x41c01783a081b7 0x145406d84150aa6 0xcc446e8023093a 0xbbc03682450346)) (q (w 0x20c0b5402f910e 0x8c004802f0c32 0x9140d1833111ba 0x143a017c2ef00da) (w 0xe1c19183ed0a2e 0x1274198802104fa 0x9dc0ed40db910e 0xc8c1f685170a1e)))) (q (q (q (w 0x221c24e838702d7 0x9fa0cdc0230662 0x142400e82350622 0xd8440284410786) (w 0x1ec3d6826b02d6 0xbd404480db0336 0x220c174800b0012 0xbdc0d18023093a)) (q (w 0x147418840db910e 0x1e7404584e50a9a 0x2c004826b10e2 0x1eb43e883a90912) (w 0x1ec01180850112 0x1e34041871b05d2 0x36c23788870662 0x1ec1d340859106))) (q (q (w 0xc841ba804907ce 0xcc4004801d0866 0x8c0428887093a 0x1eac3d2812080f7) (w 0xbd413f82430172 0x21417784ff04d6 0x1d040b7812f0846 0x8c1ee82f705d2)) (q (w 0x150419e800b0012 0x1624402838b11ea 0x68c46e807b0f6a 0x1df401088870662) (w 0x68c46e807b0b12 0x1224143407b8662 0x24005826b110e 0x8d2045c2f50112))))))) (q (q (q (q (q (q (w 0x9fa05cc2e905ee 0x1df42a680210a0a 0xd7403d88830346 0x2c135808b0752) (w 0x2e417a80890012 0x109c042802f003a 0xcc40d188dd00f6 0xbbc03682450046)) (q (w 0x10a441a85fe8047 0x2c1f985150046 0x1f0a017c10708b6 0xbc18f84230f4e) (w 0x1b12017c5150046 0x2492017c02f0046 0xd4c2e083b10ede 0x1a2c17a8089039e))) (q (q (w 0x1b4299837d0d8e 0x8c17b880506d2 0x2c13582ef005e 0x8c1bc407b8012) (w 0x14c4009407b80f6 0xba41ca802f00f6 0x1294456402f8046 0x84118877f04fe)) (q (w 0x1e7c1ef81ef010e 0xc8c0ee832f0942 0xbd417782e90016 0x11ac184802f003a) (w 0x1ee011880506d2 0x912042c0210f05 0xbbc036807b1026 0x8c402836908d6)))) (q (q (q (w 0x874117407b85ee 0x4c13784330642 0xba400e807b072a 0x16a203dc02f0046) (w 0x254422c841d0e1e 0x9ac03d83d30752 0xbbc03680090016 0x7405c82f50112)) (q (w 0x145c362408b805e 0x1b7a06dc4130a9a 0xa0406d84590a66 0x7405c877b0116) (w 0x1ec1d482ef00da 0x1b203dc02f0046 0x1c84379408b85de 0x36e140802300f6))) (q (q (w 0x1ec01180e30de5 0x9ac17a808901b6 0x2e2011c00b0012 0x760178023003a) (w 0x12fa011c12f0e85 0x158a017c36d008e 0x1ee20785cb01da 0xd9402d804700a1)) (q (w 0x17f2023c0770f62 0x155c3ef846b05b2 0x108c28a8391096e 0x14dc00840518f6a) (w 0x12cc45d405b84e2 0x8040ec40b989da 0xd8c265880309ea 0x6d206dc3c51212))))) (q (q (q (q (w 0x52c3c840e38946 0x11743eb87b482d7 0x69e0e0888a8337 0x7fc12c82110005) (w 0x73c15982b50e5e 0x3cc0788006836b 0x8340cb81b50aea 0x73c0fd81ff0422)) (q (w 0x3c63d6872e800f 0x25ba079c2a30001 0x8842a14197842a 0x77646e8000836b) (w 0x208fc11f0009 0x1ac33441ef9242 0x14dc11541f78b66 0x106c321420d8022))) (q (q (w 0xf3c1d142119112 0x90e2888000845f 0x180a0cdc16d0335 0xb7c38a425185da) (w 0xb2c11d82b084b3 0x9de24e84c08477 0x2e213ec73b0001 0x1a52143c967128e)) (q (w 0x87c0444135826a 0x16b409d85a8843f 0x53409f85cc8547 0x242af42a38546) (w 0xad635b836b00ee 0x2165c7630001 0x143400042d98a32 0xc26285800085ff)))) (q (q (q (w 0x11ba197c4690001 0x1414000435d89f2 0xde628a800086cb 0x21c5c51b0001) (w 0xfbc00043a187da 0xf0e27c83f48763 0x21eec4f907ed 0x145c00043df87e2)) (q (w 0x92e125800087cf 0x1d621f6c4f90ebd 0x13e423643ef89f2 0xfd63e7800087e3) (w 0x21fbc82b0001 0x20ec000440b9072 0x105620a80008837 0x2213c7e30001))) (q (q (w 0x1c6400040af815e 0x11b6323800088d3 0x2122237c64b0001 0x219c00044a389f2) (w 0x12fe2d38000894b 0x2260c5e30001 0x3f400044ff8ed6 0x141645c800081fb)) (q (w 0x2284c8f10001 0xd44000450b8ec2 0x1436474800086a3 0x2287c8890001) (w 0x1d540004511914a 0x145e38380008a2b 0x228cc81b0001 0x1fc4000451b9222)))))) (q (q (q (q (q (w 0x148627c88708a3b 0x21bfc37f0001 0x13e431844eb89d6 0x14c627c86c48a47) (w 0x169229ac4f91125 0x1f6c000453b89f2 0x150641b80008a7b 0x14aa0cac1950001)) (q (w 0x24ec000452b89f2 0xd6e1ad80008a87 0x22a2c7970001 0x190c00043918722) (w 0x15563b280008a93 0x22aec8630001 0x237c000418f831e 0x91627c82448abf))) (q (q (w 0x21dcc3b90001 0xe6c000442f885e 0x109621280008737 0x227cc87b0001) (w 0x2a400041f183e2 0x158643780008153 0x22b2c7310001 0x22f400044838906)) (q (w 0x2ae05580008ad7 0x2130c2610001 0x13bc000427384e6 0xffe1ff800089df) (w 0x22b6c9390001 0x14400042498492 0x846108800080a3 0x2143c2870001)))) (q (q (q (w 0x17dc34740018976 0x11961ac84648977 0x15642ab84d3003d 0x19d42548668803f) (w 0x1b9c09385fa8953 0x3be0778880824f 0xcfe271833f09c1 0x19da26cc4d90c2d)) (q (w 0xbb433244e18ca6 0x3b42d9456f8c06 0x110420084a28aeb 0x15ee29780108af3) (w 0xa94189c0170625 0x4f40a185d10cca 0x15d62ba866e8aff 0x15d20a5c14b0292))) (q (q (w 0x199412881370266 0x16404c41378296 0x19ca0a5c12d012e 0x15fc39645278a4e) (w 0x180c4ab866505be 0x15d6076866f025e 0x1e407b82a10c49 0x1cb2048c09100ea)) (q (w 0x235c06981c10a9e 0xbe4263812d0466 0x2d4068809105da 0xb5c46b80e481a7) (w 0x45c04c82f900ca 0x2d406880d301f2 0x6f406e40b585da 0xb8417180990ed2))))) (q (q (q (q (w 0x25405a8123000a 0x1940ac40958122 0x4b407b81150232 0x24404a80590132) (w 0x155c0de826880cb 0x46404c815901ba 0x52c02c80f7022a 0x194176809b012e)) (q (w 0x19dc194867280b3 0x1f2c27b8011090a 0x37c0de81b90386 0x2cc05884a70ed2) (w 0x26407b8625098e 0x1f403a80790cd2 0x19bc032805900ce 0x2cc3b4405981da))) (q (q (w 0xc401980f7098e 0xc6097857500b2 0xc601881370bc9 0x14f4339848b09bd) (w 0x100420d84150986 0x19ec1d4857b080e 0x117c0ae82550cee 0x180c33785d70336)) (q (w 0x51409881470cca 0xc42e8812f0bca 0x105429e85268067 0xb542bd867b0802) (w 0xa3c05082550bae 0x19940a7866f102a 0xc42e8812f05da 0x96433240598066)))) (q (q (q (w 0x180c09e813b0cde 0xc42e8803300b2 0x3644734031825e 0x19bc22e83130856) (w 0x4e40a082df0ba2 0x16cc097860307c2 0x16617680338062 0x19bc2e887530525)) (q (w 0x1643328151029a 0xce01885b30066 0x179409981490add 0xc601885b30066) (w 0xb7c33281e30601 0xc41eb82730586 0x117c2bd80a108e6 0x2024324403382ce))) (q (q (w 0x1ed41c683f680b3 0xa4c0ab872d08be 0x1e940f740658af6 0x16244a586650436) (w 0xcc2d9857b0062 0x1d62bd80f30cee 0x1e60b4896d1295 0x180c0f782c306a9)) (q (w 0xcc2d9857b00ca 0x25616f81ee8123 0xd4432480070ce9 0x188c338849f0332) (w 0x136a003c6730cce 0xc4c14f876900c2 0xc941958007037e 0x108c008884b02f2)))))))))) (q (w 0x117421684290f6a 0x19940b485b30af6 0x180c01981f70122 0x19dc03a866900ca) (w 0x78cc6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121525515335147634),(1,2312447264809442618846977190068263),(2,716158662347989131),(3,75264487721578229665079350),(6,1121528812863619279),(8,1491030),(9,9187564034978701901902),(10,657604719695413264),(11,12953460790),(12,16949685328359529442341665865445228578),(13,1121523315909451977),(14,136903090692231),(15,132504574460085),(17,123708950913057),(18,127008760782983),(21,571990866813158660412587647023),(22,360331405596942367),(23,1062978718636040331),(24,12214255649),(25,1013409982253768758),(27,3948013103325701726225),(28,8892123369431062618246),(29,1121528813870252208),(31,4422030815271715945757926849896587),(32,539798683504857145659517730962),(35,936862535705043083),(36,8634058125577939419334),(40,9187491978484846698610),(41,292766414727798813),(42,9887873682463994781706),(43,119303521828896),(44,100059182383134),(45,55),(49,75264192533143952200892568),(50,123707273240733),(54,1523798),(55,72846082585454464778600481),(56,86871620378763),(60,1121520016166494365),(61,105563720744993),(64,932356186829086859),(66,114363102060679),(67,62871780463815627778539664),(68,1425454),(69,1499222),(70,7600878300365559554063),(71,1121515068162900152),(73,65893541556477997068533816),(74,136902150955122),(78,72846082531392026856136735),(80,136904298438801),(81,136905372737696),(84,136899600736370),(85,8006805772276635861106),(87,9187564043226247241842),(92,9187564043223227007144),(94,824202717576118303),(95,1121528809910419486),(96,123159866613912),(99,824242854582894622),(104,132505379938449),(106,616559730283776518244101374091),(107,1008923428546789520),(109,8892389103253648261258),(112,75263491412736369298186390),(113,1121528812863619241),(117,8043618172539943247899),(118,15100747921),(119,409863304178384925),(120,72542633375179229123436558),(121,16711876722),(126,120407060537458),(128,1013430325232271517),(130,981886983952629915),(131,123709286916303),(132,1058470170803470504),(136,16617317568843919526204783753802522650),(137,1121528813870252237),(142,120410416062603),(143,524934939556557586977948573835),(147,74961665660079549385949243),(154,7600923335263932129311),(173,123709018071193),(175,123709353738286),(181,436884901942722589),(187,2312459644815663473045342135771150),(188,508950193299922958),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(199,1121508469750571122),(200,130307833077937),(202,1017933924591100018),(203,100612897775665),(205,136904298733713),(208,1040455772629491847),(210,8523413684433464967302),(211,127006882013353),(212,1121528814138679501),(213,1117015865373171770),(215,8707921672962785812686),(216,8855364996965891448886),(217,297137347494716231541116469282),(218,1085495067438080145),(223,7121294492848293650486),(226,8892371075658583056529),(233,72846303964404896910131344),(234,8523382166934332252302),(236,837765199746654346),(237,9187559533028744749240),(238,1058472919313989746),(239,110016382137542807137108011),(240,2312459644815663563120083932143647),(241,1116998272919207993),(242,9187564043226247233736),(243,8892389113699075989684),(244,15772434605),(245,132506251927705),(246,1121528813870096557),(247,16711647346),(248,16711524466),(249,8006846298075407032460),(252,75264635367613154807398598),(256,71335294263840300300902575),(262,1053944579600277547),(264,9187532506481231732850),(268,8892389113699881304244),(270,1121528814138654798),(271,1121528812326428718),(273,1008911880251637793),(274,16712081601),(276,98968060395688),(277,8633913996085943459883),(279,1085491219147604110),(282,1008911880251703329),(283,355820107844632593),(285,517946396297633818),(286,123709286514833),(288,282280554095039643588122443794),(289,124258908258418),(290,942167),(291,136903694672053),(292,9187496467788540903538),(293,100617327632498),(294,837769598330101906),(295,950361788171845811),(296,106115086336030),(297,1085494517682217105),(298,123709286506641),(302,36574175444396339576037408),(303,1044962122311278798),(304,9187537018878160076914),(309,932345737978658880),(310,1085494517682487497),(311,1085487371528036553),(313,14295728242),(314,8670987639217533354032),(315,9187519003930029269176),(316,262473514905463726972644950026),(318,136903291977842),(321,74960485050444431384567839),(322,131952066560054),(323,75264524642104469267742834),(325,29319845736439718850330655),(327,123709554925713),(328,436899197002965021),(331,704545),(332,9187564045975429062872),(337,711652313672458273),(339,1121530463137374361),(341,579423646275164647812227350559),(346,8486488641948709863502),(349,123709018054809),(350,851278747542053002),(352,824242854582894678),(357,1062978720179241074),(358,247606446115881701997610811420),(359,851283144514666529),(360,134155653832872),(361,783688461932003360),(364,136905640812658),(365,129207784546474),(366,3947873480190233665565),(382,1085496718316085297),(383,134155586650226),(387,1040445326866129038),(388,134155586912370),(390,837756402579759239),(391,8892375602350840471697),(392,101709188038688),(393,869298094524858422),(397,14499591248083033849922),(407,129208120270962),(409,8043735295270669844679),(411,9150296712871999447073),(412,16711647413),(413,409872651033993247),(414,1121530462734835865),(415,2434168959531839468935591106019362),(419,127008761258150),(420,69520577260728968090386566),(423,8855473062466562695215),(425,292759817121161233),(426,508942496047554577),(429,9187537010630480781426),(430,15705333875),(431,12175328519691929477130),(434,134705409581170),(439,120410617774219),(443,1121528264315732168),(444,16712114290),(445,15436529751),(446,15436333086),(447,1058472919582457970),(448,69520318889213394820759599),(449,14698045515),(450,1085496717980680366),(451,113813212414094),(453,16443416690),(455,508932599234945041),(456,1121520566660661362),(459,400868200961138702),(461,9187564043226246914162),(464,120410819158130),(470,8301989696356596957238),(472,117112149532786),(476,9187564043223428407410),(477,126457729998987),(478,7600923336368410181665),(480,129206509478058),(481,116562393710707),(485,136352327458880),(486,116562259992721),(490,1121528813870391501),(492,6752017273473676345373),(493,132506252378321),(494,119860928594035),(495,120410684416114),(497,1121523864255864985),(499,136905641074802),(501,72544183090809514525769742),(502,12885844032),(503,136352327688256),(504,15436898419),(506,120410818691186),(507,16712040562),(510,436896997979717657),(511,1058472920589369458),(516,1067411942136045615),(517,1121511768218574962),(518,8744265651027836411951),(519,864778000343892001),(522,131957100552306),(523,72846451650959024357851345),(525,15839436914),(527,1117015863091470423),(528,544988886527975456),(530,75264524642106118736388210),(531,9187564043225643262066),(533,123709622419609),(535,1053966022360031346),(540,247606446115881701447854997532),(541,579423646275164651110762283039),(543,16175161525),(547,1058466323049865370),(553,1067469673812541582),(554,1621353596187115559),(560,1085494517749563561),(562,34760565327023362839756826),(563,14942159955973048975366),(564,1058473471284658290),(565,15705358563),(566,124259109585010),(567,1062978720179503218),(568,1058472370161983627),(569,123705595469969),(572,508955691529609264),(573,69520318889213393814126639),(576,12013895848),(577,1121520564110164082),(582,9150593972440189042721),(583,136351656935452),(584,1116991675178483832),(585,8523413688831377244328),(586,8265069173412978876431),(593,120410751975539),(594,9187564036628237844594),(595,55616380669045303061651592),(596,70729761325728686972256298),(598,8855364983772758269967),(599,1121528813870317752),(600,486447590205251631),(601,124806650757288),(603,16376488141),(605,8855301948774091194429),(606,8855365002463449587776),(607,1099002568523808882),(608,74962256311735308865028210),(619,1121528812594897041),(620,134154177323165),(624,72542264084487545511338016),(627,8855274878243026100282),(628,71032730763038616022532234),(629,9187537021625127215218),(630,98967590600871),(631,1058472916428152946),(636,1121520566325100658),(638,134702188298408),(639,124259378307186),(640,8301976199303757439023),(641,16712081633),(642,986400482003206258),(643,132506251952273),(644,1017937225139748978),(645,136904365719666),(646,136905036890226),(647,136904768422002),(648,8338874179505261527154),(650,136903694680178),(651,124257096343666),(652,1121520564311597170),(653,1017933374499733618),(654,1121525515335155826),(655,74960484802728311279583264),(656,120410416455795),(657,2031731),(661,16644489331),(664,1884275),(666,126457662562382),(669,136353267212366),(670,1099007517198532722),(672,9187559539074112217202),(673,1053962723623813234),(674,981883686357368946),(675,15839109291),(676,136904365981810),(680,123709555286215),(682,136904768684146),(686,1121528812595118194),(687,1058473471284396146),(688,1121495274805854322),(689,1008911880251736097),(690,12147990642),(691,3318029),(692,9150639005139001606187),(693,16711041085),(694,1053966021890269298),(696,120410416038027),(697,14647165200672710262850),(699,3318091),(700,120411087519859),(701,1491059),(702,75263934283211826116313222),(704,1085494518957547718),(705,14942313105852063088706),(706,80273610948675),(709,58034269170230913495998497),(711,1035908187906162790),(713,1116972981198831736),(716,132506990485703),(719,1085494517749383337),(720,1053922586415644778),(721,436897547668414481),(740,16644177936),(741,864778000343957537),(743,1085495067505336465),(758,15436316700),(760,1085494517279613073),(768,1058472916629209118),(777,1013423729169260689),(783,132507057684680),(784,8892371088853662244999),(786,819735405792378934),(788,837749804301860922),(790,8523413688831578546310),(794,981883686357368922),(796,1008886590141939808),(798,16376537293),(799,1121521114201645228),(806,116009685147786),(809,508942496047685664),(810,292766414929133593),(811,1117024664621293736),(813,1044962120432017577),(816,1058460275534569670),(833,711654509541597217),(857,8855419053355559501905),(863,16644784218),(865,1884342),(870,103915124400186),(873,15436824666),(889,16108011632),(890,8265069192108837552161),(892,131956831314032),(900,136354878177310),(902,8486367051903113371681),(903,292764765259038737),(905,6420237140058287759494),(909,129207314825423),(910,132504909906065),(911,977397681265098894),(912,508942495779250208),(913,8855419025868775497821),(915,2031846),(916,122105197422654854925770786),(917,16644489303),(918,2031798),(927,3948013091778883608607),(930,8523382166934332694682),(931,12886392896),(932,12215107614),(933,123708950945945),(934,16644833376),(935,16644522042),(936,16644292638),(939,1085496717980950733),(941,136352328237120),(942,136354475720800),(951,8486340029205837258813),(953,614088988508968559886526275610),(954,132505111175335),(956,15436529779),(957,132505379938511),(958,1040445877024571527),(960,97309933518862),(961,936862532081139847),(962,1053941280395296874),(964,136354073067610),(966,1058466322848465038),(967,132506923581610),(969,16376537323),(972,1933493),(973,8855491099955487432747),(976,134156526633164),(978,103908211294240),(979,132506252411087),(980,128658296430698),(984,114363102093451),(986,136904298930380),(987,136351925583930),(988,7084387452663326171179),(989,1121531013564604623),(990,14698496147),(991,1013427028307992727),(992,16644685902),(995,1933373),(997,119310837670022),(998,508960090112655377),(1004,127007620407462),(1006,270248416054075421),(1007,1999021),(1008,1053962723422486732),(1010,8855450584058294812829),(1011,914292853273387022),(1012,414381198463688735),(1013,481939042305957930),(1014,119861331779735),(1015,129207784661197),(1017,132505379864764),(1018,1085494518957400233),(1019,16175161532),(1020,8707921672962785788108),(1021,123709018054801),(1024,75264524642109965081100456),(1027,1121530462130856089),(1030,1482931),(1031,414381199000559647),(1035,1121523315976634537),(1036,1121523315976364201),(1039,136351522848936),(1040,409860555399315487),(1041,8670987648569691291822),(1044,216198623187427345),(1047,129207314825421),(1048,16644276252),(1056,129207784661131),(1057,508960090113040416),(1058,16644964464),(1059,119861331779730),(1061,4169428079254035374094),(1062,481935193277063182),(1065,1085496717980852429),(1066,71032730817082911062605962),(1067,1121523315976560841),(1068,1044962122311344334),(1069,136903761952921),(1071,136904768413877),(1072,16711639221),(1074,15772000413),(1076,1121528812863414441),(1081,1058462474557808840),(1082,8670987639222433071242),(1084,932356186828841099),(1087,851282596369686674),(1088,292766414190911514),(1089,1040455772629557383),(1094,932356186828923019),(1096,1121530463137489065),(1098,1044962122311000233),(1099,70730204160228680669446282),(1100,123708950970513),(1104,72543150100214118355427370),(1105,481939041164943407),(1107,292766414593564689),(1108,111607611670570),(1109,1040450824424702118),(1111,481918149437308975),(1112,508942495175229454),(1113,120410080534685),(1114,100065759912075),(1117,1121528813870399654),(1120,1040450824827379878),(1121,292766964282294289),(1122,136904298848416),(1123,126458401448070),(1127,14631223386),(1128,7600923336362504347663),(1129,136905305702613),(1130,837768498281513018),(1136,1085495068646342832),(1137,119310837670039),(1141,136904298463385),(1142,132502762274846),(1145,8670987639219748421766),(1146,1040445877024596103),(1148,16174653597),(1149,132506252411092),(1150,129207314800787),(1151,1058466322915647623),(1152,1085487920612253835),(1153,1121530463808970936),(1155,10604142622),(1157,292766964282286097),(1158,292764765259030545),(1162,9187564039927309656240),(1163,123708951240849),(1167,7084401006901038776476),(1171,123709555376335),(1173,851242456342454304),(1176,1098983874678390940),(1183,70730204160229230425260170),(1190,105563787100214),(1191,1013428677374058641),(1197,1302574),(1198,5903665253400882323595),(1199,1531950),(1203,1121528813870252205),(1207,1499182),(1208,824220858578337824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15ec21484230ab9 0x23840de806280c3 0x1b0c0578497095e 0x1c2bd806103d6) (w 0x1e3968007044a 0x11a4197849f04c1 0xe64192867306ae 0xdc33a81791096)) (q (w 0x441d6806b076e 0x19dc396845d0846 0xcc2d980650c06 0x15ec00381010cda) (w 0x10e201bc72d0146 0xd4c485828d0512 0x19c417886490e1e 0x1c156810b0c46))) (q (q (w 0xc42e881690cca 0xcc01b81650b66 0x1cb2019c0650c06 0xadc12640378f6a) (w 0x1602030c80d0aae 0xd1445540638b32 0x1d617b803080cb 0x132420d80630645)) (q (w 0xfda031c32f0eae 0x2dc21840918992 0x124a04bc0dd01ca 0x26614d82950c7e) (w 0x1d4204dc58b0c71 0x2ce05380cb003a 0x211c1ee80f30ea1 0x230c2d640b5814e)))) (q (q (q (w 0x184434182f50112 0x2d408e85e10592 0xbbc30282e90c0e 0x75205bc0b3018e) (w 0x2d41d080b700ee 0x241c05980c706fa 0xcf41f38926816b 0x241c3a880b50afa)) (q (w 0x2ce05380b30192 0x2d62de833b0b69 0x2de34c833b0cf9 0x1c9a063c2c90ca5) (w 0x34e05380cb003a 0x32416085330b1d 0x24fa064c0a701a6 0xfcc1ee832103ba))) (q (q (w 0x1f641d0832281a7 0x1e34042838706ba 0x34c042c021090e 0x32424381810042) (w 0x46a064c64d014e 0x2202069c043009a 0x1b5434285ef039e 0x366075843d0d32)) (q (w 0xb0c05a890b016d 0x364069812102c2 0x10c02682f50112 0xba41f4835706da) (w 0xfcc20280b300e2 0x10e05380c905de 0x96c0d681c90599 0x84c486882906a6))))) (q (q (q (q (w 0x1a3443c85b51216 0x22434486270cfa 0x5dc34c40718102 0x1a40e783530a66) (w 0xb0c13940b58112 0x22405a869f1216 0x15ac2e440b78102 0x16f40e780f50566)) (q (w 0xba413880b70b86 0x1c4040808900da 0x1c643c810b05d2 0xdfc05bc2c308f5) (w 0x1c41d38713007e 0x1b400482e910f2 0xe0201fc0810112 0x14cc038c69d0ede))) (q (q (w 0xe9c03b871306fe 0x1de04080890012 0x20636d81270e9d 0x14a41f480f3085e) (w 0x101401f807700da 0x1b4021884707e6 0x32405383dd05de 0x111201fc2e90166)) (q (w 0x32401f836b111a 0xdfc2b48352807f 0x14a439385c90d4a 0xa7428a404380da) (w 0x1c615a807080ef 0x75422983f70085 0x3fc044853300e2 0x111417a80450096)))) (q (q (q (w 0xdac17483950742 0xbbc036852f00da 0x5844ae40438166 0x3263b9874e80e3) (w 0x58402082c300ee 0x134025810506fe 0x14a417780e705ea 0x1c403b8080809b)) (q (w 0x1361778529009a 0xfa402683d1129d 0xc7c19a808b080a 0x13642383dd07e6) (w 0x102038c2e90795 0xb0c164883102ca 0x1c4422874f12e2 0xcf4177806d0046))) (q (q (w 0x100c20288470f4e 0x106413c402387e6 0x203c378833b016a 0x14a435f85c90e9a) (w 0xbd403684110356 0xc9413883e9072a 0x201c17483f9007a 0x100c026802305de)) (q (w 0x10c42383f307ba 0xa406580b30176 0x1512011c03f014e 0x6240c3818507ba) (w 0xfc0148023007b 0x61440f4041814e 0xf0a021c189030e 0x61c0c2856103b6)))))) (q (q (q (q (q (w 0x231c006404d8312 0x5402688bb07a6 0x2242d081cf06a6 0xbbc17a862910aa) (w 0x6041358043053a 0x32c011864d0082 0x29c059803f0052 0x5628f869a801b)) (q (w 0x9c042800d0d85 0x3405380cf0052 0xfe0ee86c28047 0xe9c1908375004e) (w 0x33c01480210012 0x8c05383dd07e6 0x41c3df800d801a 0x29c0ad80cc8043))) (q (q (w 0x8c04187828047 0x3417b8021001a 0x8e17b800c8043 0x8c3618085112d) (w 0xa40068083004e 0x8c45a80a7019a 0xc841b083f28083 0xda41ee803e8087)) (q (w 0x33401380290082 0xf2013c023014e 0x314053836906da 0x1cb2014c00d004e) (w 0xa040b5403d8a9a 0xf433785e50cc6 0x4a406985370e8e 0x101420182ed05e6)))) (q (q (q (w 0x843f683f306ea 0x3402180230022 0x1892010c029014e 0x44010836b0a6e) (w 0x340538027018a 0x4ac22240218046 0x1caa006c021001a 0x29c00883dd01e6)) (q (w 0x3600687ed0046 0x860188537052d 0x7f2011c85303cd 0x131418d859708aa) (w 0xfec27184e508ea 0x1f3422b821708f2 0xc544518088804f 0x1a9a014c67f0632))) (q (q (w 0xc5419d403d8a6e 0xfe33f8609062e 0xc8a020c32f1045 0x16140d183470716) (w 0x65429e882f06de 0x10e01e8667065e 0xbbc191836710e9 0x6542c281a3068e)) (q (w 0x210401e8667065e 0x10e19780430742 0xf433382ef0051 0x199c17a80430d5a) (w 0x14cc3534029807a 0xfa014c0290d56 0xa435482ef05ee 0x1a9c122803d0cce))))) (q (q (q (q (w 0x41c1f386568053 0xb6c26683710efa 0xafc11481090596 0xc24121851104ca) (w 0x2c00484690376 0x7740d1832f004a 0xd6c20b84c0804b 0xcbc18f846d0a12)) (q (w 0x9401ec3f308d2 0x960ee800b0346 0x195c01fc3b109f1 0xdc41d28107082e) (w 0x1442021c1bb02f6 0xb6c021800f007a 0xbc4102820706fe 0xcbc0d2846903ba))) (q (q (w 0x9ec121403d804a 0x11b2021c1dd065e 0xf40ee832f04f6 0x3c01e804307e6) (w 0x76425c85468087 0x67c19782ef10ea 0x13602181dd007a 0x1c6236824b02f5)) (q (w 0xb6c1b883ff124d 0x10c038804d06fe 0xcbc0ee8025007a 0xf62a88322804b) (w 0x9419782db07fe 0xe7c3f282e48087 0x116c22e830b056e 0x13441c58557101a)))) (q (q (q (w 0xffc021846d0f1e 0xcbc165837f05b6 0xe2c4984043804a 0xf94191828f02da) (w 0x116c22e880d0686 0xabc181867c809b 0x5f40eb815f0a02 0x155c1d882c30616)) (q (w 0x4bc1c585090a7a 0xcc4196845d0646 0xcbc11c82bf009a 0xffc2648043038e) (w 0xf2026c025099e 0x133c1ff804d08da 0x6ba01ec025065e 0xc74199404d820e))) (q (q (w 0x9401e841b0ff2 0xcb44394071865e 0x180429f828280ef 0x1c15d81e30912) (w 0xb9417a889505f2 0xae418582bd0826 0x90c28984fd0586 0x116c0f4879908be)) (q (w 0x1c425b855907ee 0x13c02680770ff2 0xcbc01e841b08de 0x40a003c043004a) (w 0x181a012c4450f7a 0xa8c2e985b70272 0x10e27f8390807b 0x1162026c5a30b89))))))) (q (q (q (q (q (q (w 0x10fc10c404f872e 0x19dc29b86c880e3 0x2061ef844280ef 0x2161ef824b04f9) (w 0x22e1ac81df0fd5 0x2ce285847d0a1d 0x2d631f827f0a82 0x9f40f8850b014e)) (q (w 0x1de03b824b108a 0x119a052c0a504f9 0xa42b940a78052 0x31601485828177) (w 0x9a065c0290221 0xba40df40278052 0x33609280ea8053 0x158a067c2e90491))) (q (q (w 0x494450406f80de 0x17141e687b081a7 0xba435084bb1186 0x170206cc2f50112) (w 0x17cc15a834f114e 0xba41ca868b0d3a 0x37617a808901fe 0x9a06fc7c705a5)) (q (w 0x1a7c303869b00d2 0xea408380df0b6e 0xdfc1d1845303aa 0x1b41b5853301ba) (w 0x1ec06c80450096 0xbdc1d080ff05d2 0x9e17a808905de 0x114013877b0745)))) (q (q (q (w 0x17a2013c3a106d6 0x1a7c303867d05ba 0x1a9400d869c8097 0x1102034c5290a66) (w 0x9e1b58571004e 0x276111809d081d 0x36634d88c30b7d 0x116206ec24500d9)) (q (w 0x5c406c8097083e 0x2404117806f0072 0x11fc41187a10322 0x98c123826704fe) (w 0x155c49882c3031a 0xbdc17480090aa6 0x1b429080ff0112 0x128c201831f0af2))) (q (q (w 0x110400683bb074e 0x1141b5802705de 0x15c43d883a90ae2 0xe84220400985ea) (w 0x9c22983f6804f 0xdac00480450e5a 0x24008852f0ae2 0x2447e88f28013)) (q (w 0x9e3de80090302 0xf14265802f01b5 0xe63dc869e805f 0x1be47f8369004d) (w 0x6ca04bc32f0a21 0xc14421825b0682 0xb8400f40d98606 0x36e116859e803f))))) (q (q (q (q (w 0x1b7a06fc72912dd 0x3e408f40e58e1a 0x1fe03f808881d7 0x3aa07bc3370d49) (w 0x160aa8005080a 0x3ae421841301e5 0x1c207cc2c70605 0xe8427c40ff865e)) (q (w 0xea4104803a8203 0x7b40f984268207 0x6d202ec05d09ae 0x5cc0ff4105892e) (w 0x112c145410b82ea 0x233c33786630bca 0x1b2088c06d0a6e 0x1ac02741158a6e))) (q (q (w 0x14cc072406b876a 0x14dc03585b281cb 0x45e22580ca80d7 0x1b6c37386930bf6) (w 0x14941f786f10c8a 0x46606681250ac6 0x1edc3388623022d 0xbd43ae875b091e)) (q (w 0x46e02d81250ac6 0x33408d82f50cd9 0x45c370411b80b6 0x10ec0bb86eb0bea) (w 0x158c08580cd0556 0x22423b80ff024a 0x31406f8302822f 0xb240298257089e)))) (q (q (q (w 0x24c0658421089a 0x1a6436d866d0bde 0x45c36886cf0d0a 0x46c04480730216) (w 0x4942b1839500b6 0x1242049c119019a 0xb84171830305fa 0x1cfa066c7f70586)) (q (w 0x3d437f856908ca 0xbd406680890d26 0xfbc29586db091a 0x37e04981250a4a) (w 0x118207ac2f50e59 0xe741d488d5064a 0xd64426856511f2 0x42e1ca80ff0d1a))) (q (q (w 0xed42cf822d0b85 0x196c192802d0752 0x159447c87850936 0xbec08581e10dc2) (w 0xe5423b812501fe 0x1cc02d80df0126 0x13c2016c0f50112 0x1cc23184090f02)) (q (w 0x2240e7849b0fea 0x23e417a86d50c6a 0x1e241ca80ff0aca 0x24c06f802d0d0a) (w 0x24e2928692805b 0x1bfc06fc52900d9 0x1d3c07a808903c2 0x148c003847700b6)))))) (q (q (q (q (q (w 0x272016c6bf005a 0x3342fd40f58a0e 0x23e42b284b2819b 0x42e01687c081ff) (w 0xe1208bc49b0cb5 0x151208cc2f5065e 0x74c27a8799044e 0xbd408b804909a6)) (q (w 0x15a416488208093 0xbd403685291062 0x45e291874f0232 0x82419187a504e5) (w 0x1514129859f03a6 0xcb408b801f11f2 0x42c08c82f50092 0x230c2e4401f8a46))) (q (q (w 0x1dec1c585570586 0xbd4044801f07a6 0x1b41e585230216 0x4d200fc6bf0e5a) (w 0x4941de86f503d6 0x50c22f874c8093 0x49404e83d3025e 0xf2c016801f0092)) (q (w 0x1b9a00fc01f052e 0x364272402d8a4a 0x130c16540498766 0xb1400c833f038e) (w 0x11dc4b88721058e 0x22404ec21504e2 0x1d3c378864505ea 0x37c00f8523108a)))) (q (q (q (w 0x85400c872081b3 0xb1417a80890ad2 0x9c423b8971058e 0x21143a786450de2) (w 0x1cb406f80d9003e 0x7e06f86a48033 0x11cc07b40198032 0xa5c294874d0b92)) (q (w 0x4fc0a1812500f6 0x50c3a640d98032 0xa5c06c83ca81ef 0x3a406640198032) (w 0xc9c1ce40d98a4a 0x15dc05380c506be 0x8fc226844f039a 0x32c15983030e52))) (q (q (w 0x334164823b00a6 0x14ec255843701b2 0xbd404486450de2 0xbd404480730a4a) (w 0x149429d86930dce 0x122029c52b0032 0x1c0c3228477058e 0x1c0c0cb870312e2)) (q (w 0x14ac04980530a4a 0x62016c02d0a76 0x9d2029c02d00c6 0x1c0c1d982150fce) (w 0xbd404480df00e6 0xb6029802d065e 0x1cb2024c0f90091 0xb63e0874d005a))))) (q (q (q (q (w 0x5f41ef84ef088d 0xcbc1bf88230342 0xb41b480090a46 0x374031402d8032) (w 0x5403640538032 0xb4029869b097a 0x2447e826a802b 0x560168019002a)) (q (w 0xb400a81150cc9 0x18b4147830c802b 0xd3432b850507ca 0x1fbc1ff845b04be) (w 0x54029802d865e 0x14e29181250032 0xfd41d084ef012d 0x116c1a6825e80c7))) (q (q (w 0xcbc3f783ff0646 0x148c029806380c6 0x1302029c019002a 0xf2419883cf0a46) (w 0x14c1b4806f004e 0x3dc00ac019002a 0x4bc09280f4804f 0x14c016806280a7)) (q (w 0x640928015004e 0xe84083402d8a46 0x148c016871b00de 0xa5a013c019004e) (w 0x5401386a50a52 0x9e1ec8692802b 0x1c0c016c2150091 0x191435e86930dce)))) (q (q (q (w 0xb2406440498112 0xe4a029c69301d2 0x12642a1832300be 0xea4261835709e6) (w 0x82402784b1096a 0x14c0fd85c90bf6 0x2242b48073046e 0x1bfc373869305ea)) (q (w 0x1234231806d0d7a 0x6400a8523024a 0x14c47c85fa80bf 0x1fd428b82f5103e) (w 0x54291805f00c7 0x17c17a804880bf 0x126092848d08ee 0x164a02fc0530bf5))) (q (q (w 0x17c07e80ff0c42 0x9b202fc00905ea 0x17c00c40939152 0x220c2c94097802a) (w 0x22c2053c009032a 0x3f42c9802b00ce 0x17ec17a80890ad2 0x29c04b8703004e)) (q (w 0x148c00c80490012 0x9e00a8125091a 0x37c013805b0cf5 0x12540e788b0804f) (w 0x155c1c587f28057 0x9c00f40498586 0x88438e87e0804f 0x1cc458409785f6)))))))) (q (q (q (q (q (q (q (w 0x19421a40c58ad2 0x17ec07f81eb033a 0x1b4294805300c6 0xbd400a854311f6) (w 0x14e00c8523004e 0x1f0442285290189 0x5417a808900da 0x29a00fc01f00a6)) (q (w 0x54036852900be 0x14e00c801f0a46 0x65423183830969 0x19f434f826b039e) (w 0x5417a808900a6 0x64291801f0012 0xcb404388c080a7 0x17e3a587fb086a))) (q (q (w 0x64c03383eb00d1 0xc8c0b788c1060e 0x17c01283610856 0x117c20a82f50112) (w 0x9c00a856d085e 0x7c092806d0012 0x1cb402980190a46 0x1d2c44c803c802b)) (q (w 0x59c11e4019825e 0x5600a8726803f 0xec3ba82030461 0x217c400402792ce) (w 0xec06d80b90442 0x13b2029c49712ce 0xffc3fc8817099a 0x4197855f0046)))) (q (q (q (w 0x1940554023892e 0xec0898027037a 0x125c287855512ce 0x154c1a5861e804f) (w 0xde42aa802701ae 0x38c143405f892e 0x37402f801480c7 0xb64188854a80cb)) (q (w 0xec06d82090172 0x5406e849712ce 0x2c3e5406980ca 0x9f40fc809900c2) (w 0x100424b854b0fbe 0x1a406883e7084e 0x2e00a80dd00ca 0x842030c4e70d01))) (q (q (w 0x211c2b0853d0536 0x1c8c07981f10aca 0xde403b806d0516 0x7bc495808880cb) (w 0x184032806985ea 0x27437040618d66 0x1ad436786e303c2 0x11dc34386370dba)) (q (w 0x1b340f7407784e2 0x21e34282910bce 0x1582032c0650dad 0x1a4032409d85c2) (w 0x22403b8061010e 0xde429c889105ea 0x19608a81b080c3 0x3ca03bc1150cdd))))) (q (q (q (q (w 0x18403b806500ae 0x2e00a800b01ba 0x22a030c52d0d15 0x112427d80bb0b3a) (w 0x1ba41ac87e90676 0xebc26e852d0f52 0xd6405e40658756 0x18429a80650f52)) (q (w 0x10a032c3f100e2 0xde4079879308d6 0x10e00a800b00ca 0x10e021800b0da5) (w 0x14b437c863b0059 0x14d4030853912de 0xb602180150016 0x3cc20988430de5))) (q (q (w 0x18429986b680c3 0x10c005801500da 0x1a435c402d805a 0x186299806c8087) (w 0xb400580658dbe 0xb400586c2805b 0x7c444880b88017 0x3ca016c3b906f2)) (q (w 0x1464084836707fe 0x352038c32f1032 0x94026827f008a 0xa742b280b3088a) (w 0x158411984810712 0x7c41bb88430866 0x1c409283f70a86 0x3cc20983791122)))) (q (q (q (w 0x1e82022c01505ea 0x1c41bc8045063a 0x37400a802d002a 0x24ac0f740458016) (w 0x1140168042809b 0x14c4021c01501ba 0x120c14d850e808b 0x33c2ae82e10942)) (q (w 0x2442ab846b0a86 0x13c1d986f306f2 0xbd4044806d00e6 0x2c0228043002a) (w 0x11403086b6808b 0xac04440438086 0x1b8c03886e105ea 0x1943438125005a))) (q (q (w 0x2c00a804301ba 0x25c2f884a48057 0x49417d809100be 0x5406e800b0056) (w 0x19a407586768017 0xac036800b0a6e 0x1cb2005c01501ba 0x8ac1c7404385d2)) (q (w 0x89428e85b30cee 0x22403685370336 0x11602182e905d6 0x11602282e90af5) (w 0xed424b85cf0b65 0xba433483a90362 0x224046804e80cb 0x1b4021806505d6)))))) (q (q (q (q (q (w 0x11408a866f0cd2 0xc4a022c12505d2 0xa6152802902c6 0x111410680e70565) (w 0xf8c161836106fe 0x62c24f831303b2 0x24331802902c6 0x37402182a505d6)) (q (w 0x92014c2e9008a 0xa4079885b06c2 0xbac0448009024a 0xa602280dd0086) (w 0x18941df88f50b65 0xea401d80fd0cee 0x1e82032c00907fa 0x1bc012837906c2))) (q (q (w 0x19422c83a90076 0x49401485d1083a 0x5c004806d05d2 0xa6022804301ba) (w 0x16cc1b4820d071d 0x245433b8917004a 0x224014866f00f2 0x49400482eb002e)) (q (w 0x5e02182e9008a 0xba422880950221 0x19bc02880f28053 0xba406e80170052) (w 0xba401081150086 0x5c17486c2802f 0xba402d8250802f 0x93c2a44017802e)))) (q (q (q (w 0x2401240218a16 0x7d40ec402586d2 0xee0fa82fa8053 0x222021c6130111) (w 0x804044404589d6 0x196187808880a3 0x222037c1f509d1 0x7d40204073820a)) (q (w 0x1de24e808e8083 0x13d200cc01900f5 0x132c1e2836300a2 0xbe017821c80a3) (w 0x1461ca80510439 0x1de42d80770a9d 0xc8a00cc0170031 0x3e007803f00de))) (q (q (w 0x142c01082630671 0xee00b803a807f 0x194c161840d0a19 0x184430c860b00df) (w 0x40c18240798c0e 0x25bc301408788b2 0x256c00b801500b6 0xa0402b85148113)) (q (w 0x16cc10d83bf060a 0x25bc361405780fe 0x1d14054862480ff 0x24469871f0662) (w 0xa9c060408b81e6 0x1e842f282e10a8a 0x112c0f780f303e2 0x1b4045866d0516))))) (q (q (q (q (w 0xde402d866f0cc6 0x19dc00b866500ae 0x1fc06e851d0cde 0x16c02c805b0112) (w 0x25bc018405792de 0x15e02d8057011f 0xcc012857b000d 0x256c02d805700fe)) (q (w 0xe24021816e804b 0x3cc1fb8377085a 0x5406e801b118a 0x15c019807f0c06) (w 0x256c02d8025002e 0x14400a402592de 0x16c01280170c06 0x6a410e404392b6))) (q (q (w 0x543bc803e80a3 0x164021846b002e 0xff42e8404380b6 0x9c31e885b0752) (w 0x15ec1ca801306f2 0x180c00a806d00e6 0x10c012801700b6 0x19bc1e7802680af)) (q (w 0x180c00a807300ae 0x10c02d8025002e 0x23c4b7895b0af6 0x54384402580b6) (w 0x5c01c4027802e 0x19c03e80f08073 0x5c00a87508087 0x1cb402bc2f7002b)))) (q (q (q (w 0x19e43f833880b3 0x1a72039c03b0049 0x23e00b807d80c2 0x164047804d0de5) (w 0x1da026c531004a 0x5fc28d4077853a 0x1464007810906da 0xcbc020881910ae)) (q (w 0x74012804d01ba 0xc8a007c05900e6 0xd41a483cd0cc2 0x30c25380b101c2) (w 0x4bc00e84710136 0x8d414e82230ac6 0x11c4328028806b 0x9403b83c1078e))) (q (q (w 0x88c2b1823500b2 0x3c02c8073006a 0x3e0078019002e 0x158200cc0610d15) (w 0x3ca014c40b03e2 0x5fc17f4035908e 0x7400480850302 0x2244014401d86f2)) (q (w 0x11ac25f402986f2 0x2d2020c379082a 0x3401a80ad03e2 0x7402080290722) (w 0x1cc02c80dd082a 0x91414b400f801e 0x224426c809c8053 0xa741bc81ef031e))))))) (q (q (q (q (q (q (w 0x11e1ca80508083 0x259c0f687bb0ab5 0x22ec40c84ed09aa 0x125c42f804706ba) (w 0x3c03980590a62 0xbe1ca802e808f 0x1572026c059001e 0x9bc026846b09fe)) (q (w 0xe5400b8013003a 0x11c007805900e6 0x3c0398047005a 0x5c4a6400f80b2) (w 0xbdc361401d80b6 0x37428e4047801e 0x3c17b804700b2 0x146033824c809b))) (q (q (w 0x2404580830c49 0x3c028827d006a 0x202004c05b00b2 0x3043d040358152) (w 0x3bc2f2815301e6 0x292028c379025a 0x144336400d801a 0x2a401a800d0086)) (q (w 0x8ac33a80dd0012 0x16c00b86650cc6 0x134023800f00b2 0x2600782f7004a) (w 0xc02006c02f00b1 0x24c48182810092 0xde401f846308d6 0x5c33280590af6)))) (q (q (q (w 0x9402d86750456 0x3c17b8009001a 0xcc06385e48013 0x19943318677001b) (w 0x94017c05b002e 0x9600782f70012 0x3c01ac2f70af5 0xfc05781e4807f)) (q (w 0x24023801b004a 0x16c007807500b2 0x19bc00586c28013 0x16c00b86650c06) (w 0x6e4b7800f8012 0x1b2012c01707d9 0x1a6c25e88d1009e 0x2400b802b0d2a))) (q (q (w 0x1872007c01b001e 0x18441d9825d00f2 0x3c303860b0c32 0x2400b80dd0036) (w 0x3a00dc95b001f 0x97433d4035806a 0xbdc004805b0362 0x76007801b003a)) (q (w 0x199401fc2f7001d 0x19a2021c01700b6 0xd4004805b00de 0xfc00e801b0086) (w 0x3e007805b050a 0x16c007803f0cdd 0x6e4b78676801f 0x7603f802f001d))))) (q (q (q (q (w 0x5c0f780b700d9 0x1fc29880270142 0x31c2f64027801e 0x9c03f808f0de6) (w 0x6600e82f70032 0x5c332800d0cc5 0x5417b800d80b6 0x54142800f0112)) (q (w 0x9dc191401d80b6 0x42407682a906ce 0x11400380010202 0x1540874001865e) (w 0x159c120809f021a 0xa3414481830562 0x1f7418081cb03a2 0x19c431180ed0ba2))) (q (q (w 0x3a400b86650592 0x16cc33180330bca 0x374000867500b6 0x179416483550b66) (w 0x199433180330c06 0x3c00e805b002e 0x1a000c96f0032 0x5c025400780e2)) (q (w 0x1c050856b0ca6 0x6400e8001001a 0x34a013c0dd001e 0x2400b86070072) (w 0x374003802700d2 0x6400e8001001a 0x16c00d4001801e 0x374079400d8002)))) (q (q (q (w 0x12ec457401b803a 0x82c10780a10006 0x7ec0ff88a10caa 0x14bc003879b0df6) (w 0x3c216806d0bb6 0x19dc00e801908ee 0x5c35086ed00b6 0x400684ad0d1e)) (q (w 0x952000c01b0012 0x3c00e801b0846 0x8ac11b40038002 0x199433485b30a3a) (w 0xc004805b002e 0x374000801912b6 0x600082f7003a 0x16c00080570061))) (q (q (w 0x5c07282968007 0x3b42e540078002 0x5c003800d8142 0xf2003c0010006) (w 0x4bc00b822311d6 0x660008003001f 0x158c02080290001 0x1c02d8031046a)) (q (w 0x6400b80010006 0xc00b8019001a 0x16c03a40038002 0x1b0a000c0010006) (w 0x1f400480170056 0x540008503002e 0xac2bd400386fa 0x1e0128009002e)))))) (q (q (q (q (q (w 0x5c005802b0cdd 0x1992005c00900b6 0x5c003800b005a 0xc00a800100b6) (w 0xa6426a80b8800f 0x217c1ea87b510d2 0xc00a857b092e 0xca005c0070002)) (q (w 0x87c0b780b90772 0x125c02d801700ca 0x18c051842d0736 0x5400080af07b6) (w 0xd94471827e801b 0x2e448181b7034e 0x3401d83b90132 0xf6c470806310b2))) (q (q (w 0x1c00580af0736 0xc00a84970012 0x23b405f40038002 0xe00180150002) (w 0x71405c40078052 0x8d407283b900ba 0x3c003807b0146 0xc09782970062)) (q (w 0x402d8017002a 0x162003c95b0007 0x2e00080dd0122 0x18f41b984250009) (w 0xde4459844300be 0x1640008009002e 0x1b0c00180fb01ba 0x8c36140058016)))) (q (q (q (w 0x16406e80010012 0x143413180208017 0x12d426184630a16 0xd6406e80590952) (w 0x16c00486690cea 0x19b4003800b0456 0x7ba002c05b000a 0x5c0f8850f123e)) (q (w 0x402c849701ba 0x16428180050d86 0x600182f70002 0xbbc000400385ce) (w 0x1e4af8000800b 0x2004c2f30001 0x2184000400b856e 0x3e1688000801b))) (q (q (w 0x15ea000c2cf0001 0x14743614015800a 0x5e3968005002a 0xf40008273003d) (w 0x5a000c01500f6 0x3c2414017800a 0x36c00780528033 0x1ac02783a90362)) (q (w 0xde404686690cde 0x54008872d0a6e 0x1d243618235000e 0x7bc4958676801f) (w 0x1c079803707aa 0x1d1c3968537002a 0x4007801106f6 0x3e0048005001e))))) (q (q (w 0x1d1a005c00b03dd 0x13843a3401b800a 0x440f782c30a6e 0x1cb40038015000a) (w 0x21c3374007800a 0xa04209800500b6 0x140c00d83791206 0x1c1ca8013002a)) (q (w 0x1b0c002872d001e 0x411a4007800a 0x60018009000e 0x341bc82a70031) (w 0x142a000c001002a 0x423580150016 0x2872d002e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h107 h110 h114 h126 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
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
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1158,(R u98 Z2145 98),Z3963⟩,⟨Z342,Z1394,(R (R Z2641 u119 119) u123 123),Z4053⟩,⟨Z654,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2932,Z4162⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3633,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1218,Z2240,Z3982⟩,⟨(R u65 Z437 65),Z1436,Z2690,Z4075⟩,⟨(R Z722 u110 110),(R u98 Z1739 98),(R u126 Z3004 126),(R Z722 u110 110)⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),Z3823,Z962⟩⟩,⟨⟨(R u65 Z225 65),Z1259,(R (R (R Z2323 u110 110) u111 111) u125 125),Z4011⟩,⟨Z539,(R Z1498 u125 125),(R (R Z2752 u119 119) u125 125),(R Z4115 u107 107)⟩,⟨Z786,(R u34 Z1813 34),Z3111,Z786⟩,⟨(R u82 Z1009 82),Z2033,Z3912,(R u82 Z1009 82)⟩⟩,⟨⟨Z293,(R u82 Z1316 82),(R (R Z2486 u111 111) u128 128),Z4032⟩,⟨Z614,(R u126 Z1545 126),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4136⟩,⟨Z814,Z1880,Z3319,Z814⟩,⟨(R u18 Z1087 18),Z2057,Z3940,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1182,(R u98 Z2158 98),Z3967⟩,⟨Z353,Z1406,Z2647,Z4057⟩,⟨Z670,(R u95 Z1634 95),Z2958,Z670⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3661,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1225,Z2266,Z3986⟩,⟨(R u65 Z449 65),Z1441,(R Z2699 u114 114),Z4083⟩,⟨(R u95 Z756 95),Z1763,(R u63 (R u59 Z3024 59) 63),(R u95 Z756 95)⟩,⟨Z970,Z2011,Z3895,Z970⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2330,Z4017⟩,⟨Z546,Z1503,(R u126 Z2781 126),(R Z4120 u107 107)⟩,⟨Z791,(R u98 Z1829 98),(R (R Z3118 u123 123) u128 128),Z791⟩,⟨Z1027,Z2042,Z3916,Z1027⟩⟩,⟨⟨Z308,(R u82 Z1329 82),Z2525,Z4038⟩,⟨Z621,(R u127 (R u95 Z1586 95) 127),Z2898,Z4141⟩,⟨Z819,Z1892,Z3488,Z819⟩,⟨(R u82 Z1107 82),Z2064,Z3946,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1189,(R (R Z2192 u47 47) u171 171),Z3972⟩,⟨Z383,Z1413,Z2664,Z4062⟩,⟨(R Z695 u142 142),Z1644,(R (R Z2964 u123 123) u125 125),(R Z695 u142 142)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1950 98),Z3756,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z172,Z1229,(R Z2270 u107 107),(R Z3995 u107 107)⟩,⟨Z486,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4103 u107 107)⟩,⟨Z778,Z1791,(R u63 (R u59 Z3031 59) 63),Z778⟩,⟨(R u18 Z981 18),Z2017,Z3900,(R u18 Z981 18)⟩⟩,⟨⟨Z244,Z1286,Z2435,(R Z4023 u107 107)⟩,⟨(R Z588 u140 140),(R u126 Z1533 126),(R u126 Z2788 126),Z4125⟩,⟨Z797,(R u98 Z1839 98),(R u126 Z3221 126),Z797⟩,⟨Z1043,Z2046,Z3923,Z1043⟩⟩,⟨⟨Z317,Z1341,(R u34 (R u18 Z2551 18) 34),Z4042⟩,⟨Z630,(R u127 (R u95 Z1594 95) 127),(R (R Z2907 u119 119) u128 128),Z4149⟩,⟨Z827,(R Z1900 u97 97),Z3496,Z827⟩,⟨(R u82 Z1120 82),Z2109,Z3952,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1197,Z2228,Z3977⟩,⟨Z403,Z1428,Z2679,Z4069⟩,⟨Z705,(R u34 (R u1 Z1669 1) 34),Z2995,Z705⟩,⟨Z950,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3799,Z950⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4000⟩,⟨(R Z509 u66 66),(R u95 Z1475 95),Z2736,Z4110⟩,⟨Z782,(R u34 Z1800 34),Z3071,Z782⟩,⟨(R u82 Z998 82),Z2025,Z3906,(R u82 Z998 82)⟩⟩,⟨⟨Z275,(R u18 Z1293 18),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4028⟩,⟨Z607,(R u126 Z1539 126),(R u126 Z2799 126),Z4130⟩,⟨Z808,Z1866,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z808⟩,⟨Z1070,Z2053,Z3931,Z1070⟩⟩,⟨⟨Z331,(R u95 Z1372 95),(R u59 Z2603 59),Z4047⟩,⟨Z646,(R u127 (R u95 Z1599 95) 127),Z2912,Z4156⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z3553,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2117,Z3958,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u95 Z1160 95),(R u98 Z2151 98),Z3964⟩,⟨Z344,Z1400,(R (R Z2642 u119 119) u123 123),(R Z4054 u107 107)⟩,⟨Z665,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2946,Z4163⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),Z3635,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1222,Z2261,Z3983⟩,⟨(R u65 Z440 65),Z1438,Z2691,Z4076⟩,⟨(R Z723 u110 110),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z3010 126),(R Z723 u110 110)⟩,⟨Z963,(R (R Z2008 u111 111) u119 119),Z3854,Z963⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R (R (R Z2325 u110 110) u111 111) u125 125),Z4012⟩,⟨Z541,Z1500,Z2753,(R Z4116 u107 107)⟩,⟨Z787,(R u98 Z1826 98),Z3112,Z787⟩,⟨(R u82 Z1011 82),Z2039,Z3913,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),Z2488,Z4034⟩,⟨Z615,(R u126 Z1546 126),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4137⟩,⟨Z815,Z1881,Z3325,Z815⟩,⟨(R u18 Z1088 18),Z2059,Z3943,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1184,(R u98 Z2163 98),Z3969⟩,⟨(R Z374 u136 136),Z1407,Z2652,Z4059⟩,⟨Z671,(R u95 Z1635 95),(R (R Z2959 u123 123) u125 125),Z671⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3668,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1226,Z2267,Z3988⟩,⟨(R u65 Z450 65),Z1442,Z2700,Z4091⟩,⟨(R u95 Z762 95),Z1764,(R u63 (R u59 Z3025 59) 63),(R u95 Z762 95)⟩,⟨(R u18 Z971 18),Z2013,Z3896,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2333,Z4018⟩,⟨(R Z560 u107 107),Z1506,Z2782,(R Z4121 u107 107)⟩,⟨Z793,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),Z793⟩,⟨Z1032,Z2043,Z3918,Z1032⟩⟩,⟨⟨Z309,(R u82 Z1331 82),(R (R Z2537 u97 97) u114 114),(R Z4039 u107 107)⟩,⟨Z622,(R u127 (R u95 Z1588 95) 127),Z2901,Z4143⟩,⟨Z821,Z1893,Z3489,Z821⟩,⟨(R u82 Z1109 82),Z2065,Z3949,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1190,Z2223,Z3973⟩,⟨Z384,Z1418,Z2665,Z4063⟩,⟨Z700,(R Z1658 u128 128),Z2965,Z700⟩,⟨Z917,(R Z1955 u110 110),Z3765,Z917⟩⟩,⟨⟨Z184,Z1230,(R Z2271 u107 107),(R Z3996 u107 107)⟩,⟨Z497,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4104⟩,⟨Z779,(R (R Z1794 u97 97) u107 107),(R u63 (R u59 Z3035 59) 63),Z779⟩,⟨(R u18 Z985 18),Z2019,Z3901,(R u18 Z985 18)⟩⟩,⟨⟨Z247,Z1287,Z2446,Z4024⟩,⟨Z595,(R u126 Z1535 126),(R u126 Z2793 126),Z4127⟩,⟨Z804,(R u98 Z1841 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z804⟩,⟨Z1044,Z2047,Z3925,Z1044⟩⟩,⟨⟨Z320,(R u59 Z1345 59),(R u34 (R u18 Z2557 18) 34),Z4044⟩,⟨Z632,(R u127 (R u95 Z1595 95) 127),(R Z2908 u119 119),Z4153⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1901 u97 97),Z3498,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2112 u97 97) u107 107),Z3955,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,Z2229,Z3978⟩,⟨Z404,Z1429,Z2680,Z4070⟩,⟨(R Z719 u110 110),(R u34 (R Z1729 u2 2) 34),(R u126 Z2997 126),(R Z719 u110 110)⟩,⟨Z951,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3800,Z951⟩⟩,⟨⟨(R Z191 u66 66),Z1242,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4005⟩,⟨Z512,(R u95 Z1476 95),(R (R Z2747 u119 119) u125 125),Z4111⟩,⟨Z783,(R u34 Z1803 34),(R u59 Z3079 59),Z783⟩,⟨(R u82 Z1000 82),Z2027,(R Z3907 u107 107),(R u82 Z1000 82)⟩⟩,⟨⟨Z277,(R u18 Z1299 18),(R (R (R Z2482 u110 110) u111 111) u128 128),Z4029⟩,⟨Z608,Z1540,(R Z2802 u114 114),Z4131⟩,⟨Z810,Z1872,(R (R u126 (R Z3229 u110 110) 126) u128 128),Z810⟩,⟨Z1072,Z2054,Z3936,Z1072⟩⟩,⟨⟨Z333,(R u95 Z1378 95),Z2623,Z4048⟩,⟨Z648,(R u95 Z1600 95),(R u59 Z2926 59),Z4158⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3582,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3959,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u95 Z1166 95),(R u98 Z2152 98),Z3965⟩,⟨Z345,Z1401,(R (R Z2645 u119 119) u123 123),Z4055⟩,⟨Z667,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2947,Z4165⟩,⟨(R u82 Z901 82),(R u34 Z1924 34),Z3639,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1223,Z2262,Z3984⟩,⟨(R u65 Z446 65),Z1439,Z2693,Z4077⟩,⟨Z724,Z1746,(R u63 (R u59 Z3019 59) 63),Z724⟩,⟨Z964,(R (R Z2009 u111 111) u119 119),Z3866,Z964⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R (R (R Z2326 u110 110) u111 111) u125 125),Z4013⟩,⟨Z543,Z1501,Z2756,(R Z4118 u107 107)⟩,⟨Z789,(R u98 Z1827 98),Z3113,Z789⟩,⟨Z1021,Z2040,Z3914,Z1021⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),Z2499,Z4035⟩,⟨Z616,Z1547,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4138⟩,⟨Z816,Z1882,Z3328,Z816⟩,⟨(R u18 Z1094 18),Z2060,Z3944,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1186,(R u59 Z2173 59),(R Z3970 u107 107)⟩,⟨(R Z377 u136 136),Z1411,Z2653,Z4060⟩,⟨(R Z692 u142 142),(R u95 Z1637 95),(R (R Z2960 u123 123) u125 125),(R Z692 u142 142)⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3670,(R u82 Z907 82)⟩⟩,⟨⟨Z139,Z1227,Z2268,Z3991⟩,⟨(R u65 Z452 65),Z1447,Z2710,Z4093⟩,⟨(R Z772 u111 111),Z1778,(R u63 (R u59 Z3029 59) 63),(R Z772 u111 111)⟩,⟨(R u18 Z972 18),Z2014,Z3897,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1282,Z2342,Z4019⟩,⟨(R Z562 u107 107),(R Z1525 u62 62),Z2783,(R Z4122 u107 107)⟩,⟨Z794,(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),Z794⟩,⟨Z1037,Z2044,Z3919,Z1037⟩⟩,⟨⟨Z310,(R u82 Z1332 82),(R (R Z2538 u97 97) u114 114),Z4040⟩,⟨Z624,(R u127 (R u95 Z1589 95) 127),Z2904,Z4145⟩,⟨Z823,Z1894,Z3493,Z823⟩,⟨(R u82 Z1113 82),Z2096,(R Z3950 u107 107),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1191,Z2224,Z3975⟩,⟨Z400,Z1424,Z2671,Z4067⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R u126 Z2992 126),Z702⟩,⟨Z924,Z1958,Z3793,Z924⟩⟩,⟨⟨Z185,Z1232,(R Z2273 u107 107),Z3998⟩,⟨Z498,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4105⟩,⟨Z780,(R (R Z1796 u97 97) u107 107),(R u63 (R u59 Z3036 59) 63),Z780⟩,⟨(R u18 Z986 18),Z2020,Z3902,(R u18 Z986 18)⟩⟩,⟨⟨(R Z270 u2 2),Z1288,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4025⟩,⟨Z598,(R u126 Z1536 126),(R u126 Z2794 126),Z4128⟩,⟨Z805,Z1850,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z805⟩,⟨Z1057,Z2051,Z3928,Z1057⟩⟩,⟨⟨Z328,(R u59 Z1350 59),(R u34 (R u18 Z2560 18) 34),Z4045⟩,⟨Z634,(R u127 (R u95 Z1597 95) 127),(R (R Z2909 u119 119) u128 128),Z4154⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1903 u97 97),Z3500,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,(R (R Z2114 u97 97) u107 107),Z3956,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1212,Z2230,Z3979⟩,⟨Z406,Z1430,Z2681,Z4073⟩,⟨(R Z720 u110 110),(R u98 Z1735 98),(R u126 Z2998 126),(R Z720 u110 110)⟩,⟨Z952,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3813,Z952⟩⟩,⟨⟨Z194,Z1248,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4006⟩,⟨Z519,Z1478,(R (R Z2748 u119 119) u125 125),Z4112⟩,⟨Z784,(R u34 Z1810 34),Z3091,Z784⟩,⟨(R u82 Z1007 82),Z2028,Z3908,(R u82 Z1007 82)⟩⟩,⟨⟨Z287,(R u18 Z1302 18),(R (R (R Z2484 u110 110) u111 111) u128 128),Z4030⟩,⟨Z612,(R u126 Z1541 126),Z2859,Z4133⟩,⟨Z812,Z1875,Z3317,Z812⟩,⟨(R u18 Z1081 18),Z2055,Z3937,(R u18 Z1081 18)⟩⟩,⟨⟨Z335,(R u95 Z1379 95),Z2624,Z4050⟩,⟨Z651,Z1606,(R u59 Z2927 59),Z4159⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z3602,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2132 34),Z3961,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1172 95),(R u98 Z2157 98),Z3966⟩,⟨Z347,Z1404,(R (R Z2646 u119 119) u123 123),Z4056⟩,⟨Z668,(R u95 Z1633 95),Z2948,Z668⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3641,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1224,Z2265,Z3985⟩,⟨(R u65 Z447 65),Z1440,(R Z2696 u114 114),(R Z4081 u107 107)⟩,⟨(R u95 Z753 95),Z1753,(R u63 (R u59 Z3023 59) 63),(R u95 Z753 95)⟩,⟨Z966,(R (R Z2010 u111 111) u119 119),Z3868,Z966⟩⟩,⟨⟨(R u65 Z232 65),Z1271,(R (R Z2328 u111 111) u125 125),Z4014⟩,⟨Z544,Z1502,(R Z2779 u62 62),(R Z4119 u107 107)⟩,⟨Z790,(R u98 Z1828 98),Z3117,Z790⟩,⟨Z1023,Z2041,Z3915,Z1023⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2512,Z4036⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),Z2897,Z4139⟩,⟨Z818,Z1886,Z3378,Z818⟩,⟨(R u82 Z1103 82),Z2063,Z3945,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1187,(R u59 Z2178 59),Z3971⟩,⟨(R Z378 u136 136),Z1412,Z2654,Z4061⟩,⟨(R Z694 u142 142),(R u95 Z1640 95),(R (R Z2961 u123 123) u125 125),(R Z694 u142 142)⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3694,(R u82 Z910 82)⟩⟩,⟨⟨Z146,Z1228,Z2269,Z3994⟩,⟨Z460,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4097⟩,⟨Z777,Z1779,(R u63 (R u59 Z3030 59) 63),Z777⟩,⟨(R u18 Z974 18),Z2016,Z3899,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1283,Z2344,Z4022⟩,⟨(R Z564 u107 107),(R u126 Z1530 126),(R u126 Z2787 126),Z4124⟩,⟨Z796,(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),Z796⟩,⟨Z1038,Z2045,Z3922,Z1038⟩⟩,⟨⟨Z314,Z1337,(R (R Z2539 u97 97) u114 114),Z4041⟩,⟨Z628,(R u127 (R u95 Z1592 95) 127),(R (R Z2906 u119 119) u128 128),Z4147⟩,⟨Z824,Z1898,Z3495,Z824⟩,⟨(R u82 Z1115 82),Z2100,Z3951,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1192,Z2227,Z3976⟩,⟨Z401,Z1427,Z2678,(R Z4068 u107 107)⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2994,Z703⟩,⟨Z941,Z1959,Z3794,Z941⟩⟩,⟨⟨(R Z188 u66 66),Z1233,Z2276,Z3999⟩,⟨Z501,(R u95 Z1474 95),Z2732,Z4108⟩,⟨Z781,Z1799,(R u63 (R u59 Z3037 59) 63),Z781⟩,⟨(R u82 Z997 82),Z2021,Z3903,(R u82 Z997 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1290 18),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4026⟩,⟨Z600,Z1538,Z2795,Z4129⟩,⟨Z807,Z1852,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z807⟩,⟨Z1065,Z2052,(R Z3929 u107 107),Z1065⟩⟩,⟨⟨Z330,(R u95 Z1368 95),Z2594,Z4046⟩,⟨Z645,(R u127 (R u95 Z1598 95) 127),(R (R Z2910 u119 119) u128 128),Z4155⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z3517,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1132,(R (R Z2116 u97 97) u107 107),Z3957,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1215,Z2233,Z3981⟩,⟨(R u1 Z414 1),Z1433,Z2682,Z4074⟩,⟨(R Z721 u110 110),(R u98 Z1736 98),(R u126 Z3003 126),(R Z721 u110 110)⟩,⟨Z961,Z1985,Z3817,Z961⟩⟩,⟨⟨(R u65 Z221 65),Z1254,Z2320,Z4008⟩,⟨Z522,(R u95 Z1484 95),(R (R Z2750 u119 119) u125 125),(R Z4114 u107 107)⟩,⟨Z785,(R u34 Z1811 34),(R (R Z3097 u64 64) u188 188),Z785⟩,⟨(R u82 Z1008 82),Z2031,Z3909,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,(R u18 Z1305 18),(R (R (R Z2485 u110 110) u111 111) u128 128),Z4031⟩,⟨Z613,(R u126 Z1542 126),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4135⟩,⟨Z813,Z1877,Z3318,Z813⟩,⟨(R u18 Z1083 18),Z2056,Z3938,(R u18 Z1083 18)⟩⟩,⟨⟨Z336,(R Z1391 u123 123),Z2636,Z4051⟩,⟨Z653,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u59 Z2928 59),Z4160⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3632,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2135 34),Z3962,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
