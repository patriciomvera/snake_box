import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 155655) (lf 6241755211) (lf 8658067569) (lf 155655)) (node (lf 87421577519247) (lf 12765570287955625000986) (lf 3440993) (lf 87421577519247)) (node (lf 15906250925) (lf 1892455) (lf 138548666662936) (lf 15906250925)) (node (lf 1515577) (lf 132507191877809) (lf 131956025983066) (lf 1515577))) (node (node (lf 96217938927759) (lf 53331750412305) (lf 3547567) (lf 96217938927759)) (node (lf 4362313753) (lf 68725987057749) (lf 3441009) (lf 4362313753)) (node (lf 62125695688749) (lf 136905372803303) (lf 113260301500446) (lf 62125695688749)) (node (lf 106115288604825) (lf 68727597867093) (lf 138554572243056) (lf 106115288604825))) (node (node (lf 12080873621) (lf 48934106587159) (lf 3522863) (lf 12080873621)) (node (lf 1368103) (lf 6376087639) (lf 3408255) (lf 1368103)) (node (lf 106114751783057) (lf 137454793089194) (lf 123158187999296) (lf 106114751783057)) (node (lf 106115557138589) (lf 113643749955258445950812216) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 6107160603) (lf 66526426882073) (lf 3293511) (lf 6107160603)) (node (lf 15637749897) (lf 1843297) (lf 128652524994576) (lf 15637749897)) (node (lf 7852204085) (lf 16175194319) (lf 123159127523406) (lf 7852204085)) (node (lf 106115490054320) (lf 14020102025498824900700) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 11275468937) (lf 12322848423588720623630) (lf 8658034785) (lf 11275468937)) (node (lf 122056462221454) (lf 137453853442267) (lf 3260771) (lf 122056462221454)) (node (lf 1433647) (lf 13208400238713586335814) (lf 113260167282716) (lf 1433647)) (node (lf 12953526453) (lf 1085498367919587536) (lf 128657893703776) (lf 12953526453))) (node (node (lf 95668115996815) (lf 62128917192777) (lf 3490079) (lf 95668115996815)) (node (lf 6510092317) (lf 139103322218715) (lf 3277173) (lf 6510092317)) (node (lf 35737416622097) (lf 131957033582760) (lf 126454441230366) (lf 35737416622097)) (node (lf 172627352502314) (lf 16712114357) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 10671562903) (lf 103367511432038939215052822) (lf 3391803) (lf 10671562903)) (node (lf 15503581351) (lf 6376054815) (lf 3539327) (lf 15503581351)) (node (lf 132504104607917) (lf 62129722712141) (lf 138551351017536) (lf 132504104607917)) (node (lf 139101174472861) (lf 136905641107641) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14631026843) (lf 66526426767385) (lf 3490127) (lf 14631026843)) (node (lf 11678351531) (lf 6510288977) (lf 85772107743256) (lf 11678351531)) (node (lf 16443187381) (lf 16040943791) (lf 136353267253326) (lf 16443187381)) (node (lf 178126521466952) (lf 139104664527037) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1171471) (lf 122059751022734) (lf 8657838145) (lf 1171471)) (node (lf 6509813789) (lf 1810525) (lf 3457383) (lf 6509813789)) (node (lf 1360112928808026126) (lf 15571148966) (lf 126454307012636) (lf 1360112928808026126)) (node (lf 12953526425) (lf 1085497268139327664) (lf 128658296356966) (lf 12953526425))) (node (node (lf 97316511015049) (lf 123709085573265) (lf 3326245) (lf 97316511015049)) (node (lf 6510092305) (lf 123160135155868) (lf 3449251) (lf 6510092305)) (node (lf 62126769446953) (lf 1630362445917470762) (lf 138549069316126) (lf 62126769446953)) (node (lf 1548349) (lf 8121147495) (lf 1548349) (lf 1548349))) (node (node (lf 5973155865) (lf 122060287959190) (lf 3350935) (lf 5973155865)) (node (lf 7046766631) (lf 15101321375) (lf 95667175669776) (lf 7046766631)) (node (lf 132503030800529) (lf 132507057873069) (lf 1835104) (lf 132503030800529)) (node (lf 1135011022027194524) (lf 2072827) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 121508719730837) (lf 136904298930329) (lf 3490135) (lf 121508719730837)) (node (lf 7315234859) (lf 123709890961617) (lf 113259898847256) (lf 7315234859)) (node (lf 12416606359) (lf 8855513644349823500462) (lf 126458199326806) (lf 12416606359)) (node (lf 12027736546106405347334) (lf 1139548160517701820) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 43433863553039) (lf 53331750412365) (lf 3350935) (lf 43433863553039)) (node (lf 4362330129) (lf 53332555816989) (lf 3539307) (lf 4362330129)) (node (lf 1071953480082833550) (lf 66528037642343) (lf 138548935098396) (lf 1071953480082833550)) (node (lf 16711622809) (lf 16779215026) (lf 131957099724906) (lf 16711622809))) (node (node (lf 5570224147) (lf 50033618231379) (lf 3359023) (lf 5570224147)) (node (lf 1417385) (lf 6510338139) (lf 3391869) (lf 1417385)) (node (lf 132503030849709) (lf 137454927315179) (lf 131953073193006) (lf 132503030849709)) (node (lf 8389140541) (lf 66528306077785) (lf 8389140541) (lf 8389140541))) (node (node (lf 1269787) (lf 66526426882133) (lf 3227973) (lf 1269787)) (node (lf 15637749927) (lf 14967038159) (lf 117657408552976) (lf 15637749927)) (node (lf 168228769128466) (lf 138554371817644) (lf 2031736) (lf 168228769128466)) (node (lf 4362543153) (lf 2056411) (lf 4362543153) (lf 4362543153))) (node (node (lf 1302559) (lf 136354476007576) (lf 3490139) (lf 1302559)) (node (lf 12684992683) (lf 123709958062288) (lf 126454038577176) (lf 12684992683)) (node (lf 12349489318) (lf 13577380161132188991568) (lf 138552827412566) (lf 12349489318)) (node (lf 58829979639883) (lf 2056415) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 141838208024582) (lf 6241787981) (lf 8658067553) (lf 141838208024582)) (node (lf 87421510402190) (lf 12765570287955624935450) (lf 3490145) (lf 87421510402190)) (node (lf 12684992653) (lf 57731273482279) (lf 86871887822876) (lf 12684992653)) (node (lf 66524816023605) (lf 132507057856721) (lf 136354072559706) (lf 66524816023605))) (node (node (lf 113810124972175) (lf 62127843434513) (lf 3383707) (lf 113810124972175)) (node (lf 6509797401) (lf 68725987057741) (lf 3457393) (lf 6509797401)) (node (lf 35737416622121) (lf 132506789404841) (lf 117658348077086) (lf 35737416622121)) (node (lf 136902151184553) (lf 68727597867061) (lf 138555109113976) (lf 136902151184553))) (node (node (lf 1237015) (lf 47834326425623) (lf 3162419) (lf 1237015)) (node (lf 1324114368224616454) (lf 6376087631) (lf 3441023) (lf 1324114368224616454)) (node (lf 132504104607919) (lf 137454927306922) (lf 128655746220096) (lf 132504104607919)) (node (lf 139101174472885) (lf 113643749955258445145505848) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 120407194837147) (lf 66526426865689) (lf 3162443) (lf 120407194837147)) (node (lf 1400875) (lf 53332555800657) (lf 131951059927056) (lf 1400875)) (node (lf 12685058227) (lf 16175194287) (lf 126457662455886) (lf 12685058227)) (node (lf 12953551032) (lf 14020102025498824900668) (lf 12953551032) (lf 12953551032)))) (node (node (node (lf 11275534473) (lf 12322848423588720590862) (lf 8658034753) (lf 11275534473)) (node (lf 2080612377) (lf 122060556427418) (lf 3309923) (lf 2080612377)) (node (lf 1360113478899417126) (lf 13208400238713586106406) (lf 117658213859356) (lf 1360113478899417126)) (node (lf 12416622745) (lf 1085498367919587504) (lf 131956428636256) (lf 12416622745))) (node (node (lf 113261375783055) (lf 62128917192721) (lf 3178789) (lf 113261375783055)) (node (lf 4362280977) (lf 123709890977949) (lf 3252619) (lf 4362280977)) (node (lf 62126769446959) (lf 136355080093864) (lf 128653464518686) (lf 62126769446959)) (node (lf 172627352502298) (lf 16980549813) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 14429659287) (lf 103367511432038389123694614) (lf 3473723) (lf 14429659287)) (node (lf 126455515512999) (lf 15101321435) (lf 83572547584016) (lf 126455515512999)) (node (lf 132503030833297) (lf 68727060930637) (lf 1687630) (lf 132503030833297)) (node (lf 139100905971869) (lf 136905574121656) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 103914386186389) (lf 136904298930391) (lf 3244369) (lf 103914386186389)) (node (lf 15704883371) (lf 106390194929471084095537232) (lf 86871619387416) (lf 15704883371)) (node (lf 12685058197) (lf 16040911055) (lf 138552290541646) (lf 12685058197)) (node (lf 47834058006599) (lf 139104664395965) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 25839664226311) (lf 1071978771065200782) (lf 3162371) (lf 25839664226311)) (node (lf 2080579601) (lf 53332555817045) (lf 3309929) (lf 2080579601)) (node (lf 97318524510375) (lf 130857454854310) (lf 128653330300956) (lf 97318524510375)) (node (lf 16711688377) (lf 16846332083) (lf 131956831289446) (lf 16711688377))) (node (node (lf 792713258540826760) (lf 132505178595473) (lf 3211559) (lf 792713258540826760)) (node (lf 368681) (lf 138553297944732) (lf 3187075) (lf 368681)) (node (lf 62126769446929) (lf 1630362445917274154) (lf 105564793733166) (lf 62126769446929)) (node (lf 4362575925) (lf 8121147479) (lf 4362575925) (lf 4362575925))) (node (node (lf 828746454143238280) (lf 14899929238) (lf 3375425) (lf 828746454143238280)) (node (lf 11879653543) (lf 14967070935) (lf 105562780467216) (lf 11879653543)) (node (lf 132504104607889) (lf 139104127639725) (lf 1884262) (lf 132504104607889)) (node (lf 1581121) (lf 16980599019) (lf 1581121) (lf 1581121))) (node (node (lf 990878240020267148) (lf 136354476007638) (lf 3359067) (lf 990878240020267148)) (node (lf 4094042157) (lf 1013431976714764496) (lf 117657945423896) (lf 4094042157)) (node (lf 12416508055) (lf 1974385) (lf 128657222615126) (lf 12416508055)) (node (lf 7047028807) (lf 1056863) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 43432789794827) (lf 62127843434573) (lf 3416479) (lf 43432789794827)) (node (lf 6509813777) (lf 68725718605909) (lf 3285391) (lf 6509813777)) (node (lf 1071952929991475342) (lf 66528037642313) (lf 95668115193886) (lf 1071952929991475342)) (node (lf 106115288703129) (lf 1999026) (lf 136355146301546) (lf 106115288703129))) (node (node (lf 3422773267) (lf 50033618214931) (lf 3408175) (lf 3422773267)) (node (lf 1482921) (lf 6510338135) (lf 3416479) (lf 1482921)) (node (lf 106114751783081) (lf 1126030764565946538) (lf 136351119769646) (lf 106114751783081)) (node (lf 8389107765) (lf 66528306077753) (lf 8389107765) (lf 8389107765))) (node (node (lf 2080612379) (lf 66526963769431) (lf 3293509) (lf 2080612379)) (node (lf 12416589993) (lf 14967038111) (lf 119856431841296) (lf 12416589993)) (node (lf 1482931) (lf 138554573168812) (lf 2064508) (lf 1482931)) (node (lf 11806492703664571351088) (lf 16846250203) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 2080595983) (lf 51133398278219) (lf 3318163) (lf 2080595983)) (node (lf 11611234445) (lf 123709823844560) (lf 128653061865496) (lf 11611234445)) (node (lf 12349489302) (lf 13577380161132188991536) (lf 123159932829786) (lf 12349489302)) (node (lf 50033081278475) (lf 1958111) (lf 50033081278475) (lf 50033081278475))))) (node (node (node (node (lf 2617368583) (lf 1695823) (lf 8658067521) (lf 2617368583)) (node (lf 122056462254230) (lf 12765570287405265141786) (lf 3514795) (lf 122056462254230)) (node (lf 15906349229) (lf 57731273252903) (lf 105563585773596) (lf 15906349229)) (node (lf 66524816023593) (lf 132507057660081) (lf 138553095848026) (lf 66524816023593))) (node (node (lf 113811198713999) (lf 62128917192781) (lf 3408159) (lf 113811198713999)) (node (lf 4362313745) (lf 68725987057693) (lf 3482023) (lf 4362313745)) (node (lf 26941189333009) (lf 136904835915945) (lf 119857371365406) (lf 26941189333009)) (node (lf 136902151184537) (lf 1675407238955171892) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 47830836387863) (lf 103367511432038939215151174) (lf 3309875) (lf 47830836387863)) (node (lf 11745435815) (lf 6376087583) (lf 3473791) (lf 11745435815)) (node (lf 132503030849681) (lf 1941613) (lf 131954281152576) (lf 132503030849681)) (node (lf 106115557073053) (lf 136905641238745) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10604478619) (lf 66526963769417) (lf 3359055) (lf 10604478619)) (node (lf 7181033515) (lf 6510321753) (lf 136349106503696) (lf 7181033515)) (node (lf 16443154611) (lf 16040943847) (lf 128656685744206) (lf 16443154611)) (node (lf 12953551024) (lf 14020102025498824769596) (lf 12953551024) (lf 12953551024)))) (node (node (node (lf 1812062219) (lf 12322848423038629232654) (lf 8657969249) (lf 1812062219)) (node (lf 2080612369) (lf 1126021967399051418) (lf 3342691) (lf 2080612369)) (node (lf 1360113478899417102) (lf 15973810407) (lf 119857237147676) (lf 1360113478899417102)) (node (lf 16711622837) (lf 1085498367919390896) (lf 136354475212896) (lf 16711622837))) (node (node (lf 113261375897743) (lf 101553310987325458780586000) (lf 3195173) (lf 113261375897743)) (node (lf 6509764625) (lf 139103053766813) (lf 3375481) (lf 6509764625)) (node (lf 62125695688721) (lf 136355549880488) (lf 131951999451166) (lf 62125695688721)) (node (lf 172627352436762) (lf 139104933028021) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 14429708439) (lf 122610110881943) (lf 3506491) (lf 14429708439)) (node (lf 1384489) (lf 15101321431) (lf 85771570872336) (lf 1384489)) (node (lf 106114751733905) (lf 68727060930605) (lf 1753174) (lf 106114751733905)) (node (lf 139100905906333) (lf 136905573990584) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 121508719730843) (lf 123709622509721) (lf 3162451) (lf 121508719730843)) (node (lf 15704899755) (lf 123710025212113) (lf 105563317338136) (lf 15704899755)) (node (lf 16443220149) (lf 16040911023) (lf 119861129461846) (lf 16443220149)) (node (lf 56630687899719) (lf 1139548161054703804) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 25840603766799) (lf 130856783569038) (lf 3293443) (lf 25840603766799)) (node (lf 4362330137) (lf 53332555817037) (lf 3391851) (lf 4362330137)) (node (lf 1071953480082866342) (lf 15973802150) (lf 131951865233436) (lf 1071953480082866342)) (node (lf 12416524441) (lf 2048244) (lf 136354877866086) (lf 12416524441))) (node (node (lf 936845489248256140) (lf 132506252353681) (lf 3309863) (lf 936845489248256140)) (node (lf 434217) (lf 138553499295900) (lf 3219847) (lf 434217)) (node (lf 106114751783085) (lf 1630361895557480490) (lf 1425454) (lf 106114751783085)) (node (lf 4362575917) (lf 7986798679) (lf 4362575917) (lf 4362575917))) (node (node (lf 972878684850667656) (lf 1777753) (lf 3522881) (lf 972878684850667656)) (node (lf 12416524455) (lf 14967070927) (lf 1179664) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 139104396091565) (lf 1917034) (lf 8855234388183685070992)) (node (lf 4362575929) (lf 16980599003) (lf 4362575929) (lf 4362575929))) (node (node (lf 990895282651873428) (lf 123159866687640) (lf 3391835) (lf 990895282651873428)) (node (lf 7315365933) (lf 123709958095064) (lf 119856968712216) (lf 7315365933)) (node (lf 12013854871) (lf 62129722695729) (lf 131955757547606) (lf 12013854871)) (node (lf 7047094345) (lf 210015311806558) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 43432789794823) (lf 53331750412361) (lf 3482023) (lf 43432789794823)) (node (lf 6510092319) (lf 68725718605901) (lf 3375473) (lf 6510092319)) (node (lf 1450033) (lf 66528037642281) (lf 105563719991326) (lf 1450033)) (node (lf 136902151184565) (lf 2048178) (lf 138554169589866) (lf 136902151184565))) (node (node (lf 99516339658901) (lf 1522266157712302098) (lf 3457327) (lf 99516339658901)) (node (lf 1482925) (lf 6510338127) (lf 3359103) (lf 1482925)) (node (lf 97318524493969) (lf 130857723322538) (lf 138550143057966) (lf 97318524493969)) (node (lf 8389107757) (lf 113643749955258445950943320) (lf 8389107757) (lf 8389107757))) (node (node (lf 50029859676187) (lf 53332287348761) (lf 3342661) (lf 50029859676187)) (node (lf 11879653513) (lf 14966972575) (lf 123154966773776) (lf 11879653513)) (node (lf 4094074931) (lf 16175194347) (lf 117661569302606) (lf 4094074931)) (node (lf 106115557171377) (lf 2072701) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 2080563215) (lf 50033349713947) (lf 3375457) (lf 2080563215)) (node (lf 15906218155) (lf 23757373539) (lf 131951596797976) (lf 15906218155)) (node (lf 12349390998) (lf 13577380161132188794928) (lf 126458467762266) (lf 12349390998)) (node (lf 12175328519691929477130) (lf 16779165918) (lf 12175328519691929477130) (lf 12175328519691929477130))))) (node (node (node (node (lf 4764917767) (lf 12322848423588720623686) (lf 8658034801) (lf 4764917767)) (node (lf 122056462254222) (lf 138003542139035) (lf 3539297) (lf 122056462254222)) (node (lf 15906218125) (lf 56631493189671) (lf 1277980) (lf 15906218125)) (node (lf 66524816023577) (lf 132506789224625) (lf 126458870415456) (lf 66524816023577))) (node (node (lf 113811198828687) (lf 62127843418129) (lf 3473695) (lf 113811198828687)) (node (lf 6509797393) (lf 68725718491165) (lf 3539313) (lf 6509797393)) (node (lf 62125695688745) (lf 136905372803241) (lf 123155906297886) (lf 62125695688745)) (node (lf 136901614182553) (lf 16980582645) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 47830836371463) (lf 103367511432038939215151126) (lf 3359035) (lf 47830836371463)) (node (lf 15503532199) (lf 6376054863) (lf 3506559) (lf 15503532199)) (node (lf 106114751766673) (lf 68727060930667) (lf 136352327729216) (lf 106114751766673)) (node (lf 139101174472877) (lf 136905641238713) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14631010459) (lf 66526963769369) (lf 3457359) (lf 14631010459)) (node (lf 129204361732267) (lf 6510321745) (lf 138548129792016) (lf 129204361732267)) (node (lf 12685090997) (lf 16040943823) (lf 131955220676686) (lf 12685090997)) (node (lf 12953518256) (lf 14020102025498287898684) (lf 12953518256) (lf 12953518256)))) (node (node (node (lf 5033517067) (lf 130856783577295) (lf 8657969217) (lf 5033517067)) (node (lf 4362330141) (lf 137453853434010) (lf 3424615) (lf 4362330141)) (node (lf 1360113478899384334) (lf 130857454854310) (lf 123155772080156) (lf 1360113478899384334)) (node (lf 12953526441) (lf 1085498367650955440) (lf 138553498501216) (lf 12953526441))) (node (node (lf 5435957263) (lf 132506252353743) (lf 3309861) (lf 5435957263)) (node (lf 6510092313) (lf 139103322218653) (lf 3424633) (lf 6510092313)) (node (lf 62126769446957) (lf 1925227) (lf 136350046027806) (lf 62126769446957)) (node (lf 172626681348122) (lf 138555110105268) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 3825410071) (lf 14899937495) (lf 3522875) (lf 3825410071)) (node (lf 3288670247) (lf 15101321423) (lf 86871082516496) (lf 3288670247)) (node (lf 132504104607913) (lf 139104396091627) (lf 1785946) (lf 132504104607913)) (node (lf 1135012671898681516) (lf 136904768684216) (lf 1135012671898681516) (lf 1135012671898681516))) (node (node (lf 121506572181645) (lf 136903762043033) (lf 3424599) (lf 121506572181645)) (node (lf 1417261) (lf 123710025179345) (lf 1245208) (lf 1417261)) (node (lf 12416606375) (lf 16040714415) (lf 123159664394326) (lf 12416606375)) (node (lf 56630687948871) (lf 1139548161054572732) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 43432789811215) (lf 1712209) (lf 3326211) (lf 43432789811215)) (node (lf 6509813785) (lf 68725987057755) (lf 3457387) (lf 6509813785)) (node (lf 1071953480082866318) (lf 1908841) (lf 136349911810076) (lf 1071953480082866318)) (node (lf 16711622825) (lf 16779215026) (lf 138553901154406) (lf 16711622825))) (node (node (lf 936845489248239752) (lf 131955422773392) (lf 3326247) (lf 936845489248239752)) (node (lf 160532187676712) (lf 1826911) (lf 3375485) (lf 160532187676712)) (node (lf 97318524526737) (lf 131407546245291) (lf 123156980039726) (lf 97318524526737)) (node (lf 4362575901) (lf 2039929) (lf 4362575901) (lf 4362575901))) (node (node (lf 972878684850651272) (lf 53332287348821) (lf 3178821) (lf 972878684850651272)) (node (lf 11342766217) (lf 14967070879) (lf 113259361976336) (lf 11342766217)) (node (lf 1466419) (lf 131957302050988) (lf 1966192) (lf 1466419)) (node (lf 4362575921) (lf 2056427) (lf 4362575921) (lf 4362575921))) (node (node (lf 990895282651873420) (lf 136354006220952) (lf 3473755) (lf 990895282651873420)) (node (lf 11879686315) (lf 123709958095056) (lf 123155503644696) (lf 11879686315)) (node (lf 101167016493206) (lf 62129722499121) (lf 136353804124246) (lf 101167016493206)) (node (lf 50033081294923) (lf 2056431) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 43433863667727) (lf 62128917192783) (lf 3514795) (lf 43433863667727)) (node (lf 1946361873) (lf 68725718605853) (lf 3408241) (lf 1946361873)) (node (lf 35737416622125) (lf 13282196222757367775272) (lf 1294366) (lf 35737416622125)) (node (lf 136901614280857) (lf 2007157) (lf 136355548954736) (lf 136901614280857))) (node (node (lf 12080840853) (lf 48934106587207) (lf 3506479) (lf 12080840853)) (node (lf 12081004712) (lf 6510338079) (lf 3383707) (lf 12081004712)) (node (lf 132503030849705) (lf 1126030764565946538) (lf 1572928) (lf 132503030849705)) (node (lf 8389107741) (lf 113643749955258445950943288) (lf 8389107741) (lf 8389107741))) (node (node (lf 6107144219) (lf 66526426882121) (lf 3162439) (lf 6107144219)) (node (lf 15637815465) (lf 8265145767599913156766) (lf 126453501706256) (lf 15637815465)) (node (lf 7852171315) (lf 16175194343) (lf 119860592590926) (lf 7852171315)) (node (lf 106115490054320) (lf 68727329366109) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 10551960965571011592206) (lf 12765570287955625001034) (lf 3408225) (lf 10551960965571011592206)) (node (lf 12685025453) (lf 23757406307) (lf 136349643374616) (lf 12685025453)) (node (lf 11946737814) (lf 13577380161131920359472) (lf 128657491050586) (lf 11946737814)) (node (lf 5436448843) (lf 8658067577) (lf 5436448843) (lf 5436448843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169609681330a65 0x1694268812b09a5 0x87c15e820689a3 0xc261d883088b4b) (w 0x16322d3c0150219 0x11522d4c5870632 0x12c425744558842 0x12bc25884a08b57)) (q (w 0x10e625f84388943 0x12be18c83b10779 0x16b621184bd07e9 0x12f22d7c4bf08f9) (w 0xfd423e85b1897e 0x16d625f84468b67 0x12b2248c41d0921 0x36419645b18b62))) (q (q (w 0x16e625f849c8b6f 0x10e424e45bb897a 0x131e26383f48b7b 0x109e21e84a5084d) (w 0x16fe1d883b30ae1 0x16fc2ca83b50aed 0x1706072810c8b7f 0x26426e451b8a36)) (q (w 0x12cc22145c3813a 0x110e05b81590856 0xeba2e2c1b903b5 0x6ec1f1416982d2) (w 0xdea0ddc3ff0746 0xdea2e3c127063a 0xd1c18c83c30942 0x222250c3b107fe)))) (q (q (q (w 0x12ac22c45c985a2 0x9be13783ce88b3 0x212255c34f0671 0x121424145cb8092) (w 0x119e25284668907 0x17361fa820b098a 0x11a22e7c14f03cd 0x174621f8469890a)) (q (w 0x1132239c4bf08e5 0x12ec22445d3883e 0x11e2212c4250bab 0x11cc25b45d38ba6) (w 0x175e07f81d088e7 0x11722ecc1e303ce 0x10c40f485db8832 0x130e26183f48bbb))) (q (q (w 0x71c1f8810103c9 0x10f620e843c8bbf 0x17862a882bb0a99 0x15322f1c439096d) (w 0x55c0d545e5858e 0x11be258846e8bcf 0x17a62bc83b30b45 0x17ae0c8804900a5)) (q (w 0x792220c4210881 0x17be0e385ed826a 0x10a22f8c4bb0971 0x36405f45f3883e) (w 0x15bc1d9858c8beb 0x17e609a80be8bef 0x107c21f45fb8a7a 0x14f220fc429021e))))) (q (q (q (q (w 0x7a2214c5fb0276 0x71c0f245fb88ae 0x148c1d9852e8bfb 0x2dc20c84308bff) (w 0x10c61d383cc8833 0x17d22fcc13b0bf1 0x17d61e683cf0752 0xff2300c14303c1)) (q (w 0x12fc2324603859e 0x11d625d8474897f 0x1632302c3ff0a61 0x1632303c40307fe) (w 0x17f2304c407081a 0x7922fec0bf0bf2 0x18360e3860b8292 0x1c60b580710081))) (q (q (w 0x2140b5806b0081 0x78c16880490bd6 0xb242a6406b8322 0x32408d42c98a3e) (w 0x6e40db85188bd7 0x184618c830a8c1f 0x184e287805d0af5 0x167a30ac32b0715)) (q (w 0x1826304858b0812 0x15ea251c41d0945 0x185e287858f053e 0x186607c8105067d) (w 0x186e0df80e50359 0xf0a30ec16703a1 0x12cc209461f895a 0x188607281108827)))) (q (q (q (w 0x5de060815702ed 0x3aa24fc5f1093d 0x12ec21d462381ee 0x7440f046258892) (w 0x2e405d814f0c4f 0x14ee072853a8c53 0x12da210c421089d 0xd1419d444f8b6a)) (q (w 0x16e4232462b81c6 0x1296252849688cb 0x16e607c80ff022d 0x1252316c0e50665) (w 0xe141ab44958976 0x18c61a283f08c5f 0x432319c4210351 0x12cc23645bd8b7a))) (q (q (w 0x18d61cf83c088db 0x14d2231c4b308c5 0xc5c1e14637804e 0x14e409484e28c73) (w 0xf9a094c1090256 0xf641474539868e 0x18f61a3837c8c77 0x83a247c4b1091d)) (q (w 0x6fc28244b186d6 0x18fe0ab817e8a0b 0xdec08583030661 0x107424e843b092e) (w 0x112422584230836 0x6fc1a381ad088e 0xf0220dc0e507e6 0x37c1e7441d84c2)))))) (q (q (q (q (q (w 0x111e25283328847 0x106a181c30306f5 0x204147441b825a 0x1126107821107ee) (w 0x14d420dc41b0aa9 0xdac1b783670aa6 0xaa428382150ab6 0xa2402c80630102)) (q (w 0x155c11884d5051e 0x20615b8449045e 0x4b407285bd06f9 0x15540088637068e) (w 0xf541ed82150ab6 0x13542ab808107ee 0x112410b8231045e 0x155a040c3f3056e))) (q (q (w 0xd841b385530836 0x178c1f3441b86d6 0xfcc0728347021a 0xd0c07e835a87e7) (w 0xfcc2aa84498672 0x83c1178557025a 0xaa42ad81bf0836 0xfce15b82890522)) (q (w 0x4b4225843d0219 0x6fc0728557035a 0x83c2ad8555045e 0xfcc1fb83d507b6) (w 0x18c29a84d50a0e 0x44013802300b2 0xadc04085c9010a 0x8c401182108103)))) (q (q (q (w 0xdbc01382148423 0xd84117820e804f 0xfce026825287b7 0xb042a6841b856e) (w 0xb042a644978a9e 0x35406545e38a9e 0x79231bc17f02f6 0x115a320c1e702ce)) (q (w 0x104e0f480030826 0x152a22bc26b049d 0x32c0bc45e58bca 0x17762ee80b68c87) (w 0x19160f380ff03c5 0x1792323c2a90511 0x20624b80810836 0x106e2b6805f0a15))) (q (q (w 0xf0219dc3650675 0x130224bc3f50b62 0xfd413f85b188ea 0xf6e16783da84ff) (w 0x8b40f4845908d5 0x8ec11c8412845b 0xe2408083588827 0x2342744389871e)) (q (w 0x2c01b44598996 0x179616c825288d7 0x79a324c1d707cd 0x34c065464b829a) (w 0x193e0e481e28c9b 0x1302328c4c107e9 0xf841fa84b90976 0x117622e81e88973))))) (q (q (q (q (w 0xbaa25dc4b707c5 0x11c225ec4bd0b5e 0x10842644471890a 0x16be1fa81af0983) (w 0xc222ddc5bb07e9 0x63c0bc46538632 0x35606a83ce8cab 0x195e19280c7061d)) (q (w 0x19661d4815b072d 0x127e1bc849f07c1 0x16de18685b70629 0xca232dc061035d) (w 0x12c13c465d81b2 0x7a213cc24f04a6 0x5941d7445b88b6 0x10da0b2c395073a))) (q (q (w 0xfd20f4c1e90bb6 0x121423c4437897a 0x6ac26083f488f3 0xfd42d88280890b) (w 0x13060f78206897b 0x3a22d2c1ef0b49 0xd9419c45b181f2 0x18ee169863a8bb7)) (q (w 0x9a258c2d90961 0xf5c19d402785ba 0x12be20384ae8677 0x171a108c2cf0421) (w 0x105400145c7880e 0xe20b8002882b 0x2da20bc42b016d 0x10bc05b442b885a)))) (q (q (q (w 0x10b626483f4816f 0x117a1fac4c507e9 0x12d4215442f8966 0x117e24d84888857) (w 0x1052230c47b08c1 0x11ec22d441588f6 0xe228800288b7 0x116a228c4050b89)) (q (w 0x130223dc25f04b2 0x113c1f1448983f2 0x12ce2dd837c8937 0x79225ac35f07f9) (w 0xc6c2ee44c1838a 0xebe1d78398898b 0x12ca264c3210711 0x34c0bc44b3868e))) (q (q (w 0x197e0d881e48b8b 0x124a330c4b707c9 0xd2c2ee449388b6 0x3fc0aa434d869a) (w 0x1732331c1e703c6 0x16ec1bc45cd83de 0xd461a8838a8ccb 0x9fa333c19103c5)) (q (w 0x87c21b427f83f2 0x19a60a981e4886f 0x592335c3650619 0x5841d2466d87ae) (w 0x9420b0c3bd0786 0xeac1cb42518096 0x80c1008206874b 0x92401c823c8403))))))) (q (q (q (q (q (q (w 0xe7c1cb4039848a 0xe6402c85e68407 0x114211ec3d9051a 0x922146c131030a) (w 0x1c402b439983de 0xd2c1bc407183c6 0xe7c24b421b8436 0x10602080568cdf)) (q (w 0x19ae1bf83170cd5 0xc7a338c15303cd 0x64c0f0431f8926 0x19ce00880868927) (w 0xff2264c35f0991 0x95c175467586ca 0xd741fe42578542 0x19e60d281e68cef))) (q (q (w 0xfc233dc18d0799 0x19f61e98353039a 0xe3a33fc197079d 0x1640414681842e) (w 0x19ee1d4867a8d07 0x32a342c0fd01d1 0xfb2343c3270642 0x1c0f8468986a6)) (q (w 0x1062003c247048a 0x78a097c12f0262 0xc5c18941318326 0x1a2e08281e4848f) (w 0x6b231ac1810c69 0x55c0bc45d38ba6 0x1a3e21081ac8d1b 0xf3a348c3210619)))) (q (q (q (w 0x4041f646938346 0x1a5e1eb83fc8d2b 0x124044436786ce 0x58c0b683968d33) (w 0x1a761eb86748d37 0x1a7e1d183a10699 0x22406e80310cc5 0x6fc1f346a180aa)) (q (w 0xc6c18e834c8d47 0x1a9e01d84428d4b 0x46a354c139022d 0x45208dc1190c46) (w 0x8c417b462381d6 0x1ab60d081e68d57 0x66c0f146af829a 0x13060a384c08337))) (q (q (w 0x11aa358c1c103c5 0x186a359c03701c2 0x29c28146b580be 0x186c22785388d6f) (w 0x304087444f837e 0x2e409c86148d73 0x18f407285bc8d77 0x147c15f85508b7b)) (q (w 0x1af6064817c857f 0x6a235fc3670b11 0x1a1419c46c18c4a 0x94c2f046858686) (w 0xafc02685e08d87 0xafc15b86c2857f 0x17861e883fc857f 0x42a361c3d307f9))))) (q (q (q (q (w 0xd7434246c58882 0x1b2613084ae8d8f 0x42c0d480c10d19 0xff2346c4410842) (w 0x7c26746cb86c2 0x5426b46cd8032 0xdfa366c6cd0a42 0x26c26946cf8446)) (q (w 0x1422368c5410a3a 0x1452369c52100b6 0xde236ac52d00b6 0x18cc21646d78802) (w 0x3aa36cc1b90c67 0xe5a36dc11501f2 0xd8c08a46dd82d2 0x1b861ac838a8dbf))) (q (q (w 0xd5435dc3630d75 0x88411585668dc7 0xa5c14c85188dcb 0xc2e248830a8533) (w 0xbf2248c2db07e5 0x81a17ec419091a 0x8426a46e783f2 0x1bae1b283128dd3)) (q (w 0xa6428682a50b09 0x7ec0fb84128533 0xa6614c8616854b 0xfb230bc1a303cd) (w 0xec42d646ed86ae 0x1bc632e83ca8ddf 0x4ac379c31906f5 0xe441af832a8deb)))) (q (q (q (w 0x7e414146f7871a 0x10041a386648df3 0x30c05a81588ccb 0xec20a8435088a) (w 0x4340d481ad000a 0x114c21c85b50216 0x6b205ac0e503b6 0x10e42da810d001a)) (q (w 0x3940ed80b508a6 0x2d60728330801b 0xff20acc325061d 0x94109433186d6) (w 0x168a109c2cf0462 0x1056303858f0812 0x156221ac4910a99 0x1852222c4ef04c2))) (q (q (w 0x64c1e74607820a 0x1bf6168851e8df7 0x13da37fc0ff017d 0x1632380c25b04c2) (w 0x1c0e38084ff04ba 0x99e2b7826709e5 0x4ec382c18f03cd 0x1c0c13385768e0f)) (q (w 0x1c26129854c8e07 0xbca385c3d907f9 0x36408c42f3842e 0xc9c370470d81be) (w 0x9541e787028e1f 0x103423383f48e23 0x10f4007810c8e27 0xa5c23183f503fa)))))) (q (q (q (q (q (w 0x16cc12b82eb0bf6 0x16ec206837d0696 0x1c4c104820b03d6 0x3e10f840d057a) (w 0x149a0fec1eb063d 0xc7e2e184cf0162 0x118e25786ef0959 0x16ce10f84b3001d)) (q (w 0x1274148863106f9 0x170e10f85ad086e 0xafa080c1010c5d 0xf5c2ed40818102) (w 0xc7e18f86d08bb7 0x147a133c70104cd 0xdbc10945fb8046 0xdbe1ec839c8427))) (q (q (w 0x1b0a317c4010c79 0x100429c463186ba 0x122616184888a73 0x1bd212bc2bb04ad) (w 0x1004227463d880e 0x1b0e1eb8448889f 0x7f2368c0b90e1d 0x101c23141fd83de)) (q (w 0x127e200849e88c7 0x16ca21bc40d086d 0xaf42e145b38802 0x95e20182568b87) (w 0x1b0a10dc4010435 0xaf421b46c386ca 0x9fe161827e857b 0x16f221bc4050db1)))) (q (q (q (w 0xaec2d945bd8802 0x170e20685c28b67 0x82a36cc0fd06ad 0xaec0f782210032) (w 0x163c04885188577 0x17ae1b685ea8ddf 0x782311c0c50c45 0x139a37ac1890386)) (q (w 0x3aa380c56b0442 0x782387c11501fa 0x62405f47138312 0x123624682fe8e2b) (w 0xe6a38bc16302f5 0x32418a471982c6 0x15ac0f785968e37 0x1c660b687188e3b))) (q (q (w 0xa2238fc0c90de1 0xcb418742b5856a 0x1c8e0b483948e43 0x1c962cb83190b45) (w 0x704393c1c5017d 0x1cae13b82f88e53 0xb5c385472d846e 0x1cc60ad817a8e5f)) (q (w 0x1582399c3a70795 0x22239ac4dd0446 0x56c0bc47378042 0x1cee1b6871a8e73) (w 0xe9219ac1f90669 0x93413a43a587a2 0x1cf6025817a849b 0x160a39fc3190d9d))))) (q (q (q (q (w 0x7823a0c517053e 0xc641df47438276 0x45e0a281168e8b 0xd5a3a3c2230c5d) (w 0xdb40ac47498686 0xcac3704159818a 0x1d2e06383148657 0x12dc101c20307c9)) (q (w 0x16b4330474d8b5a 0xbd406e80708e9f 0xdac301407183ce 0xc841af830c81bb) (w 0x654062817c8c07 0x1d4e0c983ae8ea3 0x2fa3aac05b0a19 0x78c0e18757838e))) (q (q (w 0x15840fc857a8eb3 0x1d5603087548eb7 0x64c3ac83270e65 0x29c05184ca8ebb) (w 0x17c0308502814f 0x24c04b84dc8ebf 0x1d8e0e181e28ec3 0x174608685d10411)) (q (w 0xfd2362c6c50859 0x7c10647658802 0x6243a9476783de 0x1da60c981788ea7) (w 0x8240f781f90b21 0x13442a2476b8416 0xd1c05a41298252 0x13460a081e4816b)))) (q (q (q (w 0x79208bc021022d 0x7bc1054545828e 0x174e2e982828edb 0x116a3b7c0c10e41) (w 0x2fa150c2a30542 0xe8c17e42a382b6 0x43400280c28ee3 0x38c1a147738216)) (q (w 0xdec1dd83e28eeb 0x1de601080868eef 0xf323bdc3210795 0x8d41c6477d84e2) (w 0x1a3e347842c8eff 0x1e06167823105f1 0x80a099c1330d9d 0x7040cd42038be2))) (q (q (w 0x6b4212807e8d9f 0x1e0e2518764884b 0x1e161d4819d0799 0x59c0b5800900a5) (w 0xf441d383ee80a7 0xe46359839082d7 0xbaa359c3d70685 0x6740f1426584ca)) (q (w 0xf9614b83e48f0f 0xbda319c0e50c65 0x7c2124789846a 0x179c14b8202884b) (w 0x3940d4420380c2 0x1e2e0ad86428bcf 0x52e0a8814b017d 0x6ac0a8c0110d05)))))))) (q (q (q (q (q (q (q (w 0x1a0e21c85b5021e 0x82236fc0eb0dbd 0x56c1d2478d8032 0x1e3e10f837e874b) (w 0x20c02c863f035d 0x170408580110182 0x6be220842101ca 0x59e0b1816702f1)) (q (w 0x6b2316c1f90c59 0x189607285c10c4a 0x190a029c0bb00a5 0x18fe0c983210286) (w 0x5923c8c25b0ab1 0x87c271479387f2 0x162a372c6e509ae 0x9d41e647958802))) (q (q (w 0x1d3e14b874e8f2f 0x1e6609e80c50231 0xfe41d3c3a70729 0x16ee2dd837e8f37) (w 0x1e762a884110a7d 0x1e7e0ca818b017d 0xe52340c3170d01 0xa5c26d47a187f2)) (q (w 0x55c24247a389ce 0x1e2e3c580be8f4b 0x1e9e2af805f0a11 0x72e01e81cb00e9) (w 0x1cc206bc0d702f9 0x14ec2cd47318316 0x62c0ad873c8f53 0x1a96352837e8e7b)))) (q (q (q (w 0x15423a5c3fb0e95 0xb7429247ab813a 0xb5c2af47ad85aa 0xd0a3d7c7ad0a42) (w 0x16523d8c3fb07f2 0x19bc1f747b38576 0xb961fc829105ca 0x147a10ec21d04c9)) (q (w 0x1a04175426585b6 0x120c25682e50786 0xb961fd84c70b5a 0x67e0cf83a90799) (w 0xfec1c583450c91 0x10442d684b7023a 0xa840f580388c93 0x19240ec86388073))) (q (q (w 0xa86008811083d7 0x14a231cc7ab0a3d 0x1a337c52f0762 0x1064217845d0472) (w 0x1e18c831d082e 0x9fe373823f04fd 0x155220cc1b90ab5 0x18cc0d480e30f62)) (q (w 0x10b40ab84210832 0x66431c804902f6 0x1212217c5350822 0x3040ab810f02a2) (w 0x76c0c0817d02f6 0x1154024841902a3 0x1a06208842d0882 0x159c14b825b03d5))))) (q (q (q (q (w 0x12b43d785690ad6 0xe20f5c4110b5a 0x105c05b864908da 0xf0c1d183a1062e) (w 0x16040ec825b092e 0x12b426384710b06 0x177201cc4110b5a 0xe8c1d082eb0432)) (q (w 0x1d3c2ac825b043a 0x131c2418039052e 0x75c0f5855b0822 0x1a04095811f0246) (w 0x10bc28f82dd05ae 0xe62a687ab0a6a 0x8a411280070785 0x11c412d82eb03aa))) (q (q (w 0x16b425684c70906 0x171c26240078822 0xfc41cf8345077a 0xa4414a829307de) (w 0x127412d83f9000e 0x1e20885ad095a 0x1a08fc0e30f61 0x542003c1b50366)) (q (w 0x48e216844108aa 0xe7c0a8c1d50781 0x1c2b3834f07da 0x1ebc2b4856504b6) (w 0x10442d684ad07f2 0xfe43c885c2800f 0x30408f86c483d7 0x10b40d7859902fa)))) (q (q (q (w 0xe7c34442198092 0x6540c58497017e 0x166412d82190302 0x10b40d783f90b3e) (w 0x96c0a8418b8092 0xd3c1f6839f0ab2 0x1c0f5818b0aaa 0xb741fc81af0246)) (q (w 0x16b4256842d0092 0x76417240078822 0x15a42b3815184b6 0x62e095811d0822) (w 0x55c1f6863502f5 0xfe43168633068a 0x55c08f81a8832b 0x10b4210804902f6))) (q (q (w 0x7641e0411f8f3e 0x47c1a983ed073e 0x96c0eb81950b32 0xb5c1fc859f0b02) (w 0x12942d684ad0092 0x656095841107ea 0x47420881510b35 0x20c06082a082a3)) (q (w 0x1a3c0ab805902fe 0x10b422080e50c66 0x5fc255815082ff 0x1c0c5819503ae) (w 0xb7420883fb07f2 0xe431c879b0092 0x1e2a687ab0a6a 0x1ce0e7810300e5)))))) (q (q (q (q (q (w 0x5461fd83f90671 0x48e20880490245 0x5462aa834f02a1 0x47c05481cd0a29) (w 0x1240bf81510b32 0x14d409581b10822 0xe600380390c72 0x18e401c81b10245)) (q (w 0x1eac1328535000e 0xecc3cd8558800f 0x664065817c8073 0xfec34883fb0da2) (w 0x32e1fc86c70092 0xe4095811d0aae 0x156429a80070a9a 0x147c003854d0766))) (q (q (w 0x52c26f40398f56 0x56c1da80b10196 0x1a44024819902f6 0x1a0c33040cb87f6) (w 0x15f40dc8297073e 0xb5c20885970de2 0x1064341411f8182 0x1e3c2a54123893a)) (q (w 0xc3418b81230aae 0x3040ab80cb023e 0x1240cc817d02f6 0xed420883fb0f36) (w 0xecc2ac40cb85ba 0x153401c80cb023f 0x1eac28f80070a6a 0x1e2a887ab04ca)))) (q (q (q (w 0xf2a01cc0d700a9 0x39432d40cb8752 0x1e003853e81af 0x176a091c1050715) (w 0x11cc1f0414b81fa 0x3de07b80be82a3 0x13320bfc01f0ac9 0x2fa0c5c0910136)) (q (w 0x7ae0a781958292 0x160a10cc3f90d35 0x166c2d185170d6a 0x14bc02d861a843b) (w 0x1682112c5a30a2e 0x14c2114c40d0806 0x3942cc42658dde 0x139c2de84e28527))) (q (q (w 0x70c0cd429589c2 0xb96024817c8543 0x78c0e382a1017d 0x26c270438b8322) (w 0x1b042e043e18a56 0x1b341f0841181ca 0x5f40bc804902ae 0x4741c586af01a6)) (q (w 0x6440f181e70362 0x2ec05e815487c3 0x1c1f08534882f 0x10be10c80be87c3) (w 0x11b6003819103cd 0x62e0c586b7099d 0x2fc36780530092 0x11b40a781490ce2))))) (q (q (q (q (w 0x6440f180070322 0x1b3c05f446d800e 0x79c0f180ff0d5e 0x144a262c19108e7) (w 0x14c22b2c52b0122 0x1b5403d821f0c5e 0x10ec2ea81ad0da6 0x394346810b094e)) (q (w 0x1b5410f862e894f 0x127413286250da6 0x1594253810f0872 0x59c06087170092) (w 0x3fc08e84c503a2 0x14d40f181e70362 0x11b41f080070322 0x104404d852a84cb))) (q (q (w 0x1240ab86cd052a 0x474069817d02f2 0x78c0f386630362 0xa5637281910a6a) (w 0x79c33180d302f9 0x129e0c880490823 0xf8423682650529 0x164a132c551000e)) (q (w 0xcfc375834506fa 0x128c15d810d01c6 0x10b41fa84690882 0x641fd83f9098e) (w 0xd2c12d81fc821b 0x95c1be837f0b66 0x128c27384e30416 0xfd408684690906)))) (q (q (q (w 0x80a0fec229098e 0xfe421686510842 0x3fc0b180be8407 0x1240f381e302f6) (w 0x23428742578322 0x9941fc86c6852b 0xcfe0e180be8577 0x43c21c849d0cd5)) (q (w 0x142428a801f043e 0x47429a851f0122 0xecc2b4434b8452 0xd2e1a5826487c3) (w 0x16c087842700fd 0x1584293850f003e 0x5ec32180430696 0x1b3c0b381630182))) (q (q (w 0x95c0c8833f017e 0x47429a82bb000e 0x1c0c881e701fe 0x95e003819103c6) (w 0x1abc356814f094d 0x5f406981e68577 0xaec0c882df0096 0x43216fc00704ae)) (q (w 0x133c2918529076a 0x43637282290a42 0x136426f83b503f9 0x1b94086809b09ae) (w 0xed42e6410d8d9a 0x163c2c387350802 0x4342b0858b0ade 0x53c06f80d30e96))))))) (q (q (q (q (q (q (w 0x6440e481e7023a 0xb4c35786cd019a 0x149c14a84dc819b 0xb7c066810d8316) (w 0x95c15d86af04ca 0x6440f180070a6a 0xe2c00340cd800e 0x7f4357818a83fb)) (q (w 0x64432780cd05ba 0x78a0fec551000e 0x99636782578e4e 0x51c21742958322) (w 0xa540c581e703c6 0x334003819105ba 0xaee1d98202852b 0x1d3a16fc147017d))) (q (q (w 0x148c2988529076a 0xcfe16e82d90f5a 0x139c26f83b50405 0x26c26d42038136) (w 0x1362101c2030697 0xcfc101838b8136 0xfec1e5839f0cae 0x1392101c2d505b2)) (q (w 0xd2c04d84e70576 0x37c101851f0716 0xb640f181e70362 0x1abc16e819105aa) (w 0xaee0e884928407 0x7f400382030529 0x100c2ad4007819a 0x1e2a881fd000e)))) (q (q (q (w 0x33604e809709d9 0x7f604e80af09d5 0x13ba08fc11f0a99 0x1c101c51f012e) (w 0x1e8214ac2e10212 0x63c0f142d987d2 0x13cc05684d8867f 0x13bc05684d48697)) (q (w 0xb8408480070717 0x7240f2818905be 0x13a405684cc87d3 0x28c28340a7814e) (w 0x71c2a2442789de 0x1c1f4842688db 0xfa63ac82e10212 0x63c327864b014d))) (q (q (w 0xb84084800707d2 0x52c35943e98a7e 0x109e32c80be8297 0x129e04d80ad09d5) (w 0x129c26780970995 0x78c3588726894f 0x63c2e744c58326 0xf861f0855c89e7)) (q (w 0x14862b683b50af9 0xf942bc83b50b2d 0xf2c1cf83130a42 0x160c1d9856c87cb) (w 0x145c1d9850a8a43 0x142c35a85728a47 0x157c00c84da8acb 0x16ce1fc86588abf))))) (q (q (q (q (w 0x17a410e83b30ac9 0x5bc39045658a42 0x3fc2d981d08b87 0x64c26281e303ce) (w 0x173635880be898b 0x79c07f821903a1 0x28c284421983c6 0x173410c45cf89e2)) (q (w 0x8660f181e701fe 0x2b427a82970a01 0x2b427242978f46 0x11f42d683b309fe) (w 0xd2c372829705d6 0x15141a5c2e10e06 0xb740f28195017e 0xb84084800705ae))) (q (q (w 0xcec2b245db85b6 0x121c23e84210b5a 0xe3430a821705d6 0x71408280f90532) (w 0x1c0c16b83fb017e 0xb6c1708109000e 0xecc2cf45dd8bb6 0xbac10f861b8aea)) (q (w 0xcec2b2844d0906 0xcee17082990b7e 0x113627e80a30a29 0x173c226833b0579) (w 0x41407c833b8532 0x7742ee80bf038a 0x1c0c10c81890bb6 0xb840848007098a)))) (q (q (q (w 0xa5416e82db05ae 0x16b42f883e48433 0xbac1a5847d08fe 0x34c06f86e50e22) (w 0x79c0d88297029e 0x8640c7833f0c96 0xa5416b82db05ba 0xb84084800707f6)) (q (w 0x13943d985768433 0xfa410c853e852b 0xa5e0a381de8433 0x147a1a5c3d90511) (w 0x9d437d43e5812e 0xe9e1e883a687d3 0x1c8a226c35d0955 0xf640b2447f8326))) (q (q (w 0x13161ec847e8907 0x54115812d0b79 0x173e1eb8676802b 0xc5214bc1c5052d) (w 0x48c0f045db82ea 0x18da2eec3f70292 0x1842c246358212 0x12c611984b08c73)) (q (w 0x136a324c4c1017d 0x8942cd464b80c2 0x166c00a859e844b 0x167232bc5a309ca) (w 0x16b430f465b81ca 0x19861e882888c3f 0x1a22335c6950dd9 0xc6430f4671838e)))))) (q (q (q (q (q (w 0x19d61e986748cef 0x1b822e1c5c30db9 0xc8e05c814f0646 0x1c9a340c36b0b6d) (w 0xea41cd46838d9e 0xc94188468982b6 0x1a240e84691818e 0x79c07f84ef0d06)) (q (w 0x1a561f286910262 0x1b1234dc09b09a9 0x39428580c10766 0x145c289873d02ce) (w 0xecc31946ad83a2 0x1384025815709b2 0x5340be81790cae 0x1ab413280c7029e))) (q (q (w 0x6c408e80ff09de 0x24404d81e303ce 0x86434e869507ca 0x1dbc362465783a6) (w 0x7140f1469581ca 0x1a96352837c8d5b 0x1abe272808d0a2d 0x13642ba80150af1)) (q (w 0x53405f46b58ae6 0xf9404d84ca8d6f 0x135c1da800e8d83 0x137c27184e709b2) (w 0x47406f826f0136 0x62c36682650cf2 0x37c33c400f8cae 0xca437d426f84ca)))) (q (q (q (w 0x173c1b3800f04aa 0x1b0419781d30432 0x37c15d44d78cae 0x19ec13784d70172) (w 0xd9c00782550df6 0x86436085cf065e 0x58c321400f83a6 0x51c34181d104df)) (q (w 0x13bc33c8131029a 0x195c1f28109001e 0x8ac096837e801f 0x3c33642bb8632) (w 0xec418c85ba801f 0x2e40a6862689af 0x5426f45bb8176 0x562c985970b22))) (q (q (w 0x138427183470de5 0x190c0ad825689bf 0x18cc27042578212 0x1ad41da809b0c4f) (w 0x5f40bc804b02ae 0x6c40a780d3002a 0x5612b81e303ce 0x164204dc1090f15)) (q (w 0x18cc2cd41798c66 0x195c239801484af 0x62c007c203001e 0x79c07f809a802b) (w 0x3c00a85bb03c6 0x13ba007c51f0cae 0x3e1f2800f0322 0x3c0e4866709dd))))) (q (q (q (q (w 0x244283400f87ca 0x12e2007c51f001e 0x37c1874015868e 0x53c05f4091818e) (w 0x78c0f381c50137 0xed42b9418b8d62 0xc3e2f382038b22 0x15ca0c5c18b014d)) (q (w 0xfdc04843e58766 0x79c239c1650123 0x4240c586630d22 0x5f402683e88b77) (w 0x34c1eb816507d3 0x198c0f380df05c2 0x195e084818b001e 0x127415d82930d19))) (q (q (w 0x189c12b85ad085a 0x195c1f485bf02f2 0x19540be8157009a 0x6c408e80df01a6) (w 0xb840f181e70cc6 0x4240c585bb001e 0x164c1da857482f3 0x79c35886b68317)) (q (w 0xf641cb4257852e 0x51c38c81d0852f 0x5e412b81e303ce 0x994069867882f3) (w 0x15401c800884cb 0x19e413285d68073 0x94c01c82730262 0x1240bd817d02b6)))) (q (q (q (w 0x19c1ec82b480ab 0x124042805504ae 0x74c10c82e102f2 0x6441c54055801e) (w 0x18b4284417980aa 0x792132c50d0a26 0x872091c1490246 0x10842d585650786)) (q (w 0x85c17584870902 0x48c0828317071a 0x1c0c394861d0532 0x54c334818105c2) (w 0xd7c1ec849104e7 0x74c10c85cf096a 0x1540c781930322 0x192215ac00f02f2))) (q (q (w 0x170a15dc18f0312 0xcea1c5c3d706ca 0x15219dc2e10e06 0x2c019439788fe) (w 0xce0b987208017 0xcec05f81050a89 0x3b401980890046 0xaec26281890212)) (q (w 0x74c10c800f02f2 0x6440c782b50716 0xe5c1fb80550326 0x11fa15ac00f0922) (w 0x6442e7827307ee 0x63c24884c50326 0x864007817900aa 0x19dc2ab417983a6))))))))) (q (q (q (q (q (q (q (q (w 0x5e4139c5530ab2 0xad424887030b7e 0x6440c0800f05c2 0x182a02ac0550326) (w 0x642b44179838a 0xb3c2a542b589ca 0x1e15b80068577 0x4a219dc3d90729)) (q (w 0x12427741298212 0x52e1b2814a8717 0x45a1cbc3d30ce1 0xb1c3b6411786c6) (w 0x11fe16186e687d3 0x4ca284c2d10f11 0xb3c3554133881e 0x164e16387668a8b))) (q (q (w 0x1c22ddc3b30839 0xc9c31f40718342 0x175e20386f28b87 0x10c2226c3d30899) (w 0xb043b54197832e 0x10c6201874e8583 0x1a9213fc2c704fd 0xf5c1ca42c787fe)) (q (w 0x189e16887368c17 0x12ca161c2c30df1 0xae421844b38802 0xa5614a85688573) (w 0xdec115834709c1 0x3f405f422b86fe 0x1c0c02486a081fb 0x13621bdc1e704aa)))) (q (q (q (w 0xf8415a80190766 0x78406f83108863 0x18fe1f2859a8623 0x55c18881b10bce) (w 0x13641d984e48623 0x195e09685c089b3 0x166a338c5730aea 0x19c41d9859f0cae)) (q (w 0xdea32bc43109b2 0x1c121bdc7030322 0x6243b14671829a 0x29c06982e48cf7) (w 0xb9632781e70cc6 0x1a0e0c085bf04e5 0x11f422086570b59 0xcc437282eb090e))) (q (q (w 0x5542ef82910d06 0x64405381c903ca 0xb841bd82e5031e 0x864007805507a2) (w 0x2fa243c10903a6 0x1a86306868389e6 0x121e02a867b090e 0x11b62368671017d)) (q (w 0x121e02a867b090e 0x12fc2d583c10529 0xe7c175847d0902 0x55433e83970522) (w 0x64405381c903ca 0x1b941728181031e 0xdec34e83670b7e 0x3c02a84870c62))))) (q (q (q (q (w 0x42417081d30432 0xe9c02a867b08da 0x17c289405580aa 0x152053c633090a) (w 0x1622007c00f0922 0x11941f44055868e 0x14020e9c01906fe 0x4b43a3429584c2)) (q (w 0x12d406e85750aba 0x161a06ec69d0ae6 0xbca172c5890cea 0xc40f342eb8522) (w 0x1240c8806b0b92 0xbce02f85188063 0xdee3b284a3058d 0x13cc03580310011))) (q (q (w 0x136c04984f48013 0x24c26640318a4a 0x116622c84ea80d7 0x1196298808b0a31) (w 0x11f6296808b0a29 0x1ae22c808b00d5 0xf2a22cc2350e55 0x64c0b1816d0b86)) (q (w 0x118c1dd837e8903 0x9cc2ab8553042e 0x15342ac872b088a 0x15f21ddc5ad093a) (w 0x24c296448783de 0x1a522d5c4e309fa 0x7fc0f445c386d6 0x39431783330ee6)))) (q (q (q (w 0xc6c1d081e9868e 0x125c392831d0632 0x12542d6849d0c3e 0x7fe1fa843d0ca2) (w 0xbe428082170965 0xcce0ff825504c2 0x16541a383030169 0x39436283330b46)) (q (w 0x194424a85ad093a 0x164413086768607 0xc0e181859b09f6 0x15cc199c3470bad) (w 0xc0c2bc85770ae2 0xbf2181c5ad093a 0xd1c05a85c70376 0x984123861e85fb))) (q (q (w 0x642b5836b0af2 0x127417e850109ce 0x194424a85ad096e 0xfd421e85c10602) (w 0x91e07286c50182 0x170412385c30569 0x116a259c3f5087a 0xc6c05b82c7044e)) (q (w 0x187c1d183a1063a 0x138427d82610b76 0x12cc2cd859d0ae6 0x16b4256849d0606) (w 0xc140f981f0844f 0x34405b824908c2 0xe8c02180190026 0x6bc2e086c50c3e)))))) (q (q (q (q (q (w 0x166414982610b76 0x15d427e85ab09c6 0x10f4113859f0b42 0xfd421684ad08de) (w 0x13c2009c5ad0986 0x7c626584f90e7e 0x1cb20f9c22307d1 0x3bc0a3801306ce)) (q (w 0x6442a8811d0e2a 0xcfc0f281e30302 0x88c2de4227801e 0x89e08f8226858f) (w 0x78c0f281890329 0x89e19f8227060b 0x155219fc6330aa9 0x10b4346846181ca))) (q (q (w 0x774259c11d0362 0xecc3d445ab844e 0x175424e81a901ba 0xcc432b843b0872) (w 0x136432a81570122 0x16fc084867101a6 0x1ea407283e48123 0x1594225843d0216)) (q (w 0x59c060829701bb 0x2fc0ad81c102da 0x16ac2fb85e90122 0x3fc08e81b1001e) (w 0x2463368109044e 0x1624133824703fd 0x1282009c0130b1a 0x161c2c6858904ce)))) (q (q (q (w 0x85c235410b8606 0xe8c1d0837b048f 0xbf42b984fb0b76 0x16b425b84ad093a) (w 0x872133c651092a 0xc041334303898a 0x21c298410b8216 0x170404580590022)) (q (w 0x196c2808519035a 0x42c18142678b3a 0x3bc0c0800f0026 0x1c540e282670206) (w 0x17541fa843d031e 0x2440f381910ca2 0x1b52009c2270362 0x6b42e080590ce6))) (q (q (w 0x71400985990526 0x17540c781b10e2a 0x79c1fa843d0ca2 0x1a9a009c2270122) (w 0x18cc07281ad0376 0x12dc2aa810b868e 0x6ee32885d50b5a 0x18cc0d6815f0d4d)) (q (w 0x167432d85010b76 0x4842ac81bb0af2 0x6440c081b1024e 0x19442ea85ad095a) (w 0x4c2ab822703ce 0xa7c22740138122 0x131428585210836 0x113a093c5e90ae6))))) (q (q (q (q (w 0x14843a081bb80be 0xecc2cd84c50a2e 0x71430d85e9024e 0x63c3208013017e) (w 0x19b4113809103ce 0x2dc153845a8027 0x2de25981e68123 0x59c1ec80c101b9)) (q (w 0x16fc05f84b50382 0x79c08e80ff016e 0x4c27985cf044e 0xfdc3a940b78212) (w 0xd64319861502ae 0xfdc0b240dd8aaa 0x6c406e81050c2a 0x77400984f30b9e))) (q (q (w 0x1e9a06ec227016e 0x1a3c2af841b04fe 0x119c21e80e50b82 0x98427d412787ea) (w 0x49426541dd8ae6 0xec20d844304c2 0x394093815f0d1e 0xbd414881dd0c66)) (q (w 0xc5c30f83bf04aa 0x3bc0bc8123043a 0x1cac10b822f017e 0xd7c1ec855108b2) (w 0x12b42ea80dd096a 0x6c400785ad0ca2 0x60400985cf09e6 0x89c05b81910312)))) (q (q (q (w 0x8240fc863e8077 0xf84218846701bb 0x159410b822f0896 0x5e41ec872b0a42) (w 0x17dc05f84b508b2 0x6240c8803b0b7e 0x13cc2e7800f016e 0x6c419f40138026)) (q (w 0x79c069865502ae 0x15fa01dc18f03c6 0xc42053c633014e 0xcc432b843b0baa) (w 0x34c32a803b0b7e 0xf440c7867103ce 0x4741dd403b8026 0x3c0f28551016f))) (q (q (w 0x110a092c1e30322 0xa042ae815d0476 0x16416185af0d1e 0x1b341df808701a2) (w 0x1b1400882b50abe 0x16b425680e50b82 0xfd421e865108ea 0x166c0ee849681a3)) (q (w 0x177c14882a901a2 0xcc405f80ef028e 0x19ec0078551024a 0x78c0c881810076) (w 0x794335839f023a 0x372068c01307a2 0x88c21f852108d2 0x10c432b84d90552))))))) (q (q (q (q (q (q (w 0xcc40a385df07c2 0x16fc2fb80bf0c36 0xf4400781e501a2 0x1d5c009803b0cf6) (w 0xee009867b0076 0x158439a81d309b9 0x15bc2c582e50b52 0x3760f884fc81a3)) (q (w 0xe64288805f0af9 0x1214237841b0f4e 0x1c412a86470986 0x55c02180d10e5a) (w 0x474069865502fa 0x78c0f381b10392 0xf44007818f0ce2 0x1a741b385bf065e))) (q (q (w 0x13c2038c0130076 0x159c2b485630d92 0x139415a81f281a3 0x372092c59f0b2a) (w 0x3460688125083a 0x15dc2ba87450ae1 0x1274256846701a2 0xe7c2df85ad07ea)) (q (w 0x4740848155072e 0x7940c0819105be 0x1a741b3867b03c6 0x1d5c03880130076) (w 0x1a84009867b00e2 0x1c82009c0130cf6 0x154a01dc0c906da 0x98427c40718666)))) (q (q (q (w 0xa542bc40d18ae2 0x9840df84e881bb 0x4940df850a824b 0x49e09d803a824b) (w 0x50c0aac641017d 0x14e20afc4f30a6a 0x1a5a0e9c66505d6 0x4940e941f186d2)) (q (w 0xc640ee80dd04aa 0xc6411540dd8cee 0x4740a085510aa6 0x19dc2a9412583ce) (w 0x16b424e81250302 0x14d42ac87030b7e 0x95c28c41258026 0x2b4051818109ce))) (q (q (w 0x163c2cb85010cee 0x16fc0f881250b46 0x155c38180130a6a 0x16fc05b81e68147) (w 0x3bc04840b78146 0x144434f80bf0d46 0xc7418d83a30742 0x63c1e183c10cee)) (q (w 0x12b405b81810312 0x2462df85ad096e 0xa443a0839f0479 0xd1c0df86a307c6) (w 0x342092c59b0a2e 0x2dc048818101ba 0x16b425b81f1024a 0x14d42df86510baa))))) (q (q (q (q (w 0x372048c0a30026 0x168c2cb80b70302 0x16b425b81f10122 0x28c00985350b7e) (w 0x47403885548123 0x85c332407183ce 0x19dc12a81dd05f2 0x1c40c085530632)) (q (w 0x2de2df85ad093a 0x79c0f181c10851 0x1c94130861f0302 0x156405b85790a02) (w 0x4c29a81f10122 0x17b2048c0a30b7e 0x2442ab40a3838a 0xdb436d81e48123))) (q (q (w 0x78a05bc1270192 0x1c2068c1910e32 0x155c2ac87650946 0x6440f380d10852) (w 0x7c405b85bf0122 0xcaa038c0130a6a 0x50c30086290c0e 0x1a2c30a409186c6)) (q (w 0x2440c4818f017e 0x1b7a05bc3630286 0xd8c370832b01b2 0x3440bc80b681a3) (w 0x173c00985350286 0x1c6c29a40b780e2 0x1c400980b706be 0x2440e280d080e3)))) (q (q (q (w 0x173c29a81430c02 0x2de23e84fc8123 0x154c2aa83330aad 0x10a42ab8783023a) (w 0x6c408540d98212 0x171c08e812103c2 0x78a06ec3470bae 0x79a085c68d0362)) (q (w 0x196c0858121823a 0x42c06e85548217 0x12dc24e842d0842 0x4842eb40dd8b5a) (w 0x24c298410b868e 0x139c0bd8501009a 0x3640a0815b0e7a 0x24c295412183ce))) (q (q (w 0x137c0bd84fb009a 0x3640a0815b0e7a 0x48408581e7023a 0x16b424e80dd0a6a) (w 0x1a3206ec55300e2 0xec42a9410b81ca 0x3762ab80dd0243 0x85c17c80550b1d)) (q (w 0x19dc2eb837f04aa 0x4962d6849d0632 0x9a413180b303d1 0x164427c81ff05fa) (w 0x12dc24a81250b2e 0x16b43288441093a 0x36429a800f085a 0x4740c881890302)))))) (q (q (q (q (q (w 0x1542059c12101ba 0xbe40d8853905c6 0x12dc12a821703ca 0x6042d686770cca) (w 0x155418c80b301ba 0xcea059c5530ab6 0x48405940d982d2 0x5cc12940b38aae)) (q (w 0x19b4059855881bb 0x12c326817c8167 0x49609682c68243 0x113c148834b0531) (w 0x143c293858900b6 0x149414f81ba82d3 0x43a0ddc52b0a06 0x42e220810b02fe))) (q (q (w 0x16c0bfc01f0c49 0x141c2aa854b037e 0x197c34741c1823a 0x6ee0dd852c83a7) (w 0x162a0eec2b30a89 0x13c20b4c58f02d2 0x16c04584fb02fe 0x9941a3851482ff)) (q (w 0x5fc289810b0932 0x16c212410b8376 0x146432d85310ad6 0x10c0b481dd0216) (w 0x105c0bd82970182 0x56c39e816702da 0x6c408e80ff03a2 0x1a741f981e303ce)))) (q (q (q (w 0x1792085c535001e 0x59e1b5831302e6 0x139a0b4c06b0375 0x5ce28c8531011a) (w 0xb4005416982d2 0x7040f2861d0206 0x14d40c781910376 0x2c23285008017)) (q (w 0xcb40b380d902d2 0x42c0c8818f07e6 0x2cc038869d0a6a 0x45407c861c8017) (w 0xdb409381e703ca 0x2e059800b0192 0xb60f384730cc5 0x59412983f70065))) (q (q (w 0x2cc038802d031e 0x1c5426085cc805b 0xb4019c6710982 0x2e059873b0016) (w 0x163a016c26d04a1 0x1ac2059c53d001e 0x47435c40d98312 0xe34083861c8217)) (q (w 0x54c11a81e708d6 0x15ea093c35f0cd2 0x1a3c0ab805f06de 0xec40df80e50c66) (w 0x2cc2c3850f0b12 0x1a3a0b3c535001e 0xec40df80e50ebe 0x140c298852b0a4a))))) (q (q (q (q (w 0x18720b4c06b0a52 0x8d40f386f7020a 0x5a40bfc66902a6 0x120c29a8167005a) (w 0x2c2e784f30922 0x5fc357416780e2 0x12440b3858d0a5e 0x13cc29a800f00e2)) (q (w 0x4740e941678016 0x13404281af00b2 0x2fa0b4c42d01ca 0x6ee0bc817f81b2) (w 0x59e00584f302ce 0x110c21980010185 0x57406780018856 0x35c0d6811101e6))) (q (q (w 0x432061c0e50b82 0x3942e9875b0962 0x15ec14c8613037e 0x2cc293850f0b12) (w 0x133a059c535001e 0x1ac28184eb013e 0x2cc0168127013f 0xd7c38585cf0646)) (q (w 0xd7c19183f30376 0x2c03885cf02ce 0x1aec06e870e8167 0x1c40f8809101a2) (w 0x2cc1b181430212 0x2cc1b1871b0016 0xa410a400b8016 0x1c62e286428053)))) (q (q (q (w 0x191a048c17104a5 0x3c2a840b387a2 0x39402d868e819f 0x1624293850f0762) (w 0xe52068c5870b1a 0x19bc035854507d6 0x3440ab80b3014e 0x6c40e480710242)) (q (w 0x3c1f981e303ce 0x2c1e885350026 0xf44048839c80d7 0x14d4009837100d6) (w 0x141a035c00b0bc2 0x24628f84ef0116 0x78c0f381c90242 0x14d4009800b07e6))) (q (q (w 0xabc33e80be814f 0x19ec00785510122 0x63c1f9819100d6 0x2c29a8013014e) (w 0x15d412d858a80d7 0x4ec0f340a78b3e 0x35e33d80be81a3 0x1ac383800b0bde)) (q (w 0x37638380be80d7 0x1d52067c0cf0a69 0x6c40e481ad0166 0x7c2e0811d03ca) (w 0x147c2f083610a96 0x10b40b484410842 0x15542ac80e50762 0x4c31880cf0aa6)))))))) (q (q (q (q (q (q (q (w 0x2ce035800b0a6a 0x1ac05983630bc1 0x4041f8406b8016 0xabc0e482f703ca) (w 0x2cc01680908167 0x14d400983d107e6 0x2c0358675019e 0x4c1b685e08027)) (q (w 0x13ba005c00b00d6 0x1472009c53f030e 0x134a035c0cd03fa 0x2c43744091815a) (w 0x2bc27740ad8a7e 0x222067c53f0167 0x147a079c049015a 0x154a080c53f013a))) (q (q (w 0x43609582e909ae 0x14fa067c0f3019d 0x12c2a640f38016 0x486024851e8097) (w 0x1532048c09109d9 0x484042412784f2 0x57605784ef0a3e 0x14d2079c0f3013a)) (q (w 0x484277410d821a 0x43c0bb81aa8243 0x6040ea84410842 0x4ac1d88677085a) (w 0x16404485530022 0x147c04e80af0242 0x14fc04e8535021a 0x3ce2ab800b01e6)))) (q (q (q (w 0x33e00580cf0201 0x1b1a079c55901e6 0x31408a410d87ae 0x18da0b3c363027e) (w 0x2bc265416986c6 0x57429f41718162 0x8c044415d80f2 0x7e4086855482ef)) (q (w 0x17ec2a581ef041a 0xfd404484670022 0x2c405784d50242 0x14fc2a9854f0b7e) (w 0x2c03c8279024e 0x402086c0f305c2 0x141a086c10d0016 0x14fc03180a98152))) (q (q (w 0x2c086810102ba 0x29428340cf819e 0x20604082c8814b 0x43614482ab00c9) (w 0xafc15b804d0c76 0x20415b825307b2 0x147c162854e8103 0x94c04085e3009a)) (q (w 0x13604085e3056e 0x145a040c0190249 0x166c2d1859f089e 0x101c1ff85a08243) (w 0x15ac1618584824b 0xbcc2c241278b3a 0xffc200859e82bb 0x13dc3b085268377))))) (q (q (q (q (w 0x2742a141c1894e 0x174a0e9c52b0b12 0x77602681f90ebe 0x13402f81bf0ba5) (w 0x25429f41e183f2 0x1e943a641e98a3e 0x3940f041fd809a 0x8761b183fc83ff)) (q (w 0x13720eec0e503b9 0x5c60b884f70156 0x139a0a7c14f0c2d 0x1342b587010f1a) (w 0x8ae0a98640844f 0x7f60df805f03f9 0xaf400a83b90cc9 0xb0a00ac04d043e))) (q (q (w 0x185a0a8c34702a2 0x168a11ec1a30846 0x1542c54125824a 0x94600c84d480ab) (w 0x76a129c3470c59 0x2442a042578256 0x10242ac409182e2 0xb3422b41718aa2)) (q (w 0x141c05084ee84c7 0x4960dd812484cb 0x99e2b084030ad5 0x163a02ac0550b1d) (w 0x14ba114c2290f2a 0x12f2134c58d013a 0x134122426d809a 0x1fe026807e848b)))) (q (q (q (w 0x92213cc04d0505 0x1341254249809a 0x9fe02682848497 0x82a104c04d0411) (w 0x134103420b809a 0x836026820c840f 0x10b2140c04d0b59 0x1342614283809a)) (q (w 0xa4e0268650850b 0xfd214ac04d098d 0x1342d74297809a 0x8060268200854f) (w 0x118a159c04d086d 0x1342e842b5809a 0xaf602684b8856f 0x174a15fc04d0909))) (q (q (w 0x1343b242c5809a 0xb260268632858f 0x1a3a16fc04d0d89 0x13410c42e1809a) (w 0x3e026800e8433 0x9ca171c04d0ced 0x13430f4273809a 0x2e026800a85cb)) (q (w 0x3ca067c04d019d 0xc9c349404d809a 0xbae238824881e7 0x64c179c14903cd) (w 0xbf4151839a85fb 0xc0e0c983cb064e 0xc462ad84050a7d 0xc4218dc3a70606)))))) (q (q (q (q (q (w 0xc4204dc6e10136 0xfdc1eb809b0bba 0xf241e283a9074e 0xbbc1fe409b8636) (w 0xe040f343238712 0xc8c1fd831105ee 0xc6c1e483c5074e 0x8742d843238136)) (q (w 0x7ac1c782ef03be 0xc8c1ae83110686 0xea41e283c90136 0x79a04dc3a70636) (w 0x2fc0a48123078e 0x48e07983950752 0x26c09183f905e9 0x48c1fd82f48247))) (q (q (w 0xe9c188409b8136 0x17c162409b8136 0x5260c981e68247 0x1e1407982fd017d) (w 0x2fa079c3a70622 0xe541d483c90c8a 0x3cc1d38311029e 0xe241e2830283bf)) (q (w 0xc440ef83f707ae 0x26c07982f1074e 0x3ce032828e8137 0x77e0fc82c10ae5) (w 0x7ae0fc80e5056d 0x1fa10ec3630d51 0x17c414942b78be6 0xb1607282a68583)))) (q (q (q (w 0x9fa178c12d0b4d 0x8642a042fd88ea 0x26c20585588433 0x103c2ab853f0f3a) (w 0xd84107409b8a7e 0x3d407881ac8607 0x3d615782f481e3 0x15320d6c2910585)) (q (w 0x5c26a424f849e 0x128c14b43118a3e 0x7f614f81fc8637 0x832125c4710495) (w 0x90e234807f0486 0xc8e1fc82af0bbd 0x1d0a0efc1df0411 0x111c14b418f831e))) (q (q (w 0x32e0ce80ca864f 0xd1c20082810975 0xcae2348294833b 0x14ba193c1f9064d) (w 0xb041f3432d8c0a 0xcbe16685e08583 0x3da199c32b0911 0xcee0f281e301b6)) (q (w 0xbae0f782eb0529 0x26a160c1b90581 0xdb4026433f8c8a 0x26c149434b87f6) (w 0x167414f851286b3 0xdc6030858086df 0xce2066c0cd0a81 0xd6e1fd83f906b6))))) (q (q (q (q (w 0x13dc29380950199 0x26c14a406b80d6 0x14d4206800e819b 0x3a1bdc5570aa2) (w 0x154429a85590812 0xfe41d583ec8713 0x3aa1c7c18f0bfa 0x4ec06281150672)) (q (w 0x70c05f83fb07f2 0x1ce2062c38f038e 0xfe43a441c78312 0x71c089838f87f6) (w 0x2fc0c486f50c02 0x17bc06282d9031e 0x4d40a440c58f26 0x16cc0624113818a))) (q (q (w 0x5f2062c11301ba 0x8f430b80d3049a 0x64c05f80c5000e 0x198c0a381e68227) (w 0x44c06280b90326 0x44e089819305e6 0xe220c7c00f0aa1 0x1402089c113018a)) (q (w 0x3c2018531012e 0x14d416e867b0aa2 0x25e08980c5000e 0x163c2b081ff0a1d) (w 0x7fe14c857b0b12 0x119c3898153044d 0x49c09184770362 0x196c0ae851903f2)))) (q (q (q (w 0x100c13385850b3a 0x1ac414c81ff001e 0x14d404b81130312 0x25e089867b018a) (w 0x25c1fc80c50d8d 0xb5c11581c0812f 0x3140038113012e 0x1e5c16982b0812f)) (q (w 0x70c1d683ef0c9e 0x1c1fc86090452 0x25c0898189018a 0x49e107854a8227) (w 0x7060cc8271079d 0x155a0e1c14103cd 0x1cec29a41ff8c06 0x8a631180be844f))) (q (q (w 0x17e20a4c1490015 0xa8c3b4871f0752 0x64c0a4813b026a 0x19340f3413b8016) (w 0x31c33141498326 0xe6a063c1490326 0x2c098817502da 0x19c437f81e68293)) (q (w 0x64c06381310292 0x51c15140c78016 0x1da40c981e7029a 0x6c42f386be8293) (w 0x5260a4800a829b 0x5342c780550935 0x6c43b48157001e 0x80a007c00b06ce))))))) (q (q (q (q (q (q (w 0xa4c1f1818b068e 0x1562da85d5096e 0xf8c2ab83470aa9 0x12dc1878280829b) (w 0x1561358055029a 0x165c2bc83b50591 0x3c13580550b3a 0x1ccc1cf83930662)) (q (w 0x6c406f83670796 0x4c40f38663047a 0x31c3b481570292 0x3e29a800b0326) (w 0x58c0f380d30dfd 0x64c0bd817d0262 0x198a007c00f0016 0x152a02ac1e701a6))) (q (q (w 0x1562007c13b001e 0x156a063c557080e 0x3c1d385570802 0x1da2007c00f018e) (w 0x32e0ad80cb0cba 0x2fa09dc15b0ed1 0x4ee0c9813b067e 0x52620a822f024d)) (q (w 0x4ee00783610276 0x64c0e3819503cd 0x4ee007813b0016 0xdcc0ad81ff00e1) (w 0x1dec32140718326 0x1c4249816302da 0x1a1c2ee40718326 0x1c40c986cb017e)))) (q (q (q (w 0x1c40a4800a80e3 0x1c600783610276 0x1c209dc4150015 0x5c2038c00f09e6) (w 0x178403841498eba 0x1c62a5800f06c2 0x2c1ed85e10829 0x50c0f383630326)) (q (w 0x3e00780710a96 0x44c038c18f0a69 0x3e00782bb018a 0x26a0a1c0c70015) (w 0xd7c0b441138226 0x56e15782f6829b 0x26a089c1130431 0x102406741498292))) (q (q (w 0x5b614f81e082d3 0xb8a0b8c3630695 0xf4c25541758762 0x63e1da82ea8317) (w 0x56a00ac4090029 0xec4308415b85a2 0x5a61db8168832b 0xb020bac40702e9)) (q (w 0x10040a841e1880a 0x7fe1da833282a3 0x212061c0610185 0x2a101c2d700c6) (w 0x25e04b813b0292 0x1c600580c500e1 0x1c603880970c11 0x49204bc26f0bb1))))) (q (q (q (q (w 0xffc2ad40c5860a 0xb2c00582a90277 0x15620a4c55900e2 0xb2c09dc00b0276) (w 0x101c271421980e2 0x198410c422b89ca 0x52603882cb0292 0x161210cc3070669)) (q (w 0x1392117c58307fe 0x15b2126c4e707fe 0x77e0ef820b090e 0xd43208103017d) (w 0x19c411a81530cd2 0x57a01ac071018e 0x4401a800f04a2 0x3e410e85348417))) (q (q (w 0x183412680c50032 0xd400784f30416 0xc4200cc0c70022 0x64005800f05a2) (w 0x16e40f2403580e2 0x9840ba420b826a 0x5041058154843b 0x6400583fb0022)) (q (w 0x147a01ac0350ce2 0x3c01a8535003e 0x1c400c800b05a2 0x54c32086828033) (w 0x40c0828390806b 0x19a40f38191006a 0xd6038823502a6 0x167432d81f90245)))) (q (q (q (w 0x14ec0b641058a32 0x4141ff85170b36 0xffc28b41058212 0x48e117805f02ba) (w 0x41209dc60d0275 0xb4404f410586de 0x17640c8813b02a7 0x1c405e81790c1a)) (q (w 0x54c00540bd806a 0x1fa09dc03500e2 0x17cc14b85ff0eaa 0x10c087843f087a) (w 0x7440e380530182 0x199c0c881e7023a 0x2c16682d10276 0xd400c814900e2))) (q (q (w 0x1fa005c0bd02be 0x5ec02180c1083e 0x4740c48019038e 0x2419680358c82) (w 0x3140b1815f00e2 0x2f42798123017e 0x57a004c1490016 0x31405f8163006a)) (q (w 0x2c05e84f30246 0x1a5c08240358292 0xb44248872b0702 0x18940048035065a) (w 0x19040d8811d0246 0x2c05f822f018a 0x13cc00c814900e2 0x35c00780bd02be)))))) (q (q (q (q (q (w 0x13cc0bf80bd09e6 0x18415b4009817a 0xc404984d9052a 0xbc2005c1bb008a) (w 0x10f427d837d0c56 0xecc16380810946 0x13fc27e8223025a 0x2e0dd800b0996)) (q (w 0xdc4018c1f30af9 0xa5c15f846700c2 0xc4a01ac1bb0b7e 0x192c03f404587f6) (w 0x16fc14a85f3006a 0x5f40ab8043008a 0x198c02a80df0caa 0x199c0c881b103ce))) (q (q (w 0xfe400c854d0016 0x1c416882cd07f6 0x4240a480090376 0x1c4168851f001e) (w 0x36405180be8017 0x7f428140358e0e 0x1160dd85250bfe 0xee38380090075)) (q (w 0x15b426d80310b01 0xc614b846703fa 0x145426681f30a21 0xa5c01884670a16) (w 0x64007803b0b7e 0x240dd82cd07f2 0x2c29a80350292 0x5bc1d7400b80e2)))) (q (q (q (w 0x19040e880f9022a 0x50426881c3006a 0x2c1ee83fb07f2 0x51c30c81e48063) (w 0x14e04b81e2806b 0x7940ef8103048d 0x64405f8147006a 0x640a480530312)) (q (w 0x1c416683fb07f2 0xc4005867107ba 0xcc0054053801e 0x190408581c68067) (w 0x7f428940558032 0x2d2040c3f90afe 0xd1c0ce85c70ee2 0x79411281b10102))) (q (q (w 0x3bc0a38035016e 0x1542ec80bf0322 0x10f423380530602 0xa5c2ea84950946) (w 0xb441fd83f90526 0xf7400481bb00e2 0x14d400586710292 0x482005c0330062)) (q (w 0xa7c0ee86c307ca 0x14842918755037e 0x3c022800b0b7e 0x1c416882cd07f2) (w 0x14d40a483dd0012 0xb7a005c0330062 0x4942f4865b0182 0x190433d81c7023a))))) (q (w 0x2c03882cd0012 0x119c2c980c28063 0xa5c0fc85d5087a 0x14c42bc859d0526) (w 0xce09285850bd2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3763370006257871421479),(1,224851335921670),(3,123160269013145),(4,16644972737),(5,136354408702077),(6,316944992586160599706234126383),(7,1581134),(9,105563317805113),(10,309521584181328978241045364815),(12,16644579343),(19,13892968607),(20,8781650092014154530960),(22,123709958054041),(24,9150639025481242288175),(25,343045836792533030272281169123838003634190),(26,9224444022771659677841),(28,972878684850667664),(29,136354945573039),(32,7969822201140479205512),(37,10268893270),(38,9150666050929242931297),(42,1360223439861227567),(53,123158188507288),(56,16644833473),(57,623988277804311466754392146068),(63,1288046537603203086),(72,123158188458128),(77,1572993),(79,86871888822416),(82,10469515281),(83,9150666047630171045977),(84,10469777473),(86,864787346394046561),(89,10201342017),(97,777517622518662366106109599758),(99,16644964481),(101,1121528264047206581),(102,28724166774),(103,1117019166324293729),(104,106115221545129),(106,1121523865060974759),(108,12953493661),(110,106114953109676),(120,172630640795674),(121,1126021967331442844),(122,1139534415682797725),(123,98967926169768),(126,130304208887976),(128,12886196321),(134,9224385468831422988443),(137,1008928924962914351),(139,1085463728873529489),(141,1071985365920039054),(143,16644751479),(146,138555110064257),(147,130856783577166),(148,1080969473349263407),(151,1842034374364004401),(152,16711688380),(153,13577312602188029632529),(161,136355549790401),(164,16644792513),(165,15772475565),(166,132507191623830),(167,136905372475561),(168,309520072839559989372977274906),(172,136904701239465),(173,1139534414742806685),(176,7627107077052457967527538069274708),(178,16913481976),(179,132502896591017),(180,126458736353377),(181,139104932823228),(184,1117024110972502113),(185,1134993977986121852),(186,544997684231733304),(187,999912927401263249),(197,139104396099819),(199,4722830402015615115286),(202,13208413754460270542886),(203,139104932790441),(205,106115490029721),(207,136903694655641),(214,12766142253354638237722),(215,15975596522643776733231),(224,136904768757913),(225,106115221545105),(229,9335043392731394293913),(233,1053965470993203306),(240,563014831855861825),(244,12886196249),(245,32342123342444149682331662),(248,15772401839),(249,100949475365900790123339790),(255,38689574294820702671994959),(256,1504253408134668358),(257,120407194837142),(259,1504246261309063238),(260,1504246261309063182),(262,1504245711217672206),(264,123708950962321),(265,123708951093393),(268,896300931008729160543122047015),(269,13577366650333038239821),(270,4464621029226292117529),(275,1892398),(276,8781704120366410358956),(277,1117024658647949328),(278,29017319088589939268976656),(286,136903694753961),(289,8701861847966236941350088009269262),(290,12618104419557713788998),(292,12618104419557713690646),(293,15827837887833084313622),(295,14899937366),(296,79170139185167),(297,109412398870107955571318831),(299,96718788444595699669467183),(305,16711950551),(306,10470228033),(308,1117015863494377537),(310,4722897958209317388314),(313,74962256289160680375517240),(316,1558296054712582170),(319,1558295504352788506),(320,27717009526),(321,28992077942),(322,28186771574),(326,11806479223655571660841),(329,27918336118),(330,28723642486),(331,28455207030),(336,139101174407321),(338,27506272503543844001349638),(339,576525626845249562),(345,563014828969836586),(346,544999334170386520),(348,4612217506961602338876),(349,15101321294),(350,4722929497702038077532),(351,576525627516403738),(353,12765628834750780792858),(354,4722897966452902846490),(367,4722897934017108459558),(368,576525627516338202),(370,4722911483302723125304),(376,11142342353119804121105),(382,1878051077896093722),(385,132506051018959),(388,13208413749512468447302),(389,15680263944590666022950),(397,24764219510),(399,123158188507280),(401,9335065933821691404445),(403,38689980145717118780432426),(405,22482518134),(407,139104194666711),(413,106115490021547),(422,37783101318056363772248104),(424,8892402629447505019053),(428,27918860406),(429,1135039063265108140),(435,15772401871),(445,131956429299886),(453,10671546392),(455,1080994217663496362),(466,2072757),(467,2072825),(493,16175079631),(500,12322888959833724805134),(520,8855306451275415208080),(521,27506272503542194532073478),(524,16911966269),(528,3547451),(531,137455664988328),(535,122608231481512),(538,1302614),(542,3481903),(544,3547439),(545,234215221122891794),(546,136349643120727),(548,1135044561158914283),(550,16980517099),(552,1441220604597829680),(554,3547457),(558,224306009833544),(559,3285347),(560,15703859243),(563,3481935),(564,3514703),(566,139101174399121),(568,3514711),(572,3514715),(573,1824024375511933004),(575,12322906976431257542726),(576,9187564022333110132913),(582,27381284963),(583,3449191),(584,1761439),(586,3416427),(591,37783212016548400826384464),(593,3481969),(594,3481963),(599,13872496542763753201752),(607,3383631),(612,9298280541963685781712),(616,106115489980561),(620,1117010364996706320),(642,864776898751234109),(644,1085491220019667089),(653,91280319559469721832374286),(657,1117010365802012700),(722,100949475365906288218857546),(724,9150621011627119288416),(731,136355549921511),(735,136354878636151),(736,1360145914559586318),(739,13577348635934796931113),(740,123705729663118),(741,122056462254233),(746,3416379),(747,13577348635934797389872),(748,1135013221318951068),(749,130857387319447),(756,1135043459901522039),(757,127005338452110),(760,3416445),(761,3514655),(762,1121515066820493479),(763,1117015867252465760),(764,106114953126063),(766,1139516820677845160),(767,1117010365936230430),(769,16712081639),(773,1999083),(775,138548934615101),(784,1360145914492403726),(786,3947873474142919671822),(787,1013406134097330321),(790,13355929156955451023407),(794,126455783800879),(796,1135026961186545691),(798,111225640025577860217970735),(800,12953493680),(803,1139548159779520731),(804,869293695404581009),(807,139101174431901),(809,13208413754460270772294),(812,16779255989),(819,12953551001),(820,132504104698001),(824,12953395345),(828,136902151110809),(829,16980123829),(831,136904768684201),(832,136355549864143),(834,137454927306926),(836,2039989),(838,15975709063152478314538),(840,16711999657),(844,122056462246030),(845,9664471071),(854,106115221528733),(857,15973834922),(862,127005942472854),(867,137455128633518),(875,13577366650333306880080),(876,131957302050987),(881,9335169526511208620205),(884,96217938911248),(894,15101321246),(899,12953444521),(900,14899396694),(902,1071984816164249742),(910,9298194954321929101383),(917,9150598492536249647256),(919,15973703839),(920,12147957910),(923,999895335215218833),(925,1892527),(936,96218610081942),(938,119857236664347),(954,137454927306795),(955,63145794043468081231188187460934246448),(956,999895335215251601),(958,1121530462734844057),(959,8892402629996791070865),(960,123709555335313),(963,136902151209141),(964,1085491220154384529),(969,16913465567),(972,1071952929924194446),(973,16980582623),(976,1999071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x39406182190221 0x146c1bb862c808b 0x82410680450a5a 0x199a022c10903f2) (w 0x39427a82e10362 0x1494286808b0eaa 0x2400c8149008a 0xa4c24a85d505a2)) (q (w 0x3c14b8467087a 0x11b4270404580e2 0x1142958513011a 0xb4400580330062) (w 0x3c0a480190012 0x1362022c071059a 0x148c029c46d011a 0xcc06380450bfe))) (q (q (w 0x2400c81490062 0x2c03882d1059a 0xe940294031801e 0xb342f485ff0a46) (w 0xce005807105a2 0xa5c21e877505e1 0x23428b8515080e 0xc41fd83f90012)) (q (w 0x1c4168851f0066 0x27c0c88410808b 0xa542f9807f0086 0x136c11584cd00ba) (w 0x640a48045099e 0x42403882d10012 0x15405f40458066 0xfec1418441006a)))) (q (q (q (w 0x19c400480c707f2 0xc60188033008a 0x16842bc821d0a01 0xec23685970b46) (w 0x60400582cd0012 0x190403881c30322 0xce01885350282 0x2c168867b02e5)) (q (w 0x5ca01ac0710066 0x1c1c01980350bfa 0x1c416880310a6a 0x36c05f40318016) (w 0x72419181e503c6 0x71406e84108067 0x1fc33381910086 0xa5404985f30a02))) (q (q (w 0x17a429884e70c72 0x640a48033024a 0x2c16882cd0012 0x2e038803101b2) (w 0x36400586710c91 0x2600481430062 0x155c200855b074e 0x3fc34480be8017)) (q (w 0x24098819303ce 0x9540c785528033 0x10c348854d001e 0x64c0f380d302fa) (w 0x2400c823d04d6 0x79a005c37b0016 0x240c980cb0bf2 0x7ca005c00b0e76))))) (q (q (q (q (w 0x2fa007c3b50656 0x53c0f380ff0902 0x2c00481930262 0x44c05985508013) (w 0xa3c03680648017 0x2429f40198512 0xce03980748063 0xd62a8809d0a7d)) (q (w 0x116004803b8a3e 0x112019c0690065 0x15ea029c2db059a 0x9a42a3405580c2) (w 0x196034807480bb 0xd0a036c1ef0489 0x1964038c33901fa 0x1d6138878080e7))) (q (q (w 0x93a040c1990ef9 0x1b5a045c54d059a 0xabc283408d868e 0x23e047853e812f) (w 0x24168851f012e 0x28e2f98242813f 0x8a2047c08f0a0d 0x2ce05c80bb027e)) (q (w 0x15541d980e5064d 0x14d42a7854b0ab2 0x23c28f40b38166 0xb8205bc2d1016b) (w 0x2405b40bd81ca 0x1bf404a8030816f 0x68405f40c389de 0x30c32783230542)))) (q (q (q (w 0x1a403b40c5816e 0xb44165810700ef 0xfe404f83f1016e 0x38c0ab82a6818f) (w 0xe3c1ce80610766 0xd3c2a7851f0ab2 0x15341fc82cb05a2 0x32e062809b059a)) (q (w 0x32c1a280b306ad 0xfec1f880c7017e 0xfe404f82cb059e 0x31404d82cd0a9a) (w 0xecc0ab82be8167 0x147c2ac839d00c2 0x15341fc82cb0a9e 0x31404d82d1059a))) (q (q (w 0x72a059c0b30362 0x27c16582d100d2 0x2ca034c0b70186 0x27e04f806902d6) (w 0x27c0e68197017d 0x30c03480b304e2 0x28c17e4069816e 0x7c0fc8359019a)) (q (w 0x17c0db82e0813f 0x28e234820c80bf 0x1352059c3650629 0x31629f80b78132) (w 0x83a063c31b06fd 0x2bc1c540cb8462 0x76c1ba83e2819b 0x35e168808681a7)))))) (q (q (q (q (q (w 0x1af206cc7870675 0xaac17a40db8092 0x3be09485c081bb 0xdfa07ec32b08fd) (w 0xb7a07fc3bf03b2 0x152a081c2e103ae 0x1a4323410587b6 0x42e1868552820f)) (q (w 0x1dda04dc0090135 0x76c0c18185069a 0x44e22e812f0136 0x17ac08c865901ed) (w 0x7c29a81590192 0x7e1fd83f90022 0x3de1fc806902c9 0xfe403980b906b5))) (q (q (w 0x1ce11a806907f6 0x45609e8137017d 0xce408581ff0aa9 0xe14045854b0a9e) (w 0xb3c1fd83f9070e 0x26c17782170596 0xe42ed839c8243 0x48e17783fb07f2)) (q (w 0x154a092c2cf046d 0x153c19c855503fe 0xe0c04581298a96 0x7040cc81250246) (w 0xb2c16783fb07f2 0x48e04d82ef042e 0xfe419083830251 0x85c16582cf07f6)))) (q (q (q (w 0x7c10441258136 0x7fc24e8553097e 0x1cc2aa81f9011a 0x22c28f854f0ab6) (w 0xb2c1e783170aae 0xaec10b82d100d2 0x26c1778123046a 0x26c12b401f8332)) (q (w 0xf1c0ff810a811b 0x22c2a783950aaa 0x85c16583fb07f2 0x42e04d82bb05de) (w 0x4841a8407380e6 0x486167823707f6 0xf1c090867f017d 0x42c03982ef0f42))) (q (q (w 0x4940454073831a 0x22e1778073079e 0x2d40e7803f00c9 0xca405d80b9047a) (w 0xbb403482cb05a2 0x1cc17783cf003e 0x7c01f408b8116 0xbbc03983cd0752)) (q (w 0x1a43568032803f 0xb2c05f82ed05a2 0xf3c04583250752 0x7c1778073079a) (w 0x7c2ec80b4803f 0xf3403482d10752 0x1a43c982ef00e6 0x1840dc81aa803f))))) (q (q (q (q (w 0xfe128854a8067 0xef2039c09b03b5 0x26c1df408b8136 0x48604d83788217) (w 0xdfa091c09b07cd 0x26c14041258136 0x4b604d82828253 0xa4a097c09b0509)) (q (w 0x26c14a41318136 0x4ee04d8296826f 0xa9a09fc09b02c1 0x26c00641418136) (w 0x50e04d82bc801b 0xb7a0a3c09b057d 0x26c17041498136 0x54e04d8272829f))) (q (q (w 0x1320aac09b05c9 0x26c067404d8136 0x56604d826c819f 0x5c20aec09b031d) (w 0x26c0ff415f8136 0x3e04d800e82c3 0xb1202fc09b00bd 0x26c05e41638136)) (q (w 0x31e04d80c6817b 0x3f2069c09b01a5 0x26c07f40fd8136 0x5ae04d877681ff) (w 0x44204dc09b0205 0x40e044801108c2 0x4ea088c5a90265 0x15bc0f783b50616)))) (q (q (q (w 0x4ce16e82db0ac2 0x5b62bd825b0b05 0x14fa0b7c271033d 0x1a6c2a8417184ca) (w 0x5de16e817682e7 0xc220bcc12b0a7d 0x15420bfc1f503da 0x2a429f40ad815a)) (q (w 0x1544058853e8153 0x115403940b189aa 0x14142a44073825a 0x92c09b41858c1e) (w 0xd941eb86848313 0x5420c6c0b30192 0x153c28f855500c2 0x132415d85570ab6))) (q (q (w 0x1e840c6839f02ca 0xa4416582d1003e 0x3460d180d0831f 0x64627782d103d1) (w 0x14ca0c9c1e909dd 0x13bc0058537015e 0x9d2005c0090186 0x30e004819100a6)) (q (w 0x8438680d50231 0x6440358091027a 0xfec004800b0186 0x464056803a8017) (w 0x2da035c3fb000e 0x147c037853f006e 0x1ac168801f05f6 0x38406f80570082))))))) (q (q (q (q (q (q (w 0x2ec11e85f5079e 0xde00581a70172 0xec1fd80210f31 0xdc138800701a2) (w 0x1c06880b10016 0x2e005803704e2 0x7e407e802f0419 0x1a017c13b08ce)) (q (w 0xf5408340378e76 0x15e03480f48083 0x1de2035c2d10b95 0xed4036406f85a2) (w 0xcf41fb834080db 0x2b61eb839c8123 0x48a05cc061013d 0x64a05dc1bd01e2))) (q (q (w 0x2421a87090096 0x3b40a580e88097 0x25c2a840c38e76 0xe9c1f881b702be) (w 0xacc210855b0352 0xfdc1ce8157025a 0x1564131803a81a3 0xed41d8854d086a)) (q (w 0x2401880d101ab 0xd8c07586d901f2 0x30c2a980e306d2 0x2406a855281a3) (w 0x25c02f854e81ab 0xfc402685510082 0x354159855b074e 0xe7400481570a7e)))) (q (q (q (w 0x3a4363833701f2 0xfec1fb80d101da 0x3b204bc0c301c6 0xf5c07640d18d0a) (w 0x502068c09701a2 0x153c0ab83b500c2 0x14c16a839d0a9a 0x30c2a980e307f2)) (q (w 0x37e06880270a3e 0x13bc29f819b0675 0x53c04980990362 0x24e03084d501c6) (w 0x38604b80df07f9 0x153c04983b50095 0x30c2a980e107b2 0x85401280270a3e))) (q (q (w 0x152c068809701be 0xe741e8855a8127 0x5040a781570372 0x1534131855881bf) (w 0x3862a983b50762 0x35c10382e90aa1 0x11a406f805904fa 0x7bc0ae81370312)) (q (w 0x124429f854d076a 0x154c04980e30012 0x37e2a780110186 0xed41ce81570281) (w 0x1641fc82db0a9a 0x37c02180830112 0x44061855301c6 0x15540d680768107))))) (q (q (q (q (w 0x34407380fb01f2 0x19203bc54f0126 0x6e40d8855b055e 0x1dc05f803d029e) (w 0x1e6429f8193011e 0x38409b84790012 0x30c04b80e3008a 0x1ec26a851f01a2)) (q (w 0x24c041851f002e 0x6e429f40178022 0x3842ad8009029e 0x147c03d80450082) (w 0x153402983fc807b 0xf400b4065876a 0x19201ec0e30186 0xa3a032c55307b2))) (q (q (w 0xf6403bc2cb021a 0x53c0db803080f7 0xa3c02c80630a0e 0x19416b80e30107) (w 0x30c04b8017007a 0xf41ec8016807b 0x1941ec8082802f 0x30c04b80e305ae)) (q (w 0xa2415680f2807b 0xe341aa80ea8107 0x155c26a818b028a 0xfa410b821f0442) (w 0x154c04182d30a9a 0x24c06880970186 0xf403b8551002e 0x14fc0d884d0811f)))) (q (q (q (w 0x4a425b81e10246 0x5141c6834505ce 0x87c110855709aa 0xb4c2a683e9042e) (w 0x155206fc13708d2 0x155c2248559002a 0x4040b9866901b2 0x37c14480190522)) (q (w 0x4dc234808f0ab6 0x147c00b85530126 0x30c04b80d100ca 0xf6401e80770aa2) (w 0x7bc0518136802b 0xe9c20c4019876a 0x1534029804a807b 0x1e6421381648097))) (q (q (w 0x1ba407383d7089a 0x8842aa855709aa 0x641f481f9043e 0x14fc04e851f086a) (w 0x11a400b80970012 0x542a780d5026e 0x30c2a9809301a2 0x6413e818880cb)) (q (w 0x10c248854d03de 0x18428f82d1010a 0x3840dc814f00b2 0x8d40a940778aa6) (w 0x13540ea825504e2 0x2640a782f505ee 0x14fc28f80610326 0xfa4197854c810b)))))) (q (q (q (q (q (w 0x1a4042815b042e 0x141c03b855b055e 0x4dc234853f00be 0x1544004855301c2) (w 0x5c00a854f00ca 0x38c06180970126 0x5e08a8118802b 0x155202fc39f0571)) (q (w 0x4dc23c82c3015a 0x1de08b853480cb 0x24029802d0325 0x31428f402d8922) (w 0x1244016803a810b 0x34c085402d8012 0xc40578550811f 0xc246817e8127))) (q (q (w 0xb440494003854a 0x24e27780090326 0x15a42cd81f90b49 0x25e12d80a702da) (w 0x59a01bc0370125 0x1b8c0b240a3802a 0x28e1fc80a3017e 0x1cc2053c1390719)) (q (w 0x2b602280930092 0xdc04980a3000d 0xd4c19e40a3815a 0x165404b80c381ce) (w 0x24c00383fb04b6 0x11416e80530a9a 0x30a04bc0a3006e 0x87c0b040c387f6)))) (q (q (q (w 0x160c2cf85950b36 0xad42ab40d18ad2 0xe541cf80d10aa6 0x1d4405f80970186) (w 0x24c00383f90092 0x4dc23480ad0a9a 0xdc05180530b7e 0xfe40b2804505ba)) (q (w 0x13740108016812f 0x4cc24e80c10222 0x16342c583190252 0x25c2a085610b0e) (w 0xdc2df80a3015a 0x24c003805307f6 0x5e004804505ba 0x24c003819901b5))) (q (q (w 0x5a010c017008a 0x6e402f40378f36 0x153c2ad8395076a 0x15341fc85530a7e) (w 0x154401b802100a6 0x78c09a842e8043 0x2c01081a50cf2 0x1e0498007002e)) (q (w 0x5e1fd83f900e1 0x2400382d70075 0xbea010c0f7000f 0xfe40108271031e) (w 0x1c034801f0126 0x5bc0058016806f 0x50a00bc093000e 0x29c2ad834501c2))))) (q (q (q (q (w 0x2c05f806907f6 0x9c417d829102de 0x24c040839f003e 0x7040058329000e) (w 0x840498007006e 0x155407080b88017 0x153400382cb0a9e 0x5c005853500a6)) (q (w 0xb3c2a58021006e 0x1c168851f000e 0x1e402240078012 0x51c0ab80648017) (w 0x156c0dc80610766 0xa44157853f0ab2 0x31405a823505ee 0x2c03c802d0a9a))) (q (q (w 0x2e2a5854f000e 0x1c10782330051 0x2c1af80790e76 0x5e016811e8017) (w 0x7e064836d0235 0x14d42aa809f0a95 0x1840c680170e76 0x5e2a7802d0a9a)) (q (w 0x8b200fc025003d 0x31c1a4825f04b2 0x418e85c702aa 0x26c0ea81b50366) (w 0x4ac0728163017a 0x4a424e801f0a6a 0x162c02a85f703a6 0x2c180805d063e)))) (q (q (q (w 0x27403c802d0a9a 0x63400b82050132 0x406580b68003 0x14fc003801706d6) (w 0xf6404181648003 0x603c8001000e 0x1e22005c00702d1 0x97c2094017800e)) (q (w 0x1f400e801b02ba 0xb42a6827f0032 0x7dc23d813e8037 0x12b40ac82790472) (w 0x122c09b84790252 0x1b200ec45f0952 0x80400d847b04f6 0x11c4234848b003a))) (q (q (w 0x15340f7813708f2 0x80400d401d805a 0x15340f782c303f2 0x140ca401b805a) (w 0x97c11f807f0826 0x7642eb40058482 0x7e257817507be 0x860c183a3011d)) (q (w 0xfa2012c0010aa5 0x7ec03e80470006 0x11e4234801b02ba 0x8ec097848f026e) (w 0x152a001c02d0a9a 0x56413c80030606 0x5c17c829104aa 0x4dc23c80c5046a)))))))) (q (q (q (q (q (q (w 0x5e003802d0b7e 0x85c0ba81d90249 0xabc07a82f704aa 0xbfa014c0070632) (w 0x11e4234801b003a 0x15ac38e8653026e 0x15342ab83190052 0x127403c80b5005a)) (q (w 0x6e097848f0252 0x156403080170aad 0x760008035004a 0x86c0fd80050005) (w 0x4a424e802d0a9a 0x4bc24783190be6 0x4dc23c827902b2 0x18400b801b0a96))) (q (q (w 0x16fc01a80250ab2 0xe00e8001005a 0x97c0dc80210225 0xc14e829b003e) (w 0x12b424e84530a9a 0x5c00d8129096e 0x156400e803500c2 0x401685bf004a)) (q (w 0x155c014855a8007 0x4a424e8079016a 0x18400b802d0b7e 0x401a80250ab2) (w 0x2ec0108442800b 0x8ec0dc828d0066 0x12dc256845302b2 0x16fc09684210252)))) (q (q (q (w 0x4841ef80fe8037 0xa6c00f825f045a 0x2642a6801b053a 0x4a4256849d013a) (w 0xc64102802d0b7e 0x5c00180050aae 0x9401a855900c2 0x1ea000c54f0002)) (q (w 0x14fc01a800100f2 0x141c155828a8003 0x164030805b0a9e 0xd743594003800e) (w 0x5e00382f8800b 0xa2a00dc00705e9 0x1c043401d800e 0x86003872a803f))) (q (q (w 0x222012c0070099 0x1c0674029800e 0xd600385ca8067 0x49a01bc0070e6d) (w 0x1c34c4047800e 0x14e00381f0809b 0x37202ac00706cd 0x1c081405b800e)) (q (w 0xae084802a800f 0x14d202ec1090d09 0x84c29a4027804e 0x186313853480bf) (w 0x14d201bc0370a69 0x14c29a406580de 0x5403b80b080a7 0x1b602b80b480d3))))) (q (q (q (q (w 0x1b603682710325 0x212037c0150121 0x9c400b405f80be 0x9c02f803a80e3) (w 0x8c07740278012 0x9840a940238022 0x2f40ea838b0ab2 0x12c014801f00b2)) (q (w 0xc42aa802d0b7e 0x2401380010a3e 0x11042aa802300aa 0x147c01685bf025a) (w 0x24013800100aa 0xcc0828550803f 0x1a0400fc01f040a 0x16dc11980468047))) (q (q (w 0x9e1b582050162 0x7c01381050045 0x135200fc2050012 0xc404c819300ea) (w 0x147c00f8009008a 0x154406681768047 0xe2013c53f0162 0x13bc1c582710332)) (q (w 0xc410884d50156 0x7c0048023004e 0x8e0248036803f 0x127c2aa834500dd) (w 0x153c10b829102a2 0x6c1cf83170ab6 0x704036805b002e 0x400182710102)))) (q (q (q (w 0xec28f80b50326 0x7c2a585570012 0x153c0f585548007 0x5e410183650022) (w 0xe2c11385b7009a 0x2a4012821f09de 0x155c29f8551015e 0xd1431e85528037)) (q (w 0x1554060806f0166 0x128c21e81af021e 0x5e4008813b025a 0x14fc0248023009a) (w 0xecc00185570012 0x23411340258096 0x4a40a981b908a6 0x111400980570ab6))) (q (q (w 0x14fc016802504ee 0x12c2ac83b30aae 0x7c2a580030036 0xd140b540138012) (w 0x1cc03784a30be2 0x156c2aa813b0262 0x19c00880410c4a 0x1340bc81b700b2)) (q (w 0x5c42838023006a 0xecc2ab853f0026 0xc00d804b0ab2 0x4e004801f0a96) (w 0xac00782270aa5 0x2ac277804d0022 0x3e2a5804b09aa 0x10ec2ea803d0355)))))) (q (q (q (q (q (w 0x440608157021e 0x5e40be817b00b2 0x1240118035009a 0x11fa00dc53f0332) (w 0x9542aa8017042e 0x18c0ae854f00a6 0x7bc03080650086 0xaac00e40178a96)) (q (w 0x13c124401d80c6 0xe9c2ad845100a2 0x11c422980170256 0x4ec09b812908ce) (w 0x12c2a980e103de 0x2bc2a8800f0a96 0x6043468498802f 0x6e4072800d04a6))) (q (q (w 0xe9c0c6855b0aaa 0x5c18082270256 0x15442a5801d0a9e 0x4c00d84ef015e) (w 0x155c00f8003001e 0x6c0b880090a7e 0x155c001800f0026 0xe00f80090a7e)) (q (w 0x13bc2a9825d02b9 0x7c02180490a96 0x1a2006c4910a9a 0x3e00180450012) (w 0x15542ad80e50565 0x18d400283a702ae 0x341da8559001e 0x5400185530016)))) (q (q (q (w 0x15342a880090a7e 0x182a005c0450922 0x4a4256808b073e 0x96c1af830d062e) (w 0x180c2ac83b30aa2 0x12442a680030016 0x11041c58007008a 0x96c0aa812d030e)) (q (w 0x156406083170766 0x180c1138315061a 0x12442a6800b06be 0x14fc0018551008a) (w 0x8d403840078012 0x26404a84d509de 0xc004853f0002 0x74052400b800e))) (q (q (w 0x147c00380090a7e 0xbc2aa400d8016 0x1354006854f00a6 0x38400a800300ee) (w 0x12442a681ef000e 0x7c2a5800b0a3e 0x53402e400d8aa6 0x14240ab8555050e)) (q (w 0x1640158147017a 0x13bc1c5806b0b92 0x7428381850142 0x2429f80030082) (w 0x147c00f800701c2 0xa007c00d0016 0x82009c015000a 0x6410b8011009a))))) (q (q (q (w 0x4c2aa81f902c2 0x154c003800f0a9e 0x12442a6801f0a96 0x35a00bc00b0a3e) (w 0x53c00c80590022 0x156c07281f90372 0x153c00283a70aaa 0x153400b800d001e)) (q (w 0x384005851f0922 0x14fc00a80030aa6 0x1c00f854b0012 0x147c1af872e800b) (w 0x1430180090002 0x4743bf400b8006 0x18840a48345007e 0x4c2aa80e50c5a))) (q (w 0x1104252800b0a9e 0x10d41d9812d0276 0x42ac80c10a3e 0xd7c3018227062a) (w 0xc2a58007000a 0x9003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h29 h31 h55 h57 h61 h95 h97 h105 h113 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u91 := (R u97 (R Z4037 u27 27) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z1910 34),(R u63 Z3266 63),(R u1 Z9 1)⟩,⟨Z761,(R Z2299 u61 61),Z3760,Z761⟩,⟨(R u82 Z1115 82),Z2594,Z3939,(R u82 Z1115 82)⟩,⟨Z1394,Z2895,Z4129,Z1394⟩⟩,⟨⟨Z334,Z2020,Z3339,Z334⟩,⟨(R u16 Z789 16),Z2341,Z3828,(R u16 Z789 16)⟩,⟨Z1186,Z2678,Z3969,Z1186⟩,⟨Z1437,Z2977,Z4164,Z1437⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z2174,Z3543,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z917,(R u63 Z2394 63),Z3882,Z917⟩,⟨Z1216,(R (R Z2751 u101 101) u113 113),Z4070,Z1216⟩,⟨Z1538,Z3094,Z1538,Z1538⟩⟩,⟨⟨(R u29 Z634 29),Z2233,Z3649,(R u29 Z634 29)⟩,⟨(R u82 Z1012 82),Z2435,Z3913,(R u82 Z1012 82)⟩,⟨(R u18 Z1303 18),(R u127 Z2840 127),Z4105,(R u18 Z1303 18)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3198 u61 61),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z1982 u55 55),(R u63 Z3270 63),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R Z775 u80 80) u95 95),(R (R Z2323 u101 101) u105 105),Z3771,(R (R Z775 u80 80) u95 95)⟩,⟨Z1129,(R Z2615 u55 55),Z3949,Z1129⟩,⟨(R u91 Z1421 91),(R Z2906 u128 128),Z4136,(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2028,Z3465,(R (R Z347 u67 67) u69 69)⟩,⟨(R u16 Z793 16),Z2358,Z3847,(R u16 Z793 16)⟩,⟨Z1190,(R (R Z2696 u100 100) u114 114),Z3975,Z1190⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R u121 Z2995 121),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z544 91),Z2195,Z3591,(R u91 Z544 91)⟩,⟨(R u91 Z961 91),(R u63 Z2401 63),Z3886,(R u91 Z961 91)⟩,⟨Z1223,Z2756,Z4078,Z1223⟩,⟨Z1542,Z3113,Z1542,Z1542⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z2243,Z3686,(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R u16 Z2453 16),Z3918,(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1329 82),(R u127 Z2847 127),Z4112,(R u82 Z1329 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3221,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2006 u99 99) u101 101),(R u63 Z3274 63),Z300⟩,⟨(R u16 Z781 16),Z2329,Z3789,(R u16 Z781 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3955,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u91 Z1426 91),(R Z2911 u128 128),Z4153,(R u91 Z1426 91)⟩⟩,⟨⟨Z385,Z2046,Z3496,Z385⟩,⟨(R u16 Z797 16),(R (R Z2377 u102 102) u106 106),Z3861,(R u16 Z797 16)⟩,⟨Z1200,(R (R Z2722 u55 55) u61 61),Z3980,Z1200⟩,⟨Z1500,(R u63 Z3023 63),Z1500,Z1500⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z2221 u99 99) u123 123),Z3613,(R u16 Z584 16)⟩,⟨(R u18 Z974 18),(R u127 Z2418 127),Z3900,(R u18 Z974 18)⟩,⟨Z1227,Z2783,(R u97 Z4086 97),Z1227⟩,⟨(R Z1551 u93 93),(R u127 (R u121 Z3151 121) 127),(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨Z716,Z2268,Z3722,Z716⟩,⟨(R u18 Z1083 18),Z2472,Z3928,(R u18 Z1083 18)⟩,⟨(R u91 Z1370 91),Z2855,Z4118,(R u91 Z1370 91)⟩,⟨(R Z1769 u33 33),(R Z3227 u128 128),(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨Z310,Z2013,Z3328,Z310⟩,⟨(R u16 Z785 16),Z2333,Z3809,(R u16 Z785 16)⟩,⟨(R Z1180 u95 95),Z2652,Z3960,(R Z1180 u95 95)⟩,⟨(R u91 Z1430 91),(R (R u121 (R Z2961 u105 105) 121) u123 123),Z4158,(R u91 Z1430 91)⟩⟩,⟨⟨(R u1 Z421 1),Z2065,Z3536,(R u1 Z421 1)⟩,⟨(R u82 Z906 82),(R u63 Z2385 63),Z3874,(R u82 Z906 82)⟩,⟨Z1212,(R (R Z2747 u101 101) u113 113),Z4030,Z1212⟩,⟨(R u29 Z1504 29),Z3085,(R u29 Z1504 29),(R u29 Z1504 29)⟩⟩,⟨⟨Z618,Z2226,Z3635,Z618⟩,⟨(R u82 Z1000 82),(R u127 Z2425 127),Z3907,(R u82 Z1000 82)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z2804 u102 102) u114 114),(R u97 Z4100 97),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,⟨(R u16 Z1623 16),(R u127 (R u121 Z3162 121) 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩⟩,⟨⟨Z724,(R (R Z2275 u100 100) u106 106),Z3739,Z724⟩,⟨(R u82 Z1107 82),(R (R Z2486 u80 80) u128 128),Z3934,(R u82 Z1107 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2880 u55 55),Z4123,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z1866,(R u127 Z3255 127),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1916 34),(R u63 Z3267 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z771 u80 80) u95 95),(R Z2300 u61 61),Z3762,(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1119 82),Z2598,Z3940,(R u82 Z1119 82)⟩,⟨Z1407,Z2897,Z4131,Z1407⟩⟩,⟨⟨Z335,Z2021,Z3341,Z335⟩,⟨(R u16 Z790 16),Z2343,Z3829,(R u16 Z790 16)⟩,⟨Z1187,Z2680,Z3970,Z1187⟩,⟨Z1438,Z2978,Z4167,Z1438⟩⟩,⟨⟨Z512,Z2185,Z3553,Z512⟩,⟨(R (R Z941 u17 17) u27 27),(R u63 Z2396 63),Z3883,(R (R Z941 u17 17) u27 27)⟩,⟨Z1217,(R (R Z2752 u101 101) u113 113),Z4074,Z1217⟩,⟨Z1539,Z3096,Z1539,Z1539⟩⟩,⟨⟨Z648,Z2239,Z3661,Z648⟩,⟨Z1023,Z2446,Z3914,Z1023⟩,⟨(R u82 Z1319 82),(R u127 Z2841 127),Z4108,(R u82 Z1319 82)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z3199 u61 61),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z1983 u55 55),(R u63 Z3271 63),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u16 Z778 16),(R (R Z2324 u101 101) u105 105),Z3773,(R u16 Z778 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2619 u55 55),Z3950,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u91 Z1423 91),(R Z2907 u128 128),Z4137,(R u91 Z1423 91)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2031,Z3488,(R (R Z349 u67 67) u69 69)⟩,⟨(R u16 Z794 16),Z2359,Z3854,(R u16 Z794 16)⟩,⟨Z1191,(R (R Z2697 u100 100) u114 114),Z3976,Z1191⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R u121 Z2998 121),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z548 91),Z2196,Z3594,(R u91 Z548 91)⟩,⟨(R (R Z966 u67 67) u81 81),(R u127 Z2411 127),Z3895,(R (R Z966 u67 67) u81 81)⟩,⟨Z1224,Z2767,(R u97 Z4080 97),Z1224⟩,⟨Z1545,(R (R Z3119 u123 123) u128 128),Z1545,Z1545⟩⟩,⟨⟨Z703,Z2255,Z3691,Z703⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z2456,Z3919,(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1331 82),(R u127 Z2849 127),Z4113,(R u82 Z1331 82)⟩,⟨Z1751,Z3222,Z1751,Z1751⟩⟩⟩,⟨⟨⟨Z306,(R Z2008 u101 101),Z3317,Z306⟩,⟨(R u16 Z782 16),Z2330,Z3799,(R u16 Z782 16)⟩,⟨Z1156,(R (R Z2645 u99 99) u123 123),Z3956,Z1156⟩,⟨(R u91 Z1427 91),(R u121 Z2945 121),Z4154,(R u91 Z1427 91)⟩⟩,⟨⟨(R Z400 u80 80),Z2047,Z3500,(R Z400 u80 80)⟩,⟨(R u18 Z890 18),(R (R Z2380 u102 102) u106 106),Z3866,(R u18 Z890 18)⟩,⟨Z1202,(R (R Z2724 u55 55) u61 61),Z4019,Z1202⟩,⟨(R u29 Z1501 29),(R u63 Z3024 63),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3614,(R Z612 u80 80)⟩,⟨(R u82 Z997 82),(R u127 Z2420 127),Z3903,(R u82 Z997 82)⟩,⟨Z1228,Z2788,(R u97 Z4092 97),Z1228⟩,⟨Z1606,(R u127 Z3152 127),Z1606,Z1606⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z2270 u100 100) u106 106),Z3733,(R Z719 u80 80)⟩,⟨(R u18 Z1087 18),(R Z2482 u128 128),Z3929,(R u18 Z1087 18)⟩,⟨(R u91 Z1375 91),Z2859,Z4119,(R u91 Z1375 91)⟩,⟨(R u34 Z1802 34),(R u63 Z3235 63),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨Z315,Z2014,Z3331,Z315⟩,⟨(R u16 Z786 16),Z2335,Z3823,(R u16 Z786 16)⟩,⟨(R Z1181 u95 95),Z2664,Z3963,(R Z1181 u95 95)⟩,⟨Z1432,(R (R u121 (R (R Z2962 u105 105) u113 113) 121) u123 123),Z4160,Z1432⟩⟩,⟨⟨(R u1 Z423 1),Z2077,Z3538,(R u1 Z423 1)⟩,⟨(R u82 Z907 82),(R u63 Z2388 63),Z3875,(R u82 Z907 82)⟩,⟨Z1213,(R Z2748 u113 113),Z4032,Z1213⟩,⟨(R u29 Z1507 29),Z3086,(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R u29 Z621 29),Z2229,Z3639,(R u29 Z621 29)⟩,⟨(R u82 Z1007 82),(R u127 Z2427 127),Z3908,(R u82 Z1007 82)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2805 u102 102) u114 114),(R u97 Z4102 97),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z1628 u31 31),(R u127 Z3164 127),(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u16 Z726 16),Z2281,Z3756,(R u16 Z726 16)⟩,⟨(R u82 Z1108 82),(R (R Z2487 u80 80) u128 128),Z3935,(R u82 Z1108 82)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z2881 u55 55),Z4124,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨Z1867,(R u127 Z3260 127),Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1958,(R u63 Z3268 63),(R u1 Z100 1)⟩,⟨(R (R Z773 u80 80) u95 95),(R Z2302 u61 61),Z3763,(R (R Z773 u80 80) u95 95)⟩,⟨(R u82 Z1120 82),Z2604,Z3946,(R u82 Z1120 82)⟩,⟨Z1412,Z2901,Z4132,Z1412⟩⟩,⟨⟨Z336,Z2025,Z3462,Z336⟩,⟨(R u16 Z791 16),Z2345,Z3830,(R u16 Z791 16)⟩,⟨Z1188,Z2682,Z3971,Z1188⟩,⟨Z1439,(R (R Z2990 u50 50) u57 57),Z1439,Z1439⟩⟩,⟨⟨Z519,Z2191,Z3560,Z519⟩,⟨(R u91 Z948 91),(R u63 Z2398 63),Z3884,(R u91 Z948 91)⟩,⟨Z1218,Z2753,Z4075,Z1218⟩,⟨Z1540,Z3111,Z1540,Z1540⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2240,Z3680,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u29 Z1038 29),(R u16 Z2448 16),Z3916,(R u29 Z1038 29)⟩,⟨(R u82 Z1323 82),(R u127 Z2843 127),Z4109,(R u82 Z1323 82)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3200 u61 61),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1984 u55 55),(R u63 Z3272 63),(R u1 Z205 1)⟩,⟨(R u16 Z779 16),(R Z2325 u105 105),Z3774,(R u16 Z779 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3951,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u91 Z1424 91),(R Z2909 u128 128),Z4139,(R u91 Z1424 91)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2033,Z3489,(R (R Z352 u67 67) u69 69)⟩,⟨(R u16 Z795 16),Z2365,Z3858,(R u16 Z795 16)⟩,⟨Z1192,(R (R Z2699 u100 100) u114 114),Z3977,Z1192⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3004,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z557 91),Z2203,Z3595,(R u91 Z557 91)⟩,⟨Z970,(R u127 Z2414 127),Z3896,Z970⟩,⟨Z1225,Z2768,(R u97 Z4082 97),Z1225⟩,⟨Z1546,(R (R Z3120 u123 123) u128 128),Z1546,Z1546⟩⟩,⟨⟨Z707,Z2256,Z3697,Z707⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2463,Z3925,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R u82 Z1332 82),(R u127 Z2850 127),Z4114,(R u82 Z1332 82)⟩,⟨Z1754,(R Z3225 u128 128),Z1754,Z1754⟩⟩⟩,⟨⟨⟨Z308,(R (R Z2010 u99 99) u101 101),Z3325,Z308⟩,⟨(R u16 Z783 16),Z2331,Z3803,(R u16 Z783 16)⟩,⟨(R Z1177 u95 95),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3957,(R Z1177 u95 95)⟩,⟨(R u91 Z1428 91),(R (R u121 (R (R Z2959 u105 105) u113 113) 121) u123 123),Z4156,(R u91 Z1428 91)⟩⟩,⟨⟨(R Z403 u80 80),Z2057,Z3505,(R Z403 u80 80)⟩,⟨(R u18 Z891 18),(R (R Z2381 u102 102) u106 106),Z3868,(R u18 Z891 18)⟩,⟨Z1210,(R (R Z2726 u55 55) u61 61),(R u97 Z4021 97),Z1210⟩,⟨(R u29 Z1502 29),(R u63 Z3035 63),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨(R Z616 u80 80),Z2223,Z3619,(R Z616 u80 80)⟩,⟨(R u82 Z998 82),(R u127 Z2422 127),(R u97 Z3905 97),(R u82 Z998 82)⟩,⟨Z1231,Z2794,(R u97 Z4094 97),Z1231⟩,⟨(R u16 Z1618 16),(R u127 Z3153 127),(R u16 Z1618 16),(R u16 Z1618 16)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z2271 u100 100) u106 106),Z3735,(R Z720 u80 80)⟩,⟨(R u18 Z1094 18),(R (R Z2484 u80 80) u128 128),Z3930,(R u18 Z1094 18)⟩,⟨(R u91 Z1381 91),Z2872,Z4120,(R u91 Z1381 91)⟩,⟨(R u34 Z1811 34),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨Z318,Z2016,Z3335,Z318⟩,⟨(R u16 Z787 16),Z2337,Z3826,(R u16 Z787 16)⟩,⟨Z1182,Z2665,Z3966,Z1182⟩,⟨Z1433,(R (R u121 (R (R Z2964 u105 105) u113 113) 121) u123 123),Z4161,Z1433⟩⟩,⟨⟨Z497,(R (R Z2089 u33 33) u57 57),Z3540,Z497⟩,⟨(R u82 Z910 82),(R u63 Z2390 63),Z3880,(R u82 Z910 82)⟩,⟨Z1214,(R (R Z2749 u101 101) u113 113),Z4033,Z1214⟩,⟨(R u29 Z1509 29),Z3092,(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨Z622,Z2230,Z3641,Z622⟩,⟨(R u82 Z1008 82),(R u127 Z2428 127),Z3909,(R u82 Z1008 82)⟩,⟨(R u18 Z1293 18),(R u127 Z2834 127),Z4103,(R u18 Z1293 18)⟩,⟨Z1643,Z3177,Z1643,Z1643⟩⟩,⟨⟨(R u16 Z729 16),Z2294,Z3758,(R u16 Z729 16)⟩,⟨(R u82 Z1109 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),Z3936,(R u82 Z1109 82)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2883 u55 55),Z4127,(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R Z1877 u33 33),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z1979 u55 55),(R u63 Z3269 63),(R u1 Z103 1)⟩,⟨(R (R Z774 u80 80) u95 95),Z2312,Z3764,(R (R Z774 u80 80) u95 95)⟩,⟨(R u82 Z1121 82),Z2610,(R u97 Z3948 97),(R u82 Z1121 82)⟩,⟨Z1413,Z2904,Z4135,Z1413⟩⟩,⟨⟨Z346,Z2027,Z3464,Z346⟩,⟨(R u16 Z792 16),Z2349,Z3832,(R u16 Z792 16)⟩,⟨Z1189,Z2691,Z3972,Z1189⟩,⟨Z1440,(R u121 Z2992 121),Z1440,Z1440⟩⟩,⟨⟨Z530,Z2193,Z3589,Z530⟩,⟨(R u91 Z952 91),(R u63 Z2399 63),Z3885,(R u91 Z952 91)⟩,⟨Z1222,Z2755,Z4077,Z1222⟩,⟨Z1541,Z3112,Z1541,Z1541⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z2242,Z3684,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨Z1053,(R u16 Z2450 16),Z3917,Z1053⟩,⟨(R u82 Z1325 82),(R u127 Z2846 127),Z4110,(R u82 Z1325 82)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3201 u61 61),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2005 u99 99) u101 101),(R u63 Z3273 63),(R u1 Z213 1)⟩,⟨(R u16 Z780 16),(R (R Z2328 u101 101) u105 105),Z3787,(R u16 Z780 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u113 113) u123 123),Z3952,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u91 Z1425 91),(R Z2910 u128 128),Z4140,(R u91 Z1425 91)⟩⟩,⟨⟨(R u16 Z362 16),Z2045,Z3495,(R u16 Z362 16)⟩,⟨(R u16 Z796 16),Z2371,Z3860,(R u16 Z796 16)⟩,⟨Z1197,Z2700,Z3979,Z1197⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z3017 u106 106) u114 114),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3596,(R u16 Z571 16)⟩,⟨(R u18 Z971 18),(R u127 Z2416 127),Z3897,(R u18 Z971 18)⟩,⟨Z1226,Z2781,(R u97 Z4084 97),Z1226⟩,⟨(R Z1548 u93 93),(R (R Z3122 u123 123) u128 128),(R Z1548 u93 93),(R Z1548 u93 93)⟩⟩,⟨⟨Z715,Z2259,Z3719,Z715⟩,⟨Z1076,Z2466,(R u97 Z3927 97),Z1076⟩,⟨(R u91 Z1369 91),(R u127 Z2852 127),Z4115,(R u91 Z1369 91)⟩,⟨Z1763,(R Z3226 u128 128),Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z309,Z2011,Z3327,Z309⟩,⟨(R u16 Z784 16),Z2332,Z3806,(R u16 Z784 16)⟩,⟨(R Z1179 u95 95),Z2647,Z3959,(R Z1179 u95 95)⟩,⟨(R u91 Z1429 91),(R (R u121 (R Z2960 u113 113) 121) u123 123),Z4157,(R u91 Z1429 91)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2060 u100 100) u102 102),Z3506,(R Z405 u80 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2382,Z3873,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1211,Z2730,Z4025,Z1211⟩,⟨(R u29 Z1503 29),Z3071,(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨(R Z617 u80 80),Z2224,Z3632,(R Z617 u80 80)⟩,⟨(R u82 Z999 82),(R u127 Z2424 127),Z3906,(R u82 Z999 82)⟩,⟨Z1235,(R (R Z2802 u102 102) u114 114),(R u97 Z4096 97),Z1235⟩,⟨(R u16 Z1620 16),(R u127 (R u121 Z3161 121) 127),(R u16 Z1620 16),(R u16 Z1620 16)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z2273 u100 100) u106 106),Z3738,(R Z721 u80 80)⟩,⟨(R u82 Z1103 82),(R (R Z2485 u80 80) u128 128),Z3931,(R u82 Z1103 82)⟩,⟨(R (R u91 Z1388 91) u95 95),Z2875,Z4122,(R (R u91 Z1388 91) u95 95)⟩,⟨Z1854,(R u127 Z3254 127),Z1854,Z1854⟩⟩⟩,⟨⟨⟨Z320,Z2019,Z3337,Z320⟩,⟨(R u16 Z788 16),Z2339,Z3827,(R u16 Z788 16)⟩,⟨Z1184,(R Z2671 u50 50),(R u97 Z3968 97),Z1184⟩,⟨Z1436,Z2965,Z4163,Z1436⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z2172,Z3542,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2392 63),Z3881,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1215,(R Z2750 u101 101),(R u97 Z4066 97),Z1215⟩,⟨(R u29 Z1510 29),Z3093,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u29 Z628 29),Z2231,Z3642,(R u29 Z628 29)⟩,⟨(R u82 Z1009 82),Z2430,Z3912,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R u127 Z2837 127),Z4104,(R u18 Z1297 18)⟩,⟨(R (R Z1653 u80 80) u95 95),Z3194,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R Z750 u31 31),(R Z2297 u61 61),Z3759,(R Z750 u31 31)⟩,⟨(R u82 Z1113 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57),Z3938,(R u82 Z1113 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2884 u55 55),Z4128,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u34 Z1906 34),(R u63 Z3265 63),(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
