import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482797626) (lf 90119) (lf 90119)) (lf 129205167038635) (lf 62128917192721) (lf 3293467)) (node (node (lf 1466517) (lf 917600) (lf 1466517) (lf 1466517)) (lf 16308936883) (lf 14564384981) (lf 3162443)) (node (lf 50031738707979) (lf 1548349) (lf 7047274595) (lf 3277175)) (node (lf 88521357598865) (lf 14564270279) (lf 7718330419) (lf 10469900316))) (node (node (node (lf 110511187435657) (lf 786496) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 16309199059) (lf 3162407)) (node (node (lf 117108525703317) (lf 15436054630) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 990912328639266970) (lf 3539287)) (node (lf 121508719730843) (lf 35738222010417) (lf 1908841) (lf 100065222246416)) (node (lf 1876137) (lf 129206509478091) (lf 1103514964915290292) (lf 128653464518686))) (node (node (node (lf 1171471) (lf 1015875) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 14832804051) (lf 3277107)) (node (lf 118208171548823) (lf 101167352135846) (lf 121510733455517) (lf 3539297)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 130307900334283) (lf 10200834072)) (node (lf 126456052383911) (lf 14832738507) (lf 15638143161) (lf 16241279011))) (node (node (node (lf 113261375783055) (lf 128657222615126) (lf 113261375783055) (lf 113261375783055)) (lf 97318524526737) (lf 119311441748167) (lf 3440961)) (node (lf 119309428072601) (lf 12416622745) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 35736342749209) (lf 127008023060679) (lf 110016382146554406048989228) (lf 10201563160)) (node (lf 15637815465) (lf 1504245711217672206) (lf 3514795) (lf 11677958190)))) (node (node (node (node (lf 1006706695) (lf 12483035194) (lf 1006706695) (lf 1006706695)) (lf 128655344107691) (lf 114912791199944) (lf 3522845)) (node (node (lf 1728663) (lf 15436914790) (lf 1728663) (lf 1728663)) (lf 16308986035) (lf 14564384921) (lf 3342667)) (node (lf 120407194837147) (lf 68723839311931) (lf 6913024071) (lf 3219847)) (node (lf 88521290481808) (lf 15638143177) (lf 134706483585203) (lf 95668115193886))) (node (node (node (lf 5033271307) (lf 917568) (lf 5033271307) (lf 5033271307)) (lf 15906250925) (lf 16309248211) (lf 3162411)) (node (node (lf 30238650343447) (lf 16241279088) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 1810525) (lf 3359067)) (node (lf 121506572181645) (lf 1441187618913452064) (lf 13282128667113555558440) (lf 113259361976336)) (node (lf 125356406571176) (lf 128656686547147) (lf 843863) (lf 11677319203))) (node (node (node (lf 25840603750411) (lf 13825253454) (lf 25840603750411) (lf 25840603750411)) (lf 96768768655502) (lf 16443449557) (lf 3522871)) (node (lf 14429905047) (lf 1515577) (lf 121510666272924) (lf 3342691)) (node (lf 720663361889681550) (lf 1876173) (lf 129758144512170) (lf 10201071640)) (node (lf 7046766631) (lf 15906513101) (lf 1711436585663037500) (lf 11677466670))) (node (node (node (lf 82209907429036952849072140) (lf 14630518874) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318323159184) (lf 118761685926086) (lf 3547567)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 133056343867619) (lf 3408241)) (node (lf 53330676293663) (lf 126458200129735) (lf 62129722499121) (lf 100066027552796)) (node (lf 32438747504683) (lf 114363102445710) (lf 3211529) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 50033618231379) (lf 3490079)) (node (node (lf 945853788618670228) (lf 1876080) (lf 945853788618670228) (lf 945853788618670228)) (lf 7852171315) (lf 51133398212635) (lf 3490127)) (node (lf 12550660251) (lf 68723839311925) (lf 128108608643271) (lf 3473789)) (node (lf 417827) (lf 58829174317131) (lf 134156727763122) (lf 10603749406))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 5704933397) (lf 3326251)) (node (lf 30238650327047) (lf 3825655847) (lf 53332555816989) (lf 3539291)) (node (lf 8117414157133615939732) (lf 614467) (lf 1925227) (lf 9664503824)) (node (lf 56628540203047) (lf 5436448843) (lf 2007273) (lf 548899))) (node (node (node (lf 43433863667727) (lf 13825343566) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 1761367) (lf 3473723)) (node (lf 48932092846103) (lf 35737953542169) (lf 1585320401323098192) (lf 3309929)) (node (lf 87971601760398) (lf 56630151028807) (lf 1941613) (lf 119856968712216)) (node (lf 7046897705) (lf 15906480269) (lf 3187075) (lf 119858445107246))) (node (node (node (lf 6493974569610265067656) (lf 128657491050586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878470707) (lf 118211594469526) (lf 3260741)) (node (lf 17044376608779) (lf 103916399648923) (lf 860261) (lf 3506545)) (node (lf 53328528777233) (lf 4899528713) (lf 1657386792527724592) (lf 113260167282716)) (node (lf 58827831894059) (lf 62127843434573) (lf 3522833) (lf 12214640694)))) (node (node (node (node (lf 40133852209159) (lf 548928) (lf 40133852209159) (lf 40133852209159)) (lf 7315365933) (lf 120410953392339) (lf 3227941)) (node (node (lf 10537345173) (lf 1876092) (lf 10537345173) (lf 10537345173)) (lf 4094074901) (lf 1558296054712582170) (lf 3277139)) (node (lf 1286173) (lf 103916399665309) (lf 127558852821190) (lf 83572547584016)) (node (lf 434217) (lf 99739700883462732043010058) (lf 68727329415221) (lf 10603986974))) (node (node (node (lf 9887797121271134789642) (lf 15435874371) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899417126) (lf 7852499029) (lf 3506479)) (node (lf 10671562903) (lf 3691307031) (lf 53332555767837) (lf 3440993)) (node (lf 1302559) (lf 630851) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 127005875314855) (lf 7315529805) (lf 16443449529) (lf 786467))) (node (node (node (lf 113811198713999) (lf 14362083414) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 5839151175) (lf 3326269)) (node (lf 84628054252200188107210772) (lf 12416639157) (lf 12986944727638820388896) (lf 3457387)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 68726792478797) (lf 126454038577176)) (node (lf 11342766217) (lf 43435743043599) (lf 3293443) (lf 126455514972206))) (node (node (node (lf 7674638256168252850312) (lf 827488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 53332287348761) (lf 3211591)) (node (lf 50031738724379) (lf 103366643826858) (lf 1908965) (lf 3342709)) (node (lf 53330676293657) (lf 5973286921) (lf 7852679251) (lf 10469810204)) (node (lf 90068884478223274941366282) (lf 53331750412305) (lf 3211543) (lf 12214730806))))) (node (node (node (node (node (lf 286727) (lf 113262180548666) (lf 286727) (lf 286727)) (lf 129205167055019) (lf 101553310987325458780586000) (lf 3375389)) (node (node (lf 1728661) (lf 16241279072) (lf 1728661) (lf 1728661)) (lf 12550856883) (lf 119311441764505) (lf 3195211)) (node (lf 10404369013426366930954) (lf 35738222026805) (lf 57731273482279) (lf 3342711)) (node (lf 88521223381137) (lf 15638012103) (lf 7718199347) (lf 133051376877596))) (node (node (node (lf 109962438246537) (lf 1876032) (lf 109962438246537) (lf 109962438246537)) (lf 15906218155) (lf 133605361377491) (lf 3211559)) (node (node (lf 954862087519273109) (lf 15704391786) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685090997) (lf 120960977617050) (lf 3178841)) (node (lf 103914654638229) (lf 35738221944865) (lf 62129454243913) (lf 102264245534736)) (node (lf 1482925) (lf 129207314784459) (lf 942183) (lf 10604118046))) (node (node (node (lf 25840603766799) (lf 117661569302606) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 16443416787) (lf 3309875)) (node (lf 118209782161559) (lf 101167352135830) (lf 121510733389981) (lf 3162467)) (node (lf 1288047087694561294) (lf 1679561) (lf 130307900334251) (lf 95667712540696)) (node (lf 1384489) (lf 15906480331) (lf 134155989614776) (lf 1015843))) (node (node (node (lf 113261375897743) (lf 14362214486) (lf 113261375897743) (lf 113261375897743)) (lf 97318524493969) (lf 119311441748119) (lf 3473729)) (node (lf 6789122479188201341064) (lf 12416524441) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 53328528793625) (lf 127008023109831) (lf 110016824868412175078228012) (lf 86871887822876)) (node (lf 15637749897) (lf 113813078204559) (lf 3547567) (lf 102266795671606)))) (node (node (node (node (lf 4764803079) (lf 12483076154) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 114912791199888) (lf 3359007)) (node (node (lf 1466523) (lf 15704342629) (lf 1466523) (lf 1466523)) (lf 1482805) (lf 14564368537) (lf 3359055)) (node (lf 12550643867) (lf 68723570860085) (lf 6913024039) (lf 3375485)) (node (lf 88521156264080) (lf 15638012041) (lf 133605898215603) (lf 100066161770526))) (node (node (node (lf 1812062219) (lf 16241279040) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 5973385299) (lf 3195179)) (node (node (lf 47830836387863) (lf 1015920) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3391835)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 15638257865) (lf 117657408552976)) (node (lf 1368103) (lf 128657491853515) (lf 843831) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 15369617486) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 14564368533) (lf 3211577)) (node (lf 118209782210711) (lf 35737953558581) (lf 121510263619740) (lf 3359079)) (node (lf 720663361889681550) (lf 125358554317000) (lf 1062978719843958954) (lf 10201096216)) (node (lf 3825606697) (lf 14027432077) (lf 1711436585662906428) (lf 11677491246))) (node (node (node (lf 82209907429036952849072136) (lf 14630559834) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 118761685926038) (lf 3178821)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 133056612303075) (lf 3441009)) (node (lf 35736342732825) (lf 1646665) (lf 62129454063665) (lf 102265050841116)) (node (lf 58827026571307) (lf 113813011087502) (lf 3195149) (lf 117659958689846)))) (node (node (node (node (lf 2617434119) (lf 12483166266) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 63228026200147) (lf 3522847)) (node (node (lf 46732801155093) (lf 16241279077) (lf 46732801155093) (lf 46732801155093)) (lf 4094107701) (lf 50033349713947) (lf 3539279)) (node (lf 14698143899) (lf 68723839311917) (lf 128108608643239) (lf 3506557)) (node (lf 811043) (lf 58829979639883) (lf 133605831098546) (lf 113260301500446))) (node (node (node (lf 5033385995) (lf 14630469699) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 6241853525) (lf 3359023)) (node (lf 47830836371463) (lf 3825655831) (lf 68725718605909) (lf 3318163)) (node (lf 8117414157133615939724) (lf 680003) (lf 59930565173291) (lf 126453501706256)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 2007257) (lf 13825064995))) (node (node (node (lf 81605370723237347941498886) (lf 133054732320846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622097) (lf 5973401683) (lf 3506491)) (node (lf 48932092846101) (lf 35737953443865) (lf 1585320401323098144) (lf 3342697)) (node (lf 87421510402190) (lf 43435608825863) (lf 68727060930667) (lf 10201333784)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 3195139) (lf 11677728814))) (node (node (node (lf 7674566190327676371080) (lf 14630649946) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289920813158069854242) (lf 1777753) (lf 3293509)) (node (lf 32437673631771) (lf 103916399583387) (lf 893029) (lf 3539313)) (node (lf 53330676293661) (lf 5973352521) (lf 1657386792259289136) (lf 117658213859356)) (node (lf 58827026554891) (lf 53331750412361) (lf 3277077) (lf 15369420854)))) (node (node (node (node (lf 9740205152083120300038) (lf 13825065024) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234829) (lf 133605092925651) (lf 3260709)) (node (node (lf 12147957909) (lf 128658296356966) (lf 12147957909) (lf 12147957909)) (lf 7852236853) (lf 1558295504352788506) (lf 3342675)) (node (lf 51131384569883) (lf 103916399599773) (lf 127558852821158) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 99740291179273090748661770) (lf 13724904574675183108148) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 15704342595) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 6241820693) (lf 3522863)) (node (lf 12282175639) (lf 11437233557518980268054) (lf 68725987057741) (lf 3473761)) (node (lf 18144022454287) (lf 696387) (lf 1630362445917470762) (lf 9664692240)) (node (lf 127005875364007) (lf 5436448781) (lf 1908953) (lf 15435874339))) (node (node (node (lf 113811198828687) (lf 14362124374) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 5839151127) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 1859683) (lf 3506539)) (node (lf 35736342749213) (lf 98531217821732469624815622) (lf 68726792478765) (lf 128653061865496)) (node (lf 15637749927) (lf 1504246261309063238) (lf 3326211) (lf 128654538260526))) (node (node (node (lf 7674638256168252833928) (lf 1876064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 53332287332377) (lf 3260743)) (node (lf 32437673615371) (lf 103366643826842) (lf 1941733) (lf 3162487)) (node (lf 53330676293649) (lf 7047028745) (lf 7852679219) (lf 15369207836)) (node (lf 90068884532266470469812234) (lf 62127843434513) (lf 3424537) (lf 133053121708086))))) (node (node (node (node (node (lf 548871) (lf 117660227125306) (lf 548871) (lf 548871)) (lf 102266259734699) (lf 114912858316945) (lf 3391773)) (node (node (lf 1269911) (lf 1015904) (lf 1269911) (lf 1269911)) (lf 133603213631667) (lf 14564384969) (lf 3244363)) (node (lf 10671595675) (lf 35738222026797) (lf 7047274567) (lf 3449251)) (node (lf 88521290514584) (lf 13490512009) (lf 134706483716307) (lf 10469998620))) (node (node (node (lf 109962438312073) (lf 15435874368) (lf 109962438312073) (lf 109962438312073)) (lf 12685025453) (lf 14698602707) (lf 3309863)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 120960977551514) (lf 3211609)) (node (lf 103914654638221) (lf 35737953509409) (lf 62129454243881) (lf 9664200720)) (node (lf 1876141) (lf 129207314800843) (lf 942167) (lf 133051511095326))) (node (node (node (lf 43432789811215) (lf 119860592590926) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 14295916693) (lf 3326259)) (node (lf 12282224791) (lf 101167352037526) (lf 121510666338508) (lf 3195235)) (node (lf 88521357615247) (lf 1745097) (lf 129207851638955) (lf 100065759117336)) (node (lf 3288670247) (lf 13758980237) (lf 68726792364093) (lf 100067235512366))) (node (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 97318457409680) (lf 119311441649815) (lf 3506497)) (node (lf 7969714099905612644488) (lf 1531963) (lf 133606435250403) (lf 3285391)) (node (lf 35736342749201) (lf 117661570236615) (lf 130307900154029) (lf 10469269532)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 3383707) (lf 12214337590)))) (node (node (node (node (lf 1543626759) (lf 15369453626) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 114912791167120) (lf 3408159)) (node (node (lf 1728667) (lf 15705350250) (lf 1728667) (lf 1728667)) (lf 3825639475) (lf 977398781112287384) (lf 3408207)) (node (lf 14698127515) (lf 68723570860077) (lf 6912794663) (lf 3391869)) (node (lf 319523) (lf 1663051) (lf 134156727894226) (lf 102265185058846))) (node (node (node (lf 2885804043) (lf 1015872) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 6241820755) (lf 3244331)) (node (node (lf 47830433718279) (lf 16241361010) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 53332555817037) (lf 3473755)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 15638257833) (lf 119856431841296)) (node (lf 30239724216359) (lf 128657491869899) (lf 712759) (lf 12482723875))) (node (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 16443482325) (lf 3359035)) (node (lf 963870386419859607) (lf 35737953558569) (lf 53332555800657) (lf 3178857)) (node (lf 87971601793174) (lf 1630279) (lf 129758144315562) (lf 113259898847256)) (node (lf 3288670217) (lf 15906611405) (lf 1711436585126035516) (lf 113261375242286))) (node (node (node (lf 82209907429036952849055752) (lf 15369715802) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32439284441139) (lf 972895731106496662) (lf 3195205)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1876069) (lf 3457393)) (node (lf 53328528777241) (lf 5973286983) (lf 1657386792527921232) (lf 10469507100)) (node (lf 58827831877675) (lf 1712209) (lf 3244303) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 63228026216531) (lf 3178789)) (node (node (lf 1243039680132481045) (lf 16242221170) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 3825639445) (lf 1558296054712647754) (lf 3342673)) (node (lf 120409073901723) (lf 68723839311901) (lf 128108608413863) (lf 3539325)) (node (lf 434211) (lf 50033081278475) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 5033517067) (lf 786499) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 7852466261) (lf 3408175)) (node (lf 47832447049751) (lf 3691405351) (lf 68725718605853) (lf 3375457)) (node (lf 8117414155484147122316) (lf 811075) (lf 59930564976683) (lf 128652524994576)) (node (lf 100617059377319) (lf 7315497035) (lf 2007225) (lf 14362001443))) (node (node (node (lf 96217938927759) (lf 13825441870) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 5973401671) (lf 3522875)) (node (lf 84626873552489231146975240) (lf 11511025036863824265240) (lf 1585320401323032608) (lf 3359083)) (node (lf 1318945) (lf 56630687948871) (lf 62129722712141) (lf 10201374744)) (node (lf 11879653543) (lf 1695823) (lf 3227907) (lf 11677769774))) (node (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289920815357093109794) (lf 53332287348821) (lf 3342661)) (node (lf 50029859676187) (lf 102816351084699) (lf 958565) (lf 3277173)) (node (lf 35736342700049) (lf 7047094345) (lf 1990771) (lf 119857237147676)) (node (lf 58827831861259) (lf 62127843434569) (lf 3326229) (lf 126456051843126)))) (node (node (node (node (lf 9740205152083657170950) (lf 14362001472) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 14430150867) (lf 3309861)) (node (node (lf 14295441557) (lf 15435956326) (lf 14295441557) (lf 14295441557)) (lf 12416622771) (lf 121510733439179) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 127558852591782) (lf 86871082516496)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 16443662549) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 917571) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 7852433429) (lf 3211569)) (node (lf 14429659287) (lf 101717107957911) (lf 53332555702301) (lf 3490145)) (node (lf 17044242358287) (lf 630857) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 100067236446375) (lf 7315628109) (lf 1908921) (lf 15704342563))) (node (node (node (lf 95668115996815) (lf 15369683030) (lf 95668115996815) (lf 95668115996815)) (lf 62126769446929) (lf 5839052823) (lf 3375425)) (node (lf 84628054252200188107194376) (lf 12416639145) (lf 63229100089443) (lf 3539307)) (node (lf 53328528793629) (lf 118211393167559) (lf 68727060930637) (lf 10201464856)) (node (lf 12416589993) (lf 1504246261309063182) (lf 3350935) (lf 11677859886))) (node (node (node (lf 1237141) (lf 15435874400) (lf 1237141) (lf 1237141)) (lf 12550840499) (lf 53332287234073) (lf 3342663)) (node (lf 50029859659787) (lf 103366643761306) (lf 2007269) (lf 3211639)) (node (lf 88521357631641) (lf 99135754527527676485877768) (lf 64329148424243) (lf 126454307012636)) (node (lf 102816082665643) (lf 62128917192781) (lf 3522841) (lf 12214829110))))) (node (node (node (node (node (lf 1161964990027087878) (lf 119859250413626) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 128654538801323) (lf 114912858284177) (lf 3490077)) (node (node (lf 1466519) (lf 15435874405) (lf 1466519) (lf 1466519)) (lf 16308953267) (lf 119311441666201) (lf 3293515)) (node (lf 102815008792731) (lf 35738222026781) (lf 7047274535) (lf 3187075)) (node (lf 88521290514576) (lf 14564335817) (lf 134706483716275) (lf 10603487262))) (node (node (node (lf 1006739467) (lf 15704342592) (lf 1006739467) (lf 1006739467)) (lf 11879686285) (lf 16309215443) (lf 3326247)) (node (node (lf 17044108140551) (lf 15704490090) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 120410617757850) (lf 3277145)) (node (lf 121508719763613) (lf 1441187618913452080) (lf 62129453998121) (lf 9664225296)) (node (lf 1876149) (lf 119860593524939) (lf 942135) (lf 10604216350))) (node (node (node (lf 43433863553039) (lf 13825212494) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 14832836821) (lf 3359031)) (node (lf 14429708439) (lf 100617260679318) (lf 121510666338460) (lf 3309923)) (node (lf 87421577519247) (lf 1745101) (lf 129758144512202) (lf 102264782405656)) (node (lf 3825541159) (lf 14832771277) (lf 1711436585663037532) (lf 102266258800686))) (node (node (node (lf 26940249612303) (lf 14362312790) (lf 26940249612303) (lf 26940249612303)) (lf 97318457376912) (lf 118211661586583) (lf 3522881)) (node (lf 7969822190145161576596) (lf 33539064422427) (lf 128658297356515) (lf 3375473)) (node (lf 53328528793617) (lf 126457663258823) (lf 130307430383788) (lf 95667980976156)) (node (lf 1400875) (lf 114363102478478) (lf 3424519) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 1728595) (lf 3473695)) (node (node (lf 1728691) (lf 917605) (lf 1728691) (lf 1728691)) (lf 4094074931) (lf 1794139) (lf 3457359)) (node (lf 120409073885339) (lf 68723570860061) (lf 13208337187768711561254) (lf 3416479)) (node (lf 352291) (lf 50033081294923) (lf 134156727894194) (lf 10603724830))) (node (node (node (lf 5033287691) (lf 13825065027) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 7852433491) (lf 3309867)) (node (lf 47832447000599) (lf 3825655859) (lf 68725987057755) (lf 3490139)) (node (lf 8117288054694580748428) (lf 581699) (lf 1049465172316979368) (lf 9664462864)) (node (lf 56628003282983) (lf 1679437) (lf 1684408939645157430) (lf 524323))) (node (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3391803)) (node (lf 1253401) (lf 35737953558553) (lf 53332555735073) (lf 3211625)) (node (lf 87971601793166) (lf 47834058006599) (lf 129207784521898) (lf 117657945423896)) (node (lf 7046832169) (lf 14832738445) (lf 3162371) (lf 117659421818926))) (node (node (node (lf 88520417992841) (lf 126458467762266) (lf 88520417992841) (lf 88520417992841)) (lf 63225878454323) (lf 118761685827734) (lf 3227973)) (node (lf 1269787) (lf 1414162721943142426) (lf 827491) (lf 3482023)) (node (lf 35736342732817) (lf 7047028807) (lf 1657386792527921200) (lf 10469531676)) (node (lf 32438747488267) (lf 53331750412365) (lf 3457297) (lf 12214599734)))) (node (node (node (node (lf 79187223900077411688054791) (lf 12483264570) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315267629) (lf 12470512451469814947906) (lf 3195173)) (node (node (lf 1243039680132513813) (lf 1015909) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 7852204085) (lf 1558296054712647706) (lf 3162451)) (node (lf 14698373275) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3383707)) (node (lf 368681) (lf 58829174300683) (lf 68727329415253) (lf 119857371365406))) (node (node (node (lf 1155085) (lf 1876035) (lf 1155085) (lf 1155085)) (lf 26941189316623) (lf 5973385237) (lf 3457327)) (node (lf 10256777044238889312262) (lf 3691405335) (lf 68725987057749) (lf 3408225)) (node (lf 8117414157133615890572) (lf 598083) (lf 58830516477995) (lf 9664593936)) (node (lf 127005338443943) (lf 6241787981) (lf 16443580601) (lf 14630469667))) (node (node (node (lf 113810124972175) (lf 119861129461846) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 5973401623) (lf 3277117)) (node (lf 84628054144109948558278664) (lf 101717107974297) (lf 1585320401054597152) (lf 3391851)) (node (lf 18144022470681) (lf 47834057990151) (lf 62129722712109) (lf 15369175064)) (node (lf 12416524455) (lf 44535523139599) (lf 3260675) (lf 15369355310))) (node (node (node (lf 7674638256168252850316) (lf 14630748250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 53332287348809) (lf 3162439)) (node (lf 32437539397643) (lf 846779546229620890) (lf 1876195) (lf 3309941)) (node (lf 53328528744465) (lf 7047159881) (lf 7852679267) (lf 10469769244)) (node (lf 90067113590792198824411146) (lf 62128917192783) (lf 3162391) (lf 128655075131446)))) (node (node (node (node (lf 92919001391241) (lf 14630469696) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133605361361107) (lf 3326245)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 120960977617098) (lf 3473751)) (node (lf 85837127663781805736280076) (lf 103915929829532) (lf 127008761233574) (lf 95667175669776)) (node (lf 1482921) (lf 120410416455883) (lf 16443662517) (lf 126454441230366))) (node (node (node (lf 112161730035853) (lf 16241279043) (lf 112161730035853) (lf 112161730035853)) (lf 1360112928808026126) (lf 14564368595) (lf 3162419)) (node (lf 100615985504407) (lf 101717107859607) (lf 68725987057693) (lf 3514795)) (node (lf 1288047087694594070) (lf 696393) (lf 1630361895557480490) (lf 86871619387416)) (node (lf 126455515512999) (lf 14027432139) (lf 1777849) (lf 917539))) (node (node (node (lf 113260302041231) (lf 126458199326806) (lf 113260302041231) (lf 113260302041231)) (lf 91882494582086001678942224) (lf 12617969311018801217558) (lf 3408193)) (node (lf 119307817394325) (lf 12416639129) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 18144022437905) (lf 127007486189767) (lf 68727060930605) (lf 133051108442136)) (node (lf 11879653513) (lf 1504246261309030414) (lf 3482023) (lf 133052584837166))) (node (node (node (lf 1269909) (lf 15704342624) (lf 1269909) (lf 1269909)) (lf 133603213615283) (lf 12691760790363645214744) (lf 3424585)) (node (lf 50031738740763) (lf 102816283967642) (lf 1892455) (lf 3252619)) (node (lf 88521357631633) (lf 14027399367) (lf 7718330451) (lf 128653330300956)) (node (lf 129204361732267) (lf 62128917192777) (lf 3277083) (lf 12482773050))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a457c42308d1 0x9743e448b189e6 0x95439248b384ae 0xf6a459c8b30e3e) (w 0xe1c1a548b587ee 0xfac1bf83e6916f 0x22ee021823a9173 0x182a365c7170d95)) (q (w 0x22f632e860b8e2e 0x1c5c32e48bf827e 0x230e45e832a9183 0xbea462c0ff027d) (w 0x10141f348c7810a 0x199a465c0591193 0x233e19688cd8bc6 0x184419685e10cc9))) (q (q (w 0x234e07f880891a3 0xd2a46ac4e50a31 0x1c5c31948d7890e 0x236e0b484d691b3) (w 0x237643780ff101d 0x50c46fc60b0d69 0x193638b864c91c3 0x238e44e84010e65)) (q (w 0x23963d184010e39 0x66c33986b30c39 0xb0a474c34111cf 0x230431948eb83ae) (w 0x23be1d2849e91db 0x22da478c2c90585 0x23d61f488f3877e 0xd2a47bc7170dcd)))) (q (q (q (w 0xb0a47cc405080e 0x23f605d88fb850e 0x23fe1f588b906d1 0x1b7a309c5e30c25) (w 0xd042b1866f0dfe 0x2406101824a8ac7 0xbf20d8c1b10471 0xa14161490383ce)) (q (w 0x127c2c28546920b 0x242646c86e6920f 0x1e02485c2550659 0x183a486c8730962) (w 0x1e02487c6370dde 0x2140a74911860e 0x294161491382a2 0x245e2d4880e922b))) (q (q (w 0x2466200817709ad 0x50248dc1130945 0x247e0b4891d81fe 0x8ea47ac8f507d5) (w 0x594397492183e2 0x1c1c31f492382d2 0x18fe0cd82730c2a 0xc9a492c0cb02a5)) (q (w 0xe1c23749278612 0x243c0a0438786fe 0x58c05481429253 0x24b6326865c9257) (w 0x1dd43b883a50efd 0x177c31b823c925f 0x23ca498c1430c1e 0x6ec28d443f887e))))) (q (q (q (q (w 0xcac45e81429267 0x1c3438786b6926b 0x53249cc4d5126f 0x24ee3c487cf0182) (w 0x1fa249ec05b029d 0x1c2a49fc7c500b6 0x16b43f249418bca 0x1ff42d688669287)) (q (w 0x251e35f86bc928b 0x252e26a89498cca 0x1bbc347494d8656 0x253e2d687728d1f) (w 0x18cc11e49518ed2 0xcac319c65d0bca 0x179434583de92a7 0x255e26a89558d6a))) (q (q (w 0x18e4348c6bf0d21 0x256e11e83df12b3 0x197a4aec8df09a9 0xcaa4afc70d0e1e) (w 0x258635e85e10cca 0x1ad44b1c7170d51 0x259e2f0865292cb 0x18344b4c70f0c9d)) (q (w 0x259e4b386ae92d7 0x25b6085810d100d 0x1fb24b7c9630e15 0x186a4b8c8570b5a) (w 0x2540cd85f30dca 0x25ce1b183e4812b 0x235a4bac5a50f29 0x16c42248d78906)))) (q (q (q (w 0x177c31b49778fa2 0x191e38b86468c6f 0x1a724bcc26b05d5 0x178c379469d8e2e) (w 0x199e333897b8ae6 0x1e524a1c9431039 0x18ea4bec78b0b5a 0x6ec163497f8bc6)) (q (w 0x260e34e86b49303 0x18424c2c70f0e19 0x1c2430b45e18bc2 0x54a308c19b0c96) (w 0x1224235464b80b6 0x262616f82c2930f 0x21740d4498b817e 0x263e3358340931b))) (q (q (w 0x187a4c8c8990351 0x239a2eec19b0bba 0xbe230fc341052a 0x7f4473c2fd0116) (w 0x265605c814c9327 0x13f42c749978222 0x1ad24cdc4f71333 0x267e11e899d91b2)) (q (w 0x15324d0c42508d5 0xa0c16149a38406 0x20742d2882a934b 0x26a62d687ee934f) (w 0x15224a0c9410d15 0x44c0a649ab89ca 0x26be38b868a935b 0x1c3c35549b18d6a)))))) (q (q (q (q (q (w 0x26d627285929367 0x183a4dbc35d07d1 0x50c1ef89b98d1e 0x26f60dd851c9377) (w 0x1e124dfc1bb0495 0x20524e0c309060e 0x1f824e1c783060e 0x50a4e2c767062a)) (q (w 0x184416a49c791a2 0x13dc27e858c85ab 0x7fc2b2854a8c23 0x1074235454b8742) (w 0x168c43249c98906 0x2ec4d249cb8b52 0x273e2ef86ec939b 0x12d443449d18ae6))) (q (q (w 0x15324e9c777110a 0x1b524eac21f045a 0x18cc19647178e2e 0x27661df83aa93af) (w 0x1b524edc3e907d6 0x277629d856f11ee 0x277e060817d0299 0xea24f0c8c10da9)) (q (w 0x278e25184a70782 0xa0c17d49e580b6 0x27a64af832893cf 0x5324f5c7170e15) (w 0xa8c17d49ed820a 0x24b417549ef853a 0x173a4f9c32913e3 0x1c30a89f58e0e)))) (q (q (q (w 0x7ac0f989f78336 0x27ee0f8823e93f3 0x27f611d88ed0655 0x173e2e885cf000d) (w 0x17462f286d50a75 0x8e236ac9850dd1 0x8224ffc6510c6e 0x1c3c31a4209843a)) (q (w 0x1104265464f8c9e 0x280e49682ec9403 0x1952502c2cf0fc5 0x13dc27445e38bc6) (w 0x1956326870a89d3 0x79c503c5510a91 0xc544104a098b92 0x28362a885c89417))) (q (q (w 0x198a345c8f70d15 0x80c12345df8bbe 0x177e2ef86ec91ef 0x10411d46ed865a) (w 0x284608b84a2941f 0x91a36cc6ef0db1 0x91a509c21f044a 0x7c429e4a1583aa)) (q (w 0x1b5e38786d6942f 0x1a5a484c9090475 0x1a0234bc66b0e0e 0xe6433586818e0e) (w 0xe0c0f24a198682 0x94c39b4a1b870a 0x8cc12a8a1d8fba 0x28764598a1c943f))))) (q (q (q (q (w 0xd9a510c5530b99 0x288e238846b0702 0x129a512c35d08dd 0x154c2b84a278846) (w 0x23ae47581be9453 0x1db2515c36307d5 0x111c1a54a2d861e 0xf1c1c3846b145f)) (q (w 0x28c602d83e6870f 0x1ffa21fc43f08dd 0x11041a54a3383e2 0x99c0ce8264946b) (w 0x99e484857084cb 0x18ea51bc05b07d5 0x75c0df463b92f6 0x28e647582c692f7))) (q (q (w 0x28ee062814d0116 0x17962f2870b0b99 0xd0400389f50cd5 0x28f613689f693eb) (w 0xbfa51fc285058d 0x178c1754a41850a 0x139e27b84e69487 0x134a522c38106c9)) (q (w 0xd1c2644a4792c2 0x100426b44c7898e 0x292635f86f08993 0x1632525c42308d5) (w 0x107c2518a4d889a 0x29460218720949f 0x128a529c8df09a5 0x4fa52ac4a70782)))) (q (q (q (w 0xa142c94a578156 0x296e28b84e894b3 0x183252ec2790585 0xe544fa4a5f8e1e) (w 0x25ac1764a61871e 0x29961d4849e94c7 0x1aa2533c3150651 0x13422f2c4950bca)) (q (w 0x29a61fb83dd1362 0x92535c5530a71 0x115c2694a6d870a 0x1f9418487fc94df) (w 0x1aae52f86aa94e3 0x297e07f8499118a 0x1262208c41113e9 0xbe2539c39301ea))) (q (q (w 0x135a53ac2a10552 0x29e60a08a7791be 0x244a53dc0f3027d 0x10641d34a7d82fe) (w 0x9403d4a7f8696 0x2a0e1b184709503 0x92a542c4af0931 0x25942694a15942a)) (q (w 0x542544c497150f 0x2a3602b8a8b8302 0x232235eca490d79 0xa142c74a49873e) (w 0x135419185cc951f 0x148c1ff856c9523 0x15c083814e9527 0x2a560aa81690f12))))))) (q (q (q (q (q (q (w 0x1f2254bc4230fa1 0x26c41ed4a9982d2 0x1f1254ec4d71537 0x2a863ec8a9f8b56) (w 0x15b2551ca77027d 0x16a43e74aa587ee 0x2aa60b18742954f 0x1f22555c6b709a5)) (q (w 0x2a643c44aad82f2 0x19d633a8340955f 0x170c2b3819d0a5d 0x12042c8846b057a) (w 0x2ac63eb83470b3a 0xca4559c95f0b99 0x2a8255ac30902f2 0x2ac63ec8aa71562))) (q (q (w 0x1732548ca910ae1 0x237c09f4ab78caa 0x2aee043846a9573 0x2af636088cd14cd) (w 0x170a324c6690c91 0x134a55fc74305be 0xc3c1754abd957a 0x15b435e84d09583)) (q (w 0x2b1617c87c69587 0x1394563c59d0b19 0x11a2558cab11593 0x1dc38f4acb86ce) (w 0x1040338155049a 0x1c7c02b878880cf 0x2b3e1b483e4959b 0x2a82568c8df0281)))) (q (q (q (w 0x15c5574ad3850e 0x134426984010e3e 0x2b3c064846b08e6 0x76403d4aaf87ce) (w 0x6a416e82c11166 0x15c40aa824d0b3e 0x2abc3e683f709aa 0x1c3c35b86e9153e)) (q (w 0x16442ca85c70e1a 0xf241e1855115a6 0x1f643ee83d10aca 0x2ac41a587e1095e) (w 0xfdc2b84aaf8fae 0x2b56144820495a7 0x1f4a56bc1bf0581 0x127c3e84aaf955e))) (q (q (w 0xd2c1e683c3155e 0x153a557c7d71562 0x2abc272859315aa 0x2ac41a583c30aca) (w 0x109c5674aaf8fae 0xc2455b82e89563 0x153c3e381e70f92 0x1544135858b050a)) (q (w 0x259426a4ab7955e 0x3fc0b4849715b3 0x2b7604482c295b7 0xc245624adf8b6a) (w 0x148455f4ac58602 0x13542b6847302f2 0x1c3c35b86e909a2 0x150c56285cd0e1a))))) (q (q (q (q (w 0x2adc3e48adf0b1e 0x2a8455887cd07ee 0x15441e487e1095e 0x2a9a386c7dd155e) (w 0x1c34550c34b0836 0x1f4c3ec8aaf0fae 0x1c341e18aa08e1b 0x1c363ec8aaf0fae)) (q (w 0x2a9a550c0b5027d 0x2abc38687d10846 0x1c1c335470d8fb2 0xb12335c3410d86) (w 0x109c55746c383ba 0x2ade2c48ade9563 0x2adc55fc08f0b1d 0x2ac43e785ad0f8a))) (q (q (w 0x1c3638684e5155e 0x146a557c5ad0f89 0x163a558c52d0372 0xd0255bc59f04f6) (w 0x1b542e3466f8cde 0xd9428c4ae18ada 0x16442d9846a95c7 0x2a7c14380c915cb)) (q (w 0x2aa43c44ae78fb2 0x2a7a554c0c7017a 0x3fc1774ae98192 0x2bb61d08ace95d7) (w 0x2b9e3ec8ae7154d 0x172a577c1db0a5d 0x9ec2c84af18b2a 0x3fc24c4af38b3e)))) (q (q (q (w 0x19ce339834095eb 0x164257bc4db0b19 0x5ec5664af98b3e 0x4143b34acd82d2) (w 0x5a40b9893b0f12 0x135257dc45102aa 0x11457ec3dd1362 0x2c061fc816715ff)) (q (w 0x135a34bc6970681 0x1afc3574b0392aa 0x1aa646086a88d5f 0x28422748c18652) (w 0x2c161d38546889f 0x11a2583c1ab0581 0x2b245734b0986c6 0x16c455d8ae29593))) (q (q (w 0x2c2e2c9858d0b66 0x2c2a586c6550b95 0x1f5c564834b0742 0x1c3457384e50a8e) (w 0x2b9e02281409593 0xcb2585c34d07bd 0x7640124b0f859e 0x168627e85a09623)) (q (w 0x159a297c4f90a5d 0x63c0fc456789f6 0xd6e197835a83f3 0xe6a1cec3310739) (w 0xcc41cc439b8662 0x7ee0c781fa8733 0x166a294c4f10a51 0x64413a459b89ea)))))) (q (q (q (q (q (w 0x9ce0c8827284eb 0x105a2b0c4f30ac1 0x63c0fb44178666 0x6ce0c681b283ef) (w 0x13821acc32f06b1 0x64c26f44e18326 0x64e0c984e289bf 0x18fa271c0bd1391)) (q (w 0x63c4fc463f8322 0x27e61988a609393 0x1a208c3330821 0x176c00345d98bb2) (w 0x174e2e980068bb7 0x1a2eac5d5000d 0x179c00b40078bae 0x175e30a819a802f))) (q (q (w 0x66a2f3c6170335 0x186c0cd46158c32 0x66e30e819a8c2f 0xd0230cc66d0681) (w 0x19fc1be43418ce2 0x186e38085ae86fb 0x16ba30ec6fd0b5d 0x1bec2d7466d8e06)) (q (w 0x181638786048b5f 0x5a2fdc7050bf5 0x1c141be40178e0a 0x17be37785ee86fb) (w 0x17c2303c6bf0c0d 0x19a42fe45f18cd2 0x182633486088bfb 0x17da334c7070ced)))) (q (q (q (w 0x1c1c31045f78e0e 0x18a638386288c43 0x1b122d7c7070b5d 0x1c242f546718e12) (w 0x18ae384862a8bd7 0x174a33bc7090d05 0x1c242f345d38e12 0x186638486188bcf)) (q (w 0x18522eac6ff0ba9 0x1bfc33746158dfe 0x19ee372867a8cdf 0x185a003c6e5000d) (w 0x1b941a046178dca 0x180635986008683 0x176233fc6b30d0d 0x1acc33945d98d66))) (q (q (w 0x17d632d85f48ce7 0x18c2313c65b0c4d 0x196c32246318cb6 0x196632d86588c8b) (w 0x13822edc65b0bb5 0xcd426f44e1866a 0x64e19a819289bf 0x137a270c4ef09c1)) (q (w 0x13bc0c944df89de 0x13ae27b84ea8327 0x2b0232dc9b30d19 0x19542e4468381f2) (w 0xc1c194468785d6 0x1afe0448a388d67 0x81a362c21f063d 0x1b9617f82fb043e))))) (q (q (q (q (w 0xb9c29e46ef811a 0xcac2ef85708df7 0x1bfe2ec86428dfb 0x6ac162470184e6) (w 0x1c161cf8ace8e07 0x164a383c4411499 0x502384c58f0886 0x29361f0870f9372)) (q (w 0x126a530c0ef029d 0x79c5624ac18d56 0x50c05985da958b 0x2c4e18985dc959f) (w 0x2c5645989c50655 0x3e42e6896f0931 0x27d258bc30f096a 0xcaa1abc357069e))) (q (q (w 0x29ca58cc3090bbe 0x103c57b4a73896a 0x2c6e36c8a6a95ef 0x164a58ec4db0a71) (w 0x176c3644b1f89b6 0xc042e64b2189c2 0x2c9620785909647 0x2c9e29081ab0a39)) (q (w 0xfec387c70f07b9 0x103c58f4b29808a 0x1040a04b1f84d6 0xb0a596c60b1657) (w 0xb02597c287018a 0x9ac4784b318a26 0xc2408787c69667 0x2cd653383290ece)))) (q (q (q (w 0x125259bc9850b95 0xd341ed4b398cb6 0x2cf64b784969677 0xe4c2e3894107b5) (w 0xe4c2f249418aa6 0x16943e745e58aa6 0x1aae3558496967f 0x172a5a0c5a30fb1)) (q (w 0x2cf618780f9167a 0xca25a1c68f07c1 0x2d1e09f8b45917a 0x2d262b6868b07b5) (w 0x11a25a5c13f0f11 0x88c2b34b3b9676 0x151c5a7c54f169b 0x2d4e052846e96a3))) (q (q (w 0x1b4248ac26b1229 0x19cc3704b558ce6 0x12922b0c2190ac2 0x21423546e1874a) (w 0x11ac04284a296af 0x2cf220cc41916b3 0x15744744b3d896a 0x26142e448e98abe)) (q (w 0x2d762a9856c96b7 0x160c2bc8b0d0d05 0x178c3414b5f896a 0x2d8e07784a496c3) (w 0xe3424f4b65871a 0x2d461d28b5096cf 0xcb25b4c40f08d5 0x12d424b46678cce)))))))) (q (q (q (q (q (q (q (w 0x23c35f4b6b81ea 0x4dc03f81328d7f 0x2db63eb81a8826f 0x105a5b7c173148d) (w 0xe4c24a46978d2e 0x441ad4b71881e 0x2dd64a384d096e7 0x12525bbc0c108d5)) (q (w 0x13942078547071a 0x23343494b799592 0xf6c33c8b7296f7 0xca25bec61907ba) (w 0x154c2e34b7f82f2 0x2bee57d87429703 0x2e0e1a6840f08d1 0x11a25c2c8b5092a))) (q (q (w 0x2e262378b878112 0x3bc5c5c40f092d 0x1e2449d8b77171b 0x2bee0bc8afa9277) (w 0x2c125c7c3610a31 0xb5c1614b918686 0xf745b983da9727 0x13945c88b7896e7)) (q (w 0x2bec3e44b91891e 0xac0088b20972b 0xf6c1ee84990a72 0x1ad44d789630e2e) (w 0x2dca590c39309a2 0x1a6433c8417067e 0xac00880070ba6 0xf6c1ee8499092a)))) (q (q (q (w 0x134435a89af12c6 0x2e662728546972f 0xede1db83b307b5 0xe725cdc425093d) (w 0xbe1ef83db005e 0x1b4a5acc42316b1 0x24dc2694b9d8bba 0x134a5d0c5cb173f)) (q (w 0xe242344ba39292 0x2e96564836111aa 0xf725d3c8db0f91 0x159a5d4c041071a) (w 0x153c38682230686 0x146a5d5c4e51732 0x2dba5d6c51f0706 0xf045824baf860e))) (q (q (w 0x4fa5d8c4e51732 0x2342524bb392ba 0x2ede04582c2976b 0x3bc4bc4bb9810a) (w 0x1bba5ddc4a30b22 0x2c543e446ef811e 0x1c7c3b387c902de 0x2ef62ae856c962b)) (q (w 0x2945b44bbf87e2 0x2f0e14282c09783 0x4fa5e0cbc1092d 0x177437c46ab8d56) (w 0x2f1e1648328978b 0x2f2626184c10695 0x5cc3b381091329 0x2f2e0aa87890f92))))) (q (q (q (q (w 0x151c2a783cd1699 0x2f362d287de969b 0x2f3e30a862d03f1 0x1d9c08484250945) (w 0x24925e8c4d5097e 0x1f1408984a51752 0x2f4435a89af0b4e 0x1f7c3ee83f70f12)) (q (w 0x11c25d4cb950fc2 0x1041ef834d084a 0x1f1408980cb124a 0x135435a89af0b4e) (w 0x1e243ef87dd07ee 0x2f343e78ba90952 0x2f2c3a14ba98fa6 0x5325e5c7c902f2))) (q (q (w 0x5543e787891552 0x1f4c5e58ba89553 0xbc340898e9753 0x2ea65d487d08d03) (w 0x17325aacb550a51 0xc3c5e5c4d5126e 0x6f428d4bd1897e 0x2f561fb87dc97a7)) (q (w 0xdac5e88bc90ecd 0x18b41cb852903ee 0x1854535853b0da6 0x84c2cc85770bba) (w 0x15c42e385cd039e 0x1f543eb85530ada 0x273c35a87170f52 0x135435b89850d76)))) (q (q (q (w 0x12142374bd78952 0x1045854bd986c2 0xd2a585c15308de 0x14625edc4850902) (w 0x14ac5c74bdd8a56 0xd842128468971f 0x2e6c3eb83a30696 0x10663e787d10832)) (q (w 0x10645ed83a31735 0x1f7c3eb85a50f9e 0x11d426844198fa2 0xe045714b9b896e) (w 0x10645a04bdf8a32 0xf1c45b44198fbe 0x127459d48b7888e 0x2d5c2534b3b871a))) (q (q (w 0x16943e78b3b084a 0x2a6426a86b5135e 0x1f741fb84a90fbe 0x2f8e031807697c3) (w 0x2c544e2832b049a 0x1d0c0b187c9030a 0x2f6c24483cf0986 0x169436087cf119a)) (q (w 0x2f8423988b709a2 0x4e43ef83d50fae 0x1f4c3ee83f70952 0x10663e88ba90832) (w 0xca258acbb5093d 0x73c5aa4bb58612 0x2f862b6857106ee 0x10945f2c10d0945)))))) (q (q (q (q (q (w 0x271425f8bca97cf 0x1f240b48be70ece 0xfdc2a985a50f9e 0x2f2e3f087df0fba) (w 0x2a725f4c3090655 0x11cc1a6846116ce 0x1f445e587da96cf 0x2f2e20c8ba90fa6)) (q (w 0x1f725f5c5d90c49 0x13fc5ea8a9917ae 0x2d043f087db0fbe 0x1f4420c8bcb0fbe) (w 0x2fa220ccba90fa6 0x7da54cc7c91166 0x14625d4c5d70c52 0x2e345854bcb8a42))) (q (q (w 0x279a5c6c0cb08d6 0x15e4180849701de 0x1f143f085c70b9a 0x2f0409f4bd78b4e) (w 0x11a41a688b49783 0xb1a5f6c40f0926 0x2fc60648bef8506 0x2f5c2a885470a2e)) (q (w 0xe3407f87c71712 0x1e245e08bed092a 0x169c3ec87c5171a 0x26bc4b189850b46) (w 0x1b0435a86b70c26 0x1f241fb8afb09aa 0x1f7c5e687cf0fba 0x1f4c20c87e1095e)))) (q (q (q (w 0x26bc4b18b8c979b 0x2f5e4b38496971b 0x29aa58ccb190ae5 0x1b9c2bb8bed8e2e) (w 0xfdc2a9856d15c2 0xe4c3ef85210fba 0x2b8620c84af0fb6 0x1b5c5f9c5770a71)) (q (w 0xd344a088b50d1a 0xfdc2a987d90a32 0x12bc57087dd0b46 0xe4c27587df0fc2) (w 0x1f4c20c8bcd0fb6 0x27e620989f89283 0x36c06b8293012d 0x32c3c480f50276))) (q (q (w 0x32c5a540d7814a 0x144c162413b814a 0x263c1b880d68a27 0x173c23885cb0be6) (w 0x103c2bc8413000e 0x12541a680110056 0x26141ed83dd150a 0x1adc2fe89af12c6)) (q (w 0x1f5426886c10d6a 0x1f3c25787a90f96 0x1f7c2d387c50b4a 0x149c1be40d788e6) (w 0x19bc30a801906a6 0xc2c0fc862d0baa 0x171c2e582ef0abe 0x15e420985830926))))) (q (q (q (q (w 0xe4c3d487cb0faa 0xc245234019872a 0x5fc3e488b306a7 0x1e24065814d1552) (w 0x3bc07c80ff0ece 0x169c3e28019092e 0x1d0c3eb8bdb075e 0x1f7c2d287cf0912)) (q (w 0x258c36085e30d72 0x134435b89850d6a 0x25042398419095e 0x11c428b85468033) (w 0x171c09d8551058a 0x1f3c20785790926 0xe342d387c50b4a 0x6e413b8b6c86e3))) (q (q (w 0x80406482c50586 0xbf42a88b2286fb 0x125c077837d0a9a 0x640bc87c706e2) (w 0x184c2df87dd0f92 0x261435a89630d82 0xe3423984d10d6e 0x2f5406b83930fb6)) (q (w 0x1d0c25785a70f8a 0x1f3c5ed83af0912 0x25043eb87df0b4a 0x103c24d40198832) (w 0xdc62e0851281af 0x2d043e980190fc1 0x118456440198fbe 0x2354272838117be)))) (q (q (q (w 0xe344b184948827 0x162c26885470d6a 0x16fc3ee82c307ee 0x16ac3e28473095e) (w 0x2b24231840f0e1a 0x1f642d487cf090a 0xf5400c85bb0826 0x1f3c2428ac9152e)) (q (w 0x16ec20987d90b52 0x1352209c01907aa 0x1adc1ee857300ce 0xf141df868f139e) (w 0xe3458286ad1366 0x2eac3868b7907ee 0xf54272852b0fba 0x14843f084af091e))) (q (q (w 0x106606482c280cf 0x2f0407f87c7050a 0x184c4b18b8d0f12 0x2bec26a86c10d6a) (w 0x16f43ee87c907ee 0x1f8425784130032 0x19c3ec85ab0f8a 0x19c3ec8aa70032)) (q (w 0x27a42e540678032 0xa1410082f88927 0xc0418487c70a27 0x1d0c0bc84930be7) (w 0xb7416f87c916da 0x2f1c16146b98592 0xa1417d80c90602 0x2f0407780ff0f8e))))))) (q (q (q (q (q (q (w 0x258c00c8b8d0f12 0xd843868b909283 0x1f142d587d911aa 0x233430989631282) (w 0x2bec26a86c10d6a 0x2a424a0c01907aa 0x15444c286bb0dce 0x2c14346868f135e)) (q (w 0x2b8c1c68343116a 0x23542728bab069a 0x25043e785a90fb2 0x19c3ee87c907ee) (w 0x641ea848f095e 0x1f62033c7e10826 0x108c5d2846b15d2 0x27a621485929283))) (q (q (w 0x1f642728a91850e 0x1f3c2d685a90f8a 0x104c03387d11282 0x19e00c87d30fc2) (w 0x104e1fb85531585 0x1ea43e58bd5172d 0x1ad254bc0190aea 0x104c268850117da)) (q (w 0x5e41a94aa787ee 0x230618488c09553 0x114454b8aa70fb9 0x12bc23987db0726) (w 0xfdc2a98b20952f 0x1f3c2d487dd095e 0x1ea43e587e1152e 0x1f6c3e980190aea)))) (q (q (q (w 0x125254bc47300ce 0x26bc4b188b508b2 0x11661fb84d10d6a 0x2a9e4d789631709) (w 0x2bec26a8ac38d6a 0xe4c3ee87c907ee 0x2b863f084af0fb6 0x11542298b391169)) (q (w 0x2b843e787dd08b2 0x1f6c1c987e1095e 0x116603387d3152e 0x2a5e2cd833f0a51) (w 0x139c37a86cf09fe 0x84c2c686170bce 0x17340e785950536 0x273c4c285710b8e))) (q (q (w 0x104c26886bb0d6e 0x2b862ba83f70aa6 0x2ba61e683c3093d 0x1ea43ea8ae10fb9) (w 0x6421184730fb6 0x104c3ee4b218fc2 0x2b142e644138a42 0x1adc38b89850a76)) (q (w 0x2b84268858b0d6a 0x1f2426d83f70aa6 0x1f842098bdf0fba 0x1f6c1ea87a90faa) (w 0x16a43ec84730032 0x11643e88b210f9e 0x11c2209c7d300ce 0x11cc5b38aa3014a))))) (q (q (q (q (w 0x58c5ea84a301de 0x128c3a181090f12 0x1382562c4230912 0x29ac1a7866b8cd6) (w 0x1e221a7c5531692 0x1294590c109174e 0x1c5c4a3834f071a 0x14842b686e70de2)) (q (w 0x11cc2ba87cb0faa 0x1f3c2d484bb096e 0x12a425f8767158a 0x6422c87d10826) (w 0x1f6c2a987d307ee 0x251c36d4b2380ce 0xe345358b211673 0x1f6c3e984a3093e))) (q (q (w 0x5e426b4b2188e6 0x136c2148b209693 0xf541fb8b2317be 0x2b143e785a90fb2) (w 0x104c25484bf0ece 0x1f4c03384590fa2 0x104e3f087dd0032 0x2cec562cb57144d)) (q (w 0x2bec26a86b5135e 0x12a421183f70f92 0x173257dc7dd16b2 0xe34184849f0952) (w 0x136c1428a6b0f8e 0x16c43e4858d0b22 0x261437387170032 0x154c1fb856d0dd2)))) (q (q (q (w 0x2d22590c5210fba 0xb7c3a187c908f2 0x2cc6598858e9647 0x173417584a916c5) (w 0x9ac14287c70612 0x2c8c2d887c91662 0xd2c1d7834f071a 0x26145cd8b21083e)) (q (w 0x1ba42f18717128e 0x15b437986e70de2 0x14ac3ee83f70aa6 0x1f2c3ea87d70a42) (w 0xd3e3ec80190aea 0x1f1c590c28505f5 0xca459a83010612 0x1f243608179119a))) (q (q (w 0xb2416f8b230e86 0x2141614b238032 0xd0c57185871663 0x161e1ea8a650946) (w 0x273c45a839117c1 0x1c4423a8455135e 0x12a42e38ae10e16 0x1ea43e587d50b0e)) (q (w 0x16a43ec85ad0f8a 0x1f6c2a983f70f9e 0x2c8c2e184290b2a 0x16b43e2834f07ee) (w 0x6457d87cf0b52 0x104c3ee87db0fc2 0x1f4c03384590fa2 0x19e1fb8b5c8033)))))) (q (q (q (q (q (w 0xd3e2cf827f0b21 0x2b5a1c8cabf0b19 0x13945c74413850a 0x161e34983de88b3) (w 0x15c56bc17f029d 0x3e43c4876715c3 0x2c5257dc0ef01fe 0x25cc5a04b23969a)) (q (w 0x2cd63eb8bdb0742 0x2d0459dc3630a31 0x2d2600c87cd167e 0x1534554837d0f8d) (w 0x10141e487431166 0x2f6c2448b350742 0x1f3c3ec87c509d6 0x16942d185a71692))) (q (q (w 0x1f7c00c87cd0fae 0xd2a1bec7c908e6 0xdf43ee4aa98742 0x1f4c2dd85bf0fc2) (w 0x2cd6111820486fb 0x97e12f85e70c79 0x2d0431ec3631711 0x1f7c1be80190f9a)) (q (w 0x1e2453e871e86fb 0x5cc0b4817b0ece 0xb242e14a7d959a 0x1f7c1be8b3e959b) (w 0x2c8e1d28b2286fb 0x12925a0c6bd0ae1 0xd745c44b499792 0x2d5e05281429697)))) (q (q (q (w 0x2425b1c26b0585 0x96c2ee409d813a 0x2d40a14b6784b2 0x11643868b78970b) (w 0x2de6146863e8e1b 0x250421184851591 0xb0c16c86b89283 0xc243e382850192)) (q (w 0x170a35cc7e10b96 0xb0c16081db08c6 0x118e14284130b22 0xc24175813b16c5) (w 0x118c3e38a9915f6 0x184c46680190f9a 0x2db209dc7c90bc6 0xb6416e83290be6))) (q (q (w 0x1ae42ca813b0592 0x1f642d587c90f8a 0x1f4c4a087d10e1a 0x1b04466837d0fc2) (w 0x1adc4c286b512c6 0x4ee3ee87d3172a 0x125420782870b25 0x2eac1c683a50fa2)) (q (w 0x16b43ec87c509ca 0x1f3409d87cf0b52 0x1ad44b1837d0032 0x7c0df82c48277) (w 0x3ae16f80c301d6 0x1f220dfc38d07cd 0x10841a5446394fa 0x4ec23184d28be7))))) (q (q (q (q (w 0x4ee00c87cd0fa6 0x118e5358af70929 0x177436986f9152d 0x15b42b881cf0426) (w 0xe7c3e846b98536 0x18f41c68bdb08c6 0x13fc35c83ed12e6 0x15d43d487d50fae)) (q (w 0x273c35a871712c6 0x171c2ca85cd0d76 0x1c362a986b7130a 0x1c3427384270b19) (w 0x1adc4c285c70b2a 0x1f1a386c7db0aa6 0x24740448517147e 0xa1c3c485910b1e))) (q (q (w 0xf941f3804100ae 0x2c82231c463071a 0xc244e287c7021e 0x1c7c23187d10f92) (w 0x1ae43e283ed0802 0x1f3c2d485ad0fb2 0x1f343d487d50e1a 0x1b0430985750032)) (q (w 0x273c35a871712c6 0xc042e385950d76 0x154c35b89850b9a 0x1f1a231c7e10fb6) (w 0x1f2418489c5152a 0x13fc35c84010e3e 0x171c2ba87a90faa 0x154c35b89850b9a)))) (q (q (q (w 0x1ae63f086bb139e 0x125c24480ff1275 0x2ab43e887c70e86 0x1f142078423050a) (w 0x16ac2c6858f0f9e 0x1ae43ec84e70b52 0x171c2ca846302aa 0x1ad435b8963130a)) (q (w 0x1f6c2a980190f9a 0x12243a144638fc2 0x166a35ccaad0c7a 0x3aa37bc6730dee) (w 0x2ab43a1848902aa 0x1f3435c87d9153e 0x2fc54640eb8032 0x5a40bc87890e86))) (q (q (w 0x643e68aaf0f92 0x100438f80eb0f9e 0x4ec23184d309a2 0x3ae3ee837d0fa6) (w 0x23f209dc3c1145d 0x16b43e2846385be 0x18f43e784790e86 0x6600c87cd08e6)) (q (w 0x1bda35ccbc50b35 0x11aa14dc29b086a 0x1c7e213870d8192 0x171a3a1c41b158d) (w 0x28fa14dc5cd0536 0x1c7c3e747a991d6 0x11cc2d585a90f8a 0x45c25347c78fb2))))))))) (q (q (q (q (q (q (q (q (w 0x643e347cd8852 0x66075837d0fa6 0xf92075c3a11191 0x109c235437d8742) (w 0x1f561a18aec8f8f 0x1b023ebcaf10721 0x16542c847d9919e 0x1f7614482fe8fb7)) (q (w 0x135a464c3c11469 0x1282467c56d0d7a 0x14e2250c47107c6 0x12a45f343998732) (w 0x12bc3e884bf0ece 0x2cfc3e980190fc2 0x7d429f493b8fbe 0x43421484a29283))) (q (q (w 0x12fc3b384a9138b 0x643f084af0fa2 0x2a0a00cc93b0fa6 0x2f723b3c08d010a) (w 0x7d44fb47d386be 0x24ee0ea81bc8fc3 0x15ca51ac3c90695 0x10042648a7d8d7a)) (q (w 0x2a5e14482fa952b 0xbb254cc0c50299 0x9ac1604a9f92ce 0x10045a084c8955b) (w 0x2b2653e84d6955f 0x125a576c1e70a75 0x2e43a24af181f2 0x2bde0b481790f16)))) (q (q (q (w 0x169457dc9b50ff5 0x129c3f683930fee 0xf741aa838d0fea 0x135c35a89af07be) (w 0xd541fb87f886ab 0x2e43f5874508f2 0x1fa404480c7010e 0x2bdc020814700ae)) (q (w 0xd5617e87e2828f 0x12bc3fe4b3f8602 0xd4e25783529683 0x29c43fe84af148d) (w 0x10dc14a809494e3 0x4740e5821501a6 0x1824194832b023e 0x25618386c1119a))) (q (q (w 0x1ff414682910925 0x1fac320841504e6 0x103c2158b770682 0xbac24c84970762) (w 0x1fc43f3864d12c6 0x187a069c37308e6 0x72c10a83bb086e 0xcac10ac11f023a)) (q (w 0x34c32e86030652 0x1fc43d587e701f2 0x2bdc4f640d386e6 0x5cc0b487690f16) (w 0x15343fb429582aa 0x2cfa21bc5510aa6 0x2652304c32b17d2 0x19060be861f820a))))) (q (q (q (q (w 0x25fc30481e70475 0x94c3f24609919a 0xf7c22a84d695ef 0x2d8e34986c1167f) (w 0x1f8c18a81070ed1 0x2d8c4668be90656 0x19043b44b6d852a 0x135423c84bf0e8a)) (q (w 0x1b043fc84010992 0xa5457b80410c12 0x125a5c6c7fd0fde 0x291c32e896308a6) (w 0x1f8c18384b10656 0x44c08887690fda 0xa545c680ef020a 0x2db25c6caf70fde))) (q (q (w 0x1fe43f787fd07ee 0x2e4612a87f896db 0x12fc55e4b6d96da 0xc1c0f38354957b) (w 0x25fc195823b0602 0x11e426b86c1119a 0x6040bf87450ed2 0xa540a383f7029a)) (q (w 0x1fa45b687f904aa 0x2e34390804100ae 0x12fc52341478fde 0x2e643fb4355862a) (w 0x97455785510aa6 0xe343fa87fb0ff2 0x26bc1ee85a90b4a 0xfe414a84d70d6a)))) (q (q (q (w 0x1da25b6c7fd0fde 0x19041958b8d862a 0x11e45b18745119a 0x1fbc200825d052a) (w 0x1045b687fd0ff2 0x1f1402a8721127e 0x80c3fb4147828e 0x51e0a387e48c83)) (q (w 0xc0418482fb0fc5 0x182408887e296db 0x1b0446687e517d2 0x1fe40208af70992) (w 0x5340828768972b 0x2e545cbc15502e2 0x2e560a387eb018e 0xc5425f8b91148d))) (q (q (w 0x2e460bf87690fca 0x26143fd87db0b95 0x134c54486b716be 0x1fb43f184bf061e) (w 0x22c088808d0ed2 0x53407781050226 0xa543f247db9722 0x31c5ca87210fb6)) (q (w 0xa563fe81470fd6 0x18f43edc5a30fe9 0x109c3fd823300c2 0x1fac063847308d6) (w 0x13525c8c295028e 0x9541fb86090d82 0x1da425887f90ffa 0x2e4402b817f0fd2)))))) (q (q (q (q (q (w 0x5343f681550fca 0x11cc235808d084a 0x1fac0638041052a 0x255a14ac7ef028e) (w 0x1fb423884b1069a 0x414089808d0ed2 0x2e5c49f83f90082 0x1c840a387eb018e)) (q (w 0x182614a87c500aa 0x11c4239834d1605 0x80c17f495788d6 0x2e5612e87f89723) (w 0x1fdc5c887e314e2 0xf74585839308e6 0x1fb43f286b5135e 0x2e5c4ab808f084a))) (q (q (w 0x24fc02a872107f2 0x1f1406386090082 0x18260a387eb052a 0x1fb43048b4109a9) (w 0xfe45cb8957084a 0x154390893f0082 0x1fac14a87c5018e 0x1f920a3c7ef028e)) (q (w 0x252c5f4429597d2 0x13942a74609895e 0x29c625887ee927f 0x91a585c30f0b99) (w 0x2e5e3e282ed03ce 0x3bc2f187f904aa 0x1da43f18307049a 0x2140a887e502fe)))) (q (q (q (w 0x1ff25d2c721028e 0x17325d3c4d5097e 0x1fe43fe8569097e 0x1da43f183070fde) (w 0x2140a887e502fe 0x2e9438a8721028e 0x4445d286c1174e 0x5fc3b487ef02aa)) (q (w 0x1c840a3808502a2 0x11e423587ea974b 0x1f8c5388baf08e6 0x44c088808d0fda) (w 0x6043a287e50fde 0x2140a8817f0ed2 0x2e965d28721028e 0x1f142a98641086d))) (q (q (w 0x2bdc2f18b96886f 0x134c5d786c1049a 0x25426a4641860e 0x29c4183864101a6) (w 0x1da40c587ed0fc6 0x1eac08281130222 0x19407781470fe2 0x1f940a38913174a)) (q (w 0x2565598be880cb 0x1f92032c0650fdd 0x194082876902de 0x246c3f64065974a) (w 0x2243f784a9095e 0x34e0a3806502a6 0x16a42d28afb0fe9 0x22404380c70fd6))))) (q (q (q (q (w 0x1f940328b6c8c83 0x1d1423c87ea94e3 0x2532559c0b9018e 0x54a4a6c25d097e) (w 0x19060a380650c82 0x29c43208a210fed 0x134c35b8985010e 0x54c55987fd01a6)) (q (w 0x51c032814f02aa 0x28a2032c7f90fde 0x85c2e640d38bbe 0x190607d85da828f) (w 0x172a538c3110651 0x2ace1888329052e 0x2bde12782510bad 0x2bee1848a0317d1))) (q (q (w 0x17625b6c059048d 0xb441944b9781fa 0x9440cd4ba58606 0xe844654ba7849e) (w 0xbf414f82fe9197 0x2ebe3f981a89757 0x2f2a49dc2411275 0x80c17e4bc189b6)) (q (w 0x2f1e2ba8a5a978b 0x82612482090495 0x2f2e26b89370b91 0xfa25e6c1b70a35) (w 0x259424a4bd580b6 0xf0c1d34bdd89a6 0x2f862a78bdf8a92 0x29b24d8c9b107b9)))) (q (q (q (w 0x77e039807703be 0x1ec0f1838b1501 0x2e642728b4e83c7 0x27a614489e88717) (w 0x2a0613f859f0b1d 0x5025a7c1b70489 0xd7c1a54be781ea 0xb3c244875297db)) (q (w 0x2fde0d5823c97eb 0x242231dc63b0479 0x128a484ca2903e2 0x54a5fcc34b088e) (w 0x2ff60638bfb8226 0xc7a5ffca030655 0xfa2600c225053e 0x28de51b89d993b2))) (q (q (w 0x26b221fc43f07d1 0x109451149ad818e 0x301621185929807 0x2fe2603c20f13ed) (w 0x34c5f44bf994aa 0x6ec16240d384ba 0x147c0ed81bc9813 0x5e43a84c0b8a32)) (q (w 0x303e04c80e6981b 0xba25facbf50fdd 0x2cd42a3464f8c9e 0x31c0a64b358a9e) (w 0x304e1b1851e9823 0x302a60ac3610695 0x1af426c4c1786c6 0x95c39144d99452))))))) (q (q (q (q (q (q (w 0x13e459d88889833 0x9545874c1b89ee 0x28ac21f8a82983b 0x23b411c443f86c6) (w 0x307e1b1851c91db 0x30861c4838308dd 0x2fe2611c22d0acd 0x2fe6238846b06c2)) (q (w 0x54a612c30113f9 0x54a613c1130112 0xfb40df4c29818a 0x283e0f38a0e837f) (w 0xb14615c0870581 0x30be0448590985b 0x207a618c3c107cd 0x67c0114c33859e))) (q (q (w 0x15241e1854e8047 0x30de2d48824986b 0x16a444e4c39903a 0x16ac3f24c3b90c6) (w 0x213261fc825187b 0x21f2620c7e90b56 0x15ca621c7ef0b56 0x16ac44e4c4587f6)) (q (w 0xfdc4674c478ff2 0x26c64d884d6919f 0x59c3924c4987ee 0x1e7a625c8210f1e) (w 0x1faa626c7950b52 0x31462d48c4f8b56 0x314442f85ad0fe9 0x1e5c088814c98a3)))) (q (q (q (w 0x314e0aa875102c6 0x58c3d381070299 0x12bc25887610f0a 0x134426b815518a6) (w 0x3cc3b84c5387ee 0x1e0262ac8030f26 0x315e40987a301e6 0x271a62cc4bf09a5)) (q (w 0x9543764c5b8152 0x31762d5879e8ddb 0x16ac3fe4c5f8f16 0xf72631c8a118c3) (w 0x16a44264c6587ee 0x31a612a881a98cf 0x30d42a48c2305f9 0x206c028878e9847))) (q (q (w 0x2656089899498d7 0x6a2345c68b07b9 0x7f40d44c6d8f3a 0x6a2638c82318df) (w 0x23c2534c739046 0x31de5d6836498eb 0xbe263cc4e50a35 0x75c1224c7b8546)) (q (w 0x22c1634c7d83ba 0x92c0ff820898ff 0x31ee14e8c7a9903 0x320e1fc840110a1) (w 0x321625784b10f09 0x1382643c9af07b9 0xf6a644c5dd0d92 0xe4c1ee4c8b8726))))) (q (q (q (q (w 0x323e0828c10991b 0x3042648c4271445 0x27945fe4c118222 0x27961018115084a) (w 0x12541a68b430d59 0x18f42e08b3a9687 0x32565e481349927 0x21da64bc06102a5)) (q (w 0x32166428775097e 0x146a64cc08705f5 0x80c5f04c9b8a42 0x2c962ca8b2497c3) (w 0x16424e9cc8513a5 0x1e8264eca97011a 0xd0c2064c9f8aa6 0xfdc26a440b8816))) (q (q (w 0x328601080e4881b 0xf7c1bc800b0039 0x2e1fc806b09ae 0x1e2a00ec0f917ad) (w 0x328e3d28bd78b4e 0x1e7a652c5ad0f15 0xe4c24c4ca78b46 0x32ae08784a29953)) (q (w 0x190c0d9819904e5 0xba400785d90c4a 0x236432682390476 0x18960f883270cba) (w 0x193411d802b05d9 0x189432e8cad91b2 0x32b2312c1f1064e 0x7c429d4cad83e2)))) (q (q (q (w 0x32c62578796995f 0xa2463681b71669 0x13942c685930b3e 0x9540aa8c249967) (w 0x1e2403d808d152e 0x764020805d166a 0xf9c3c781d5036e 0x2e6428d83c907a2)) (q (w 0x31b41d0852d0f46 0x1e742ce859f0696 0xd7c2728abf09ca 0xe842f943c983ce) (w 0x1e741e482231732 0x30d42f943c986be 0xd7c272879d0792 0x17ce296851a8793))) (q (q (w 0x15943c4ccb318da 0x167c1a583a11732 0x1e741e4858d0b3a 0x4d21e4c35f09ca) (w 0x10a41d345658602 0xd941e483430716 0x1e221c5c3c9084e 0xe9e2728b990446)) (q (w 0x14b428d81b715a9 0x1a4a3c4c4e518da 0x4d445a876316c2 0xd3404580810f32) (w 0x8043c6826b0f26 0x1e5c3d18789043e 0xe341d183c1078a 0x1e741a58c35074e)))))) (q (q (q (q (q (w 0x164c2cf859d0792 0xa1c65243a789ca 0x164c1d383610f2a 0xe2e3d384e50716) (w 0xe421d3c5bd0589 0xe421c5c4e50716 0x302a1e4c4e50b3e 0x7fc2c485b70586)) (q (w 0x23540ed83c918da 0x13941c5851f0112 0x1626272808f0b1e 0x164a2dbc2871815) (w 0x31b40ff85b70b12 0x139428f81db0792 0xd2a0edc38b11aa 0x16342ce83c98a56))) (q (q (w 0xe2c46a879d011e 0x162627281db186a 0x30d42c487090791 0x13941c588d503b6) (w 0xe941f341db8f3a 0xf2602c83e68717 0x16260628c7f1531 0x1d6a2dbc393114d)) (q (w 0x220a3c4c87f08f2 0x1e9255fc75f08f2 0x2d863cf8ad583b6 0x22e2636c1111249) (w 0x274a1d5c3430756 0x6ca63fc4a90946 0x1b3c3108619000a 0x13c40e485290d9a)))) (q (q (q (w 0x1c740bd8798800b 0xfdc3f449239246 0x79c2a64ca58ff2 0x32d602887e89967) (w 0x2bba65bc3f709ad 0x248c6254aef89f2 0x1a5e19986969247 0xd5237bc4f50ded)) (q (w 0xd0c382435582e6 0x23a627988e88e0b 0x32725a5c4851695 0xc3c5af4c4b8512) (w 0x28de02d8a3696bf 0x14e2ea85ed00a5 0x23522eac80d0351 0xe4c58b45ed86ca))) (q (q (w 0x32e60628a5c993b 0xb0a65dc40f1445 0xd9c2374cbd853e 0x1adc4c28a20997f) (w 0x330e0828a989983 0x33160628287058d 0xda2663c5530a75 0x28de51b83ab8756)) (q (w 0x6a2664c16d0ed9 0x2edc54c4cb99972 0x2fc0a64ccb818a 0x8161028548999b) (w 0x211a5cecb9d0a51 0x159a667c72f07f6 0x147a668c549186a 0x3145db4c7798ee))))) (q (q (q (q (w 0x334e062864b176f 0x14fa66ac3930935 0x7fc1224cd78726 0x336e02c807499b3) (w 0x2f0a66ec0c30585 0x6a266fc41303aa 0x9dc0d44ce189ee 0x168622185a099c7)) (q (w 0x339639c83fb10a5 0x339e08b8c7505f5 0x1032674c4230b19 0x29c2ed4cc19982) (w 0x33b608784a499d7 0x1b5651086d51451 0xbfc17e831b19c5 0x33c614282f899df))) (q (q (w 0x19d2679c6bd1451 0xe045174cf596ce 0xbda517c46b08e2 0x152217bc2831662) (w 0x9dc1604cf78452 0x33ee0dd82c099f3 0xb0c16281b919c5 0x125c59285ca99fb)) (q (w 0x1e940ed87a0964b 0x34060658c0899ff 0x340e16c82dd19c1 0x50a682c633064d) (w 0x212c0d44d0788ba 0x247407987749a13 0xe4c4344d0b8282 0x79c1224d0d908e)))) (q (q (q (w 0x344602388529a1f 0x1d3a689c5ab113d 0x1daa68ac0b50152 0x2ac4024d1781ea) (w 0x1faa68cc7470f1a 0x345668a87450156 0x346e11d890f1239 0x8ea68ec87b0351)) (q (w 0x22240d4499d933a 0x8ec4ac83dc9a3f 0x34861c6853c92b3 0x128a691c0431a35) (w 0x34962118a55145e 0xe261c18389115d 0x1134693c0870b21 0x295469283890696))) (q (q (w 0x23821c4c4230946 0xf82470c40d00a2 0xb46034d2980a2 0x2962695c23d0472) (w 0x1f3421482ff0a8a 0x16d45474d2d822e 0x34c62da85909a5f 0xcaa699c1e70471)) (q (w 0x5841944d3584aa 0x157c2e44d37859e 0x163c36485950bba 0x7e269cc4db0326) (w 0x34ee17482eb0062 0x34f61438c2f0585 0x159a617c087185d 0x7242944d3f87a2)))))))) (q (q (q (q (q (q (q (w 0x1444234d418a0e 0x351602889309a87 0x351e1298043138d 0x9cc2cd86450df1) (w 0x16b443242738522 0x22cc41446458b4e 0x249c4134d49943e 0x154c6574d4b914e)) (q (w 0x353e14285909a9b 0x12626a8c08f1575 0x142c4ff4d53953e 0xa14402830905d2) (w 0x2b7c2c749ff84d6 0x219c26d89ff0b26 0x27fe40e886304aa 0x79c29b854f10c1))) (q (q (w 0x313a29bc38d09b6 0x2d4229bc53713fe 0xfb41fb88430e0a 0xe94421470590c6) (w 0x12dc33949ff8a8e 0x2d461d2885695bf 0x239a589c3111625 0xc0418488050406)) (q (w 0x1cac02a89129aab 0x5540b4817b0f2a 0x5a451d87949aaf 0x326664c814c9477) (w 0x55451d4d59820e 0x2ef61fe8bbc9477 0x1524668822d11cd 0x79c6904d5b8406)))) (q (q (q (w 0x16412383e71a43 0x357e5b386f89abb 0x5cc3ca8d590ee5 0xcb4180815502d2) (w 0x22452c4d59864e 0x35626b1c9051ac3 0x20126b2c56f0bbe 0x1f5a6acc9271ab2)) (q (w 0x15cc3828857095e 0xc242d188650a02 0x207442c84ff09b6 0x2614430886310ce) (w 0x1f5e33189cf0cbe 0x8e46b3c02d03f5 0x15c4281823d0abe 0x29643f545038ae6))) (q (q (w 0x12bc24a85ab081e 0x18c4281870510ae 0x15d429b81930d92 0x20146ad87cf1396) (w 0x23644b189cf0fae 0x13fc26d865d0cc6 0x2184431886710b2 0x355c51d8c4e8a07)) (q (w 0x14de43384ff17d2 0x2412382ca8516a1 0x358c3f547d78112 0x14dc40285ab1396) (w 0x136c2818d590592 0x140e433881d10b2 0x15a442b802f13fd 0x14de2e484af0aa2))))) (q (q (q (q (w 0x2d9c69d82910b96 0x1b1c364867f0c62 0x64c2808509177a 0x26bc2d18985139e) (w 0x197432f86630c9a 0x96442c87b510b6 0x1f3c6ad88051aaa 0x2074431850304aa)) (q (w 0x27fe43384db10c2 0x1c2c5de85371565 0x194432689cf0d1e 0x2d9c14682971a76) (w 0x1b1c364867f0c62 0x168c28085090326 0x355c40289ff0652 0x9643e78d551ab6))) (q (q (w 0x216c430850304aa 0x207442c84db0f6a 0x28820c9c86310ce 0x19741848be9099e) (w 0x133e3738a290e16 0x357413082631319 0x14266ab8a3a8a07 0x14245f48d631009)) (q (w 0x1bcc4668d590592 0x16ac28087eb0ade 0x207442c84ff09b6 0x219443188670aa6) (w 0x1bda284c19309ba 0xca425d84b7052e 0x14de2a98a210b92 0x19fe25d84b70ce9)))) (q (q (q (w 0x27fe42183ed1ab9 0x1c5c4e780670ada 0x28ee2a9865d0cc6 0x12dc14b8d5f0b35) (w 0x251c4c284d50b92 0x313e2b686f10dd2 0x210c38587171ab9 0xfb41ff83f70a6e)) (q (w 0x216c4188329189e 0x28ec6ab85530f6a 0x9543e7825d0e56 0x34bc3eb4537849a) (w 0xc2440287d794b2 0x16ac28087eb0a6e 0x64c26e88650a12 0x219c40e885909b6))) (q (q (w 0x79c668419390c6 0x137669d82e90416 0x6ec284cc2b1811 0x8e46b3823c989f) (w 0x2b7e25d8ade9abb 0x172c257899510ad 0x26340ff85489abf 0x70c6b3c5511ac7)) (q (w 0x16542cf8d390b92 0x219430e858f04da 0x218c26e826b0b02 0x218426d87b510b6) (w 0x137c36486310ce2 0x261432e864d0326 0xba2136c7cf0cbe 0x136c2c085771412)))))) (q (q (q (q (q (w 0x197c4c2865d0c9a 0x6ac699854889bb 0x16c42e4851b0aa2 0x137443283910b2a) (w 0x197c46c898504da 0x218442f84db0cba 0x1faa26ec8050326 0x193c11c4a099986)) (q (w 0xac42ee81e90c9f 0x282415782cb059a 0x5cc3e787950ee6 0x2fa40aa8d5702d2) (w 0x201418484dd1ab2 0x137c36487b510b6 0x263226ec8590326 0x357410081ab0be6))) (q (q (w 0x136c2a8855f0a92 0x1b24318886110be 0x218c172819309be 0x15c41ff8ade9a73) (w 0x1d3c4cb87949ad3 0x35ae0aa817902d2 0x1fac6b6c9cd0e9d 0xc4c2ee82cd05a6)) (q (w 0x3564164832b0622 0x35be6b587b510b6 0x357416c8277160d 0x1fac2e4855f1a72) (w 0x1b2431885a70aee 0x218c172819309be 0x136c4308d5b0f9e 0x34e46b485cc84ef)))) (q (q (q (w 0x1f3c13b88651502 0x216c41888631ab6 0x137c363886109b6 0x16f467c42778326) (w 0x359428d87eb1a72 0x71c0e481ab035a 0xc4c3e785dd1aba 0x9dc4318d5b0622)) (q (w 0x198c46c8985139e 0xb946b7865d0cbe 0x1ed442d885909ba 0x18c4430885f09b6) (w 0x6b60c984df0d92 0x218c6ad82550f9d 0x9b412a886284ef 0x1faa136c1ad0612))) (q (q (w 0xb2416584dd989e 0x2d9c3e78d570652 0x216c42c886304aa 0x1dca583c85f0f6a) (w 0x5a40b987951412 0xc241368b069413 0x1b240d68277100a 0x64c26d886109be)) (q (w 0xffc0e88b9c835b 0x216c6ac8a290ade 0x1352136c5530f6a 0x6ca13bc40d13fe) (w 0x137e11c823b001e 0x27fe085827d05f5 0x12dc2bb83ff0cd5 0x28842e48a290976))))) (q (q (q (q (w 0x197c3318985139e 0x20c46ab8cf98656 0x6b42a9819310b6 0x15dc1bb866a9a73) (w 0x172426b84bb096e 0x26144a3856b1442 0x20c432f86651476 0x9342a9819310b6)) (q (w 0x15dc14b8c888cd7 0x15b41bb84d6852f 0x2c1c33f4a3b87fe 0x273c4a382771476) (w 0x1c2c38887130e2e 0x19ac19482970b92 0x96412e825b0e56 0x21646ab8d39049a))) (q (q (w 0x64c3da885b1062 0x9de0d688630aa6 0x19b2335c8050612 0x3c2c082b50bb6) (w 0x32b4490823905d2 0x216426788d90c9a 0xc240c987b51062 0x1f3c0d681f104aa)) (q (w 0x160643188050cd6 0x140c3f58a810c89 0x1484421872b1266 0x15bc1f683f70802) (w 0x198c38b89cf1452 0x64c42f84db0cba 0x1faa281c8590aa6 0xa5c43282cd151e)))) (q (q (q (w 0x1ed442d85950aee 0xbf214bc19309b6 0x215c08784a51a42 0xa5c2e384a9095e) (w 0x1b9c3748717130a 0x140c14bcd5904da 0xc4418a83130ee6 0x64c42c8d390602)) (q (w 0x16040d688630aa6 0x338c2de82c08a07 0x1fac55889330376 0x7f436484e10b4e) (w 0xc0418888e716ce 0x217442d850304ee 0x64c42f84db0f6a 0x33e213bc58110c6))) (q (q (w 0x79c47345038aa6 0x28ec5ce81c90472 0x23644e789470ade 0x216c32e86630cca) (w 0xa5c2a981930f6a 0xc4418a83130ee6 0x21646b585030602 0x154c0c9885b1062)) (q (w 0x1f3c12a8581035a 0x28220c9c86304ee 0x64c43341ad82aa 0x41c5704193903a) (w 0xa5e2de8c2c84ef 0x160649985038376 0x167c16081b51319 0xba4135858f0b6a))))))) (q (q (q (q (q (q (w 0xe42335c1e703fe 0x15442e48a098b2a 0x217c4e5866b0a92 0x197c32689850b02) (w 0x3554402832b0cba 0x21646ab88671ab6 0x12dc1fb8a1895c3 0xd450cc4af0976)) (q (w 0x14ec5108a291526 0x1c5c4c289cf14d6 0x2fa4267865f0cc6 0x272a549c5530612) (w 0x217c54988050fae 0x355c57088610b02 0x216c418885910ce 0x358a549c81d0326))) (q (q (w 0x172428d8551036e 0xe442ca85b10b3e 0x26142d5864510be 0x1fac6aa832b0cbe) (w 0x2b8642c8d5710ce 0x28845148a3b1431 0x273c4a380351433 0x1994535853b130a)) (q (w 0x2fa438b865f0cc6 0x216c4188309099e 0x219c2a988590326 0x273c4a38a18960f) (w 0x197c3318665130a 0xbe250cc5530656 0x79c50c83010512 0x20c4535853b006a)))) (q (q (q (w 0x154c6ab819310b6 0x2e72644c645100a 0x15bc16682cb0626 0x1b9c6ac832b1476) (w 0x1b6c38b88cd128e 0x216c27f8c890dba 0x32262a98d570f6a 0x2c1c64485ab10bd)) (q (w 0x219c6ab8ae110c2 0xbea570c7eb10b2 0x2a4c5704c898216 0x2d444214a93903a) (w 0x30a43ca805101fe 0x2bec4fe80ef0082 0x15e434b4ae18612 0x12bc24a85cb085e))) (q (q (w 0xfdc42183a510ae 0x258c1c6885b07fe 0x2d4632f89850cba 0x1484283851b10bd) (w 0x10ac4fa4cf98356 0x215c54284950056 0x210c2e283a509a6 0x15cc1ff83f716a2)) (q (w 0x8e411d800f19f2 0x23644b189cf128e 0x20c432e86630cca 0x79c2ae87b510b6) (w 0x15442a3838d0a92 0x6ac5e189ca9a43 0xab446c823909be 0x11f423d88e89a73))))) (q (q (q (q (w 0x188469c86b509a6 0x27343a782d30bae 0xcac16483110b8a 0x2b844028d211ab2) (w 0x157c2a4854703ce 0x1ed442d88310aa2 0xab442c81ad0f9e 0x10bc2bc86f691d3)) (q (w 0x12bc24a83110b8e 0x153c42b838d16a2 0x210c0f380410716 0xff41fb8239047a) (w 0x15c451d8cf907da 0x26144e789470ade 0x198c33288d912c6 0x2b86418865d0cbe))) (q (q (w 0x3bc0878a8510ad 0x21642a78c23071a 0x175c3108d389a43 0x34840f38239038e) (w 0x1ed442d88d912c6 0x10d42694d218592 0x66c56f86730b8e 0x15bc2b881d107fa)) (q (w 0x1ad4373870b1476 0xc4c40287731a42 0xcac5f48311062a 0x6b44748ae11ab2) (w 0x1ed442d883110b2 0x2a4c40e82ad0f9e 0x6ac6998cd091d3 0x146e5e9851b033a)))) (q (q (q (w 0x236428d85b10721 0x16ac42f86450f9e 0x28246af451b8fd6 0x5540b4874f0f2a) (w 0x1c2c6ac832b059e 0x1fac322851b0cba 0xa24644451b90b2 0x20143b986450b63)) (q (w 0x146c1808309062a 0x1b8228dc7eb10c2 0x23a428d46e1821e 0x146e549881d10c2) (w 0x2864474c30111cd 0x14ec01a81e71413 0x64c42d883114d6 0x6b458388050aa6))) (q (q (w 0x33c2570c2ad10b2 0x2e7411c89cb03ce 0xc04188831319f2 0xcac2b78a3b03a2) (w 0x25fc4a386e71ab2 0x1b7436d8717119a 0x6b4583880515c2 0x154c3da885b10b2)) (q (w 0x2a4c3e7881d055a 0x35ac5044ae18a36 0xd440281e71413 0x20c45358d4d0a76) (w 0x32262a9819310b6 0x35ac13683130655 0x133c6ac88050596 0x1b7438b88cd0dce)))))) (q (q (q (q (w 0x1fac2d588591912 0x1f3c40e851b15c2 0x188426f451b9526 0x219a570c5d71527) (w 0x29409f451b8a36 0x2fbc0428b909913 0x15141f34cf98506 0x10043958059137e)) (q (w 0x1b843b94d2187da 0x12a425784bf10ae 0xfa402c872a8dc3 0x352699c3ed0802) (w 0x74c1638097014a 0x11fc135826f03a2 0x17d43528d3b0a52 0x19fc30c862f0da2))) (q (q (w 0xddc25f84b715be 0x135c26a855d0abe 0x17ec1848b190ae2 0x251c33189cf0cc2) (w 0x210a04bcbe90cca 0x201206ac3f71a42 0x355c06a809719f2 0x272c27481bb10b2)) (q (w 0x193442d883110ca 0x340a04bc7cf10c2 0x15342e180d583fe 0x1a0442183a5120e) (w 0x157423984a9096e 0x148429185050aa2 0x15c426b84d510ae 0x216c41886091632)))) (q (w 0x251c33189cf10be 0x21646ab8be90cca 0x1caa137c86109ca 0x10045a888430792) (w 0xf261f683fd07ee 0x355c1848be904de 0x137c86110b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,31738066279019207557824551),(3,1805979736741068806),(5,3925385817382702699704222881551757502893400078),(11,127242025229758921382625287),(12,1425454),(14,11621863147636018077725),(17,109963310661769),(23,827043686533867342118183862342),(41,193138595101796550231355113478),(50,12215115830),(51,111225787599529900205940815),(74,309517654212968340240143351840),(75,4605433314548938416335765200791857926855065646),(78,7859258829188887683222),(105,309519165923712737481087778833),(106,8670992133476010287275),(107,1558361475654434842),(117,1058459725644046478),(155,990895282853224588),(157,1026942225639629000),(163,14020088496554242351149),(201,14362107990),(205,14905419600110310195234),(214,7895643359994905542689),(216,11142297321521979711530),(217,10847144912192706764806),(223,113808983597131),(237,1094503917570736158),(239,62871485144761566481203340),(241,70427603630808318149271692),(251,10994520702001000833034),(252,10994736874783114616842),(253,10994736881380184383498),(258,8707921672960638042284),(260,1053944579131490446),(266,212523165492200682788326650029407069528578917757329434),(303,2271877479334687806636249575604240),(306,11879694480),(307,34156139261147557071765518),(310,33618106069145009582322096114794204290354862489644),(311,30511556528836169613427263062173730423374214553648),(313,526983834202718259),(314,1378164162030895155),(315,932347937874485393),(330,96720780746995556891885600),(331,15637864614),(333,63140865383266934065693321275441217602),(362,247605237042488134778759692312),(379,846779546632380586),(416,14794739153262386675778),(423,133604757168309),(425,309514329630174497402702397472),(426,4612122915974116933661),(427,2028456387322359838346025126608906),(428,12027664488512367419398),(429,12027736550504451858438),(440,8597223194671707512982),(446,1058460275534569670),(451,8412710711340798976150),(452,8966167083895043580058),(453,1058466322915647630),(456,16376553698),(460,7343049349592778218679346689310730),(461,12175328513094859710474),(462,12175328519691929477130),(467,128105386918038),(469,70730646931632093518160014),(475,1504253408134668358),(484,53340040227017839473760762098386346044),(517,14027440272),(518,12987016787981905813536),(520,2028466291749516060052333485178886),(521,73450729886136926427529384),(523,1522279351986061395),(524,118209849516210),(539,500184299868538469886584078382),(543,8523422700980246069390),(551,73752592536779443454320793),(556,1094503917571203273),(561,16308953241),(585,37783211921949166198521888),(592,544759813907237043329574289551),(611,14832844956),(612,12987016787981636993041),(615,1020100375472462402827751743536),(620,2535581007247682056356713288040480),(622,8523359633540884643894),(623,747804643539490373091471999016),(624,194621209362531),(625,14430150809),(627,15705358563),(628,16242229475),(629,16242262243),(641,128108608282799),(644,1040432681274695846),(649,8966176069101918019757),(653,1017931171113910320),(660,1621353597059530792),(663,128108541313192),(667,291302477584231965642934744574133545697329),(677,8670987641972487217325),(688,2271899778577775247328590166507581),(689,2515288693821595292415957181939756),(690,8117274542246028476477),(691,15906472108),(704,127008761110703),(707,1945599024791339022),(708,100616455323807),(717,1675403390463148084),(720,134706416476340),(727,1751962934055714870),(728,133603280773277),(731,1053910488633172043),(743,1751936541212622854),(744,1860046026913366058),(745,1769950939722104838),(746,837768498281513018),(747,14315123789751604543522),(748,1823994135250550790),(749,1842008533760032774),(750,15089887040847405711394),(751,3023169),(752,3514655),(753,3547451),(754,309519165923766794971811274812),(755,14499591230488700059682),(757,3219725),(758,73450914556265487358607560),(759,3481873),(760,3547409),(761,127008760996006),(763,3186967),(765,3449113),(766,3547417),(768,3318043),(770,3416349),(771,3514653),(772,309514329630138468605683433504),(773,3383583),(776,16309330130),(777,3547423),(778,14647165183078376472610),(779,14794739135668052885538),(780,14499591248083033849922),(781,1801502529956790326),(782,1765473732937826358),(783,87971601817753),(784,3186983),(786,1271288134118283426971757827006145081196797986),(787,3350823),(788,3186987),(789,3219755),(792,3350827),(793,1445681871819423758),(795,3481903),(797,34155991687194967395319822),(798,127008090284239),(799,34458075451054643992690728),(800,123615100291544634567647238),(802,16242098231),(803,3383607),(804,3547447),(805,932341340804694166),(806,3383611),(807,18136064235226508149735462),(810,3121467),(812,3350845),(813,2842959),(819,34155991687204313848217632),(820,3187015),(821,427435032919996547369821147523202693955643),(822,1837531326975754294),(823,14647165200672710262850),(824,3219811),(825,14942313105852063088706),(826,15052993570294320398402),(827,3219787),(829,3285319),(831,123315045737123898500644930),(832,454634856505781752285016908601761049657410),(833,11585118278274758623261),(835,37783211994004011390222362),(837,1661872248267030542),(839,3481935),(840,3514703),(843,34458075595187426402336840),(846,3383639),(852,2842945),(853,27808651527870649867649046),(855,3514715),(857,11806208973589243494429),(860,289712427268365146958739079202),(862,3023201),(863,126457998663854),(865,824256049930616982),(866,103915929821340),(869,3383655),(874,37783101309053563100954672),(875,3416427),(876,3481963),(880,581896503633272400235494875222),(882,1053945129088696474),(886,13614206068893428342816),(887,128657021952174),(891,35365286459720864111280180),(893,109411771653769707727052827),(894,34156139261156903793066016),(895,1382641371768242182),(896,282270278225572919239466106886),(897,101167351906343),(898,57493877713855375860888194889378512922),(899,133605831188693),(900,133605831123122),(902,118761685926071),(903,24181431311140196295327758),(907,3383659),(911,133605160050871),(929,133605831139541),(947,127008023109787),(964,1053925882802675799),(980,73450729886136376336171158),(995,133605160050838),(998,133605361270971),(1001,127008761307337),(1002,8671005660219488985293),(1003,133605830910135),(1004,1589806406348177440),(1005,126456051949622),(1006,133603213525146),(1008,17780452848009533727299891914971824134),(1111,1094495120471548102),(1112,13429788191944845393964),(1113,95667176218673),(1114,12322934001327489499206),(1115,125359158403281),(1116,113813011112078),(1117,11142049619144025038865),(1118,2629919),(1119,1445673074652561430),(1120,12802603372845937917984),(1121,1292568831210160160),(1122,10551947470165694996502),(1123,103366643826839),(1124,1026942225236975816),(1125,1058459725644292241),(1126,3547457),(1127,34156139369260888915304480),(1128,1292568830941724704),(1129,837722313356206107),(1130,1094503917638443206),(1131,1026940026482163865),(1132,3383599),(1133,12986944725439260139551),(1134,8486484160886587252763),(1135,2892063),(1136,279803768724178316658479456278),(1137,1035907085978312785),(1138,711647912471961630),(1139,12617998506),(1140,12550750269),(1141,8486326530506415726742),(1142,1445681871819456550),(1143,1058466873409683663),(1144,100617260548153),(1145,1026940026280878283),(1146,8412692695292820635790),(1147,1058448728581857422),(1148,1026937277300465809),(1149,133603012305046),(1150,133603012305049),(1151,1035945575932575886),(1152,1058448728514674830),(1153,103366643630123),(1154,1094477526137757846),(1156,309519165923712734181814820878),(1157,11806425149669892284448),(1158,981870488190722141),(1159,2482463),(1160,702623118883528763),(1161,10738720910),(1162,101167351095319),(1163,126456320155706),(1164,12987016787981636935697),(1165,120960977617055),(1166,10551947470165694996494),(1167,86441775180659589822799886),(1168,11142315338119512449038),(1169,10604380193),(1170,968374535870169230),(1171,11806479192865622130736),(1172,1364608281359892494),(1173,10551974489564368805902),(1174,2629947),(1175,7490080713748104462364),(1176,14508844000472858901004302),(1177,1044962122311065775),(1178,19647258394216945615552526),(1179,3121505),(1180,1715924790516776992),(1181,100067437764751),(1182,932341340871843994),(1183,1094503917571096746),(1184,13355924648406880313355),(1185,14362787904),(1186,14362787964),(1187,3514721),(1188,2892097),(1189,1445708812874547232),(1190,2535581004224740196409047903346705),(1191,117658213605404),(1192,117659959263260),(1193,19647258394225192422604814),(1194,1589814654229069838),(1195,532377691032703401500782886926),(1196,24181431311148993462222862),(1197,24181431293134594952708110),(1198,1292586425543950368),(1199,3121473),(1200,1589806406616612896),(1201,3383643),(1202,2892123),(1203,2842939),(1204,3416379),(1205,2580767),(1206,86322065391674),(1207,3121499),(1208,119861130215514),(1209,1040449725382910154),(1210,117658348314654),(1211,8043496567099238236206),(1212,1414228693312036890),(1213,126456253759655),(1214,117659959279646),(1215,3547439),(1216,1040432131183337622),(1217,2892119),(1218,3416445),(1219,118211594100886),(1220,100617260572822),(1221,100617260621977),(1222,963869287847886934),(1223,14315123807345938333762),(1224,98967590600828),(1225,103366643802285),(1226,120407261962393),(1227,102815075917977),(1228,133606032556210),(1229,16309330098),(1230,1589797059895312398),(1231,1589797059895279630),(1232,120411020517526),(1233,1062978718233223343),(1234,102816686727318),(1235,16242098240),(1236,12214599767),(1237,1094504467595583658),(1238,120410952958111),(1239,3383631),(1240,29319698112943136232964110),(1241,3416411),(1242,1094503917571162290),(1243,968388282987126926),(1244,2744607),(1245,24181431293125797785813006),(1246,1044962120432017583),(1247,1040432130981970062),(1248,85766269542459),(1249,8929061886975671803965),(1250,133605428519069),(1251,19647110820264355939139598),(1252,264949393987766175309473579014),(1253,16242098279),(1254,102816686727321),(1255,3481969),(1256,1914091971019407408),(1257,14631010397),(1258,129206173802669),(1259,19647110820272602746191886),(1260,8634058125027915120782),(1261,1053962173465280654),(1262,34156139382775536758947882),(1263,968361341596418201),(1264,2974017),(1265,1053962723422486682),(1266,8080642281020750913695),(1267,103366643867802),(1268,133605831172283),(1269,3121515),(1270,87971601817750),(1271,102816753819802),(1272,1445688469694595098),(1273,19647258443769736931311642),(1274,247613398103517356855681695750),(1275,247607957051759260403119505414),(1276,2332724719933924086383570313297926),(1277,11142315338119445266446),(1278,19647258394225192691040270),(1279,103366643851421),(1280,121510196510876),(1281,1445688469694529562),(1282,6863008486290155315225),(1283,129207784259693),(1284,160150894595192177705677187486662724815413815695245322),(1285,68725919686685),(1286,1711498158918238268),(1287,1360181105307025455),(1288,120960977617083),(1289,103915594293390),(1290,96218677321870),(1291,13355929156954310008879),(1292,1393950400318465135298120220238428231199621130),(1293,7416487435123968778406),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,1035946125889749142),(1298,972895730905194646),(1299,1094495120404332698),(1300,13577366650333239574576),(1301,1040449725315760270),(1302,702630265642000443),(1303,8412710711340798935190),(1304,936862535503962271),(1305,837728358858350635),(1306,1067478470241165512),(1307,579425459663930110099156361358),(1308,1035928531555958934),(1309,111234162421339913628229664),(1310,16616688732438838669006218255830958086),(1311,1094477526070509718),(1312,1094477526070542490),(1313,1950091627960090650),(1314,119311374598343),(1315,29319845722916825407553568),(1316,986402131606118542),(1317,1094495120471548054),(1318,23879015370781403396653070),(1319,1094498968963555482),(1320,6715263390866586460175),(1321,1292586425544015904),(1322,120410617782426),(1323,10551929440923711389721),(1324,1094498968359362743),(1325,133056142303399),(1326,101167352160406),(1327,27808651491856696322809878),(1328,87971601694747),(1329,1292566082363932698),(1330,8634067138824709456076),(1331,11806479192865420607517),(1332,34155733486843123370377230),(1333,13356005721448725102666),(1334,109412682498185),(1335,12986944727638752886807),(1336,11806479192865420779552),(1337,104576695564619044209549341),(1338,134702725243050),(1339,1292586425275514912),(1340,29319698112917294823981070),(1341,10551803340134145040406),(1342,1589832797848731696),(1343,68916704768358342830153928),(1344,133605830910133),(1345,1040449725517127830),(1346,12765709902292852490266),(1347,1562802403186245664),(1348,29319845736440270149648410),(1349,716156463458951310),(1350,932332544308986001),(1351,1099011914909311159),(1352,133605831172279),(1353,963208628226785770182269026344),(1354,34155991763778151360233489),(1355,133603280773274),(1356,100616052662426),(1357,1589814654229102662),(1358,29319698112943136233275424),(1359,1562782060006162458),(1360,10551929453568162258970),(1361,29319698112917294823981078),(1362,13577312604388730871887),(1363,8377170021389043374715695199281226),(1364,8670996651920655474888),(1365,1873550777474809888),(1366,101167352037427),(1367,34156139337730741036646417),(1368,127008761110697),(1369,114859759342597481028821024),(1370,309517654397557380915957006361),(1371,133605830877365),(1372,1589788262728417302),(1373,118761685926067),(1374,37782510927659966457446429),(1375,1089954680358510679),(1376,1292583126337929242),(1377,7160225445169943149278860122120266),(1378,8966104026902922150090),(1379,133605831123154),(1380,34155991763778153507848224),(1381,8486475169637500305608),(1382,134155989614649),(1383,8296213655892576140887563882840074),(1384,1589788262728417294),(1385,13577312604388260962352),(1386,1058472916629209118),(1387,716158662750642318),(1388,1562802403186180128),(1389,240188176272891670370858786847),(1390,116010826260658),(1391,122408351372412926619615298),(1392,411078048925814595148352666896638757109794),(1393,8560329705974331457736),(1394,1094492921045336214),(1395,10551893412126692425745),(1396,130306826453197),(1397,11584965138294637936671),(1398,1630397080600928354),(1399,128108541313191),(1400,12765561280206010277917),(1401,133604757135541),(1402,12765561280205473407007),(1403,117269494144196338226946082),(1404,133604757119154),(1405,37781330205425513064038426),(1406,29319845686895725909377038),(1407,240188175867049786649616834577),(1408,3579082724901046706193),(1409,29319698112943135964528654),(1410,8707921672962785788108),(1411,529872492916537448010896244768),(1412,1040450275608510671),(1413,14020088505352482938909),(1414,1418702609883824188),(1415,11806208971389683367961),(1416,109962371203209),(1417,123617277192009961460531234),(1418,14765744330),(1419,4612172457219889520669),(1420,309519165813032273038830600224),(1421,15680295474736128606282),(1422,1630427866926506058),(1423,133597307232307),(1424,1094478076094898330),(1425,129207784661199),(1426,7708172377343631389729685710012442),(1427,127006881423399),(1428,34155069322960886986653713),(1429,1288108110657085466),(1430,1860065263333138458),(1431,133603012305055),(1432,101167352135835),(1433,100615380738099),(1434,1058470170803519662),(1435,1878069771875614780),(1436,2974049),(1437,1044962122311327951),(1438,4612208486017445355549),(1439,871610736541905742518072639502),(1440,819708464737247286),(1441,60147454136610015368790030),(1442,1292568831210225696),(1443,19647258430245742634549270),(1444,8412701696994047139994),(1445,14430101705),(1446,129207784677578),(1447,1040428282691272873),(1448,436961609539799465611248144405375297880124),(1449,118761685827607),(1450,259998239548057189669654773800),(1451,1288112508703596558),(1452,1094495670428696791),(1453,1878069771875745852),(1454,13577366650333239771216),(1455,4612203982417885093917),(1456,1058432781501906974),(1457,130567567578587403869487118),(1458,120960976511003),(1459,123616834470152191827386402),(1460,118761685434451),(1461,12765709898993713274909),(1462,932341891634380945),(1463,29319845722916825407553565),(1464,12766097217358431739983),(1465,827042477460455760500823244872),(1466,1932097572630626384),(1467,972895731106177177),(1468,34458075464566542386429992),(1469,2744641),(1470,454634191891773956306766173656031850725442),(1471,11806353092076122865689),(1472,14020088509751939129436),(1473,118761684885575),(1474,10551929453568162258958),(1475,118761685827735),(1476,14497276102),(1477,1558361475721682970),(1478,6715317473095985897526),(1479,127008761372873),(1480,1058448728716075162),(1481,824258249557745814),(1482,819690869933613073),(1483,122407096840658888262115334),(1484,1094504467595583690),(1485,12987070831177098764368),(1486,259998239548003133278107533346),(1487,1715924790516842528),(1488,37783211944482009621430304),(1489,1445708812874612768),(1490,11806208973589042167833),(1491,122105197422654854925770786),(1492,2028384577127457100133599765872650),(1493,102816485294234),(1494,127008761258150),(1495,819754099772031030),(1496,73450951463264434129682638),(1497,29319845686869884500394006),(1498,11806479192865622130720),(1499,101167351980187),(1500,12349530267),(1501,777500098112323837167787278395),(1502,13577366650333038387277),(1503,13577366650333038239821),(1504,127006881423459),(1505,1094477526137757862),(1506,1058449279075868826),(1507,124807925784691),(1508,1026942225773822109),(1509,309520072655047510439846445088),(1510,1044962122311000233),(1511,2150183021712667094620374800023562),(1512,37782916796570231252451357),(1513,8560329705972183711912),(1514,936862535235526815),(1515,100066162270238),(1516,127008023060630),(1517,125358889951436),(1518,29319845736440270149992480),(1519,8670987648019868508330),(1520,8670987648019868377263),(1521,515045322516465976012992290956),(1522,120960977617053),(1523,10551947455322220896270),(1524,11806479192865622065184),(1525,1328598176239796230),(1526,8523422699330979070151),(1527,102816619479190),(1528,118210050842790),(1529,13355969693751284949066),(1530,8006855301971831169081),(1531,1360178899908419598),(1532,69823878784448976383066262),(1533,120407194779790),(1534,120410952949902),(1535,19647258443765338347929626),(1536,103915862761628),(1537,1035948325248549014),(1538,1094498968963571890),(1539,2028404386888390116774549011906566),(1540,1040432681274695830),(1541,1040455772025569454),(1542,8043465016613079097377),(1543,7969822190145430036630),(1544,118210050654367),(1545,1040455773166624934),(1546,8523422700980582056135),(1547,8523413693780991590574),(1548,6862837375892594237487),(1549,125908511481958),(1550,96718234826095207838384153),(1551,1044962121573064870),(1552,128107534688406),(1553,1058470169796755610),(1554,57124143269719434202447886),(1555,120410684514446),(1556,100615985512590),(1557,101167352037527),(1558,12349530278),(1559,16376553623),(1560,995409880751382670),(1561,981834200615673881),(1562,129207784546474),(1563,15435751488),(1564,15436791872),(1565,15436791920),(1566,12214657088),(1567,15436529728),(1568,126457663111246),(1569,15436529760),(1570,13577312602188029493265),(1571,15436529776),(1572,34155733468823776722681870),(1573,134156727582907),(1574,126458199785502),(1575,127005942538415),(1576,15436791990),(1577,7139947978865406967813683114868815),(1578,7600896314770914394139),(1579,837756402579406875),(1580,12987070831177165439005),(1581,160949132097932079029763121166),(1582,126454440845342),(1583,126456052301854),(1584,12214829159),(1585,15436529788),(1586,12322934001327489499150),(1587,126457662333006),(1588,927803650880184367),(1589,927828388952268815),(1590,968376736504078478),(1591,8412557569709665771688),(1592,6899893027719043416128),(1593,98967590600768),(1594,120410080698522),(1595,1040455773099507878),(1596,1094503917638443174),(1597,102816753819818),(1598,101716571013289),(1599,115459191160925),(1600,837765749569536142),(1601,113256207884305),(1602,119857237205085),(1603,1860030631871332366),(1604,1288112508703596570),(1605,12322906976431257542726),(1606,12322906976431257542670),(1607,118208238706845),(1608,1094501167718318230),(1609,1040455773166624953),(1610,564566853982301698837080866956),(1611,7600842272125008134288),(1612,846779545021571226),(1613,127008760971369),(1614,37782916841612276182507549),(1615,8633787863964255625246),(1616,65289410570967669760229521),(1617,133053122068510),(1618,927841585306673206),(1619,126454441336862),(1620,12765628834750780792858),(1621,990912328639144093),(1622,124825538748690652589318155),(1623,13355929156955920621615),(1624,8043492053604476100638),(1625,129758144315435),(1626,7600878243190485016591),(1627,12987016787981637378080),(1628,8412544060559849750687),(1629,1035946125620854867),(1630,851281496925184150),(1631,8486475169637231820950),(1632,309519165923789313519502458912),(1633,100616052662429),(1634,133602945056927),(1635,13356005721448725102634),(1636,702614872478982169),(1637,101167351988383),(1638,824246703410593945),(1639,927820695659610193),(1640,129207784276138),(1641,932346290217803935),(1642,12765628834200420999194),(1643,13355924648408021327914),(1644,1058442681200779430),(1645,62871780364736984255660168),(1646,968375087236792473),(1647,73450729886136926427553966),(1648,124806650757288),(1649,8412557571359201657000),(1650,8929151952371149840465),(1651,120410080772283),(1652,1099011914909573335),(1653,123615100178952994213257226),(1654,990912328102273181),(1655,68915671624569631903293594),(1656,1094478076094898346),(1657,13023964328121953026096),(1658,18777373889419200718953653516160606242),(1659,1058470169125691562),(1661,1040432681274720431),(1662,69823878640316744065187990),(1663,1040418382992457758),(1664,8523364137141049614495),(1665,124806986391724),(1666,19647258430254539801411598),(1667,10551929462364255281166),(1668,927840490828922958),(1669,86446239585456102966550542),(1670,981897975645864011),(1671,96768768655403),(1672,8929151935873978343439),(1673,133056342933559),(1674,963870386016215063),(1675,6862891406993494630427),(1676,7896044219949998620695),(1677,225322920576877649162462814222),(1678,98967590600800),(1679,1035926881885814886),(1681,225322920576877649162462814225),(1682,8966144560948835467414),(1683,134156727763095),(1684,12322780866295170981919),(1685,411077715929231053555777641852316439298054),(1686,8966176086144348250290),(1687,1094498966815842487),(1688,133604757151922),(1689,529900906031006659969305722961),(1690,11806425149670160719904),(1691,11806208974138932191257),(1692,68627358840714616415199425797950881832),(1693,777516413555760094553181634604),(1694,134156727550135),(1695,15906209933),(1696,197919140020263),(1697,927794302950825999),(1698,23878056036510077672480790),(1699,19647110815760756311769105),(1700,95667175694383),(1701,11806970107764993884208),(1702,109412398870107956040917039),(1703,1099011913835569335),(1704,14497276083),(1705,27808651491857247890653210),(1707,7895994646814563770401),(1708,792346307286115673470891655216),(1709,129207784399023),(1710,747805852612901954708832616486),(1712,1094498966815826071),(1715,581900130668954163450116677718),(1717,7896048690010092216353),(1718,7896048737845357756440),(1719,8296297874203106841439874941722672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc37086811085 0x148c282855d095e 0x20c42b9857109aa 0xf242fac86110b6) (w 0x198c33289cf128e 0x80c67883010656 0x21646ab826f100a 0x26bc04b84e510be)) (q (w 0x217a04bc7cf10c2 0x9be2d5864509ca 0xe741d28b731085 0x19a40f381ef0a9a) (w 0x19bc4c782390d0a 0x15741bb84b7000a 0x135c26a88570aa2 0x20c43048b190ae2))) (q (q (w 0x21844d788d910b6 0x19944a38663139e 0x7be42c81ad17d2 0x3bc42b8c75058d) (w 0x50c0a0891d014a 0x10402b8a5b0f2a 0x210c39583e707ca 0xff41fb840116a2)) (q (w 0xc245f481ef07da 0x272c3f580970c16 0x21841378859035a 0x143178d5c83df) (w 0x157c1bb84b715be 0x15c426b84d50aba 0x19944e789470ae6 0xdb4017439d8cc6)))) (q (q (q (w 0x12ec370867f1086 0x20c426b84d5095e 0xf26344886110b6 0x34e40d9800103f5) (w 0x175c31686211aba 0x273c2b981d10c2a 0xc4c16483c90d76 0x35bc195832d0622)) (q (w 0x1ed442d8831073a 0x6b43f589af11b2 0x27f21cec80510b2 0x15341f381e70082) (w 0x210c1fe83ed16a2 0xf9a1e4c85907ee 0x1c12344c54d141e 0xe342a282fd01de))) (q (q (w 0xf2418086890e0b 0x9bc0d6896311b2 0x21641fb884307da 0x104002823c8793) (w 0x15bc2e383e70b2e 0x273c1e485510a82 0x236432f8663130a 0xff41f689cb04de)) (q (w 0xfdc42186e107fe 0x239a1e4c86510b2 0xc0438286890a86 0xfdc42183c90656) (w 0x7bc402839d07da 0x23644e58859035a 0x9bc3f5809712c6 0xe942a641ef90c2))))) (q (q (q (q (w 0x1a040f38843073b 0x15442ae84b70472 0x215c28385230a0a 0x182458c857109aa) (w 0x26bc46c885b1062 0x251c33189cf10c2 0xb1a1e4cbe90cca 0x6ac0a18287014a)) (q (w 0x10402b823d0f2a 0x2d44421872b07ce 0xfb41fe83f70802 0x182c1848be90792) (w 0x217c3f5809711b2 0x7bc2728859035a 0x17d21e4c86104de 0x198c33289cf128e))) (q (q (w 0xb2446389048a83 0xa14195832d0602 0x2d4418087048a87 0x134c14d85510d12) (w 0xffc1fb88430dc2 0x26144a383ed07fa 0x150c32f86650a82 0x21640d683c9100a)) (q (w 0x7bc2ba84e510be 0x236442d8831012e 0x9bc3f58963135e 0x146c40e886710c2) (w 0x7be2148a10812f 0x1f3c5838d5710b1 0x8221e4c1931a9a 0x219a2a0c1bb00b2)))) (q (q (q (w 0x21621e4c8050792 0x14ec0f380351412 0x216c4188a6b0aa6 0x25c1e488670326) (w 0x135201ac81d0e2e 0x35b204bc5710b8a 0x20c46b7867508f6 0x134c6ac82c910b6)) (q (w 0xffc1fb88430dc2 0xcac402809707fa 0x219c3f581ad17d2 0x2074430826f10b2) (w 0x1b9c35a865d0a36 0xc4c1364097806a 0x20146b5832b0622 0x197442c8867099e))) (q (q (w 0x14c427384ff0dce 0x207428d8035012e 0x25e02a814e806b 0xd920d6c3bd0ac5) (w 0x9245d6851f00b2 0x167c6b385c884db 0x1fac32283910b2a 0x219c13681b70376)) (q (w 0x2ab21e4c65f130a 0x79c0ff82e91a06 0x9bc3f581bb048a 0xf2632e864d0792) (w 0x12fc42b89c50ee5 0x1352267c4a9095e 0x133c28dc5cd0ad2 0x194c32689470e16)))))) (q (q (q (q (q (w 0xb2c30a862d1a76 0x6ec3f58645055e 0x9343da885b04da 0x974395825b04b2) (w 0x9543e788591aae 0x13722a1c8670612 0xca4164854304de 0x974395824d0792)) (q (w 0x1f3c42c8d5710c2 0x2074184803504aa 0x133c2e643c990ce 0x261433585490aa2) (w 0x216432e865f0c9a 0x2b742c944dd90ce 0x137419482c9050e 0x219c18488591aae))) (q (q (w 0x91406a8c2c89bb 0x26144a3851a81ab 0x34f228dc65f0cca 0x143a2a1c5cb0b2a) (w 0x210c2b58d33069a 0x1b2c4a3840d09aa 0xb242a1870b0e26 0x6ac267851b0652)) (q (w 0x272c3f584dd01aa 0xc241e4885f0b56 0x219c430824d0326 0x9543e788591aae) (w 0x2b4206ac81d006a 0x133c3ee84d501de 0x210c3ca84e907ee 0x10402c80550376)))) (q (q (q (w 0x9bc12282470fd6 0x3544028d5b0406 0x93442c88671aae 0x97439582550f9e) (w 0x356430881d006a 0x12ec25b8a3b16a9 0x199428d89cf128e 0x169c19485370cc6)) (q (w 0x1fac6ab85530612 0x9b40dd885910ce 0x93442d883109fe 0x1cac12a87cf04b6) (w 0x35440e803504ba 0xca4267851a8327 0x21644338d570612 0x64c42f89cb0793))) (q (q (w 0x207401a82550f9e 0xddc2cd8bca8327 0x15ac19fc6f9067e 0xb2c29b8b67173a) (w 0x219c3f585530b4e 0x13fc13681bb10b2 0x96412687b510b6 0x1cac12a87cf04b6)) (q (w 0xc9419080d504ba 0x288226ec81d006a 0x14dc2b584cf1272 0x272c2d1885910ce) (w 0xc8419284dd10be 0x35440e80350326 0x9541e487ce8327 0x64c275881d006a))))) (q (q (q (q (w 0x2e721e4c0d50a62 0x1fac1658b67067e 0x154c29b856b189e 0x219c1648321064a) (w 0x15d427f83c910b2 0x216c0c984eb09ce 0x1f3c12d82590f6a 0x14c440e803504aa)) (q (w 0x2343ee419381aa 0xa244c6859303fa 0x6ec3f586451502 0x1faa136c26d036e) (w 0x217c2d589cb0fae 0x42c3b9426d84da 0xc86180831505f6 0x14dc510856b1271))) (q (q (w 0x219c6ab84cf0642 0x13ac144857510b2 0x1f3c12e872b04da 0xd4126881d04aa) (w 0x64c40280d50a62 0x35625784d4806b 0x64e2ed867d06b5 0x14fa136cb5b0cbd)) (q (w 0x193438b82ed16ca 0xd601a88628643 0x17ca192c0fb0b9d 0xf26272833f836e) (w 0x3112267c3ed1461 0x93412344dd84ba 0x173429a84988a37 0x26144d98b248a6f)))) (q (q (q (w 0x158e35a840c8a87 0x173a06ac40101a9 0xdcc4fa456b809e 0xeec013843d001a) (w 0x4fc26984d50b96 0x1c2c08f811d0282 0x193430385e1128e 0x3cc25f82eb0ca6)) (q (w 0x12bc5d94027861e 0xff467a43bb81fe 0x17d630581408be7 0x181e5098b2d0cb9) (w 0xbaa335c4b115e1 0x7b43f0467d81e6 0xca415782ea8d13 0x8e415a82e88dc3))) (q (q (w 0x193a37cc8d90c9a 0x197449382af0562 0x1762327c3090df2 0x14a237cc04d0092) (w 0x8642b8856f06ea 0x34543ca47058426 0x1f3e487823a8e57 0x25e425780ff0a85)) (q (w 0xd0430d47e181fe 0x1864352847e8fd7 0x874114854c8d4b 0x32b450c853c8453) (w 0x197438b81f10aa6 0x216e18482550656 0xba2483c1f105d1 0x294462493996f2))))))) (q (q (q (q (q (q (w 0x231448a82ea931b 0xcac32e860b0c9a 0xfdc2b9491581fe 0xa7c15182c09413) (w 0x2866028891c941f 0x285a518c4b50a85 0x6d46164a178726 0x2ab6280856e94b7)) (q (w 0x8ea568c5070479 0x9d2578c253008e 0xc6c5d746ff8dfe 0x12bc5294b078632) (w 0x2c961a6851c94a7 0x1b1617d86c505fd 0x8fa596c3fd0ded 0x625a8c143121e))) (q (q (w 0x6ac11b8b5b8492 0x1bfa11bc24d0082 0x116c55c46ff8322 0x1aaa55cca8909a6) (w 0x2ae655c845308ae 0x184c4d78d0707bd 0x26ea5b2c6c10d6a 0x2d9426b845708aa)) (q (w 0x2d9625785ca9377 0x1dc25d6c0431269 0x16943c14baf862a 0x2eb61298bac9797) (w 0x320c39483f70e6d 0x320e296851c98eb 0x1fe2656c04d172d 0x16b43a24cf58b5a)))) (q (q (q (w 0x341e130824699f3 0x32d43c54d2183fa 0x34ce0d58b24996b 0x114468a80af0e7d) (w 0x34e60288142815f 0x6d41244d3b8156 0xb8c0744d5584c6 0x2aa42a34d57803e)) (q (w 0x35662ef856e9553 0x6a26afc6111129 0x11c4fe4d63912a 0x9545694d6584a6) (w 0x206c023872495a7 0x35a62d1887c9acf 0x35ae56986bd0819 0x35b620686bd1549))) (q (q (w 0x29f61fb8a7d0819 0x1cb26b7c3931509 0x1e9a6b8c73b095e 0xae411e4cb19962) (w 0x22aa6b9c65d11b2 0x21ca6bac781062a 0x242a6bbc78101ea 0x1cca6bcc40d1292)) (q (w 0x19d26bdc7210b56 0x135225cc4bd0972 0x184c5f34d7d8952 0x197407785f49aff) (w 0x2ae607f8ab88beb 0xbaa6c0c5a910dd 0xb241624d83851a 0x8f41968d858356))))) (q (q (q (q (w 0x362618487e09b0f 0x2a6c5c5ab101d 0xee42b0400b8bd2 0x1bfa2b0c5c70b96) (w 0x16b43f44d8d8622 0xca44858d749b1f 0x364e07f87e29b23 0x2ae26cac03d025d)) (q (w 0xcc1cd4d97895e 0xac41598d448737 0x35ce6b989c69b33 0x2da6cdcd99065a) (w 0x63411f45f98bf2 0x19743704d9d831e 0x1b86306860b12d2 0x12526cfc39303f5))) (q (q (w 0x5ec38d46a98d52 0x169c5b04da182e6 0x27e424b4b618b56 0x16b443149f98932) (w 0x154c4284da38ff2 0x169444f4da5909e 0x1dca42fc9cb10be 0x2840734bcb9796)) (q (w 0x12bc43840a18916 0x8ac0974da7914e 0x16ac412422b863a 0x36ae0ae876c9b53) (w 0x171a575c1f115d5 0x8740d44dad92de 0x1f6e2d387da9b5f 0x344e3ed8d130ff5)))) (q (q (q (w 0x2ca26bfcd7f0d61 0x2f9a594c39301ea 0x228a6d8c4b112ba 0x29ca6d9c81303e2) (w 0x1443c64d7f9afe 0x30644094db59006 0x36de2d1889a9833 0x8126dccb610f15)) (q (w 0x15441334dbb89f6 0x1c2c510426783ce 0x1d740bc88289b7b 0x5a40b187489b7f) (w 0x5a40bc873e9b83 0x1d142d587589b87 0x58c0ae873c9b8b 0x1cfc0b687629b8f))) (q (q (w 0x22440d44dc79b8e 0x372e1fb8a769b93 0x20926e6c86d0351 0x88c5cc4dcf8b46) (w 0x12fc42a4dd1927e 0x12fc3c04dd38ee2 0x11e44334dd59156 0x360442b4dd78ec2)) (q (w 0x219c2d488a090af 0x2114023872c9b03 0x376e6d288549bb3 0x37763ae816d0f01) (w 0x377e42a8da50b99 0x11c26f0c085094d 0x3fc43b4de38a2e 0x1446244de5902e)))))) (q (q (q (q (q (w 0x205c0f888a69893 0x37a62d1889c9bcf 0x168c4294deb9152 0xfe46434ded909a) (w 0xd8c2374c878d6a 0x37c62d188a09bdf 0x29126f9c36311e9 0x3d4403446588ca)) (q (w 0x2ec52e4a458ed6 0x8f428683de94bb 0x1bcc373897f135e 0x311612b8c450a1b) (w 0x2a526fac4011451 0x23143ba4a9584ae 0x24a411d4df794f6 0x37e63bd81a89253))) (q (q (w 0x37ee44d85a910c1 0x37f63ae847910c5 0x37fe38d84010f01 0x2182700ca2110e5) (w 0x16a43b94e038f12 0x11e44024e058efa 0x11e43b948058e8e 0x1d9c0304e078e7a)) (q (w 0x382e0898a989c13 0x32c0a68e0902a1 0x344668887389c13 0x3522117c22f1a7d) (w 0x13e41c44d3f8466 0x27fe18c89fe8713 0x2ba137c5ad04dd 0x21c46340af855a)))) (q (q (q (w 0x34b61448d2c918f 0x2e7265ec2a31979 0x63c5d44b9d89e2 0x6b627981ac9753) (w 0x351a5d6c1651759 0x5645944d4782ca 0x9e0ae802682b3 0x28f2382c1970e09)) (q (w 0x13942c641918322 0x2af60b98abc947b 0xf72594c15d1b61 0x5146364d4987f2) (w 0x88e11181a8828b 0x36c6161808f1445 0x1cd2706c55310fd 0x383e0f88db304ae))) (q (q (w 0x1dda484c3fb1211 0xd345a94e1182ae 0x384e2008d7096a7 0x127a484c2571211) (w 0xc3c33e4e158846 0x2da62398b689c2f 0x18fc27784f3195d 0x8fc109828f038a)) (q (w 0x7c44908aeb05da 0x183c4b486d70c6e 0x32a20e2c0ff0c1a 0x3e4258840d12ca) (w 0x1440e28a18851f 0x2bae141841889df 0x2682657c2870831 0x370c3c749a18192))))) (q (q (q (q (w 0x5dc3924e199b82 0x1e409280749c37 0x1ffc0bc874680eb 0x1ea614287a8824b) (w 0x28e270ec17f1531 0x32da70fc2830192 0x6044cb4e21928e 0x2a2e02a8a8a9c47)) (q (w 0x38962578b9f16c9 0x322a713c08f058d 0x23ac5f74e2987ee 0x38ae02a818a91d7) (w 0xbfc17d81e71849 0x23b6476832a984b 0x38a70dce1b0e91 0x2cd2071c0990306))) (q (q (w 0x36ac3c74e2d874a 0x22c0428a389b57 0x38c614182fe9c5f 0x5a43b14e338406) (w 0x1e4a6d5cdab02e6 0x1e7a71ac81b02d2 0x256a71bc82502d2 0x322a4adc5050a0e)) (q (w 0x5f4666465b8cb6 0x23ae14188ea9c73 0x3a256ec08f15b9 0x1db21c2c381070a) (w 0xda271dc82d097e 0x2342c94369870a 0x5e438c4e3d8116 0x15c0a84e3f82f6)))) (q (q (q (w 0x390e38384c49c83 0x36843b681710e49 0x1e740b4882282e3 0x36264b48d889b43) (w 0xbaa722c0c91a49 0x199432983291666 0x391e0b0874c9667 0x92412581dd18dd)) (q (w 0x13dc0d28dba9c93 0xa1c21385929b77 0x3936230849e9c97 0x18ca601c0c91805) (w 0x2842319c90b04aa 0x9542b74a11884a 0x1dc470b88029c9f 0x9346874e178f26))) (q (q (w 0x2be057872a9a1f 0x2422299c5330471 0x107c532472b808e 0x31c3e34909868e) (w 0x1cdc0ba875c9ca3 0x395612e86d49ca7 0x1cc03c8227007d 0x1e618a8a20807f)) (q (w 0x2c52113cc15115d 0x34c40a4c15874a 0x1c8a72bc739114a 0x3bc1754e5984ba) (w 0x39764df80189cb7 0xc9e4e089f1064d 0x21da32dc65b1951 0x27c645388551952)))))))) (q (q (q (q (q (q (q (w 0x21c26c5cd8b0fc5 0x7c44ac4e019c02 0x125c7004e5f8726 0x39864c289b313e2) (w 0x13d434c81cb0c2d 0x105c5f48ab3041a 0x1a6619485cb085e 0x206c41685531939)) (q (w 0x20a43b6881f104e 0x398e07f8496993b 0x32fa345c68b1451 0x16ac4374e658196) (w 0x7c43274e678fda 0x1fdc2d5889a9cd3 0x38d671a88469cd7 0x39b643f8169104d))) (q (q (w 0x196a737c169103d 0x5843a9465b81fe 0x333c0694e719042 0x39ce41088810e5e) (w 0x1cbc1848ccf1ca9 0x3956410888110fe 0x96414682b30c7d 0xca446282eb0396)) (q (w 0x233430985e317d2 0x3fc1848ddf0e2a 0x212442888451036 0x25bc5104e758f26) (w 0x34343cc830915ea 0x2084440886910fe 0x39be73787969cef 0x32a2736ce6d0f41)))) (q (q (q (w 0x257c5da4e7992c6 0x1d240ab878e9cf7 0x58439e41578eda 0x3e41878d529cfb) (w 0x30fa73fc3931aa7 0x207a740cdc502f2 0x5546474c0d981a 0x20a41fb84d89d07)) (q (w 0x156c35c4e8586a6 0x72c3df888f085e 0x2ed45108b650b9a 0x1bea217c3091566) (w 0x10bc4148a210aa6 0x32a41c984951d0a 0x1c5c4b186c1119a 0x134c35b89850d6a))) (q (q (w 0x207c1848e00885f 0x2dd65ba87129d0b 0x3a1e4398e8507ee 0x39d2587c25d161d) (w 0xbb273ac8551c6a 0x398c18486998d32 0x1e843de882701fe 0x178c4b18985085e)) (q (w 0x1b0435a86b7119a 0x2dd45104e8989a6 0xc240b487a307ee 0x3a2e4b284d096eb) (w 0x20a43c783f715ea 0x3a24736839316ea 0x34cc11e4b759d0e 0xe4c37d8ca89a67))))) (q (q (q (q (w 0x22fa37dc71712c6 0x1fb245fcd370152 0x25e42a14e6d8b56 0xd0c1a284c49d13) (w 0x14fc58f84949d1b 0x19341c981f1120e 0x135258fc71712c6 0xfe40238c87990e)) (q (w 0x1d4c0ba872e9d1f 0x178c49c4e3f9c7e 0x390a748c8cd176a 0x2ec65d884e5079a) (w 0x11342f189790b21 0x173426287150882 0x25e62548551079a 0x197432f864d1d11))) (q (q (w 0x3a261648bb49c87 0x6432e860b1431 0xbac4968bb49d27 0x3a560288018925b) (w 0x2a7e07f8a9f1cc5 0x3a5e40d83091bbd 0x11a44d7834d1915 0x1794510840f0e16)) (q (w 0x1adc20645e587ee 0x288458f870a9d33 0x3a761bb8b9c9d37 0x1adc2f186991cc1) (w 0x103449b840d0d82 0x39861f986968d33 0x258c4a3849509aa 0x1ae274fc65d0cca)))) (q (q (q (w 0x2ed45f48ab30396 0xe4c21784351d3e 0x17342e585590ab6 0x10ac1f78e608ab3) (w 0x251c24a84d51cc3 0x1564385871312c6 0x3a722acc393085e 0x28a42688067039e)) (q (w 0x1bec1fb86b50dce 0x20a441388210aa6 0xc2c18687af1036 0x5a42ac41cf8612) (w 0x15d43df888f0f46 0xc3622885e51052 0x3fc0b48e430d31 0x1ef445188270f42))) (q (q (w 0xd345e045598aea 0x273c645853900ce 0x1c2c38889af0e2e 0xe4c510855307ee) (w 0xc36186855880cf 0x73c7288e771cea 0x12a422884ff1762 0x36b465445e58aea)) (q (w 0x97439946998aa6 0x39c09480768df7 0x1ca41f6874d0306 0x93402080a501a2) (w 0x134c06a84d50592 0x2ed45f4891f118a 0x3624721860d0d6e 0x1e4c71a830901fe)))))) (q (q (q (q (q (w 0x12a442388511036 0x11441868e768253 0x1c4616f8cdc861b 0x1824360825b1d21) (w 0x182412c83f7081a 0x2d841fb87111c32 0x36e43d1879b0f32 0x151c0f3858b153e)) (q (w 0x13141e683c10a9a 0xc34565840f0882 0x3a342f285750952 0xc362638e510252) (w 0x1ef6510896f1951 0x103c4648cb3153d 0x25e43de85591596 0x20a43c7882101fe))) (q (q (w 0x12a4228830d1046 0x39440948e8d0bca 0xebc37b430d898e 0x1a6421a84c506a2) (w 0x209c5ba87070cb6 0x20642ba84a909ce 0x208441483f7104a 0x10321a8c78f01fe)) (q (w 0x162c35a87111b82 0x23247318b4d12c6 0x1f941a88acb081e 0x1e3c41288210b56) (w 0xc2418588231052 0x3a347288129061a 0x12a422885e5098e 0xc2e4b487e08253)))) (q (q (q (w 0x327c3d1430d8c1a 0x10347288e6e86a3 0x2ec47428713128e 0x21cc42284a910d2) (w 0x32cc49c44358252 0x2ed4742825b04b2 0x23342f1898517d2 0x135436086b70b56)) (q (w 0x207c184887310d6 0x30340608cbe8ab3 0x13141e685591cde 0x12a456584411192) (w 0x10d4437886d0aea 0x211443483f71d1a 0x2bd2094c12910e6 0x1e9a21ac16915b2))) (q (q (w 0x229c1c984351ca2 0x12a44428bb107ee 0x22ac416887710aa 0x399463044358252) (w 0x2b6c3d345599142 0x2b2c1fb840f0ab2 0x21dc2548e8d110a 0x4a4455882d10aa)) (q (w 0x56c73e4129886a 0x15665ba8e76886b 0x1d3474b8179173d 0x22022f2c8471036) (w 0x3a6c43f465b9c1a 0x36f46df47e19102 0x25be2ba842f163e 0x209c12a81790c11))))) (q (q (q (q (w 0x25bc451875b07ee 0x21a23f0c1cf0fc2 0x154530496f9d0e 0x395443f87bd02fe) (w 0x19c6df49799102 0xb3c5bf4a61885e 0x134436088cd104e 0x2984451875b07ee)) (q (w 0x16fc680806512f2 0x25bc0e787e10032 0x2ec424485e50ab2 0x15d4254845109fe) (w 0x73e09484c708e6 0x2aaa3f0c3091049 0x29863c98e351b12 0x9ac24a8967120d))) (q (q (w 0x16542c6858f081e 0xe4c58f870b0b96 0x163e410887f0612 0x163c18489790031) (w 0x392c740458f9042 0x10bc7258e6a920f 0x11cc2ba84a9120e 0x131c2c784e70912)) (q (w 0x12240e784e70bca 0x25bc254812908e6 0x122423984a90bca 0x298440d442f8252) (w 0x10bc2ac8847108a 0x11cc2ba84a908a2 0x34f4032442f8252 0x21f42df85b30b56)))) (q (q (q (w 0xba415789388ab3 0x17340e582171966 0x23342f18985176a 0x2e8436086b709ea) (w 0x163e18484d3148e 0x163c0aa8cc31d01 0x179624484730952 0x241e2df85b31a79)) (q (w 0x16ac3f280cb1921 0x15d42ac85e5104a 0xf040e7842f098e 0x4a422384c5079a) (w 0x2ed41648cae8ab3 0x58445f8e430fde 0x1e643a9830901fe 0x122425488691042))) (q (q (w 0xf041e6858e8bcb 0x32ea2c7c4a908e6 0x1e3c4628e63014a 0x184c4b1858f103e) (w 0x386426986c10d6a 0x122421785590bca 0x11cc2ba84a9039e 0x73e0948447098a)) (q (w 0x1b3a217c553142d 0xfdc43945598bd6 0x79c691458f908a 0x17ae1c98a6a8bcb) (w 0x259e4348a190f31 0x25be0b48a8715e9 0xb3c06c8431082d 0x176c3fe80a50d36))))))) (q (q (q (q (q (q (w 0xd34008892508e2 0x22ac53488b50082 0x3fc24a87a7081e 0x27c41c980ef0202) (w 0x1f0c2ba8451114e 0x17f443b88551082 0x1ad44b189af0d82 0x12243b0817909a6)) (q (w 0x1ff2080c4a908e6 0x2ec445085ab120e 0x4a4442882d0202 0x13e45e94101839e) (w 0x1dc2094c4f70342 0x10320e7c8450cd6 0x56c3cc44319586 0x25e66d588210eee))) (q (q (w 0x27c623580870b25 0x285e04c80bd01c9 0x29863c983f70f45 0x29a671f8e1b1041) (w 0x20a22b1c9630ac5 0x26f400c49119222 0x2a7e1fb8dbe950f 0x39ac6208b710b19)) (q (w 0x5ac3b14aab89ce 0x55e0ab84350e7e 0x1fe221acbaf10a9 0x34d2561c75d059e) (w 0x9fc6374adb92be 0x2bd61fc8afe84ff 0x9fe17e827f05f5 0x134a57fc2890dc9)))) (q (q (q (w 0x1ad424a83dd1cc2 0x183c30589b30d1e 0x103c5a14b1f8c1a 0x2c825a1c46b08de) (w 0x41c4ef4b618216 0x1ab436c85ea96e3 0x2e7e1fb88a296eb 0x1b9c20683231451)) (q (w 0xfdc36d8717128e 0xc473c86e68647 0x18c45b381f71452 0x29ac29e84e10d92) (w 0xfdc18983110646 0x20241c980670aa6 0x202c40b87ff1026 0x13fc3d688031022))) (q (q (w 0x3f45d441f78466 0x4fc29d82cb04b2 0x184c38b83290656 0x1c5438581c3119a) (w 0xc0418d8ddf19c2 0xd3c23580a50b62 0x213c42484db0466 0x1b2642888551b4a)) (q (w 0xbfc38581e70ba1 0x16c418081211bbe 0x38d43c986c90b16 0x206c4278da50fd2) (w 0x7dc72884db10aa 0x28822c5c4a90aea 0x21fc44085eb13d6 0x2c7c0a145d1910a))))) (q (q (q (q (w 0x1cdc13182490082 0x10c444787a315ea 0x170a218c57508a2 0x2d9402085951c92) (w 0x1adc30989850286 0x1e84451840d0d82 0x13dc2188393114e 0xb8c00f80ec8863)) (q (w 0x174421889231c32 0x4ac18d812719c2 0x16c428b85110602 0xd3c2358469014a) (w 0x162c72884db0952 0x12a42ba81f7084e 0x16cc144859081db 0x15d40fb842701da))) (q (q (w 0x16d45e140ed8952 0x109c0768d4f0376 0x3b6254857503ee 0x21544278da50a75) (w 0xd3e0db8c828257 0xc6c218c33f0351 0x2a0426283490b62 0x12a40fb80ed0e0e)) (q (w 0x3b626381010aea 0x5e40fbcba31839 0x206c42887e90e9a 0xe4c5cf4349908e) (w 0x22122c5c3e107be 0x122455345d18cb6 0x28a46b586e7024a 0xe4c12a83f70aa6)))) (q (q (q (w 0x1ffc40988090032 0x196e4018811102e 0x196a364cadb1441 0x2bfa383c4a90b62) (w 0x12a432d87070242 0x9540288c5a8243 0x22045fa87990ea6 0x34e232dc8210fde)) (q (w 0x1e8c3ae87078152 0x58432d49eb8ff2 0x196e41087990ea6 0x131c08080ed0241) (w 0x91426d8aec81db 0x9340db833f0e2e 0x380436a8dcd0e16 0x16c418083190636))) (q (q (w 0x21cc1fb88710aa6 0x39bc5b88c0c8243 0x21a409087d11ad6 0x207c43888730aa6) (w 0x3b44228877100e 0x3b626381010952 0x203c72585ab0fc5 0x49c608412189ce)) (q (w 0x1ad462946d58b62 0x2aac04489631886 0x1f4623984e70b1a 0x1c5c29e81e70fb9) (w 0x1a642e380ef0e16 0x311c2a987d10b2a 0x12247358c630726 0x13542828e368fa3)))))) (q (q (q (q (q (w 0x1a3c35a8c8b0ada 0x258c2a983f7139e 0xe4c24a8c470d5a 0x318c2078c431cd6) (w 0x3a3436a87d11596 0x3b408081211882 0x392a090c4a9098e 0x486076812109ce)) (q (w 0x4844378e4b1cd9 0xca2076c0ed09ce 0xf044d1412191d2 0x111c5654505879a) (w 0x4046c544418882 0x15b60b28ae68203 0x4060768bb10201 0x53c0a98127118d))) (q (q (w 0x41c3ee4127820e 0x5542068c42829f 0x8ec31c89471822 0x53c0f381270082) (w 0x30fc00c84a904aa 0x1444ce4127988e 0x5e41678d78829f 0x1f462138aca8dab)) (q (w 0x370c6dc814f0819 0x311c61f865b04aa 0x11cc2448349024e 0x79c00c84a90fa2) (w 0x131c08085050a9a 0x110426283c1079a 0x3b674680ed1762 0x40612a8db50475)))) (q (q (q (w 0x3b4093c9070e3d 0x53e12e89c681db 0x1943c54349808a 0x1e040b988808883) (w 0x1fbc0b4878a898f 0x53471581528cb7 0x23a606482c68fa3 0xb1c164826b13e5)) (q (w 0x62483c1bb1812 0x2bc3c5499d848e 0x12d46a940af9a2a 0xe442cf81a8954f) (w 0x1df4187880e9557 0x4fc4628d1695b7 0x2bd6022814295db 0x15cc2b882191739))) (q (q (w 0x2e7e0218142963f 0x18f25d4c39f12e5 0x25cc2028baf97b6 0x1ce4054814e9763) (w 0x302c5ea80591946 0x5e416788a909d6 0x23cc3af83a10082 0x12245ed88831be6)) (q (w 0x19141b188950902 0x344c31e82ad1a26 0x23ce4158645055a 0x95c5648b270479) (w 0x24ac3d2805b0fbe 0x2464360897f0c26 0x1014454873902ee 0x12245ed88830ebe))))) (q (q (q (q (w 0xfb41b1889508e6 0x23cc515804112e6 0x18f432282ad1a26 0x5de1568d130c8a) (w 0x23ce12a8d731215 0x23ca593c2551055 0x23ce02882551b32 0x15aa5e0c3150b95)) (q (w 0x4fc0a185d701e2 0x27ca078c2b30596 0xf7a2b5c2b70566 0x1141a489f396a6) (w 0x12fc3c181830e72 0x19944d7894709aa 0x20ac32284890cba 0x220c1fb88ad02aa))) (q (q (w 0x2d4e0bb88531152 0x9743c181830e71 0x20ac5a9832d14ce 0x2d4e45688a902aa) (w 0xb3425f895d01e1 0x1ad42f3800a81e3 0x182c18985ef0d1e 0x97457a89350c1e)) (q (w 0x9644b0400b808a 0xc5425f80f109aa 0x2c39c81830f06 0x2d4c15982cb059a) (w 0x33c3e0883f1126 0xfdc45681551056 0x5dc42988a91106 0x1ce418a894c8017)))) (q (q (q (w 0x1e940be81810f06 0x22a445683f70016 0x5dc42981551106 0x2dc43c1400b9056) (w 0x2fa41958815062a 0x25361bb868081e3 0x135c06a855d096e 0x1374514857109aa)) (q (w 0x19944d789cf128e 0x974078865d0cc6 0xd34415883f1126 0x191424480c108de) (w 0x25860bb885307ee 0x157425b84af1299 0x15cc2b884d509ae 0x26bc4e789471452))) (q (q (w 0x3c432e86630cca 0xd34415883f1126 0x191424480c108de 0x3c60bb885307ee) (w 0x3c412a8a8b0031 0x30441589610e72 0x3c644188a90c8a 0x20540208d210e71)) (q (w 0xcb45da83df04ba 0x1b0435a88cd135e 0x12bc2128874929b 0xb8c0d4894d09aa) (w 0xfdc1a688950592 0x191445488f30032 0xab40788ca31056 0x39a078c17710a6))))))))) (q (q (q (q (q (q (q (q (w 0x11bc00580f10106 0x3c6322848908d6 0x3c4170809b01cd 0x26e00586450912) (w 0x24d2078c4af10e9 0x26a4a6c04504ba 0x26e4418645017a 0x22b24b0c08d0299)) (q (w 0x25845bb409b8136 0x2c32284890182 0x328c0b488828017 0xab4415809b0016) (w 0x11ec23e86748017 0x103458983b30137 0x1ad41ee8d3709ae 0x182c12d868f0cba))) (q (q (w 0x2a40a189c70c1e 0x26a1d9c2cf07ee 0x135c2068b13076e 0xfdc32e86b51a6e) (w 0x348414581a8876f 0xaec0c888150dfe 0x9240db83b70c8e 0x93412c825b046e)) (q (w 0x23cc00c8d13112a 0x2a416783490e72 0xecc027804b0082 0x22a4456882b1c32) (w 0x1f04005875f1106 0x5dc4298893107e 0x26a0c8c2ad1946 0x22944d188150c82)))) (q (q (q (w 0x15c45148551076a 0xe343e0883f1126 0x251c09f84d70de6 0x197433288cd0c16) (w 0x363415d4349865a 0x23343248d37176a 0xd2411b81910d26 0xb3c1fb80a907b2)) (q (w 0x13c02588f30032 0x22b44158e190766 0x2c3af88831152 0x214c449883f0f82) (w 0x6461568ca302ee 0xc4411b86ff0575 0x192469b8bb5065a 0x8de16780a9119a))) (q (q (w 0x11ec23e84bb16f9 0x1a4c36084d7081a 0x12c0278191046e 0x20ac70c83f70766) (w 0x328c44188a9115a 0xab43e0883f1126 0x5dc42985ad0b56 0x12920c8c00b0ebe)) (q (w 0x19e40848b73071a 0x12bc30c878310ea 0x11f425484bf0976 0x1b0426b840d08f6) (w 0x16b42d5883f1126 0xfdc0c8800b0ebe 0x1ce211bc17710a6 0x1e0c12e810715ae))))) (q (q (q (q (w 0x2ed4533832d102a 0x644005875f059e 0x23341d9c82b0693 0x220c4568041046e) (w 0x1041d988ac846f 0x8de11b8693119a 0x26b44f2817f1385 0x1ce41268055048e)) (q (w 0xca4587832d0032 0xb3c0c88645183a 0xece005875f1056 0x1914239834d1711) (w 0xf7c332894709ae 0x214c1d9865d135e 0xece441823702ee 0xede42983f71105))) (q (q (w 0xe4c10d84ab0359 0x1a406a840d06de 0x251c1ef83dd0ae2 0x199c4d789cf0bde) (w 0x97432e86630cca 0xd221ecc2cf161e 0x1b0400c88cd00aa 0x22b4257840d1af2)) (q (w 0x21d444183d90e72 0x20fc41582cf0766 0xedc005875f10a6 0x5de11b81770322) (w 0x5dc41581791105 0x2e454800b0ebe 0xb240bbcc4f0031 0xb5211bcd350652)))) (q (q (q (w 0xcb410c81c70526 0x19742b7823d0656 0x183c30589cf0c6e 0x7fc275434984aa) (w 0xece130824518ee 0xecc6b182dd189d 0xece00587fb0376 0xb7c33381750ebd)) (q (w 0x97400587fb0592 0x1f7c688863a82eb 0x5d41628c090356 0x1ce400587fb04ba) (w 0x344411e417599ca 0x1fec0d581bb0fbe 0x2c941ef43b78016 0xedc4298d1107b3))) (q (q (w 0x26bc4e784dd0a42 0x214c32e866311b2 0x137639c825d19ca 0x3822324c1ab11d9) (w 0x50a2c4c5890376 0x182c4d786ff93e6 0x2b5e13c84189517 0x13541de81d316a9)) (q (w 0x1ad42b8857300d6 0x183c30589cf0bde 0x59e20081670286 0x17be44181691055) (w 0x22b2592cd3502ed 0x313a5a9c81517d2 0x2c3fd8b5585be 0xa4c1fe8b1e96fb)))))) (q (q (q (q (q (w 0xd2448581c9000a 0x2df43ef8b271262 0x182c4e7865d164a 0x1f0444981430c1e) (w 0x20ac2f782df1152 0xd2600587fb1106 0x1b9c26a83bd0ae1 0x303a1dec3fd0d6a)) (q (w 0x182c53d87830306 0x1242e7898f077a 0x20fc4498349009a 0x2c9c4e688150f82) (w 0x1f7c41581691152 0x1fec16f80bb1812 0x59a1a4c8830016 0x2c9c1a487390086))) (q (q (w 0x22a405d8c090fbe 0x11d422b885f05be 0x16a423b8abf08f2 0x1fec41f889308a2) (w 0x1e9423988830016 0x8f400980b682cf 0x355c29740b78286 0xd2c22184450b86)) (q (w 0x14439c885306ba 0x182c46c80b70086 0xd0427f83af077a 0x1a8c35385f70b5e) (w 0x30c23f846b08de 0x224c44a80cf05be 0x59c4328473107e 0x2c3fd882b02d2)))) (q (q (q (w 0x1afa05bc8830f4a 0x8cc44a846b087e 0x1e9402888530082 0xbf21a0c00b0ff6) (w 0xd021a4cd350602 0x2c3fd88650192 0xb4c58988ac8683 0xef44858d350cea)) (q (w 0x1f0441f88930cba 0x2742221c8831056 0x263c3318d4107fa 0xc42e7832d0d9a) (w 0x50411d80a701a2 0x23641a08143047a 0x2dc3af84430c16 0x11cc3e0883f1126))) (q (q (w 0x1e94415816902ce 0x1441ef40b79106 0xfbc25684d48683 0x2de05b88a8888b) (w 0xb0c23582a10b41 0xc2445642a18b86 0x313c064885e88ff 0x395a2d0c00b0ff6)) (q (w 0x1642a587390802 0x22b46a88db117b6 0x5a445484e9112a 0x358c57588831056) (w 0x313c42f82c304f2 0x1fec2d082c5036a 0x26e463245ef8016 0x1fec6d8885e8bef))))) (q (q (q (q (w 0x336c39c46a38016 0x220c26b84c907da 0x270c64a88748d4f 0x178c17782e901fe) (w 0x121453686a70d82 0x11ac23884730912 0x284c0f382210d46 0x20546b185ef048e)) (q (w 0x2b7404582790102 0x220c44a816915d6 0xb140da88a91056 0x217c2d082c304d6) (w 0x20600587fb189e 0x2043d28cd31b61 0x1fec627885f0b42 0x2edc49240818016))) (q (q (w 0xb14604824110be 0x1fec062800b0ff6 0x30aa120c0810016 0x2b5c42f45ef8376) (w 0x2c3fd85a11812 0x148423982a08d47 0x273c4a3857309ae 0x2d4a353c6630cca)) (q (w 0x1ce420086a715d6 0x22a43518d6304c2 0xb1460481b510be 0x9043d281690b42) (w 0x20ac4418081049a 0xeca040c00b0ff6 0x1fec04082d900b2 0x14ba120c85f0016)))) (q (q (q (w 0x3cc0a043b39842 0x2ad44d080f08a5f 0x2294499855310be 0x7f40ff881509d6) (w 0x358c164882b1106 0xb7c3af82dd05b2 0x16f42df800b0ff6 0x3c645688a90102)) (q (w 0x1ce4429826116d9 0x168625780d5081a 0x26fc26482410e71 0x5e4432885f157e) (w 0x1fec04082df0ebe 0x22a441588830016 0x168443a89a101e2 0x20545da8665128e))) (q (q (w 0xb7416c8d630592 0x1fec16f875f02f2 0x16fc41588830016 0x3c445688a90102) (w 0x1a8e0878cee8483 0x214c1c580590e71 0x10341f68401114a 0xc5425f84d51442)) (q (w 0x168443a86a30f06 0x197c3328985128e 0x22b407882410242 0x358c3af81791152) (w 0xb2416c82dd05be 0x20ac44188950102 0x296a040c00b0ff6 0x1f3c0a140f183ba))))))) (q (q (q (q (q (q (w 0x1e9405f875e8243 0x2c3fd816902f2 0x1e92120c82b1106 0x168600587fb018a) (w 0x66a353cdcb1a71 0x74410c87cf8df2 0x27461498ac90ae2 0x66c16980bb0ebd)) (q (w 0x29b637c86d10e0a 0xcb419581430526 0x1aec4668613139e 0x1f0441f88930d82) (w 0x2c9c415800b0ff6 0x1f7c05282410b42 0x10b44fa4a7b8102 0x214c1a683e8885b))) (q (q (w 0x2c960e38238956b 0x1c1418b819b05ce 0x1be432b86cf0cfe 0x46c00385d30bb6) (w 0x273c196832b0526 0x1a8434f88cd12fe 0x1242168ab508be 0x4fc0a18041009a)) (q (w 0x20ac3e0883f1126 0x1f7c05286a7164e 0xff41ff84d30102 0x4e40b38a7b09ae) (w 0xb9e44182410b42 0x1f0441f889314d9 0x273c2d0800b0ff6 0xcac19682930c1e)))) (q (q (q (w 0x2c9c173860b0cba 0x20ac12080810fbe 0x22c40f88316885b 0x1b7c2b78adf0972) (w 0x2e740cd85dd0cae 0x71c10786170c2a 0xa4c21689310242 0x273c32e832d0656)) (q (w 0xff4173860f0c16 0x29ec26b84d307fe 0x220c3e0883f1126 0x59c12080a51056) (w 0x1f7c59385a10272 0x27440a142e78102 0x184c4e7832d0656 0x135c36086bb119a))) (q (q (w 0x22a459382e707da 0x224c43289cb02ce 0x20ac44187c1107e 0x90405280810fbe) (w 0x1fea120c5a10272 0x906120800b0192 0x220c23e847b016d 0x14ea05bc0810fbe)) (q (w 0xb9e0f58557155a 0x301a216c47b0fd5 0x8ec0188013038e 0x25fc0a18141047a) (w 0x27da2abc2930c26 0x16863e0883f1126 0x40a34fc4251505 0x17fc33a84b90956))))) (q (q (q (q (w 0x176a003c0070bb6 0x8f411d80130062 0x182c46c8d390282 0x155c349401380a2) (w 0x19741a0832d0656 0x224c2378a8b069a 0x90441587c1107e 0x1440b3886508e6)) (q (w 0x12e63d280810fbe 0x5322ffc6bf1445 0x2fa445846a182fe 0x1b7c19e87eb83e2) (w 0x18545ce8ae1102a 0xa4c0e8821919fa 0x25fc196832b0592 0x2a5455786c1119a))) (q (q (w 0x1f0444988950992 0x20ac441800b0ff6 0x1f7c4548b270482 0x32e236fc4ff0102) (w 0x2afc16f82c50372 0x2c3fd889502ce 0x37bc43248b18482 0x1b7c23988b11397)) (q (w 0x1044a948b18482 0x2edc0be81531386 0x22a4593882b1996 0xb140d580810fbe) (w 0x273400587fb0482 0x1fec0b38abf05be 0xdc03649d18016 0x2c7c0f3837b0462)))) (q (q (q (w 0xa4c0e8830115c2 0x17c44e7832d0656 0x1aec2a888cd12fe 0x132454a8aaf0d82) (w 0x272a036c20b0802 0x22c4036847313a2 0x220c00587c11126 0x1f7c4548b270482)) (q (w 0x20ac132873909fe 0x1b9c58f42318102 0xedc1bb81d111b2 0x1fec3e082c502ea) (w 0xb2427f82410016 0x1374195832d0526 0x220c39c84010462 0x2043ef88a9164e))) (q (q (w 0x1b436f41759056 0x224c39c826502ea 0x20ac441800b0f82 0x2043ef88a9164e) (w 0x154c456406d89fe 0x1f7c59382e51aba 0x1fac40a87030102 0x177419e86290dc6)) (q (w 0x8645708b1f0bae 0x15c4164829303a2 0x25fc4e7832d0656 0x135c36086bb119a) (w 0x1fec3e088931592 0x90441588830016 0x2043ef88a9164e 0x8c60e88b9c82eb)))))) (q (q (q (q (q (w 0x1fec12082c91349 0xbdc3fd42658016 0x10ec4fa42f78016 0x1d7c06d80dd015a) (w 0x10fc43282f705be 0x8e4020802d03ce 0x22540e981c9047a 0x1fec3e0883f1126)) (q (w 0xffc59382410016 0x5d41fb885307fa 0x134c33085fb09fe 0x22a44858665128e) (w 0x220c41580810fbe 0x2e7418888ac815b 0x5d41ff87c1015a 0x20ac454830109fe))) (q (q (w 0x171445641d39106 0x83c54986cc867b 0x15bc05681d30a52 0x19944a384d3067a) (w 0x20ac00582651216 0xffc04087df164e 0x22a444184ff02ea 0x79c17b40ad8602)) (q (w 0xb2416281ab0472 0x2b437988cd065a 0x1f7c59382411056 0x1fec18088a90102) (w 0x82c5ce40ad8016 0xa4c2b78cfd03a2 0x134c196833d0592 0x23644a3865d0dce)))) (q (q (q (w 0x1f0444a80ad0c72 0x904415800b0ff6 0xffc04087df164e 0x22a444184ff02ea) (w 0x7465928ae0815b 0x20ac056847f1029 0xd4c1ce8874815b 0x20ac4418551115a)) (q (w 0x22940f388a9164e 0x74e04087df03e2 0xe2c43a83531159 0x2e740e4823d0082) (w 0x7c445281d30ade 0x1f7c593882b0f82 0x214c1ff83ed0102 0x22a4441817507ee))) (q (q (w 0xac007870084cb 0xbb417488ed13fa 0x2c3e0883f04ca 0x197432688d9164e) (w 0x20ac69a8663139e 0x99604087df1152 0x137c015800f17d5 0x3e17688ed13fa)) (q (w 0x18642558c1510e9 0x22942b785290d9e 0x66400781f103a6 0x1f0441f889304ca) (w 0x214c1fe83ff0016 0x291c254817507ee 0x193446c8b271106 0x34d433189cf0cba))))) (q (q (q (q (w 0x2043ef88a91056 0x65c0f4800e82eb 0x2c3e0883f02ea 0x197432688d9164e) (w 0x1f7c454882b1a6a 0x6ac5f7400f8102 0x20ac593824111da 0x1fec04087df1152)) (q (w 0x23c17f41758016 0x1e0c43a810f1956 0x79c4568355095e 0x12a4007881502ea) (w 0x20ac44180ad148e 0x2043ef88a9164e 0x6ac4eb400f89fe 0x35ac1da8b72815b))) (q (q (w 0x10b422184bd135e 0x1e0c3af847d08f6 0x19ec4b0817f0302 0x224c228861b08d6) (w 0x13fc120882b107e 0x2c9c25c847300da 0xfdc00780810fbe 0x5d600588a91106)) (q (w 0x2afc16f81811995 0xfdc25c817510ca 0x2c9c441800b0ff6 0x1b404087df1152) (w 0x2a3455f4175801e 0x214c6f7886502ce 0x1b4007847302ea 0x1afc235400f8482)))) (q (q (q (w 0x2c3fd847300db 0x3c42f80810482 0x3c036885e82cf 0x20400587fb0482) (w 0x10c283899e82eb 0xcaa0cbc919152a 0x74e466832d0aae 0x1b5c37382e70f9d)) (q (w 0x20fc449863511b2 0x2c9c007889f0f82 0xb4404087df1152 0x6ac695882b05a6) (w 0xb2416882d3058a 0x20fc449832d0656 0x20ac00587fb0f82 0x3ac452804d0482))) (q (q (w 0x59c3af81970e72 0x1f7c4548b27113e 0x5d45ed88830102 0x3c42f8041112a) (w 0xb4416987ce83d3 0x20ac3e0883f1126 0x372132c0810fbe 0x17a433a801b0126)) (q (w 0x1be42e985db0336 0x15ba00dc049009a 0x6bc1ac850f0a66 0x174c00d86790a4a) (w 0xb9c26b83ff04ca 0x1c5c2fd89cf128e 0x198c33288d90d96 0x22940f4865d0cc2)))))))) (q (q (q (q (q (q (w 0x134024873901d6 0x1f0441f8893032e 0x1f7c4548b271106 0xf5444f85a90102) (w 0x2f6c1d7875f02ce 0x3c42f889502ea 0x44c43a401b8082 0x1ce40bf87830962)) (q (w 0x22a444184d30992 0xb245db409382ce 0x24c36088cd065a 0x6c3d2892502a2) (w 0x20ac00587fb0082 0x1f7c4548b270482 0x6e007885f0102 0x376466897f1b0d))) (q (q (w 0x15c492809302a1 0x132439c800f10be 0x2c9c00d80dd0d82 0x20ac04087df0482) (w 0x22a40b3800b0ff6 0x141c2b740939106 0x8f4195833d032f 0x183c30586370cba)) (q (w 0x22a4593882b0282 0x3c44f80810fbe 0x29c07d85a083d3 0x195c33f8931062e) (w 0xb1430b85dd0356 0xb2416882d30236 0x20fc449832d0656 0x135c1ff875f0f82)))) (q (q (q (w 0x7a444f86dd05ce 0x5d45ed80eb114a 0x217c2648739112a 0x134c04987a5001e) (w 0x1bcc44181670d82 0x9044548b2701ba 0x1fec41580810fbe 0x1a08dc01b0016)) (q (w 0x8ec49080a703e6 0x197430588d90286 0x3ac45281e90236 0x1d7c3e0883f1126) (w 0x22540ba8bdb075e 0x134c379800f10be 0x132439c84d707fe 0x2c9c00d80dd0d82))) (q (q (w 0x20ac04087df0482 0x22a40b3800b0ff6 0x1e04987a51106 0x205443a80ff03d1) (w 0x1afc475808b0942 0x24c3d280071472 0x1b0437984d30952 0x2c3fd801b01ba)) (q (w 0x2c9c120882b1106 0x217c04087df1152 0x1b2003c167001e 0x2c3fd80070912) (w 0x3c42f82410102 0xe0c57783a6800f 0x122416f846f0542 0x1b636084d68037))))) (q (q (q (q (w 0x1e9405b805103a6 0x20ac3e0883f1126 0x214c1fb87df164e 0x1d7c4548883000e) (w 0x904007885f0036 0x24e00587fb0102 0x5440bf81451385 0xcac0208d11124a)) (q (w 0x135c36088cd01ba 0xfdc049817508e6 0x3c42f800710a6 0x2c3fd88a9164e) (w 0x2043ef882b1106 0x41471c40078482 0x5cc3d2875f0f06 0x20ac003816902f2))) (q (q (w 0x1e00587fb1106 0x2e07288b700f5 0xca2007c6130285 0x1445264081859e) (w 0x2de1fb8b028127 0x2d32072c3151a69 0x9540e9411b893a 0x59e12b88ba828b)) (q (w 0x12520bac1d30de5 0x21417f41e9895e 0x2244f142418506 0x2dd45394265822e) (w 0xbde257882085cf 0xb0a19ec3011441 0xfe4643435985ba 0xe760dd851e8707)))) (q (q (q (w 0x24721dac23d0031 0x54a1dbc0ff1582 0x168c68f442d8116 0x110e2d1880e8877) (w 0x11fe6fb8aed100d 0x199a24ec161117d 0x31a442844a184aa 0x12f612e85708973)) (q (w 0x295a26ec1ff1a0d 0x116c09f44df82c2 0x14ce1c9868a8a1f 0x9be137858d0c89) (w 0x134a2abc3a5094d 0xe4c58045a1895e 0x17a646881408b8b 0x1fda2fdc099025d))) (q (q (w 0x8e2314c8610b5a 0x23344bf832d0562 0x19860288d9a8caf 0x92c0f0804107b1) (w 0x10321ecc1b7169e 0xe7c5f64667895e 0x19e647c83e707d2 0x126233dc40109a9)) (q (w 0x9746fa44b18962 0x1afe10382f88d17 0x3062365c5a50069 0x1b3611e823f1c1e) (w 0x19d236fc5ad0069 0x135a371c47508ee 0x3e4258470188f2 0x84c14c89f68963)))))) (q (q (q (q (w 0xcb406c81cd0012 0x1aca004c14301b6 0x33c46f540d982b6 0xa8c16140db8376) (w 0x6d44488ce31b92 0xb243038a66839b 0x4443d1815b0586 0x20a445580ef05e2)) (q (w 0x84e0e6831b0f02 0x87c1098a411bd5 0x36a0e6c1bb039a 0x269206dc1cd03fa) (w 0x6d406d8dc905b2 0x31f41128dc881b7 0x2fba0e6c2a3048a 0x2419440db81b6))) (q (q (w 0x84e1808b448013 0xa6616c82dd1b91 0xa640fe81cd05f1 0x73606d82bf057a) (w 0x6ec04484e714b1 0x90415ec2031786 0x218a0e6c1cd01b6 0x36c06486078b4a)) (q (w 0x204a06dc1cd1152 0x20820e6c87301fe 0x282c3bb47039b82 0x1d7e12a82388e73) (w 0x2b4a3d2c5a3000d 0x1bbc4f147c18bbe 0x1f0469a46ef822e 0x1f3e0c18ca08f83)))) (q (q (q (w 0x316a3efc1e712b1 0x75448047eb859e 0x2f823fdc203048e 0x98c02c8b4f09d2) (w 0x4b240ac7fb0406 0x5945cf483f8216 0x93412a8b5a90a7 0x2214632885490cb)) (q (w 0x129450084a690eb 0x9744618ae69107 0x22560b2894c9127 0x1e7c43e81630eb1) (w 0x1e640b087028eb3 0x1a381ce190ea6 0x257c5b2489f8b4a 0x95451448a58656))) (q (q (w 0x22b644f80349153 0x210a458c5a51039 0x37f444048438b4a 0x22fe18a86c89177) (w 0x234645582551059 0x34a2475ccb10f31 0x229248ccd391372 0x1e3c3d3879704aa)) (w 0x21ea4a6c7a30f32 0x333c44049599b42 0x95f98ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,31738066279019207557824551),(3,1982578),(4,239478555724302879372056982676053456799775627191435274),(5,37887480728195765903539943364824760456),(7,1950076232918024206),(9,8377647825138995449960361045000223),(11,127242025229758921382625287),(12,1425454),(13,8929260077799500357782),(14,11621863147636018077725),(17,109963310661769),(19,2535548817783202240660741470543901),(23,827043686533867342118183862342),(26,1753174),(31,62871669612204502599975048),(41,193138595101796550231355113478),(50,12215115830),(51,4685546137609459657245335354990652),(54,1945608371244236832),(58,62871116281940435107168392),(60,114852565058373786924490781),(64,11806208974138932199449),(73,23879015370789649801011226),(74,309517654212968340240143351840),(75,788217906391629969),(77,123314123386405014953541657),(78,7859258829188887683222),(80,7859141725703172726934),(86,50475051297868320851886094),(87,963870386419859479),(91,34155733468823776454246414),(105,309519165923712737481087778833),(106,106390084321065885076029457),(107,1558361475654434842),(108,11806208973589243486237),(109,102816619552880),(110,1072111387911702669827462397966),(113,6789108968389319205000),(114,96718677764131256539545629),(117,1058459725644046478),(118,1094496220117393614),(120,100617193644201),(128,6125797787819870336855373083172906),(141,1058470172078858451),(144,14508844018487257410486286),(146,837753100084658209),(147,16309215415),(148,127008962429102),(149,13356496664934795034666),(155,990895282853224588),(157,1026942225639629000),(162,71946757431751741791064576996849999886),(163,14020088496554242351149),(167,279794095989244148338743451662),(171,86871888822305),(172,34156102417216046910119953),(179,11142342353119804121105),(184,85771571437601),(186,61312669709967341806068548343781646350),(187,127005942538286),(200,133051511095351),(201,252565762575990229080561762310),(203,13577312604388663361575),(205,14905419600110310195234),(214,307042076882487431396084695084),(216,11142297321521979711530),(217,10847144912192706764806),(223,113808983597131),(226,5821333838919109726230351664373774),(230,981886980864598043),(231,856720401243413320762238025787),(232,411078048925822023393198867443441444667426),(233,71946493676246668789299004826024402958),(237,1094503917570736158),(239,62871485144761566481203340),(241,70427603630808318149271692),(244,12765709902292852555850),(247,133605428519099),(251,2292152473388800892537029227970585),(252,10994736874783114616842),(253,10994736881380184383498),(258,8707921672960638042284),(260,1053944579131490446),(265,1292637001266692128),(266,212523165492200682788326650029407069528578917757329434),(273,1067478468093370536),(275,601708682971479263127449272524),(276,129206173704365),(277,544750745893543643508466991252),(279,1941645),(280,31738066224965565326655522),(283,96722588789153246367678496),(288,102816619511959),(303,2271877479334687806636249575604240),(306,1053962723153895575),(307,71635164107590728847581198),(310,1445724207648178236),(311,1099007516057681975),(313,526983834202718259),(314,1378164162030895155),(315,932347937874485393),(319,73450656103665879947215002),(327,279806791223248854758038175773),(330,96720780746995556891885600),(331,15637864614),(332,101717107900528),(333,63140865383266934065693321275441217602),(336,73148572348830995663216790),(350,73449143452635238231269527),(362,247605237042488134778759692312),(371,309519165923793816569373777949),(379,68725718605888),(389,1032515439619671655611281924127),(390,710651029405472784137509625887),(400,1022604971449958754996294475818),(401,7362824205291480153206371719323709),(402,117570471193471488694116358),(403,47150505307443287751524378),(414,14020376745075893166172),(415,127008761045161),(416,12322785372643577421855),(420,792338148697296961379989053472),(423,127006881996969),(424,1053929182612791326),(425,309514329630174497402702397472),(426,4612122915974116933661),(427,2028456387322359838346025126608906),(428,100617260703894),(429,12027736550504451858438),(436,69521130730622216419066004),(440,8597223194671707512982),(446,1058460275534569670),(449,29319845682389374684241934),(450,7416487435122425118868),(451,8412710711340798976150),(452,1094502817254269082),(453,1058466322915647630),(456,16376553698),(460,7343049349592778218679346689310730),(461,12175328513094859710491),(462,1040455772025577647),(467,128105386918038),(469,70730646931632093518160014),(473,1049465171444301974),(474,1360182748199043086),(475,27506087995559712257204238),(477,309514329630138465305336471574),(478,15200626076826045120544),(484,1094503917570875561),(492,100953829121806994521063503),(517,14027440272),(518,12987016787981905813536),(520,2028466291749516060052333485178886),(521,73450729886136926427529384),(523,1522279351986061395),(524,118209849516210),(534,98416962224270),(535,896306371543924372040243961903),(536,8523422707025748287660),(538,927827290380312637),(539,500184299868538469886584078382),(541,1035926881885814899),(543,8523422700980246069390),(544,12214255646),(545,126456320385082),(546,12986944727088460570656),(551,73752592536779443454320793),(556,1094503917571203273),(561,16308953241),(562,119310837670039),(575,86446239720617418101612566),(585,37783211921949166198521888),(590,2398346975798534291481),(592,34155991687204313848209440),(600,12765583798203610259485),(604,113254932553775),(606,13577312604387119996945),(611,85769423691809),(612,12987016787981636993041),(615,932356185285451857),(620,2535581007247682056356713288040480),(622,1058442131310518414),(623,10551929459065653248025),(624,194621209362531),(625,14430150809),(627,15705358563),(628,16242229475),(629,16242262243),(631,2312459641490674747247342876098591),(641,128108608282799),(642,1058467422225785007),(644,1040432681274695846),(646,111527207249060129654824974),(647,10551929468961325047834),(649,8966176069101918019757),(653,96218677100593),(660,1621353597059530792),(663,10551803340134145040398),(665,309519165923762285324668370958),(667,7708172341677700124820318760296474),(672,70730683775565250262589585),(673,1032515441575152628765896966170),(677,8670987641972487217325),(683,1058466323049865370),(684,2957581),(688,517249969260297448407461202620828797698114),(689,12802549347244810297376),(690,8117274542246028476477),(691,15906472108),(693,19647258443769185967489047),(694,10551893430268634284049),(704,127008761110703),(707,1945599024791339022),(708,8523364136589750165648),(709,100953939450947229094297614),(711,981897974974726225),(717,1675403390463148084),(720,12987070831177367224352),(727,1751962934055714870),(728,133603280773277),(731,1053910488633172043),(738,32342344757422828875407377),(743,1751936541212622854),(744,15704367200),(745,1769950939722104838),(746,837768498281513018),(747,14315123789751604543522),(748,1823994135250550790),(749,1842008533760032774),(750,15089887040847405711394),(751,3023169),(752,3514655),(753,3547451),(754,423402998674928286149736914961),(755,14499591230488700059682),(756,19647110820264355939172366),(757,109412398870107956041179215),(758,73450914556265487358607560),(759,1040432681274695831),(760,3547409),(761,153824247165813226898073070772647151149090),(762,1445740694684819470),(763,10588940058398791647246),(764,14462634693044667080710),(765,8117288054694580789388),(766,3547417),(767,8486470661088258408598),(768,3318043),(770,3416349),(771,14362239088),(772,309514329630138468605683433504),(773,3383583),(776,16309330130),(777,3547423),(778,14647165183078376472610),(779,14794739135668052885538),(780,14499591248083033849922),(781,1801502529956790326),(782,1765473732937826358),(783,87971601817753),(784,3186983),(786,1271288134118283426971757827006145081196797986),(787,3350823),(788,128657223237738),(789,3219755),(792,3350827),(793,34154552733070276633559054),(795,3481903),(797,34155991687194967395319822),(798,127008090284239),(799,34458075451054643992690728),(800,123615100291544634567647238),(802,16242098231),(803,3383607),(804,50475051315882719361450016),(805,932341340804694166),(806,3383611),(807,37781330205429361757511722),(810,3121467),(811,130868618297737561342558240),(812,3350845),(813,819741997962543137),(816,23878683261842879380979743),(819,106390084321065885076414496),(820,3187015),(821,12765583798204147130397),(822,1837531326975754294),(823,14647165200672710262850),(824,3219811),(825,14942313105852063088706),(826,15052993570294320398402),(827,3219787),(828,69823878784447326914224270),(829,12987016787981905428497),(830,11584825526706189361181),(831,123315045737123898500644930),(832,454634856505781752285016908601761049657410),(833,11585118278274758623261),(835,37783211994004011390222362),(836,2170465435548038785070237630087174),(837,111225787599529899735916561),(839,3481935),(840,3514703),(843,34458075595187426402336840),(844,309520072839559989372977274906),(846,3383639),(847,1040451924875927702),(848,716158662750683281),(849,68916852234211894783967389),(850,247614909629780805311978291224),(851,279803768576604364068803043350),(852,1445706064028385354),(853,27808651527870649867649046),(855,3514715),(857,11806208973589243494429),(860,289712427268365146958739079202),(862,3023201),(863,8633923006042299809964),(865,824256049930616982),(866,842272098311438490),(868,309519165923766780676683456544),(869,1753203),(870,91282533294879697443012622),(874,279803768724178326555627741209),(875,3416427),(876,3481963),(879,1753143),(880,86742825904327642453377050),(881,123314123386405015691821122),(882,1053945129088696474),(886,13614206068893428342816),(887,1053962723153895598),(891,35365286459720864111280180),(892,14942159963120948469775),(893,8486150854381987700785),(894,34156139261156903793066016),(895,6775032974612055878588697816588302),(896,12986944724889504055321),(897,10604445729),(898,13578424996245335941165),(899,86441110935733452277014553),(900,133605831123122),(902,118761685926071),(903,24181431311140196295327758),(904,118209782366361),(907,3383659),(911,133605160050871),(917,37783101309046414865981457),(924,85770296361021),(929,133605831139541),(940,1035914785915191329),(943,11142342363015744405542),(947,127008023109787),(964,1053925882802675799),(978,1982567),(980,8966153550553756844182),(990,309519165923766794971609792538),(992,279807093454649707523289243680),(995,133605160050838),(998,133605361270971),(999,65289410557456870878118033),(1000,6457076583911337951382),(1001,127008761307337),(1002,8671005660219488985293),(1003,133605830910135),(1004,1589806406348177440),(1005,15436529779),(1006,133603213525146),(1007,51684530623402246461054990),(1008,1035896640617553979),(1013,19647073926776208520060942),(1021,1058448728514699406),(1026,7896044216647773003834),(1034,73148683038287243408384145),(1055,6936818032816577216652),(1057,117661569540174),(1065,10551830369978246414353),(1067,126458468679770),(1069,20771479611373918284407259527203119136),(1071,16242229462),(1074,747675611052908593),(1082,12323352850938523631630),(1089,986400482137440410),(1097,279798327561780294207553093649),(1098,34155069282443883503075345),(1103,1982551),(1106,309520072249192106574746091552),(1108,111225787599529898595065903),(1110,1982678),(1111,1094495120471548102),(1112,14362239040),(1113,95667176218673),(1114,12322934001327489499206),(1115,125359158403281),(1116,113813011112078),(1117,117657945636953),(1118,2629919),(1119,309519165923766780675810918429),(1120,12802603372845937917984),(1121,1292568831210160160),(1122,10551947470165694996502),(1123,12617998487),(1124,1026942225236975816),(1125,1058459725644292241),(1126,3547457),(1127,34156139369260888915304480),(1128,8321900591),(1129,837722313356206107),(1130,1094503917638443206),(1131,1026940026482163865),(1132,3383599),(1133,12986944725439260139551),(1134,8486484160886587252763),(1135,2892063),(1136,279803768724178316658479456278),(1137,1035907085978312785),(1138,711647912471961630),(1139,12617998506),(1140,118209782366374),(1141,119857371389982),(1142,19647258394225192691089440),(1143,1058466873409683663),(1144,100617260548153),(1145,34155069282441135797829663),(1146,8412692695292820635790),(1147,1058448728581857422),(1148,1026937277300465809),(1149,133603012305046),(1150,133603012305049),(1151,1035945575932575886),(1152,1058448728514674830),(1153,103366643630123),(1154,1094477526137757846),(1155,4685689757393953241241532473016346),(1156,8966171583096624423118),(1157,11806425149669892284448),(1158,981870488190722141),(1159,2482463),(1160,85769423659067),(1161,10738720910),(1162,3732416480631746550397719739105311),(1163,126456320155706),(1164,23879015370789649801011222),(1165,120960977617055),(1166,10551947470165694996494),(1167,86441775180659589822799886),(1168,11142315338119512449038),(1169,10604380193),(1170,968374535870169230),(1171,11806479192865622130736),(1172,14508844018487257410519054),(1173,10551974489564368805902),(1174,309504657079788838461712367642),(1175,7490080713748104462364),(1176,14508844000472858901004302),(1177,1044962122311065775),(1178,19647258394216945615552526),(1179,3121505),(1180,52174511276858908223245567086349860904),(1181,100067437764751),(1182,932341340871843994),(1183,1094503917571096746),(1184,13355924648406880313355),(1185,14362787904),(1186,14362787964),(1187,3514721),(1188,2892097),(1189,1445708812874547232),(1190,65892286862575127517986846),(1191,117658213605404),(1192,117659959263260),(1193,19647258394225192422604814),(1194,1589814654229069838),(1195,532377691032703401500782886926),(1196,15369224225),(1197,31738103154494604124217358),(1198,1292586425543950368),(1199,13825605713),(1201,3383643),(1202,2892123),(1203,708167594758010030823435526176),(1204,3416379),(1205,2580767),(1206,86322065391674),(1207,240188176272918688670088126495),(1208,119861130215514),(1209,1040449725382910154),(1210,117658348314654),(1211,8043496567099238236206),(1212,10604478497),(1213,126456253759655),(1214,117659959279646),(1215,3547439),(1216,1040432131183337622),(1217,2892119),(1218,3416445),(1219,118211594100886),(1220,100617260572822),(1221,100617260621977),(1222,10552217703737335218207),(1223,14315123807345938333762),(1224,98967590600828),(1225,103366643802285),(1226,120407261962393),(1227,102815075917977),(1228,133606032556210),(1229,16309330098),(1230,96768432914478),(1232,120411020517559),(1233,1062978718233223343),(1235,16242098240),(1236,12214599767),(1237,1094504467595583658),(1238,120410952958111),(1239,3383631),(1240,29319698112943136232964110),(1241,3416411),(1242,1094503917571162290),(1243,968388282987126926),(1245,29319661219454985995280398),(1246,1044962120432017583),(1247,1040432130981970062),(1248,85766269542459),(1250,133605428519069),(1251,19647110820264355939139598),(1252,264949393987766175309473579014),(1254,102816686727321),(1255,3481969),(1257,14631010397),(1258,129206173802669),(1259,19647110820272602746191886),(1260,8634058125027915120782),(1261,1053962173465280654),(1262,34156139382775536758947882),(1263,968361341596418201),(1264,2974017),(1265,1053962723422486682),(1266,8080642281020750913695),(1267,103366643867802),(1268,133605831172283),(1269,708156714425885718883279953952),(1270,87971601817750),(1271,102816753819802),(1272,1094498968762245330),(1273,100953275899579284265820174),(1276,57491443542417847953778846112267059206),(1277,11142315338119445266446),(1278,19647258394225192691040270),(1279,12550840477),(1281,1445688469694529562),(1282,6863008486290155315225),(1283,129207784259693),(1284,13577312602189237706800),(1286,1711498158918238268),(1287,103916131229862),(1288,120960977658043),(1289,103915594293390),(1290,96218677321870),(1291,7969961801733878521992),(1292,86441553765684210439553055),(1293,7416487435123968778406),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,1035946125889749142),(1298,972895730905194646),(1299,1094495120404332698),(1300,13577366650333239574576),(1301,1040449725315760270),(1302,702630265642000443),(1303,8412710711340798935190),(1304,1032515441575152628214060523546),(1305,837728358858350635),(1306,1067478470241165512),(1307,579425459663930110099156361358),(1308,1035928531555958934),(1309,111234162421339913628229664),(1310,1099011915513651410),(1311,1094477526070509718),(1312,1094477526070542490),(1313,1950091627960090650),(1314,8043618171433854951451),(1315,29319845722916825407553568),(1316,986402131606118542),(1317,1094495120471548054),(1318,23879015370781403396653070),(1319,1094498968963555482),(1320,6715263390866586460175),(1321,10588994101595125514272),(1322,120410617782426),(1323,10551929440923711389721),(1324,1094498968359362743),(1325,101167352111273),(1326,101167352160409),(1327,27808651491856696322809878),(1328,927828391167139870),(1329,1292566082363932698),(1330,8634067138824709456076),(1331,11806479192865420607517),(1332,10201727009),(1333,13356005721448725102666),(1335,12986944727638752886807),(1336,11806479192865420779552),(1338,134702725243050),(1339,1292586425275514912),(1340,29319698112917294823981070),(1342,34155991763780352463994912),(1343,68916704768358342830153928),(1344,133605830910133),(1345,1040449725517127830),(1346,12765709902292852490266),(1347,1044962120432017454),(1348,29319845736440270149648410),(1351,1099011914909311159),(1352,133605831172279),(1354,34155991763778151293124625),(1355,133603280773274),(1356,100616052662426),(1357,1589814654229102662),(1358,29319698112943136233275424),(1359,684600475110727713),(1360,10551929453568162258970),(1361,29319698112917294823981078),(1362,13577312604388730871887),(1363,4612095886679368613917),(1364,71335294353922738880110792),(1365,1094500068944609448),(1367,34156139337730741036646417),(1368,127008761110697),(1369,114859759342597481028821024),(1371,133605830877365),(1372,29319845736439718850330655),(1373,118761685926067),(1374,4612122915974116999197),(1376,1292583126337929242),(1377,819738702581866553),(1378,8966104026902922150090),(1379,133605831123154),(1380,34155991763778153507848224),(1381,8486475169637500305608),(1382,134155989614649),(1383,8296213655892576140887563882840074),(1384,11142306355109513519118),(1385,111225344855148633803726895),(1386,1058472916629209118),(1387,118209849516213),(1388,1562802403186180128),(1389,8486340029207381065789),(1390,14161477815),(1391,122408351372412926619615298),(1392,411078048925814595148352666896638757109794),(1393,8560329705974331457736),(1394,1094492921045336214),(1396,130306826453197),(1397,118210050850999),(1400,11142189240628413808657),(1401,133604757135541),(1402,10551893412126692392977),(1403,117269494144196338226946082),(1404,133604757119154),(1405,37781330205425513064038426),(1406,29319845686895725909377038),(1407,1094503364862263450),(1409,29319698112943135964528654),(1410,8707921672962785788108),(1411,6973711533059362496566),(1412,1040450275608510671),(1413,14020088505352482938909),(1414,1418702609883824188),(1415,96718234826095206831693841),(1416,109962371203209),(1417,123617277192009961460531234),(1418,14765744330),(1419,4612172457219889520669),(1420,309519165813032273038830600224),(1421,15680295474736128606282),(1422,1630427866926506058),(1424,1094478076094898330),(1425,129207784661199),(1428,3579078221848289452046),(1429,1288108110657085466),(1430,2373324208111935957114982991675444),(1431,133603012305055),(1432,101167352135835),(1433,1059731987518848873676346228762),(1434,1058470170803519662),(1435,1878069771875614780),(1436,2974049),(1437,1044962122311327951),(1438,4612208486017445355549),(1439,871610736541905742518072639502),(1440,819708464737247286),(1441,534855082268526168386226962446),(1443,19647258430245742634549270),(1444,8412701696994047139994),(1445,14430101705),(1446,129207784677578),(1447,1040428282691272873),(1448,14206428078128464511811598),(1450,127005875363993),(1451,1288112508703596558),(1452,1094495670428696791),(1453,96768164479022),(1454,13577366650333239771216),(1455,4612203982417885093917),(1456,1094478076094898333),(1457,130567567578587403869487118),(1458,14020088509750865256508),(1459,123616834470152191827386402),(1460,118207567044691),(1461,12765709898993713274909),(1463,29319845722916825407553565),(1464,968376734893449369),(1467,972895731106177177),(1468,34458075464566542386429992),(1469,2744641),(1471,11806353092076122865689),(1472,14020088509751939129436),(1473,118761684885575),(1474,10551929453568162258958),(1475,118761685827735),(1476,14497276102),(1477,1558361475721682970),(1478,6715317473095985897526),(1479,127008761372873),(1480,1058448728716075162),(1481,824258249557745814),(1482,819690869933613073),(1483,122407096840658888262115334),(1484,1094504467595583690),(1485,12987070831177098764368),(1486,31738066224962816010682402),(1488,37783211944482009621430304),(1489,1445708812874612768),(1490,11806208973589042167833),(1491,122105197422654854925770786),(1492,8523382168583667310797),(1493,102816485294234),(1494,2398346971400487747601),(1495,1040456872678252748),(1496,8523422700980246495377),(1497,29319845686869884500394006),(1498,11806479192865622130720),(1499,101167351980187),(1500,12349530267),(1501,777500098112323837167787278395),(1502,13577366650333038387277),(1503,13577366650333038239821),(1504,14020088509750529499165),(1505,1094477526137757862),(1506,1058449279075868826),(1507,124807925784691),(1508,1026942225773822109),(1509,133055269535772),(1510,1044962122311000233),(1511,2150183021712667094620374800023562),(1512,37782916796570231252451357),(1513,8560329705972183711912),(1515,100066162270238),(1516,127008023060630),(1517,125358889951436),(1518,29319845736440270149992480),(1519,8670987648019868508330),(1521,515045322516465976012992290956),(1522,120960977617053),(1523,10551947455322220896270),(1524,11806479192865622065184),(1527,102816619479190),(1528,118210050842790),(1529,13355969693751284949066),(1531,1360178899908419598),(1532,69823878784448976383066262),(1533,120407194779790),(1534,120410952949902),(1535,19647258443765338347929626),(1536,103915862761628),(1537,1035948325248549047),(1538,1094498968963571890),(1540,1040432681274695830),(1541,1040455772025569454),(1544,118210050654367),(1545,1040455773166624934),(1547,8523413693780991590574),(1549,125908511481958),(1550,96718234826095207838384153),(1551,1044962121573064870),(1553,1058470169796755610),(1554,463043377573595008880301309966),(1555,120410684514446),(1556,100615985512590),(1558,12349530278),(1559,16376553623),(1560,995409880751382670),(1561,981834200615673881),(1562,129207784546474),(1563,15435751488),(1564,15436791872),(1565,15436791920),(1566,12214657088),(1567,15436529728),(1568,126457663111246),(1569,15436529760),(1570,279805884750195533073965260814),(1571,15436529776),(1572,279803768576604378913216659487),(1573,134156727582907),(1574,126458199785502),(1575,127005942538415),(1576,15436791990),(1578,7600896314770914394139),(1579,837756402579406875),(1580,12987070831177165439005),(1582,126454440845342),(1583,126456052301854),(1585,15436529788),(1586,12322934001327489499150),(1587,126457662333006),(1589,927828388952268815),(1590,968376736504078478),(1592,6899893027719043416128),(1593,98967590600768),(1594,113259362132049),(1595,1040455773099507878),(1596,1094503917638443174),(1597,102816753819818),(1599,115459191160925),(1600,837765749569536142),(1602,119857237205085),(1604,1288112508703596570),(1605,12322906976431257542726),(1606,12322906976431257542670),(1607,118208238706845),(1608,1094501167718318230),(1609,1040455773166624953),(1611,7600842272125008134288),(1612,846779545021571226),(1613,127008760971369),(1614,8634058124475004092475),(1618,927841585306673206),(1619,126454441336862),(1620,12765628834750780792858),(1621,990912328639144093),(1622,1002758937318736161087940681743),(1623,133605092688055),(1624,981871586695684126),(1626,7600878300365559554063),(1627,12987016787981637378080),(1630,103916131229846),(1632,309519165923789313519502458912),(1633,100616052662429),(1634,133602945056927),(1635,13356005721448725102634),(1636,702614872478982169),(1637,101167351988383),(1638,824246703410593945),(1640,129207784276138),(1641,932346290217803935),(1642,12765628834200420999194),(1643,13355924648408021327914),(1644,1058442681200779430),(1647,73450729886136926427553966),(1648,124806650757288),(1651,120410080772283),(1652,1099011914909573335),(1653,123615100178952994213257226),(1654,990912328102273181),(1655,68915671624569631903293594),(1656,1094478076094898346),(1657,13023964328121953026096),(1658,12214730839),(1659,1058470169125691562),(1660,100065759387672),(1661,1040432681274720431),(1663,1040418382992457758),(1664,8523364137141049614495),(1665,124806986391724),(1666,19647258430254539801411598),(1668,927840490828922958),(1669,86446239585456102966550542),(1670,981897975645864011),(1671,96218407903275),(1676,7896044219949998620695),(1677,225322920576877649162462814222),(1678,98967590600800),(1679,1035926881885814886),(1680,842269349196734606),(1682,8966144560948835467414),(1683,134156727763095),(1684,12322780866295170981919),(1686,1094503916765667511),(1687,1094498966815842487),(1688,133604757151922),(1689,91282459710525253729247246),(1690,11806425149670160719904),(1691,11806208974138932191257),(1692,10551893420373096783894),(1693,86441406191725022686732313),(1694,134156727550135),(1695,9664077871),(1696,197919140020263),(1697,927794302950825999),(1698,23878056036510077672480790),(1699,2398328957001978265617),(1700,12322861933837510909966),(1701,11806970107764993884208),(1702,109412398870107956040917039),(1703,1099011913835569335),(1704,14497276083),(1706,824254950418817166),(1708,1445717610041507888),(1709,129207784399023),(1711,15369650290),(1712,1094498966815826071),(1714,23878683284360327426474001),(1715,927820692370874383),(1716,15435980896),(1717,279807093454708262015361998880),(1718,34156139369260889183739936),(1719,104576695564622343550132250),(1720,981863890114289680),(1722,85769423691837),(1723,981870488190181403),(1724,279803768724178326555694850080),(1725,126456052187152),(1726,1585388571379499040),(1727,309517351944682983435171766286),(1728,15436791932),(1729,11584825526706659303450),(1730,100615380738087),(1733,126456320933946),(1735,113261912186958),(1736,11806618804453869215776),(1737,6863008500583537827867),(1738,66498483964537087903039633),(1739,37782510941182860168790047),(1740,23878388113937700028153887),(1742,166029410197518),(1743,737839769391406242160554893322),(1745,14362787952),(1746,1053955570891857998),(1747,1053962166686457949),(1748,15435563063),(1751,1026919682966642856),(1753,1053944574902657067),(1754,7600896314764337471503),(1755,128658296430698),(1756,129204831371294),(1757,129207985717422),(1759,83570400698401),(1760,83569393541151),(1761,711652310518341665),(1762,126456052252696),(1763,711654513232846881),(1767,15435980864),(1768,1094503917571096749),(1769,927827291655610446),(1770,85769423954013),(1771,963853891463290969),(1772,8043708236831480209423),(1773,128656685768782),(1774,702645112270495777),(1775,14020579451587936239676),(1776,120410617757847),(1777,8523418197380820164758),(1778,981886981669904411),(1779,1053944575707963435),(1780,15435980912),(1782,133056343687246),(1783,1040450275608486038),(1784,15436054643),(1785,69823878775441777262977166),(1788,810742502202245148),(1789,128658297241706),(1790,963853890657984601),(1791,702640713217220636),(1793,1053959970750283865),(1794,126458199769116),(1795,7895909108658951888924),(1797,120408805474463),(1800,702614320642777113),(1801,8043428996612623147089),(1802,1094495670428688586),(1803,777488611213829415970521333810),(1806,824246153520562321),(1807,1035946124346056878),(1808,15827815375332908326944),(1809,102815008759953),(1810,37783211944481459865616416),(1811,116010759012502),(1812,100949475383920686996774982),(1814,8670987648569691291822),(1815,126456119541915),(1816,102816619511962),(1817,1058448729051619482),(1819,1035914782559707169),(1820,824246153520562329),(1821,85768417288256),(1822,16309305499),(1824,932333094467453073),(1826,8966144560948835704986),(1827,7600743148397011410975),(1828,68915671633582329186009230),(1830,8117553800062038524103),(1831,13577312604388730609711),(1832,133605160050847),(1833,684626315714240545),(1836,6862837375893064073265),(1837,1414215499172503602),(1838,1040432130646196270),(1839,264946674421302480245042307086),(1841,12765561280206010277919),(1843,126458468417626),(1844,37782879758955350617096239),(1845,128658296979562),(1848,83569326432287),(1849,62264992935455414584565792),(1853,14056981969858187427872),(1855,309517351981630540618521722909),(1856,1035927980054683681),(1857,118208171581473),(1858,114856586921469712085499963),(1860,11806749441829015871520),(1861,1562802403186245712),(1863,29319845682389375690997777),(1865,97022716900882642953830431),(1866,95662813470735),(1868,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258626a825519e5 0x1c3a4cfc2030a91 0x12bc2e249a58726 0x3d42878b6a9373) (w 0xd42287c9630c16 0x26142e6850f03b6 0x12d444f865d0cbe 0x2c841428b3083b7)) (q (w 0xb245f483010ed6 0x1e046c882551a6a 0x79c5d386489387 0x1be41808a0f0516) (w 0xa1459086c51482 0x295c23f814301de 0x2ac4e1865d0c16 0x1d943b787790ec6))) (q (q (w 0x55c3b4873d0eda 0x1926247889f0b5a 0x1e3c3cf831503b5 0x76e2d4865d0a1e) (w 0x11444be82370f45 0x1efc11b87aa8ecb 0x13d42cd86f50c2e 0x2acc2e6821b087a)) (q (w 0x1c2c08f811d1782 0x1d9407a850f0c06 0x72c25a85a50b5a 0x13d653383150656) (w 0x173410d843d0d71 0x47c08e8bc11566 0x3d428786030e16 0x13d43dd879f110e)))) (q (q (q (w 0xc54533832b0396 0x3d625a85a90b4a 0xe345478aa70ffd 0x26ac5cc84e503ce) (w 0x209c2a98828823b 0x172c2a88595023a 0x20a208ec4b50b9a 0x13942ca88271702)) (q (w 0x2c840468e3d0b22 0xc0418787ff050a 0x2094287870b023a 0x76c07a87e50f1e) (w 0x16a444f85ad096a 0x206c4dc882081eb 0x47e2728390823b 0x31ac09a87d31191))) (q (q (w 0x103c1db808d0106 0x76e1c6878f1046 0x1abc09f845b0935 0x9ac17786530bc2) (w 0x1ffc07f81db0b26 0x804110821f0032 0xe343c781e703fe 0x2ac441181a91ba2)) (q (w 0x16b43f284e5156e 0x76e44f85a9104a 0x206c1a680930031 0x14ac3e988d51266) (w 0x1ffc2ce80ff0696 0x30d41168513023e 0x37441c681db0a92 0x13945588ab70352))))) (q (q (q (q (w 0x208c2d687e5113e 0x24e2d488250f1e 0x71607f81c50281 0x33c20edcd971041) (w 0xb640d48c710636 0x208c0dd8bc305ba 0xb740dc8bc28437 0x1afc18c8c72845b)) (q (w 0x10f618d8b608723 0xa1410d822d0722 0x209404981db0ffe 0x16b43b687e50f1e) (w 0x24e07a85a9113e 0x26020edc43d113d 0x182c644421b810a 0x270c16f865d0586))) (q (q (w 0x3bc10d80190c92 0x3d40ed87630d8a 0x227c14281a30126 0x114421e8e048347) (w 0x68e07a81a3113e 0x3340c180850259 0x336066803b0132 0x184c13f88530031)) (q (w 0x10045d986c101de 0x1fbc0edc4af01aa 0xc6c0d2819d0ff2 0x334390878b014a) (w 0x16b4228831b113e 0x6740ed87f8819b 0x1a141cd41db834a 0x19bc24a84970aa6)))) (q (q (q (w 0xffc23a84530536 0x1354269840d07fa 0x169435886c10e2a 0x12bc2d687f10fce) (w 0x23e461884c4845b 0x1d140c180a10266 0xb24149819b05a6 0x242c69a86f90fd2)) (q (w 0x10413f801911c2 0x184c09f814301de 0xec3fc822d119a 0x227c24781db0e42) (w 0x1e2c10581a5033a 0xc6c3f887ab0fce 0x24c07a8769019a 0x16b40d187ef095e))) (q (q (w 0x6412881d2819b 0x173c13f8ab30bae 0x3bc09e88cd130a 0x2a2436086b70066) (w 0x2cc22d8a6f17ba 0x1fbc25780cd08ae 0x6940ce889f0126 0x1eac3f3878b0416)) (q (w 0x68c3b4831b0fe2 0x8c2059c0f50b5a 0x22a4066c56f06ea 0x6cc00081fb0aa6) (w 0x179c30a86230c5a 0x4844988311038e 0x273c12a890b1a6a 0x50c305865d0c1e)))))) (q (q (q (q (q (w 0x68e54084308267 0x1adc4c2833d152d 0x50c0a08a6f01de 0x1fbc257822d0c26) (w 0x1fdc3fc85ad113e 0x314444f81a309ca 0x71e2d687f308a2 0x74c0edc22d0fdd)) (q (w 0x1eac3f3878b04aa 0x643fc85ad0fe2 0x71e2d6878b038e 0x233419583010b61) (w 0x9340f38cc70dba 0x136c124824b0fee 0x227c0d181b70ff6 0x31443fc80410fe6))) (q (q (w 0x2b820d1c5ad08a2 0xcac18883131392 0x76e0ed88cd12fe 0x16a444f8c790fee) (w 0x9543f887ab0fce 0x114462885ad0ff2 0x1f9c2d481da845b 0x9542d687f10f56)) (q (w 0x8bc1e6856483b7 0x23b408580830696 0x79c2c987091552 0x139466882890fa6) (w 0x8b40d581db0c52 0x14402682550fd2 0x14b43fc81a30032 0x1144628889f0386)))) (q (q (q (w 0x16c20d1c5ad0fe6 0x1da40e381a3160e 0x68e44f85ad0f16 0x6ec0e1cd031785) (w 0xd6455541c789ce 0x2a3c52c84fd0112 0x42c70241db850a 0x11440e384e51722)) (q (w 0x353a0e3c89f050a 0x1d447c80890b3a 0x1ccc42681d916c2 0x2f0c20982c319be) (w 0x1e7c681804300a2 0x16a422884e51c0a 0x10427b889f050a 0x95418c878080eb))) (q (q (w 0x6ac0dc88ed0352 0x2bca0ecc1e70602 0x6e40d48cbd0112 0x1d435f84e70386) (w 0x227c14281c70032 0x19744e1407589ee 0x50c0dd860b0032 0x42c0528e050ec6)) (q (w 0x227c14284510586 0x227c0ed80751a06 0x71e44f81db0386 0x8b60eb89ef0351) (w 0x645a881d90f3d 0x8b416182bd014a 0x29040f381c30356 0x13dc03a81c71642))))) (q (q (q (q (w 0x2cc0d1828503b6 0x24c07a85a9113e 0x33842cf8d3c80eb 0xb02059cd030372) (w 0x3d60598d03050e 0x68e2d682c10fc5 0x16b43f18287113d 0xb429d41a38346)) (q (w 0x17f438b81430012 0x1b0435a88cd0c26 0x1eb4257880509a6 0x20243a3880b1002) (w 0x346416480098aa6 0x16b43f181a305be 0x136c44f84e51022 0x1d42d4880f0f1a))) (q (q (w 0x1d440984510126 0x346400488128347 0x1e3404982c905be 0x227c272881109b6) (w 0x203c2d687e308a2 0x2582004c5a900ea 0x202425783e907da 0x16a42d681330082)) (q (w 0x70e00c880b0f5a 0x1f8c0e180a511f5 0x1394408878d0b5a 0x70e2d4880f113e) (w 0x36d42f581d30db9 0x20043d6878d1006 0x136c0e182551016 0x203c44f84e51022)))) (q (q (q (w 0x2440980190b52 0x82c0d181bb0a2e 0x1f8c049889f01ea 0x1d42d4880f0b5a) (w 0x15c450388108013 0x134c35d89cf09b2 0x117c09e8a8881eb 0x3d41fe83ff0822)) (q (w 0x744026804903ce 0x25fc0e9869d065a 0x1b0435a8311119a 0x1eb425784d3148e) (w 0x14641a6880b1002 0x204c499801904aa 0x16b43f185a9101e 0x3d4231880481eb))) (q (q (w 0x16b43f1878d1012 0x24ca07ac451113e 0x1f8c2d4880f0b7a 0x1f8c0dd85090b5a) (w 0x68e2d4880f0b5a 0x3d4558820b0ba9 0x1f8c55b85a9101e 0x15ba07ac89f0b5a)) (q (w 0x1e3412a8db502ea 0x5d640588010f5a 0x171c23a84771659 0x202425785a109aa) (w 0x251c4c282370622 0x1bcc37886e9119a 0x16b43f185a50ade 0x95440085a9101e))))))) (q (q (q (q (q (q (w 0x167408f41c39026 0x20446e883a10696 0x6208fc80d0aa6 0x204c08f81c30346) (w 0x14b42ea852b0a42 0x2adc2d4880f01ea 0x47e44f85ad0fc6 0x37420d1c1bb18ed)) (q (w 0x11744088d29071a 0x74c09985530d26 0x6412a8db502ea 0x82c08f88030346) (w 0x3d4290852d0baa 0x202c0048813156e 0x203c3c687ad1002 0x16b422880750fc6))) (q (q (w 0x2604985a9113e 0x1e7c2d48d9710f9 0x2140a840758b52 0x228207ac05b127a) (w 0x1d62d4885700ea 0x47e1f583bf07d1 0x4ce731857d16c9 0x25a44d9898505d6)) (q (w 0x12bc48e80ff0c1a 0x109c064847082eb 0x8b416341c386c6 0x87c1428c2f1a7a) (w 0x353c0468b211482 0x212c0ecc5b5038f 0x90410f88c683b7 0x23f472387928417)))) (q (q (q (w 0x6412a88ed018a 0xc0412081e7057a 0xb0c0d5881b10a2 0xb0c463828503b6) (w 0x34220edc28503b6 0xa8c120821f05ba 0x76c51f8bc3118e 0x8b4670899883b7)) (q (w 0x75c1428a41043e 0x13dc0ec422f8546 0xb0c69782850586 0x370c3cc41d9850a) (w 0x39c219ec78f129a 0x178419e81431b82 0x23fc020823f0c72 0x641038d2d0a8a))) (q (q (w 0x2f0c15e81ab0372 0x2ec0648301014a 0x9040f38595018a 0x71c154820b19c2) (w 0x7644638d6109ee 0x358427b81c70b6a 0x2c820e3c1db03b2 0xa1416182c7045e)) (q (w 0x76e14182c083b3 0x81e06081810299 0x139a111c4fb0445 0x8be60284231bc6) (w 0x642154c2551b65 0xb5c52e41918b4e 0xcf60828e1c8583 0x1faa1c8c4b51cfd))))) (q (q (q (q (w 0x63c5e7439b82c2 0xfae02d8a3687d3 0x17fa208c3fb1889 0x11c20844318192) (w 0x6e061801a8823 0x502033c4af00cd 0x10f602182531186 0x50a22dc473196d)) (q (w 0x44c69244638bee 0x22e451a83e6898b 0x13d6055875089b3 0xfdc284c55317a1) (w 0x15964028aae8a1f 0x12fc252896d0ed5 0x245a2bec48f0952 0x2a722cdc03500ea))) (q (q (w 0x49440445d588f2 0x371c7088752824b 0x17de71b887c8bcf 0xc36184830d123d) (w 0x1fb22fec5671609 0x4c22ffc7510152 0x7845a7422b8456 0x348400c4603979a)) (q (w 0x158e2b184968c2b 0x1c9439d86090e59 0x18243c746238e46 0x18b63cb878d0f4e) (w 0x502324c0ff19a9 0x164a34ecd0b148a 0x1b0a358c4270512 0x16dc43b46b983aa)))) (q (q (q (w 0x215445588750b6f 0x1b0e1598bb48d7f 0x188e3978c750c45 0x1c72374c3090939) (w 0x1bd63c787a304ba 0x2f4071462d8c5a 0x1fae46b8a168ecb 0x2152402cd430f31)) (q (w 0x1444284853895e 0x10449548758f46 0x230e37488209173 0x205a464c0bd0121) (w 0x23ee4e0876b062a 0x376a429c8531089 0x23fe2b9856f07ee 0x153a04ac3090129))) (q (q (w 0x3192111c5470446 0x95400c49178082 0x134c54f84d0927b 0x20840b7872e929b) (w 0x16320b7c1710eee 0xfdc40d411b8236 0x22c2c841719052 0xd2c441841f089a)) (q (w 0xe945a684f71792 0x1f542118ac49107 0x2d342728883078e 0x23ec3ff47d5874a) (w 0x25861fb88129107 0x134c26b83f30cfd 0x2acc10b85d692db 0xcac19481cb0b9a)))))) (q (q (q (q (q (w 0x1b5c5f985c8842f 0xe8c5ed4999930a 0x9ac60284e716b2 0x385425180ef05d6) (w 0x34924dcc4231112 0x9ac17580ef010e 0x12a42e585950b22 0x25a444484231372)) (q (w 0x8341f449b9930a 0x270e17582e90062 0x20fa10ac3730429 0x195417643738132) (w 0x139c2c946558b9a 0x20fe14384270386 0x1fda4e5c5a70fd9 0x1fe43b4872102b2))) (q (q (w 0x27463d2886e82b3 0x224a4facc330ea1 0x364c3f6416582ca 0x1e8c0ad87809127) (w 0x12f61fd84bc82b7 0x134a4fbc2550ae1 0xcac19484d5042a 0x182c302865d0d6a)) (q (w 0x3b210ac3070c1a 0xee429c4605944e 0xa1c10d43b98762 0x14e62728e3c8437) (w 0x28061838a0301b1 0x120e20d848308d5 0x134c501c949046d 0xcb44938124940f)))) (q (q (q (w 0x1d4c0b98748824b 0x5ac3bb49278e7a 0x283e58682ec9417 0x8b250bc5a70fc9) (w 0x15fc66b422d8402 0xe4c4d986d7092a 0x8fc17b881b0c6a 0x209c275882d1926)) (q (w 0x90c4bd8019045a 0x79c5758bf10356 0x15d450b80411046 0x32c5f742f782a6) (w 0xa0c11682fe92f7 0x8b6411897b15d6 0x207c4f282830dc9 0x20ac1168e3105ee))) (q (q (w 0x3492116c0cb03b2 0x250a17bc823018e 0x30e4415c4e51522 0x2e4217bc11305ee) (w 0x20ac412497b8512 0x3492415c4510b52 0x139460280870a72 0x2796415881d1046)) (q (w 0x108c2ab8c031879 0x2794412882b103a 0x20b41878ba0942f 0x23bc4bc84a91042) (w 0x292c511859508e6 0x22c04287ff0b22 0x285c086876d022e 0x20ac40e842305ee))))) (q (q (q (q (w 0x32461e42f793ca 0x16e4657482b904a 0x1f9421382870b22 0x20ac23588250b56) (w 0x10540c945b9884e 0x32a424a80110056 0x26bc4b18c8d07b6 0x99c2a740118726)) (q (w 0x16ec28c402b8a8e 0x153e07f849a84cf 0x16ee4148d3f1451 0x20ae129804303a5) (w 0x279645083150ef9 0x22b61ea81c71159 0x285e39b80430f45 0x228251ac3a11669))) (q (q (w 0x221c43e880f10b6 0x22f44624a379072 0x132441448bd976a 0x2b22522c8210e4a) (w 0x2142ab4a5784aa 0x264c00c4a598112 0x364418088fb14bb 0x2a4444f4a6d8652)) (q (w 0xe344978a6b09b6 0x134c3ba84a9162a 0x1c5c4a38cb70b42 0x1e14536865d0cca) (w 0x37e40bc87810eda 0xb6416e873d1c0e 0x11443b682c905be 0x29ce3d2877c94df)))) (q (q (q (w 0x1dcc18f8af3113d 0x224575820b118e 0x3812105c2830586 0x106405d8e07140e) (w 0x23ec3c087770586 0x281a20cc20b0eda 0x1e946a8877d08e6 0x1ddc20c82871796)) (q (w 0x82c3b688fb0f02 0x55454c89788417 0x2ee456e8c7f0416 0x106628d80188417) (w 0x18345da82b308fd 0x169c3c1830b0cbe 0x82c3b487770eea 0x1db43c2830905ca))) (q (q (w 0x2f42448a4a88ff 0x1da424e873d129e 0x1db43c283090416 0xe244a7451b88fe) (w 0x132c223844d0b86 0x146c07784a314aa 0x11fc10587690852 0x1da409c8190888f)) (q (w 0x253a223c4470416 0x11fe0778153018e 0xca432e864d05da 0x244c0c0873d059e) (w 0x1c6c02a824703ce 0x93412a825d0032 0xc2410587690f02 0x111c3b1876d0f0a)))))))) (q (q (q (q (q (q (q (w 0x79c23f8afa8a37 0x1e141058769048e 0xa0457c447f8eda 0x169c01a8783084e) (w 0x37e43b9c7690b5a 0x15423f826104c6 0xf0c5ed447f8416 0x1df44d58e51127e)) (q (w 0x1dfc0f380350f06 0x193c2d685a70b56 0x1dbc3bc877b10b6 0x245c49743c38ed2) (w 0x246c58a8c27071a 0x35433d87750952 0x6423f871b0d16 0x82c3c087770786))) (q (q (w 0x198c4e7865d135e 0x1e145f48665128e 0x111c3b1851b0eda 0x12242d9826e8787) (w 0x1fc3de80e70efe 0x5343b880ef011a 0x2e402b877513a6 0x5bc4938913132a)) (q (w 0xf0c0aa897902f2 0x1e143c087770612 0x9be10587690eda 0x5540bc8997124d) (w 0xca463f8ba28787 0x5341808e070112 0xf0c0888c991822 0x2542223c7770eda)))) (q (q (q (w 0x23c4ab447f8416 0x1dc412a83f7184a 0x1f4402080570032 0x62c23f80c702a6) (w 0x1e0439e82cf088e 0xf0c088820b0ed2 0x8a23fc7770eda 0x20c36280e9070a)) (q (w 0x12242378b771aa2 0x11fc4a780b91c46 0x1dac10587690222 0xa24362402384de) (w 0x3a63b481910ee6 0x8c137876b0416 0x644572803484df 0x22c042808d0b5a))) (q (q (w 0x82c3b4802304de 0x93412a899c8047 0x135426787708323 0x29b43328947081a) (w 0xb243b687810eee 0x1db43bb83c30046 0x1540c584468417 0x37e417181d71c92)) (q (w 0x9be01182c90ef6 0x9bc171c11113dd 0x1dca105c0230416 0x1dfa1c2c02305b2) (w 0x27544c284479442 0x29b44c9865f0602 0xb243b687850f02 0x82e10589790046))))) (q (q (q (q (w 0xb743c185a70ed1 0x82c18f8df91896 0x82e01185b5070a 0xc0418f89d5088d) (w 0x10411d81e711ce 0x251c26a83ed07ce 0x197c33288d9130a 0x35e448587710cba)) (q (w 0x8c16487850eee 0x82c00c876d04aa 0xf0c4bc43858f02 0x1db43bb83850787) (w 0x1df460f8e06870b 0x1d7c0d884d30356 0x19943b888d9128e 0x5e460e86d50cba))) (q (q (w 0xb840f387690e7a 0x9541c28c7b05b2 0x1e043bb820b0032 0x6c601185bd0eda) (w 0x10402c823b0031 0x15a42a683e703ce 0x15443b883ed1bfe 0x173420684d50efe)) (q (w 0x23644c289471442 0xca432e865f0cca 0xb243c287810eee 0x6c43b688fb0046) (w 0x341415a83268417 0x53400c80ef04aa 0x244c05c804100aa 0x5bc49382df0ed2)))) (q (q (q (w 0x82c0aa897902f2 0x1ddc0d888fb0ed6 0x8c164876d0f02 0x1ddc58a8c848363) (w 0x2f2a0d8c1b10952 0x214046859108d6 0x8c2df85b50116 0x1b1414180e88417)) (q (w 0x3a6011820b13de 0x82e08a808702a5 0x24bc02b868b0e35 0xe340208c650ee2) (w 0x1dd408a86c50416 0x26bc4b189cf150a 0x1e043bb865d0cc6 0x6c41c6876d0f0a))) (q (q (w 0x29b413780188417 0xb243b6820b1b22 0x3a417180e90046 0xf0c3bb40e98046) (w 0x19143b4420b8eda 0x16fc14182891aa2 0x3a407789ef0d8a 0x1f1a074c0230416)) (q (w 0xd43c1820b985e 0x16fc2da85ad0b4e 0x381a137c7690046 0x22d465b834d1712) (w 0x6c41c685bf0f02 0x251c32e89af02f2 0xb7c39e8b7f0cca 0x8c164877704de)))))) (q (q (q (q (q (w 0x3a63b680e911f6 0x29ca0d8c5a30ef9 0x29bc01a81270c7a 0x1ddc13780e90ee2) (w 0x32da011c0230b7e 0x9ca074c90b1292 0x28842e4857b0872 0x261417587f90aa6)) (q (w 0xc2432e865f0c9a 0x9bc5ca8be884df 0x1b842b5813e84df 0x10fa137c30904de) (w 0x16cc51e427380ae 0x15cc6a0823c856b 0xc2437042e384ae 0xadc159892c864f))) (q (q (w 0xade1848327118a 0x2a8a1c2c11f0695 0x12245bb43c38152 0x5b43cf8dc50873) (w 0x16b401a85ab02ba 0x26e435b4447855a 0x3242267cadb08ff 0x21f228dc593010e)) (q (w 0x106c56545699d02 0x2022b5c3450902 0x1b0446688250612 0x130c26784d08103) (w 0xe8c4508e150952 0xfdc444847317b6 0x139c62385ab109a 0x1c17284230a36)))) (q (q (q (w 0xab42d680350b4e 0x10341c68a9a899f 0x2f408687590c0a 0x12a41a184cb1ca2) (w 0x22bc5ac8acb069a 0x21341fb84cf1496 0x16b401a8423188e 0x21f42d38007055a)) (q (w 0x296427344cf8b56 0x108c52589f109a3 0x111c23f8c588a37 0x38545e4877d15b6) (w 0x12145ed839f1142 0xb94267851b08e6 0x16b401a84231112 0x16ac43e85a7000e))) (q (q (w 0x139c3ea88ee888f 0xd14240856b0e86 0x16b401a8423088e 0x15a2223c5a7000e) (w 0x16b401a84890b56 0x1b0c462447f855a 0x3fc18583270cbe 0x169c003879f1c6e)) (q (w 0xc2415684471cce 0x133e2d588a1104a 0x1c2d6820b0069 0x2a4462451b8b4e) (w 0x134c0408dc48ad3 0x146c239848908fe 0x16b401a887d095e 0x228415684471cce))))) (q (q (q (q (w 0x394426740818b56 0x16ac2d6803510fa 0x3892267c5a7000e 0x11cc23f887d0fc2) (w 0x22840408595099e 0xab42d584471cce 0x111e0638a828103 0x4ae0f88cd70255)) (q (w 0x4ac42780470e69 0x3e439e412b9bb2 0xabc4fa82cf05d6 0x1b0446685e30652) (w 0x274c64e84d31382 0xd4244847308ff 0x169c00384e50b5a 0x109c22344cf8102))) (q (q (w 0x13dc06384c4888f 0x16b406380348a37 0x24841588d4a8ad7 0x25fc38b812b0d9a) (w 0x135c36086b5119a 0x1a84172895f1a7e 0x41427284db08e6 0x204223851b099e)) (q (w 0x1c2d680350ad6 0x2c3c394412b8b4e 0xf7c428874d1036 0x1b0435a88cd135e) (w 0x10402a895f09ae 0x145c09580190412 0x15ac2138471069a 0x169c00384e5088e)))) (q (q (q (w 0x1224239808105ca 0x1cea095c5ad006a 0x2ed419688ab04ba 0x1d6c0698718899f) (w 0x133c167875d0ec2 0x1314645881e8ad7 0x131641188271036 0x54c5fe810508fd)) (q (w 0x2a0c15a848908e6 0xd42138081018e 0x16d62d380070b5a 0x23344d7856b0989) (w 0x257c26b86c10d6a 0x2a0c1a685b500aa 0x109c0638471056a 0x11cc04085a7000e))) (q (q (w 0x13162d680350912 0x16d660d805b1be5 0x118615a846104cd 0x5fc605846513d9) (w 0x1224239808108fe 0x4ac15685ad006a 0x31c5fc447f898a 0x16f621181130c22)) (q (w 0x131460b846108fd 0x1c09580810b7a 0xab42d680350b4e 0x20b42dd882688ff) (w 0x23344e784610ad6 0x257c26b86c10d76 0x131400c8c1708fe 0x2042d380070256))))))) (q (q (q (q (q (q (w 0x16b401a848908e6 0x3074410412b855a 0x10bc23fc6dd119a 0x6460b8847110a) (w 0x21fc24487531102 0x1c04085bd10d2 0x16b401a812b0b4e 0x31c0a844c5855a)) (q (w 0x20822b5c05502fe 0x15ac4af872f01a6 0x22142e88b170eee 0x21a426285b51a1a) (w 0x169c00385ab0b7a 0x21fc44084810102 0x131609585ad006a 0x221443f84471ce5))) (q (q (w 0xd42d380070102 0x1ddc2b5812b0b5a 0x22044428553162e 0x21a443f84471a1a) (w 0x1c04084c50a36 0x16b401a812b0b4e 0x7c423f853e8ad7 0x146c686856b0032)) (q (w 0x21fc26284db088e 0x220404085a7000e 0xd409584890ea6 0x1394230412b8b5a) (w 0x1c2d680350256 0xe12095c0810b4e 0x39421c2c3631836 0xd42d380070256)))) (q (q (q (w 0x12a457e44618b5a 0x11fe25384a3071a 0xe3435a8d7d093d 0x3bc0a0870f0c16) (w 0xb84155447f88fe 0xb861018a748557 0x2602155c09f0555 0x176c04d44c5853a)) (q (w 0x16d60dd8bee8ad7 0x7560f081d50a39 0x269a0f0c1110459 0x2240dd88e9136a) (w 0x16f6143822d9302 0x33dc308c2790351 0x1916078822d1046 0x184611688230c21))) (q (q (w 0x11b628885c108d9 0x55423980b71041 0x26f42c4834d08d6 0x2a0c236805f1036) (w 0x30b44148087011e 0x104322861104c2 0x3c411681bb137e 0x11b413c8dae88db)) (q (w 0x9e6116882301e2 0xa740ff82dd0351 0x269c13c8c4f048a 0x6ec411822d0b7a) (w 0x13ac2c0422d8f92 0x208213cc7c9045a 0x207a236c5730802 0x331c04984db1522))))) (q (q (q (q (w 0x207a2c0c1e7105a 0x26f404983e3094e 0x9342368521105a 0x209c0dd8581048a) (w 0x8b441f881d0436 0x273c30686d70112 0x1d240af81430c1e 0xa1c4c080a50176)) (q (w 0x1f2402d878f04f2 0x3314392805f1052 0x24e3e481bb04f2 0x9a435c81dd0bdd) (w 0x24c12489bf043a 0x27ba049c7c90376 0x2f0c51f8e49010a 0x8b402088230412))) (q (q (w 0x1f240dd809304f2 0x9ec16c8cfa8127 0x1f24130826318e6 0x55a0afc09304f2) (w 0x184c0a18155025a 0x20b42a9853b0dba 0x340c10f82211052 0x1040f38c4f104e)) (q (w 0x8b410d8cc50f1e 0x260403e80bb014a 0xa1c4748c7709b6 0x92402c824504f2) (w 0x1f24049815f0376 0x55e07c876c8127 0x620afcd3f1241 0x9ac67d421b8412)))) (q (q (q (w 0x1144f98af4843b 0x9862d6874e8443 0x9a625584ad131d 0x1a344d984530929) (w 0x1d14647826084f3 0x249c6e181551986 0x2f6c11342618ea6 0x1a236c4c30982)) (q (w 0x9843a44581980a 0xc2e18580068b13 0x16f639080450fd1 0x1f7a2c9c593000d) (w 0x151e2a38549071a 0x1a2a4c7dd000d 0x10d46ef45ef9922 0x19161c988a28c23))) (q (q (w 0x1a8607f830905d5 0x1a35cc31919c1 0x108c00346c59356 0x9ee13d80068847) (w 0x1a140c281000d 0x1634003459f8b3e 0x16462c880068b1b 0x1a272c4e5000d)) (q (w 0x15d427542898512 0x16162c2800689d7 0x1a20dc41b000d 0x1084003441f883e) (w 0x10a621480068843 0x1a213c427000d 0x16740034285850a 0xa1e14380068b3b)))))) (q (q (q (q (q (w 0x13a2366ca27000d 0x293c00344e98aea 0x1b8651f80068dab 0x1a38ccaf3000d) (w 0x2cbc003471b91aa 0x1c2638480068e53 0x1a39ac743000d 0x2e64003445988b2)) (q (w 0x1d0e45780068e7b 0x1a3a7cbbb000d 0x104c003471f8e3e 0x1d663e680068827) (w 0x1a3b8c9c5000d 0x27a400347739502 0x1de654b80068eeb 0x1a3becc4b000d))) (q (q (w 0x33a400345ed8bda 0x1e1654780068f07 0x1a3d2ccf1000d 0x241400347c79786) (w 0x144e28980068f93 0x1a3e6ca4b000d 0x349400343898712 0x1f5669780068fa3)) (q (w 0x1a3eecd2d000d 0x150c00347df956e 0x1f8649f80068a87 0x1a0f7c1ef000d) (w 0xf24003482391fa 0x217e2ba885e8793 0x1a44fc5751bd9 0x2a4400347a98f52)))) (q (q (q (w 0x23567228006915f 0x1a474ce3d000d 0x16c400340ed81da 0x23f64f880068b63) (w 0x1a482c909000d 0x2d8400349099c2a 0x9fe13f80069227 0x1a113c227000d)) (q (w 0x2bfc00349179ca2 0x249e52080069237 0x6a150c5750541 0x34c4003401b8aea) (w 0x24be5558006925b 0x1a40ac5751029 0xaf4003493f936a 0x252663c8006857b))) (q (q (w 0x1a4a7cb21000d 0x2cc00341c7838e 0x254651880068167 0x1a0ecc1d9000d) (w 0x266c003422f845e 0x70e0e180069327 0x1a4cacac7000d 0x1814003499796b2)) (q (w 0x15d62ba89d08c0b 0x1a41fc83f000d 0x46c00346b18d62 0xc3618680068237) (w 0x1a29cc539000d 0xbdc0034447888e 0x266e693800685ef 0x1a105c20b000d))))) (q (q (q (q (w 0x120c003497b92f6 0x49e09380068907 0x1a28dc51b000d 0xad400347d78fae) (w 0x26766628006856b 0x1a2dcc5b9000d 0x22cc1da400788da 0x11b64888812876b)) (q (w 0x21cc43881f10ebd 0x35a439448b3900e 0xb1a488c0c51812 0x17ba216c0c5085a) (w 0x168c26e8859107e 0x54c082818b0b52 0x6a443e80c502a2 0x54c5db82df05b2))) (q (q (w 0x21ec21681bb036a 0x17bc42c442d818a 0x269e43e85a90b46 0x169442c85bf08d5) (w 0x6ec4c0899d011e 0x244402d80c5134e 0x16c21f442d885a 0x441b78c8a90b3)) (q (w 0x154c35a8d6d135e 0x1fe43fb87fd09aa 0x1eac3f787e90fda 0x462d185a70fce) (w 0x28a488c42313c5 0x37c2258123054e 0x1de4213846b0122 0x28e0638c110512)))) (q (q (q (w 0xbfa06fc1110b4e 0x1941418bef0486 0x44406f80c702a6 0x44c2128bf88247) (w 0x7600e8682854f 0x209c40d83910ed9 0x207c45980188897 0x15c2459c1ab0376)) (q (w 0xffc2f940cd819a 0x9860bc82608be7 0x1fba4d3c5a70fc5 0x169c3fc49ab8b4e) (w 0x1fe471487e8936b 0x3943f249b98fee 0x141628280e58032 0x14143fb80790fc9))) (q (q (w 0x1fcc5ed87fd0ff2 0x1adc4c286c1119a 0x12243a2816d09a6 0x1fbc23984a90ed2) (w 0x2dac50887ec80f3 0x2e8435a857912c6 0x1ff418a84bf18b2 0x179c03c876908e6)) (q (w 0x1fbc091878b0912 0x3943fc40798fca 0x1ff462c86c1119a 0x12243a287ef02da) (w 0x1e603c876908e6 0x96451080f707d1 0x261417482eb04aa 0x16642bd87f90bc6))))))))) (q (q (q (q (q (q (q (q (w 0x2e840e586c10d6e 0x12fc55e835518b2 0xc1c23987f102e6 0x1ff403c87e30ed2) (w 0x1e636587e50fde 0x20c09783c517b5 0x43c3f98ced1956 0x12145e440e580f2)) (q (w 0x1e43f986cb01ca 0x3de24486ca81cb 0x1a44d18a1d0fc9 0x1c844af80110b7a) (w 0xf441e5803d12e6 0x1e409b8037078a 0x1b042f887db095e 0x1ff43f98bdb0b42))) (q (q (w 0x169401a816308e6 0x1fbc07287ed0e8a 0xe3469a8436806f 0x1f942bc8bdd0ff2) (w 0x12bc1808e250b9a 0x1adc4c286c1119a 0x78c28e41378b42 0xd3412687210356)) (q (w 0xd0411d8167047e 0x153400c81e700a2 0x1fa41fb80111346 0xf041e789730ff2) (w 0x4dc01b88b7079a 0x1f6c4bf89af17b6 0x12bc2d086c10d6a 0x58c2d280350ffa)))) (q (q (q (w 0x3943f680f70e8a 0x1e2c3f784730fe6 0xde12a87e48023 0x39669d847914ed) (w 0x4de032865b0fc9 0x16420b6c2250639 0x2c1c5e241e384d6 0x52e082814a863b)) (q (w 0x88630589af0441 0x207a1e2c4e51ab5 0x5e4505415782ae 0xf346648820879b) (w 0x9546ac43cd8b12 0x21c3e843cf9a6a 0x1fcc1e8c58111d2 0x32d410487c487d3))) (q (q (w 0x1fa41178a4d0082 0x11241a5839f0746 0x1f342c8834d0702 0x214045878b08e2) (w 0xe3407781ef0226 0x1fcc09b89090946 0x16540f141ef8846 0x1f8c1878ba105d6)) (q (w 0x130c3b487fd026e 0x1e2c09f80a5145e 0x184c21180ef00ca 0x1fbc26986c10bc6) (w 0x12a423981370fe6 0x29545ed41e383de 0x78e3f9842303c6 0x7bc3f983c117b5))))) (q (q (q (q (w 0x13420f1c1e30eb2 0x1f341f484231612 0x2143e6438183c6 0x11ec2b0443783c6) (w 0x1c2c26a84d3081a 0x22d43fc44498d6a 0x1fc43fe8449135e 0x7bc25481370fce)) (q (w 0xdac3f48531069a 0xe043a184e506ce 0xfa405e8745071a 0x1b3404385910b2a) (w 0x108c0f187cd086e 0x10343fc43678fde 0x4dc2e58713128e 0x1fbc1c087e90952))) (q (q (w 0x1ff45e48769061e 0x1d0c1f484e706c2 0x7be0f787f303c6 0x1f8c0f785951335) (w 0xd9c0f187cd0846 0x78c3e6836704ca 0x2f6c01a41e38702 0x1f6a0f7c7f30b4a)) (q (w 0xdf42754265982e 0xd1c47c826506c6 0x34cc1ef42658fb6 0x6f428e4367935e) (w 0x9340ea8ac90a42 0x14720dec13707ee 0x1f945888a570a42 0x10465a817f00e2)))) (q (q (q (w 0x1c61fb83d5026e 0x11cc2908a570fc9 0xdc11e41d5826e 0x6f4038851d0356) (w 0x1b044bf87c50686 0xde1e58137196e 0x10465a817f0295 0xdc1a6846507be)) (q (w 0x7bc03c840b03aa 0xd424487db0f8a 0x26bc1fb83d50b4a 0x1fe43f78cb70d6a) (w 0x147201bc473026e 0x1c60ef80731622 0x147449d8b1100f5 0x1c402080b7069a))) (q (q (w 0x1e2c65a814480e3 0x754038817f0fca 0x1f9c3d587f1007a 0x1b041fb83d50686) (w 0x1c62398137196e 0xa401c855905c5 0x1ac6a4837b0abe 0x95c557804700d2)) (q (w 0xdc0388721152a 0x25fc2f889af139e 0x32dc36086b50d76 0x46409b847307ee) (w 0x7bc1d787ef00f2 0xd424487fd0f8a 0xa63ed87f90b4a 0x14844bf8bf7183d)))))) (q (q (q (q (q (w 0x132454a82570d82 0x37cc13280410e42 0x1fbc3f9813708e6 0x1f6c3e281ef068e) (w 0xde3fc85a5006a 0xa601b80290fd1 0x1fb41c68b0719cd 0x14641a689b9153a)) (q (w 0xcfc2a988cf0a42 0x26bc1fb87f709d6 0x1fa43fc8cb70d6a 0x42c18e4037826e) (w 0x26bc01b820307b2 0x1fe41fb8cb70d6a 0x1ff409b87e90fb6 0x1646f987da806f))) (q (q (w 0x11cc2468189006e 0xd0c3f780790fe6 0x3dc01481ef068e 0x83c0fc40118022) (w 0x32a42c182eb05de 0x17643178b411cc6 0x1b0435a85e312c6 0x13c02587f9196e)) (q (w 0x1eac0208df30fd2 0xd1c3f981370fce 0x1f8c36587db01fe 0x7bc119878b0022) (w 0xde01484730fde 0x1fa439080591be5 0x29e43fc83f70802 0x11cc07f87db006e)))) (q (q (q (w 0xd1c3f787f3026e 0x1f8c3c5802903de 0x329201bc6cb0022 0xa5201cc3ed1752) (w 0x28341e94069826e 0x1fdc4e183a30af6 0xe34726406b8fe2 0x154c275899904ce)) (q (w 0x1c8401e806b0a62 0x2e94184825b04ba 0x8cc3fe80690fca 0x1e426184890e8a) (w 0x1fe435b89850bc6 0xe426b86c1119a 0x4dc0f780290d96 0x1fb43ed87ef08e6))) (q (q (w 0x4600887e3006e 0x130c00883bf1629 0xdc3f681ef00f2 0x20b2014c0650023) (w 0x7ea01bc8fb145a 0x31b43ce40398422 0x642a3804100a2 0x1a627d84f7133e)) (q (w 0x169c3f989330875 0x6940d084f909ee 0x23c6af406b834e 0x36ec038c06b1326) (w 0x1fcc661877a80e7 0x39a40aa817312b2 0x1c400c825510b6 0x20344c88073111a))))) (q (q (q (q (w 0x684639883709da 0x224443d81a5034e 0x1d5c5b8877a80e3 0x31cc0bc817312b2) (w 0x21ec0d281a70342 0x1224150407380e2 0x22a203cc0c305be 0xb244c8890b0bbe)) (q (w 0x31cc27c84fd0b86 0x22440d281a70342 0x273c454889880f7 0x1ec2398cb70d76) (w 0xfdc034888d00e6 0x21744448b3b1096 0x13dc3c285a50b46 0x1c443d84f909fa))) (q (q (w 0x69c0d08c7304aa 0x35aa034c891034a 0x2222039c4af0aa6 0x1a43f985ab0252) (w 0x16c43bd40698032 0x26440338301062a 0x1e0c59d886d1096 0x16b42d5885d1112)) (q (w 0x1ac44687850fe6 0x13f427b8069133e 0x68463984fb09f2 0x224443d81a5034e) (w 0x3fc560406980e2 0x2874195406b918a 0xde01b888280e3 0x1ee3978d7109a9)))) (q (q (q (w 0x205a07bc5a70ff9 0x362a08cc87700d6 0x16b403241298102 0x52e2d38064828b) (w 0x20a43ff85091059 0x5e63b68821104e 0x62626b898308bd 0x68651486bd01a9)) (q (w 0x6820a2c1450069 0x35ec63181a18802 0x310c6238e6b1cce 0x1f8c1dd87fc834b) (w 0x1e2c09b87ef0fda 0x6f6034834a834f 0xe1a0eac06911ad 0x1a453f41df80d2))) (q (q (w 0x7e603488f483df 0x2f6a0d4c0690351 0x1a445b421180d2 0xa560348bc884cb) (w 0x2fe2171c069087d 0x1a409d42ef80d2 0xc760348cee8277 0x1f421a5c069145d)) (q (w 0x1a46f9437b80d2 0xe1e0348b488703 0x9fa1dfc06911a9 0x1a4113427f80d2) (w 0xf4e0348bb0844f 0x24ba005c0690015 0x1a435143d980d2 0x102e0348dae87d3))))))) (q (q (q (q (q (q (w 0x136221bc06911f1 0x1a433c443b80d2 0x9ce0348272887f 0x2eba003c069000d) (w 0x1a442c444980d2 0xa9e03482a688bf 0xf42232c0690fd5 0x108c01a406980d2)) (q (w 0x1236589832887a3 0x7c440083491031 0x504077853f03ce 0x236436b85e10cba) (w 0xcd419886350c72 0xae428380048693 0x184c37381430ade 0x154c53586dd0e2e))) (q (q (w 0xcc41a4823d1082 0xcec19b8339066a 0x13462d688308693 0x136619983310a9d) (w 0x7a6199833103d1 0x77e0ef80a51765 0x20d2276c5ab1071 0x13de40c879102d2)) (q (w 0x33227cc1551822 0xcac19681eb0622 0x1c5c46686570dce 0xcc453585530dba) (w 0x20f412a87b1066a 0x206427c88410b56 0x20c227cc5ad1062 0x20ec27285ad0d62)))) (q (q (q (w 0x1f2c27c85a709da 0x2004734884089db 0x20f43e5825509da 0x6f40f38c3489f3) (w 0x139442087350c9e 0x95427c883b08b2 0xab409485a71032 0x13b440087cb107a)) (q (w 0x139460b445989a2 0xd8c272826689a3 0x29ac417883b0c7a 0x1ab434786d9116a) (w 0xcc4197884103d2 0x20c42d3883d066a 0x13b62d588390b5a 0x84227cc4e500d1))) (q (q (w 0x1c9c31e80591492 0x1b9c45a868b105e 0x29ac36d87170d22 0x210440c84f91076) (w 0xcc419784ed1066 0x20c42d3883d066a 0x11642d588390b5a 0x13944574459906a)) (q (w 0x13ee22c87e709db 0x13dc39380c51c81 0x1b9c11b868b02aa 0x29ac36e8717119a) (w 0x206419a83310612 0x210441e84590fce 0x71c40084fb1076 0x20d422c87e7105e))))) (q (q (q (q (w 0x13f641885a91072 0xcd4282ca6b1081 0x20d445a868d0dae 0x265228cc32f0662) (w 0x13b441d4547883e 0x16a441c84fd0a32 0x20f422c87e71062 0x116460187e689fb)) (q (w 0x20ea28cc3d509fa 0xcd428c84fb0a0a 0x20d445a868d0dae 0x13ee197883d0662) (w 0x77e25483ed03bd 0x182c23986b509a5 0xe2c02081410e3e 0x44c3c8816903be))) (q (q (w 0x23bc2ab84a901de 0x20d422c87e71032 0x13ec41784fd0846 0x13f427d882f107e) (w 0xdea0efc4590fce 0x2b621bdc0cb0226 0x3a2a1c5c1e9095e 0x175227dc1e9095e)) (q (w 0xcbc41a83f704c2 0x1d2c41e88190662 0xfdc130838a89fb 0x1c440e388351082) (w 0x20f40ef88331032 0x98622c87e7050a 0xfdc257827909f5 0x71c41a8841116a)))) (q (q (q (w 0x77c4198331065e 0x20c422c87e7107a 0x3243f3426184c2 0xf8c640427988b2) (w 0xe743ef82230352 0xe2e0dd84e50792 0x1043c884f7076d 0xccc1988209133a)) (q (w 0x98440081df1066 0x1f9c0dd84590fce 0x1f9c130838b08b2 0x20c42d4883908b2) (w 0x15bc2a988408717 0x25fc3738239000a 0x7c429f86dd0e2e 0xcdc19c83350662))) (q (q (w 0x95413088010676 0x8e641e84591032 0xe840de82870e11 0x1f7c3e98ab10446) (w 0x1f2c11c883b09ca 0x20c42d488390716 0x49c41784590fce 0x20d211cc4590fce)) (q (w 0x1364356868f116a 0x77c4198331065e 0x20f411c82611002 0x5f405f81488673) (w 0x1dbc492883109fa 0x26cc24d866b01de 0xcbc41a88b50d1a 0x98440083330662)))))) (q (q (q (q (q (w 0x20f411c81df1066 0x11643f383390f22 0x20d40f488408293 0x1041f0868d1366) (w 0x77c41982390292 0x20ca0a4c331065e 0x11ac42084af084a 0xfe41c18a9d08e6)) (q (w 0x1040aa817f0e4e 0xcc41978925029a 0x41422c87e70196 0x11cc264883c82fb) (w 0x1b042d188390c7a 0x16c3e5825301ba 0x52440c817d105e 0x1c9c0aa89250082))) (q (q (w 0x32c082814d02fe 0x20c20a6c4590fce 0x5240a6817d8b4a 0x16940a4414d906a) (w 0x3740208c6c83bf 0xcbc45a82550d26 0x1f9c06588190662 0x20f409187cb08b2)) (q (w 0x22d45bd823683d3 0x7a44008307107a 0x20c4198832f105e 0x5cc2d1883903be) (w 0x1f9c40c814d0ede 0x8e60a4883508b2 0x20e411c808f1505 0x20c406581490b46)))) (q (q (q (w 0x8e622c87e703be 0x104393825313ad 0x260417182730f96 0x6ac16182c91032) (w 0x11643f380cb058e 0x9862d1883884a7 0x7a2129c14904a6 0x77c418881902e6)) (q (w 0xce645a883c83d3 0x2004359865d135e 0xb24129882f03d2 0x20c406582390586) (w 0x5cc198832f03be 0x1f9c40c814d0ede 0x19f20a6c83508b2 0x9840a44173860e))) (q (q (w 0x104171817c83d3 0xcc403583b7014a 0x1e440b481490666 0x7a441a8819029a) (w 0x169434f883080d7 0x1ac41981e90292 0xfb44b988308473 0x3bc2548bb30b4a)) (q (w 0x294044855711de 0x1e440b481490472 0x7a441a8819029a 0x20040358833074a) (w 0xe8c0f784a280d7 0x2f641c3829503df 0x3cc419876f0473 0x29341db883101de))))) (q (q (q (q (w 0x246402885a5014a 0xcbc400806b105e 0x5a40a483330662 0x20d440c814d0f22) (w 0x95441e406b83d2 0x34a4028869301ba 0x1e440b48331065e 0x1f9c41a8819029a)) (q (w 0x9944b940f388b2 0x129445682538c7a 0x45c1d284590fce 0x1ac0f480f3105e) (w 0x2f74257884080d7 0xccc198863d08e6 0x20640a6879102d2 0x5f441981e9106a))) (q (q (w 0x52403580f3105e 0x52413c817c80d7 0xd22035c06b01e7 0x5343c8816904aa) (w 0x98641e88351032 0x7a441d82e30082 0x1ac0a480f302fa 0x20bc028826081e7)) (q (w 0x1e44035883b01e6 0x343c2b9406b829a 0x26bc36b86e70a7e 0x20bc45a83f70d1a) (w 0x16944188363107a 0x20d419a8331065e 0x24cc290839d0376 0x1f9c0a4853109d6)))) (q (q (q (w 0x7a403587cb08b2 0x307c064837081e7 0x6ec0becc130c7a 0x98419c882e84c3) (w 0xcbc34985a51062 0x1f9c41a81490662 0x7a403587cb08b2 0xcc4197833884c3)) (q (w 0x20f41188a0884cb 0xcac182832d0516 0x2004078824d0816 0x1044df89010492) (w 0x1e440b483370f62 0x3cc41d84ff1032 0x26bc3738261119a 0x1f2c0f481bb04ca))) (q (q (w 0x1f9c0a6883500d6 0x93466c40f188b2 0xa7416e832d0352 0x2944c08c090592) (w 0x1e440b480f10286 0x6ec41a8819029a 0x1ac3e584590fce 0x2334079883b03d2)) (q (w 0x20c2078c2610c26 0x5242d28e271506 0x7a403587cb0376 0x3c441784590fce) (w 0x77c064883080d7 0x1ae22c87e700d6 0x502078c4211329 0x33aa079c04b01fa)))))))) (q (q (q (q (q (q (w 0x1ae413f414980d6 0x7c4225882c829b 0x64a0efc3d50a62 0x29e400a836f0066) (w 0x14462486a7016e 0x204a019c06b07ee 0x324177419381b6 0x98621881e9884a)) (q (w 0x70201fc185007d 0x2720c2c9010ff6 0x298c09f409d883a 0x9962d681368383) (w 0x1d1a13cc8e50c59 0x23341a9832d140a 0x19ea145c5a10d82 0x1a7a14ec17b0fb2))) (q (q (w 0xcf464b43078192 0x1aca197c0c5020a 0x109c235433182d6 0xccc21382b48667) (w 0x22ac0838008856b 0x16b43fc894f1aea 0x204c18088630b4a 0x50c656813e866b)) (q (w 0x12243ae433780d6 0xcee3498b3e8673 0x28aa1a4c06b06ad 0x1684455435793b2) (w 0x24ac1b8c60b0d6a 0x111c02087030f46 0x11cc4408363023e 0x1fe4244875d0422)))) (q (q (q (w 0x5a41b889ea8707 0xe2e23984890f46 0x641c581110145 0x28e414888110e6) (w 0x239a1c5c4890c79 0x2baa1cec31b0402 0x17a14cc2010532 0x621dbc7fb102a)) (q (w 0x15ec2c843e19302 0x9c1878ba10b2a 0xe8c58a84a91156 0x1efc23584730422) (w 0x2340458085111e 0x22040ae81171026 0x44c3d1810d0f02 0x169429c430f80d6))) (q (q (w 0xc3e18788631876 0x2e9417681cb0d11 0x23342f180d90656 0x375426943e380d6) (w 0x11b41f186c1083b 0x223c3df80a71052 0x57408b881301de 0x44c3d1810d0f02)) (q (w 0x182c35a841c87c7 0x11ac23983e3027e 0x23404280ef1146 0x1e8c086878102ba) (w 0x14fa0aec30f0226 0x574440430f9b66 0x20a4236849c82bb 0x218a20ec7a307c7))))) (q (q (q (q (w 0x194c2f08aa1130e 0x1d74414815b02e6 0x23404280ef083a 0x4343c081130f46) (w 0x1fe408b881304e2 0x280415981c082e7 0x3bc2d385391b66 0x11b43c088130f46)) (q (w 0x44c414815b022e 0x23c45004271821a 0x21407785391b66 0x1e0440987a30116) (w 0x4340898829022e 0x9c600c82710ff2 0x218c0ae833908d5 0x9c404680850b4a))) (q (q (w 0x9c61198a3882bb 0x1cdc1d2856d10a1 0x10412384dd0452 0x7fc32e860b0a5e) (w 0xa940eb81a901b2 0x20a416182c70592 0x22bc27385911c5e 0x234045808501de)) (q (w 0x1e0408b88130f46 0x434089882902b6 0x366623889d0b46 0x1f320adc15b1051) (w 0x1d742d688630912 0x26040b987f907c6 0x22c04280ef02ba 0x43406c87a3022e)))) (q (q (q (w 0x36cc00c40d98226 0x14ac1848a0f137a 0x16540de88ab06be 0x13941d484a9089a) (w 0x295425384a30b22 0x3642148287115e 0x218a0aec8291026 0x5742d2817383d2)) (q (w 0xea20aec0d90ff2 0x1b3452a84e50892 0x218c21481e980d2 0x3640ae85ad0b4e) (w 0x311c6f483be82bb 0x62114c0d91876 0x1c2c4de8717061e 0xe342e5835f0a56))) (q (q (w 0x129c4f184a9052a 0x228c2ca84db0ee2 0xc2411488af09ca 0x10a414385911156) (w 0x91e409882901b2 0xcac19481cb1271 0x1dc2152c8cd0bc6 0x1fe42d68863000e)) (q (w 0x1fe2163c229048e 0x5ce2d385a502e6 0x3640ae8c57058e 0x5ca0aec1390452) (w 0x1b920b9c22901b2 0x295422442c781b6 0x1fe42d688631222 0x10a42c984e5058e)))))) (q (q (w 0x8a406c81730512 0x4ac48b8862858f 0xa1c496430f8b5a 0x10a418787f90e52) (w 0xb1c0ae87a31026 0x91c0ad415d82e6 0x5740aa82c71c16 0x7a4431415b82e6)) (q (w 0x10a40ad87f90b5a 0x36606c822902e6 0x56e44088bb1299 0x5762d38489122d) (w 0xb9c7f91b46 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,31738066279019207557824551),(3,8523391177982414659698),(4,5829734127279257632800),(5,4482848325663525781442146834940040),(7,1950076232918024206),(8,977381185301667894),(9,8377647825138995449960361045000223),(11,127242025229758921382625287),(12,1425454),(13,1035946124077375603),(14,37782326473739374294351901),(17,1277980),(19,2535548817783202240660741470543901),(20,119309226369078),(21,581900130225930512271197724686),(23,827043686533867342118183862342),(25,153825078034754829045910159355506726273055),(26,1753174),(27,12483526717),(28,10994750418568285085706),(31,515044717389392312852649459848),(41,193138595101796550231355113478),(50,12215115830),(51,571966081251154743316013768764),(52,124259512541298),(53,67),(54,1945608371244236832),(56,11806699912678475268128),(57,2535581007247682051848164851703840),(58,69521278372114502424944672),(60,1044953323332116595),(61,12987489691780497276944),(64,15435522103),(73,127005874454574),(74,37782916774043986778521632),(75,788217906391629969),(77,123314123386405014953541657),(78,7933059316282608001174),(80,7859141725703172726934),(81,4422102624559776713780489857400911),(86,50475051297868320851886094),(87,963870386419859479),(89,8523418179786083983474),(91,34155733468823776454246414),(102,7464206541237453734074509424951330),(105,309519165923712737481087778833),(106,106390084321065885076029457),(107,1558361475654434842),(108,1794160),(109,102816619552880),(110,1072111387911702669827462397966),(111,118210050646071),(113,6789108968389319205000),(114,240186664709775253519741476889),(116,279803768576604373966018437152),(117,1058459725644046478),(118,995415378846400626),(120,15168348274),(121,10551947481160811274251),(122,113811198836895),(123,12214829171),(128,6125797787819870336855373083172906),(140,539798076754199746246133145622),(141,9003069578142340046962),(142,62264291878107022088200209),(143,113813212414094),(144,14508844018487257410486286),(145,118210050777247),(146,96720928442581621129281584),(147,14429905010),(148,126456320933943),(149,977368534273679392),(153,517286689366230118061172669833153459150879),(155,12214255649),(157,121510599155912),(162,14362787999),(163,14020088496554242351149),(164,15089589791725851959306),(165,12215115891),(166,562081301574764766021884788850),(167,279794095989244148338743451662),(171,981870484969185307),(172,579410950266383153657041829919),(173,12987471681782182281295),(174,118208171548727),(175,11142481997694742421518),(178,34155069282443883503108113),(179,11142342353119804121105),(182,103916332548273),(183,10470162465),(184,113256207884352),(185,100066229690480),(186,2535585955985303143781221217329166),(187,127005942538286),(188,8633913981794037268512),(190,1040449725315604646),(194,8671005645374336917646),(196,240186967199498103152342990870),(200,765690009562390577),(201,100617058910266),(203,13577312604388663361575),(205,14905419600110310195234),(208,309519165923789312967666040849),(209,8523413693231168676015),(210,70730646931614497103020064),(211,65893320177534708943863830),(212,12081004712),(214,307042076882487431396084695084),(216,126454307119132),(217,10847144912192706764806),(222,14228750536),(223,113808983597131),(224,18136064199188913963876374),(225,1040449725315604594),(226,2312459641489936854962547059843086),(227,102816619053134),(230,981886980864598043),(231,856720401243413320762238025787),(232,411078048925822023393198867443441444667426),(233,71946493676246668789299004826024402958),(234,119311441690777),(236,842273745968218226),(237,102816686727334),(239,47152054978073312753049647),(240,968376736504078400),(241,986406528108871734),(247,581898317464849825275187888282),(251,2292152473388800892537029227970585),(252,977397681265098894),(253,10994736881380184383498),(258,8707921672960638042284),(259,968361341395083409),(260,1053944579131490446),(261,134154915864690),(264,14564384972),(265,1292637001266692128),(266,390660774542806199975480254115423709274138),(267,64475265903537215234865257122017591328),(269,1053944578527313966),(270,1040432681274695731),(272,1022603762376443580140264611857),(273,1058470170803470504),(275,69823546729544850863652978),(277,66497783078335928956305556),(278,1058472918306521134),(279,70730241089731879131857010),(280,31738066224965565326655522),(283,96722588789153246367678496),(284,581901642010853765502330945686),(288,102816619511959),(297,1040453024387555530),(303,2271877479334687806636249575604240),(304,8080642291466648273050),(306,12214525985),(307,127008761389254),(308,117269494288334069109948482),(310,1445724207648178236),(311,3691708065215589379378009461702673),(312,1035928531555762223),(313,8523364149783822516369),(314,1378164162030895155),(315,932347937874485393),(316,65893320069440622446247966),(317,100617462112370),(319,6936818041063652671602),(320,12148170866),(322,102816619585650),(323,12282388594),(324,12550824050),(325,30908242676918713102727459530913218592),(327,279806791223248854758038175773),(330,121510733349021),(331,15637864614),(332,8670938091379993436272),(333,63140865383266934065693321275441217602),(334,34155733486830477442940945),(336,70125667499463421895819379),(338,71946777714161043026866710741162213408),(339,1040451924875534486),(340,8633913931764177690667),(341,9002857884217955819673),(346,1058472920454709362),(347,309512515282083773737479692314),(350,56524071293057989585592434),(352,12282405017),(362,247605237042488134778759692312),(368,1103511113872875695),(369,1040449725315334286),(371,309519165923793816569373777949),(375,8523382168583801094294),(379,129207314038848),(387,1040451924875927735),(389,1032479775902164654429017956383),(390,309519467786282299260091490318),(391,5866578087373768679456),(398,6899906535768945041562),(400,1022604971449958754996294475818),(401,7362824205291480153206371719323709),(402,117570471193471488694116358),(403,86745039536134485736423450),(407,927842140230508701),(408,11806208973589243469849),(409,118761685434482),(410,64681663829918476099076128),(411,1002817873374779577945752330262),(413,1069686582993754852333218693134),(414,100615985537169),(415,127008761045161),(416,12322785372643577421855),(420,247614305093061503704348508170),(421,995413729243398294),(423,127006881996969),(424,1053929182612791326),(425,309514329630174497402702397472),(426,4612122915974116933661),(427,70730683825120790693068942),(428,100617260703894),(429,12027736550504451858438),(435,8377382952218088548518203918508046),(436,69521130730622216419066004),(440,10588935554799969697824),(441,6936818032816577257612),(445,986406528176349298),(446,1058460275534569670),(448,8523373161384681005198),(449,571993890308592077517305544795),(450,69823399137573463825432678),(451,986399382491603098),(452,1049459124130234482),(453,127008023109785),(456,37782879876059936313393181),(460,7343049349592778218679346689310730),(461,2398324453952106733582),(462,129205167038621),(467,128105386918038),(469,70730646931632093518160014),(473,1049465171444301974),(474,11142617126028152455182),(475,581897712522198554209873543283),(476,1630361895557537869),(477,309514329630138465305336471574),(478,15200626076826045120544),(481,240186966941122062539573903385),(482,1058472918575865970),(484,1058472917770510450),(486,10470228001),(487,34156139369243294849949728),(488,120410684145750),(489,1040449725315760273),(492,124256358039666),(496,1040432131183132718),(500,8080516178031825715357),(501,70730646931632093517963423),(517,98967926169768),(518,12987016787981905813536),(520,4169432591649756012561),(521,69520134538887693346340978),(523,1522279351986061395),(524,93468018221102),(525,118211795902578),(527,120410819158130),(528,14295916658),(529,120410953375858),(531,14430134386),(532,14698569842),(534,100617059295328),(535,896306371543924372040243961903),(538,927827290380312637),(539,116562259992721),(540,118211594150041),(541,1067469673812541582),(542,19647258389713345988214801),(543,8523382166934332252302),(544,12214255646),(545,126456320385082),(546,12986944727088460570656),(547,1040449725315407986),(548,127008023109836),(551,73752592536779443454320793),(557,12987485171139580911648),(559,8523364149784896331926),(560,87415134281760),(561,279803768244540444497489870862),(562,7933018773990558343304),(566,102265051283517),(575,542281209391555010140188172302),(577,968391028141899890),(582,8296297847301297351307029624668192),(585,37783211921949166198521888),(590,2398346975798534291481),(592,34155991687204313848209440),(600,12765583798203610259485),(604,113254932553775),(606,13577312604387052888081),(610,8523229028602338467990),(611,85769423691809),(615,11806564761258542170144),(616,71032915266509249380204658),(622,1058442131310518414),(623,10551929459065653248025),(624,194621209362531),(625,14430150809),(626,129208120270962),(627,15705358563),(628,15436898419),(629,15705333875),(630,1058472920723415154),(631,2312459641490674747247342876098591),(634,8043465012764586795031),(636,1058472920723677298),(641,128108608282799),(644,309519165923789306921090285597),(646,111527207249060129654824974),(647,309519165923789306371334471709),(649,8670816494190054449266),(653,1022437526366052466),(660,1621353597059530792),(663,10551803340134145040398),(665,309519165923762285324668370958),(667,7708172341677700124820318760296474),(668,129208119681138),(672,70730683775565250262589585),(673,1032495794575179479632694444058),(675,124259512524914),(676,102815746965618),(677,8670987641972487217325),(683,1058466323049865370),(689,279803768724232379098615513114),(690,35560621791800706892969010868934410257),(691,15906472108),(692,86441553675610017862246425),(693,2028481147634192094949027329687558),(698,126458467868762),(702,66196141946244982651985978),(706,134705409843314),(707,1945599024791339022),(709,100953939450947229094297614),(710,134155586912370),(711,981897974974726225),(712,134154512908402),(713,124258908258418),(717,8486484176285388226592),(718,16443416690),(719,16443154546),(720,12987070831177367224352),(727,1751962934055714870),(728,103366643654770),(730,1040434330542137494),(731,1053962167894270027),(732,126458266533952),(733,111226488629847895086465071),(734,7600878292668978028559),(738,32342344757422828875407377),(743,1751936541212622854),(744,15704367200),(745,1769950939722104838),(747,14315123789751604543522),(749,1842008533760032774),(750,15089887040847405711394),(752,3514655),(753,3547451),(754,423402998674928286149736914961),(756,19647110820264355939172366),(757,109412398870107956041179215),(758,71032952232058840738758770),(759,1035946125620854898),(761,18777373921608059924054163248659177506),(762,1445740694684819470),(763,126454441230369),(764,14462634693044667080710),(765,8117288054694580789388),(766,8670987648019868516524),(767,8043600154838469697559),(768,3318043),(769,1040455770481967273),(770,8154429267762761384050),(771,14362239088),(772,309514329630138468605683433504),(773,3383583),(776,114856586867443558987186241),(777,3547423),(778,842268247806033966),(779,14794739135668052885538),(780,14499591248083033849922),(781,1801502529956790326),(782,1765473732937826358),(783,87971601817753),(784,3186983),(785,65894058065304357106352144),(786,1271288134118283426971757827006145081196797986),(787,3350823),(788,128657223237738),(789,3219755),(792,3350827),(793,34154552733070276633559054),(795,3481903),(797,34155991687194967395319822),(798,127008090284239),(799,34458075451054643992690728),(800,123615100291544634567647238),(802,1053903891563405387),(803,3383607),(804,104576031409769848825667615),(805,932341340804694166),(806,3383611),(810,37782916774041237999403034),(811,130868618297737561342558240),(812,3350845),(816,23878683261842879380979743),(819,106390084321065885076414496),(820,3187015),(821,12765583798204147130397),(822,1837531326975754294),(823,14647165200672710262850),(824,3219811),(825,14942313105852063088706),(826,15052993570294320398402),(827,3219787),(829,12987016787981905428497),(831,123315045737123898500644930),(832,454634856505781752285016908601761049657410),(833,11585118278274758623261),(835,37783211994004011390222362),(837,111225787599529899735916561),(839,3481935),(843,34458075595187426402336840),(844,309520072839559989372977274906),(846,86446239720617418101612558),(847,1040451924875927702),(848,94905288935630121780789279),(850,247614909629780805311978291224),(851,279803768576604364068803043350),(852,1445706064028385354),(853,27808651527870649867649046),(855,3514715),(856,124259243876466),(862,3023201),(863,12323479003411378044942),(865,96718677547955176427749399),(866,1062978720179241074),(868,309519165923766780676683456544),(869,1753203),(870,986406529451376754),(874,1017933926604423282),(875,3416427),(879,1753143),(880,842273746773524594),(881,123314123386405015691821122),(882,1053945129088696474),(884,37781330205429360616488985),(886,13614206068893428342816),(887,1053962723153895598),(890,86871082672158),(891,35365286459720864111280180),(892,14942159963120948469775),(893,8486150854381987700785),(894,34156139261156903793066016),(895,6775032974612055878588697816588302),(896,12986944724889504055321),(897,10604445729),(898,13578424996245335941165),(899,86441110935733452277014553),(902,118761685926071),(903,24181431311140196295327758),(904,118209782366361),(907,3383659),(908,115461003321458),(909,1058473471284658290),(911,118761685704818),(916,101167351980146),(917,37783101309046414865981457),(924,85770296361021),(926,1062978720179503218),(929,986407080079966322),(935,777500097263769101223275757627),(940,120410080764018),(943,11142342363015744405542),(946,7932928700348474990728),(947,127008023109787),(952,120960977182834),(953,124257364779122),(954,124259512311922),(956,103366643630194),(958,134153036587122),(964,1053925882802675799),(978,846779546565165170),(980,8486344547653704138866),(990,309519165923766794971609792538),(992,279807093454649707523289243680),(995,842274297670320242),(996,842274297670189170),(998,986407080079573106),(999,65289410557456870878118033),(1001,127008761307337),(1002,1017916332539568242),(1003,124257364795506),(1005,15436529779),(1006,1058466321506164850),(1007,124257096343666),(1008,1058472919582457970),(1021,1058448728514699406),(1026,927828391099752463),(1041,101167351930994),(1045,8782530966338704681682979587874833),(1055,1053960524197716082),(1057,117661569540174),(1065,981897974974750798),(1067,126458468679770),(1069,20771479611373918284407259527203119136),(1071,15436791923),(1074,747675611052908593),(1082,927828392173494287),(1097,8043618185727237677083),(1098,34155069282443883503075345),(1103,126457662562382),(1106,309520072249192106574746091552),(1108,111225787599529898595065903),(1111,124259512279154),(1112,14362239040),(1113,747786514412194790885234630746),(1116,10552181678238582693913),(1117,117657945636953),(1118,309512515282083774287235506198),(1119,309519165923766780675810918429),(1120,12802603372845937917984),(1121,37782473903561930608689177),(1122,10551947470165694996502),(1123,12617998487),(1124,7933045805483725889684),(1125,1058459725644292241),(1126,3547457),(1127,34156139369260888915304480),(1128,8321900591),(1129,837722313356206107),(1132,3383599),(1133,12986944725439260139551),(1134,8486484160886587252763),(1135,2892063),(1136,279803768724178316658479456278),(1137,1035907085978312785),(1139,12617998506),(1140,15167873138),(1141,119857371389982),(1142,19647258394225192691089440),(1145,34155069282441135797829663),(1147,1058448728581857422),(1150,1017932277471658098),(1151,111229809408576032768532528),(1153,103366643630123),(1154,8634067138824910782578),(1155,4685689757393953241241532473016346),(1156,990912328974811250),(1157,11806425149669892284448),(1158,981870488190722141),(1159,2482463),(1160,8634062633025789968498),(1161,846779546565058674),(1162,3732416480631746550397719739105311),(1164,23879015370789649801011222),(1165,1053945128820097138),(1166,10551947470165694996494),(1167,86441775180659589822799886),(1168,11142315338119512449038),(1169,10604380193),(1170,968374535870169230),(1171,842273747041992818),(1172,14508844018487257410519054),(1174,115461137514610),(1176,14508844000472858901004302),(1177,1044962122311065775),(1178,19647258394216945615552526),(1179,3121505),(1180,52174511276858908223245567086349860904),(1182,95665095450673),(1183,1058472920119394418),(1184,13355924648406880313355),(1185,14362787904),(1186,14362787964),(1187,3514721),(1188,1058473471284396146),(1189,1445708812874547232),(1190,12987192428367373336655),(1192,1032495794575179479080858001434),(1193,19647258394225192422604814),(1194,1589814654229069838),(1195,532377691032703401500782886926),(1197,31738103154494604124217358),(1198,1292586425543950368),(1199,13825605713),(1200,837722862441324602),(1201,3383643),(1202,2892123),(1203,708167594758010030823435526176),(1204,3416379),(1205,2580767),(1206,8276094665860160089353458796740640),(1207,240188176272918688670088126495),(1208,119861130215514),(1209,1040449725382910154),(1210,117658348314654),(1211,8043496567099238236206),(1212,10604478497),(1213,1058448728514576498),(1214,117659959279646),(1215,3547439),(1216,1040432131183337622),(1218,3416445),(1220,100617260572822),(1221,100617260621977),(1222,10552217703737335218207),(1223,14315123807345938333762),(1224,98967590600828),(1227,990912329042026610),(1229,134154512687218),(1230,100616455315570),(1232,120411020517559),(1234,264946674421302465400494309390),(1235,102266796138554),(1236,12214599767),(1237,12214755424),(1238,120410952958111),(1239,3383631),(1240,29319698112943136232964110),(1241,3416411),(1242,12214755440),(1243,968388282987126926),(1245,29319661219454985995280398),(1246,1044962120432017583),(1251,19647110820264355939139598),(1252,264949393987766175309473579014),(1253,119858982183002),(1254,102816686727321),(1255,3481969),(1257,14631010397),(1259,19647110820272602746191886),(1261,1053962173465280654),(1262,34156139382775536758947882),(1263,968361341596418201),(1264,2974017),(1265,1053962723422486682),(1266,1035913683047817277),(1267,103366643867802),(1275,13577312604387119996975),(1276,57491443542417847953778846112267059206),(1277,11142315338119445266446),(1278,19647258394225192691040270),(1279,12550840477),(1281,106696226800973937059004448),(1288,120960977658043),(1289,103915594293390),(1290,96218677321870),(1291,711647913478316047),(1292,86441553765684210439553055),(1293,7416487435123968778406),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,1035946125889749142),(1298,972895730905194646),(1300,13577366650333239574576),(1305,837728358858350635),(1306,8670987641972487307438),(1307,569508637291333108608163766304),(1309,111234162421339913628229664),(1313,1950091627960090650),(1314,1585346239577718816),(1315,29319845722916825407553568),(1320,6715263390866586460175),(1321,10588994101595125514272),(1322,120410617782426),(1323,279805884528870633537433624608),(1324,129207314800791),(1325,101167352111273),(1326,103366643785774),(1327,27808651491856696322809878),(1328,927828391167139870),(1330,8634067138824709456076),(1331,11806479192865420607517),(1332,10201727009),(1333,13356005721448725102666),(1336,11806479192865420779552),(1340,29319698112917294823981070),(1342,34155991763780352463994912),(1345,1040449725517127830),(1346,12765709902292852490266),(1347,1044962120432017454),(1356,100616052662426),(1361,29319698112917294823981078),(1362,13577312604388730871887),(1367,34156139337730741036646417),(1368,127008761110697),(1369,114859759342597481028821024),(1372,29319845736439718850330655),(1373,118761685926067),(1377,819738702581866553),(1382,134155989614649),(1383,8296213655892576140887563882840074),(1384,11142306355109513519118),(1385,111225344855148633803726895),(1386,1058472916629209118),(1387,118209849516213),(1388,1562802403186180128),(1390,14161477815),(1391,122408351372412926619615298),(1393,8560329705974331457736),(1396,130306826453197),(1397,118210050850999),(1400,11142189240628413808657),(1402,10551893412126692392977),(1403,117269494144196338226946082),(1405,37781330205425513064038426),(1409,29319698112943135964528654),(1413,14020088505352482938909),(1417,123617277192009961460531234),(1418,14765744330),(1420,309519165813032273038830600224),(1421,15680295474736128606282),(1422,1630427866926506058),(1425,129207784661199),(1428,3579078221848289452046),(1429,1288108110657085466),(1433,1059731987518848873676346228762),(1434,1058470170803519662),(1435,1878069771875614780),(1436,2974049),(1437,1044962122311327951),(1438,4612208486017445355549),(1440,819708464737247286),(1441,534855082268526168386226962446),(1443,19647258430245742634549270),(1445,14430101705),(1447,1040428282691272873),(1448,14206428078128464511811598),(1450,127005875363993),(1451,1288112508703596558),(1453,96768164479022),(1454,13577366650333239771216),(1455,4612203982417885093917),(1457,130567567578587403869487118),(1458,14020088509750865256508),(1459,123616834470152191827386402),(1460,118207567044691),(1463,29319845722916825407553565),(1464,968376734893449369),(1468,34458075464566542386429992),(1472,14020088509751939129436),(1473,118761684885575),(1474,10551929453568162258958),(1475,118761685827735),(1476,14497276102),(1477,1558361475721682970),(1478,6715317473095985897526),(1479,127008761372873),(1480,1058448728716075162),(1481,824258249557745814),(1483,122407096840658888262115334),(1485,12987070831177098764368),(1486,31738066224962816010682402),(1490,11806208973589042167833),(1491,122105197422654854925770786),(1492,8523382168583667310797),(1493,102816485294234),(1494,2398346971400487747601),(1497,29319845686869884500394006),(1498,11806479192865622130720),(1502,13577366650333038387277),(1503,13577366650333038239821),(1504,14020088509750529499165),(1506,1058449279075868826),(1507,124807925784691),(1512,37782916796570231252451357),(1513,8560329705972183711912),(1515,100066162270238),(1516,127008023060630),(1519,8670987648019868508330),(1521,515045322516465976012992290956),(1522,120960977617053),(1523,10551947455322220896270),(1524,11806479192865622065184),(1527,102816619479190),(1528,118210050842790),(1533,120407194779790),(1535,19647258443765338347929626),(1536,103915862761628),(1537,1035948325248549047),(1540,1040432681274695830),(1544,118210050654367),(1545,1040455773166624934),(1550,96718234826095207838384153),(1553,1058470169796755610),(1554,463043377573595008880301309966),(1556,100615985512590),(1558,12349530278),(1563,15435751488),(1564,15436791872),(1565,15436791920),(1567,15436529728),(1568,126457663111246),(1569,15436529760),(1571,15436529776),(1574,126458199785502),(1575,127005942538415),(1576,15436791990),(1578,7600896314770914394139),(1579,837756402579406875),(1582,126454440845342),(1583,126456052301854),(1585,15436529788),(1586,12322934001327489499150),(1587,126457662333006),(1589,927828388952268815),(1594,113259362132049),(1597,102816753819818),(1602,119857237205085),(1604,1288112508703596570),(1605,12322906976431257542726),(1606,12322906976431257542670),(1607,118208238706845),(1609,1040455773166624953),(1613,127008760971369),(1618,927841585306673206),(1619,126454441336862),(1620,12765628834750780792858),(1624,981871586695684126),(1626,7600878300365559554063),(1627,12987016787981637378080),(1632,309519165923789313519502458912),(1633,100616052662429),(1637,101167351988383),(1638,824246703410593945),(1641,932346290217803935),(1643,13355924648408021327914),(1648,124806650757288),(1654,990912328102273181),(1658,12214730839),(1660,100065759387672),(1661,1040432681274720431),(1663,1040418382992457758),(1664,8523364137141049614495),(1676,7896044219949998620695),(1677,225322920576877649162462814222),(1678,98967590600800),(1679,1035926881885814886),(1690,11806425149670160719904),(1691,11806208974138932191257),(1692,10551893420373096783894),(1693,86441406191725022686732313),(1695,9664077871),(1696,197919140020263),(1698,23878056036510077672480790),(1699,2398328957001978265617),(1702,109412398870107956040917039),(1704,14497276083),(1706,824254950418817166),(1709,129207784399023),(1714,23878683284360327426474001),(1715,927820692370874383),(1716,15435980896),(1717,279807093454708262015361998880),(1719,104576695564622343550132250),(1722,85769423691837),(1723,981870488190181403),(1724,279803768724178326555694850080),(1725,126456052187152),(1727,309517351944682983435171766286),(1728,15436791932),(1729,11584825526706659303450),(1730,100615380738087),(1733,126456320933946),(1735,113261912186958),(1736,11806618804453869215776),(1738,66498483964537087903039633),(1739,37782510941182860168790047),(1740,23878388113937700028153887),(1742,166029410197518),(1743,737839769391406242160554893322),(1745,14362787952),(1746,1053955570891857998),(1747,1053962166686457949),(1748,15435563063),(1753,1053944574902657067),(1754,7600896314764337471503),(1755,128658296430698),(1756,129204831371294),(1759,83570400698401),(1762,126456052252696),(1767,15435980864),(1769,927827291655610446),(1770,85769423954013),(1771,963853891463290969),(1773,128656685768782),(1774,702645112270495777),(1775,14020579451587936239676),(1776,120410617757847),(1778,981886981669904411),(1779,1053944575707963435),(1780,15435980912),(1783,1040450275608486038),(1784,15436054643),(1789,128658297241706),(1790,963853890657984601),(1793,1053959970750283865),(1794,126458199769116),(1801,8043428996612623147089),(1803,777488611213829415970521333810),(1807,1035946124346056878),(1808,15827815375332908326944),(1811,116010759012502),(1814,8670987648569691291822),(1817,1058448729051619482),(1820,824246153520562329),(1821,85768417288256),(1824,932333094467453073),(1831,13577312604388730609711),(1833,684626315714240545),(1836,6862837375893064073265),(1837,1414215499172503602),(1838,1040432130646196270),(1839,264946674421302480245042307086),(1843,126458468417626),(1844,37782879758955350617096239),(1845,128658296979562),(1853,14056981969858187427872),(1857,118208171581473),(1858,114856586921469712085499963),(1860,11806749441829015871520),(1863,29319845682389375690997777),(1865,97022716900882642953830431),(1866,95662813470735),(1868,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3845b78aeb08d9 0x24343c0882908e6 0x37bc00d40e181b2 0x6e44080e10e3e) (w 0x1054409801d1155 0x262413582870506 0x6c43180d910e6 0x2e4414864b143a)) (q (w 0x24343c08a990302 0x3640b988811c72 0x3e41358a428037 0x64c4c486c108da) (w 0x257c03084d501b6 0x22043c0890d0036 0x38e40aa818102a6 0x36443981731532))) (q (q (w 0x22c4c4401b8172 0x6e0b980b90036 0x2672030c5a7061d 0x31c15a40b98376) (w 0x24346ee84d281c3 0x64e0bf809682e7 0x7a6257894b1769 0x2b2114c45f1bd1)) (q (w 0x287402080ad8592 0xb8c56e8e271ca6 0x646f48a8304e6 0x6c4da88290452) (w 0x2a0c0938c468453 0x30ec114c229084e 0x220445d8352848f 0x330c19e8155143a)))) (q (q (q (w 0x20a400d80d910e6 0x12d42a1865e858f 0xb1c3c080f90662 0x2e445582c90612) (w 0x20a42d28729050e 0x364439801b0eba 0x33d4123822910c6 0x5ca114c22910c6)) (q (w 0x368a123c8811176 0x8a611480c5018e 0x169c4318e83061d 0x2e42f742c78b5a) (w 0x389c4ab42e3818a 0x1041718de90376 0x4144288925065e 0x55416387f9018a))) (q (q (w 0x8a40bf895f1102 0xb2450e832c85c7 0x1b0439480b9119a 0x218c61d87010b4a) (w 0x5fc440895f05c6 0x8a400d875d02aa 0x330c16387f91052 0x19aa114c2c70ff2)) (q (w 0x2204123817316d2 0x1abc4a3878110e6 0x20a4236816b1666 0xb9400d875d018a) (w 0x21cc114878101f2 0x377403040f981b2 0x8a407c87f91102 0x37c40940618036))))) (q (q (q (q (w 0xc044f340df80c2 0x3e603088130222 0x2d0c31883951b3d 0x5cc22284730136) (w 0x199446c8947047e 0x214407c83290cba 0x93c19e8057121a 0xb240d589d71a7e)) (q (w 0x1fe45758bf103c2 0x640aa804101be 0x31c0918c1102a6 0x1d7406c8873111e) (w 0x18440981110036 0x76200dc06b1102 0x204c08880c50b4a 0x33d400d886300c2))) (q (q (w 0x1ba200dc01b10c6 0x62030c813039a 0x5a46cb40df99f6 0x218c244871e81f3) (w 0x273440988ab01f2 0x1e8c06c887305be 0x3e641488810036 0x218c45d837109bd)) (q (w 0x5a407c875d024e 0x1e8c06c88731052 0x368c07cc8810036 0x5ae05e846a82a7) (w 0x1a5c4d983b10931 0x4fc3558bb30c1a 0x58c23d847d095e 0x29405e875d1156)))) (q (q (q (w 0x21cc447847308d6 0x1144440801b0f46 0x5ce06c8153084e 0x58c0548371027d) (w 0x1d74244816a8453 0x54c21381730452 0x36443980f90ff2 0x3e6440801b0f46)) (q (w 0x176a0a9c06b1391 0x1ac567417380d6 0x91e035866e8453 0x263a163c06b0ce5) (w 0x1ac33a42e380d6 0xcc60358618861f 0x174a19cc06b0b9d 0x1ac14d437180d6))) (q (q (w 0xe5603586f68537 0x2e5a1d4c06b0d01 0x1ac32043b180d6 0xf8e0358624877f) (w 0x19fa20ac06b15bd 0x1ac42d441d80d6 0x9e03580268863 0xc92225c06b0df1)) (q (w 0x1ac0d6432580d6 0x74e03581d2835b 0x4a04dc06b0135 0x1ac352401380d6) (w 0x116603586e2889b 0x17ca029c06b00a5 0x1ac4b6445f80d6 0x856035821488db)))))) (q (q (q (q (q (w 0x9a224cc06b1055 0x1ac2b5426980d6 0x126e0e38c4680d7 0xbfc0ed821f0165) (w 0xca407782c905f6 0x1f5c41483350a86 0x30ec2d687f9050a 0x233425782e510c6)) (q (w 0x22ac2d086b70d82 0x1d7408882068167 0xacc19b82cf0f46 0x1c41948ba70b5e) (w 0x223c19582171566 0x1c622880190f7e 0x76e27f83011052 0x81e38b890319ad))) (q (q (w 0x81c42883830c79 0x1c46ba89130216 0x139445181db1052 0x1c626d84af09fe) (w 0x1c60388e1f188d 0xe341c9873d1145 0x233403886b083b7 0x261435a86c10c26)) (q (w 0x2cc45585a10d6e 0xe0445c875c80e3 0x18f43d184810912 0x184c2d688630246) (w 0x1fe445585a10d82 0x36c623807101b6 0x72c12f40b380e2 0x173419583290ab6)))) (q (q (q (w 0x1de42e28ab30602 0x218c09187a31052 0x228c65480ef0b5a 0x2cc4288c47078a) (w 0x1c411980db0ff2 0x1adc4668963130a 0x12bc2d086c10d6a 0x1c63df888f1156)) (q (w 0x1e8c39b8107012d 0x20a40b4817b098e 0xbea04bc07102aa 0x165425784930602) (w 0x2aec16785911156 0x1d746df88290ff2 0x19120bdc10b0167 0x249c00c89190532))) (q (q (w 0x42c0bd80db038e 0x11a4235834d014a 0x37f20bdc7a31b7e 0x42c4934207884e) (w 0x2d4418f81e704bf 0x67c0ce80a5118e 0x1f1c20987a90356 0x58406d80190592)) (q (w 0x84c69c42999052 0x762109c0a5118e 0x84e10983290bea 0x1e8a19ac3d50935) (w 0x131c6df816916e2 0x1c21c0c8811052 0x22041c0833308e6 0x21ca249c0d910e6))))) (q (q (q (q (w 0xf540e380d90706 0x2ca19ac3350c7a 0x1c42498207010a 0xe0406c88731102) (w 0x2202059c493017a 0x21cc0598473012e 0x364051409781b2 0x28e04b833510a2)) (q (w 0x10ac2a881db0929 0x13541f9844d0536 0x26cc4c286b5088a 0x1e8c69c860d0c16) (w 0x114444780cf0182 0x3e2059c4af014a 0x81c3d1817b1aee 0x1c442888ab0166))) (q (q (w 0x28c62388810702 0x124c19a80970032 0x1c600d80d910e6 0xa6430b84ff0c35) (w 0x84c0e5824f05a2 0x21d41808161126a 0x231c00c875d0f46 0xab406d80c30196)) (q (w 0x29419a885100e2 0x1efc44788290926 0xab4094407188a2 0x28e0b180e4812f) (w 0x204203ac0750069 0x1ffc40988170d92 0x1cbc21e87988167 0x34c39040c19042)))) (q (q (q (w 0x1fdc3f287e30ffa 0x19ec39040e58ff2 0x4da094c7f90fde 0x1a462841638b4e) (w 0x16a401a417b8fb6 0x81e21184a283b7 0x84e286895b0ae5 0x234461280ef0bd1)) (q (w 0x14441682850592 0x90214cc817038e 0x2940d58b5103ce 0x14414c87c90f8e) (w 0x244a14cc817038e 0xb5c16d8991043e 0x25e43b0825f139a 0x586416813902c2))) (q (q (w 0x249a10fc2990031 0x3a540e342998222 0x1e9c0a0804111ee 0xca432e860b0532) (w 0x249c180822501de 0xa6641682010a26 0xb0a10fc2e5043d 0x90216dc285118e)) (q (w 0x87c14282c3057a 0x21dc2db80d68483 0x2604433822f1446 0x29405589630dc2) (w 0x3bc1948b470cba 0xa6417c89270602 0xb744c8876103fa 0x90416482d905be))))))) (q (q (q (q (q (q (w 0x87c416828507aa 0x4440ec40d7838e 0x1e9c06280d70f4e 0x3140ec40d781ae) (w 0x44406b81610f4e 0x35e06b81610f4e 0x2de20b0c2c70da1 0x25020e5c1cb041a)) (q (w 0xc4175420d872e 0x26c2d0403185d2 0x8be5198826843f 0x5a63ff81690f19) (w 0x11fa120c26b0a85 0x257448e428587ee 0x31c1534299895e 0xa4c1bb8230854f))) (q (q (w 0x1ad4195832d196e 0x131460442bd8cba 0x19640ca831685d3 0x12bc256809b00d6) (w 0x19a41714195814e 0xf7c1ee835b071e 0x65426a86b5135e 0x344196832904b2)) (q (w 0x3cc48e8143014e 0x11f423d88cd0c26 0x2a920cac3f71652 0x96c12c8529035a) (w 0x15c410c82bc835b 0x19740d6832b0ae6 0x5041ad860b0006 0x12bc24886690d9e)))) (q (q (q (w 0x111426a82e30662 0x1bcc1ef83dd191a 0x11ec0ca86930d82 0x27e2001c3f708fa) (w 0x24d20cac4d512ca 0x2acc589819b028e 0x18344c2860b0cba 0x137400c41478286)) (q (w 0x8660e986c0835b 0xc5e2c5858f07bd 0xcd640f80ff0ffd 0x16421adc3710bf1) (w 0x2f4a1b8c2810b3e 0x5a4404438189ca 0x92c0ee840a82d3 0x8423242498492))) (q (q (w 0x8aa1c1c4c3052a 0x23241c18131053e 0x1c0c0aa8099084a 0x25e4086892312f2) (w 0x4c40aa89ac8263 0xf3404684388263 0x4dc0ae83cc8457 0xf340aa822b199a)) (q (w 0x8ae21b83e682bb 0x5760aa8c8f02b9 0x125214fc2551cd1 0x1a344d9864911d6) (w 0x17ea1c1cc8b0726 0x1c0a1c7c3c70796 0x2f438143978912 0x2341c743cb82ba))))) (q (q (q (q (w 0x5541e5846b0812 0xe5c1bf89790e06 0x5741cb437f82ba 0xe3c05e846e871f) (w 0xdfe0ae870306fe 0x120c0618081026d 0x75431e843702d2 0x5744918703080a)) (q (w 0x18f42fb85a306fe 0x1c0c491840503aa 0x16421bfc15d06fe 0xe5e20d838f8b3a) (w 0x36521e5c0590031 0x138c23581bd011a 0x109a202c0bd0132 0x122405e846b0b46))) (q (q (w 0x10ae0ae87030bee 0x1dc031898102c5 0x23c09682a302da 0x55423580e7011a) (w 0x26405e842b06fe 0x94c076848902ba 0x4c40de803d0782 0x1f3a031c42b09c6)) (q (w 0x12242024077890e 0x2f40aa807700c6 0x25e40ae89230132 0x18e0ae870302ba) (w 0x1de04f83190259 0x55401d831b06e5 0x248c4bc870300c6 0x1d940ee800a8077)))) (q (q (q (w 0x1dc09781a9003e 0x55408580bd0132 0x248c4bc870300c6 0x9f404e400b8076) (w 0x1f3c00f81bd0352 0x119408580bd0132 0xec005803d03aa 0x55438189791246)) (q (w 0x554608400b80c6 0x323a005c0630016 0xd34237401f82fe 0x3d400c403b88e6) (w 0x1094063846a80c7 0x2762d3851a80ef 0x2204fc0a51665 0x7f400c40ed9b2e))) (q (q (w 0x4b63fd801881eb 0xcaa098c34f0031 0x1774236415d860a 0x94432e86b5174a) (w 0x34ec49a860b049e 0x58e18480ab00a2 0x5360a6831b04fd 0x58a0b6c3c50031)) (q (w 0x1a9c40987bf111e 0x4e407641638156 0x5fe0d1801881db 0xf8a0d1c52114ad) (w 0x234c43441dd8592 0x7f457d888483fb 0x21c46d38ab884a7 0xa8e1248c0884ff)))))) (q (q (q (q (q (w 0x1da43fb850f0ff1 0xcea1a7c7e90fc6 0x11430586130d6a 0x17da1b9c3f915ea) (w 0xdcc390437f8b52 0x117458143738b5a 0x16f41b983c188ae 0x8f21b9c5ad0fd2)) (q (w 0xa8a154c23f0552 0x2042151c1bb05d2 0x241a1e2c8091ade 0xb2410e43f9814a) (w 0x18344b488bd0d42 0x3fc18483f9118a 0x2d415a8034843b 0x32415143f9814a))) (q (q (w 0x182c4c682a2880b 0xcb42f4865d0082 0x18f401a442b81fe 0xfdc15e85728873) (w 0x2d9c22c866c857b 0x8dc1828303057a 0x182c25689cf0cba 0x23145d98aa30c1e)) (q (w 0xfdc07f82ad09fe 0x6402082a2887b 0xab41c984ef0e1e 0x294151444581fe) (w 0x149c52b445d8082 0x1641ab446587fe 0x11ee0dd820886af 0xfbe1f784bb09a9)))) (q (q (q (w 0x1774243c09b08d9 0xe1a249c3ef05a2 0x1b9c15e41ef83de 0xe343498c64857b) (w 0x36d412a802b03a6 0xfdc3d6880b0272 0x19740ae82bc8057 0x389c045855682bb)) (q (w 0x1b5215ec1bb1302 0xf9224dc4e50a72 0x389a1f2c35f080e 0xb1c0a3440788ce) (w 0x115c23a84cd08b2 0xb1e193813e828f 0x36d4233c47b0031 0x4e4211847f0082))) (q (q (w 0x9540e944759006 0x2ffa23dc01900a2 0x2c40a144a584aa 0x6343af87be8163) (w 0xf461e8847e894f 0x175a02cc059087d 0x130e07f832510d6 0x1a8214ec25d0539)) (q (w 0x19344b189850266 0x4ce184865d0cbe 0x6f2136c26d0651 0x2e4a262c437136e) (w 0x35540d444c784f6 0x5cc34d44c989ba 0x79c0c84417882e 0x11cc2548996899b))))) (q (q (q (q (w 0x18fa26cccb7081a 0x2fa4146825904b6 0x182c4b4865d0d42 0xa3645e88c50c1a) (w 0xbb45da81cb17d1 0x182c4b4865d0d42 0x72e07f83090c1a 0x1ad424b8b690b41)) (q (w 0x12bc306860b1366 0x85610a8140892f 0x137e0ea8a250379 0xb1413d81b50351) (w 0x6fc52f41b58586 0x74a0dfc4af0776 0x59213dc97f1b3a 0x1cbc44288810612))) (q (q (w 0x596404884703fa 0x9a2271c5a71949 0x12c02781950672 0x6a2001c47d0006) (w 0x3a540ba419583fe 0x22ac4098309043a 0x4cc11b44ef87ee 0x200c42a88530612)) (q (w 0x163c27784f790a2 0x874749823689df 0x21a444288810612 0x1d1a27dc809108e) (w 0x2efc5b38b550136 0x13f63d6880b0ae6 0x2e74282c25b0659 0x13fc27e83770462)))) (q (q (q (w 0x8c611b83130f5a 0x313c12282d90329 0x15cc5ae824d1022 0x6560dd85210a5a) (w 0xd342028041016d 0x11ec1188195137a 0x23344e789851566 0x135436086bb0d6e)) (q (w 0x201c40b8813095e 0x3a520cac80b0f5a 0x22ac118c299043a 0x3544388447b90e6) (w 0x2a8c22e8a7889fb 0xc27e876088bb 0x225c3e1845d08e6 0x3fc22884ff043a))) (q (q (w 0x182c3e1815c8007 0x6412a8a190c12 0x50a001c4ff0006 0x3ec1df8149009e) (w 0x3ec644890681f7 0x1edc27e87510136 0x107207dc47310d6 0x4c1a08b1906de)) (q (w 0xfbc07d801904aa 0x26bc4a388db09aa 0x8dc32e86650c16 0x1edc43588770612) (w 0xe0ca847b0006 0x1b2a07dc4f71089 0x13ec27780fb0006 0x11ac4b18b8a8007)))))))) (q (q (q (q (q (q (q (w 0x135405280290d6a 0x12bc1dd85a7006a 0x130a07dc0ff1b2e 0x3ec4e541958596) (w 0x26ac27189a701ee 0x258440140038006 0x6443a830c81ef 0x3ee09c88ab043a)) (q (w 0xc2411b830b0cbd 0x3dc07d83f710aa 0x1484499436f8b1e 0x4042728a7d0032) (w 0xc4c0fd881116ce 0x8dc07985eb1566 0x25fc3098717130a 0x1ad435b84e1119a))) (q (q (w 0x1354338862b0d82 0x12bc004861d0cda 0x1eb440b88031026 0xab427f81391016) (w 0x225c23e82688203 0xeec5518bb30ec2 0x7ee07f80a50186 0xad42228231114d)) (q (w 0xab427f85af03f6 0x24f430441fb88a2 0x117474a421d843a 0x10f401a84570782) (w 0x215444b87c303f6 0x40407d80ff043a 0xddc5ae802e81f7 0xbe33b833106da)))) (q (q (q (w 0x13c1718325027d 0x187419d847708ae 0x13541f784b7005e 0x26bc4e7894711b6) (w 0x198c33288cd0c16 0x21cc18482370cba 0x1edc435884510ee 0x13ec1b780fb100e)) (q (w 0xbe00184ff055a 0xf5c15988c11509 0x22ac193891f118a 0x377a07dc0ff07ee) (w 0x23141fc82b31cf6 0x215418480ff064e 0x163c07b80fb10a6 0xb3428240fb994a))) (q (q (w 0x66c38282168203 0x2acc1d883390da2 0x2c602780b083f7 0x7ec1e283f91765) (w 0x261407981010162 0x23343098963139e 0x1b0435a86bb0d6e 0x204c3f184af09aa)) (q (w 0x202c3d688171006 0xad43fb410189fe 0x365c25787bd006a 0x1fa43fc80a50612) (w 0x3fc09c81a70ffa 0x7a415983ba834f 0x139421388fc83f7 0x4645c183da842f))))) (q (q (q (q (w 0x11cc34782170b6e 0x3fc4628aa30c1e 0xd341c1411983f6 0x1224235846f081e) (w 0xfe405488a70ec2 0x7ec09c8119014a 0x7ec42a81fb128a 0x40607d8101034e)) (q (w 0xad404384270b25 0x24dc742411989ca 0x5c37541a789aa 0xdb41bc8a3b009e) (w 0xb2c158844d0986 0x5e1848bb51a6e 0x2c451d83bf061d 0x1974331860b139e))) (q (q (w 0x65200bc8db002e 0x23343098bb50162 0x12dc16380170d82 0x96c12c81a70976) (w 0x46443885530dfa 0xc24439886b0f6e 0xcca00bc451100e 0x5c05285ff0912)) (q (w 0x211443b89710fda 0xbc00180fb0202 0x221415b87ee8007 0xc404886903fa) (w 0xb6456b4003805e 0xbe06485ee802f 0x10341dd8947013d 0xc242578de907ee)))) (q (q (q (w 0x227c22180ff1be2 0x27e00185750006 0x26bc36086130dfd 0x95410940b18d6a) (w 0x4e4017859a81f7 0x6d204fc09f0006 0x13746aa8d1d05b2 0x259c48e80190082)) (q (w 0x59414680a50396 0x4e444085a3110a 0xc43e8809055a 0x27c434884710f2) (w 0x1a8412d8b788203 0xb240f68969122a 0x231445e81c10c1a 0x19220b2c309055a))) (q (q (w 0x3cc357804f082e 0x2940e58b33123a 0xc243de84b302ca 0x21e43dc82ad110a) (w 0x76c434884708a2 0x40443f8d691102 0x27c404887d03fa 0xc3ed409f8006)) (q (w 0xc2c74c40f3813e 0x311c6318309095e 0x3cc7338d8b1882 0x27c621809f0006) (w 0xe8c108409f8006 0x4061c6857c81e7 0x204c0b2c4250509 0x36d42028018832b)))))) (q (q (q (q (q (w 0x200c09c81950082 0x74c3794195813e 0x1b2a0d3c2551152 0x13e423a4195832a) (w 0x1394015817e8383 0x10a4142402b9006 0x7b6020820882ff 0xac40181bb02fe)) (q (w 0x5fe40980f70382 0x5fc00c8db5034d 0x7040158811102e 0x1eb440980f7032a) (w 0xae04f81391016 0x315c0bfc2150f01 0x103401b8a02832b 0x1bca0d3c4a9052a))) (q (q (w 0x2c642b9889704f6 0x620e0c05104aa 0xfdc0e081fb8a06 0x362104c52101b2) (w 0x10423f421587ee 0x6ec4de8405080e 0x640288164842f 0x82410a80d9042e)) (q (w 0x6520b2c09f0056 0x1efc09c84a9052a 0x37540bf4195911e 0x223c3df813918ae) (w 0x826203851e82ff 0x2c520b2c1650d95 0x385a079c9a101e6 0x12a414a85cb0af6)))) (q (q (q (w 0x3bc0f78c54842b 0x10741ff8a5683df 0xd6c03585cb0032 0x342bd82a302e6) (w 0xbac020802d014a 0x7bc0a082ed027e 0x14842958bbd042a 0x1ecc42482ad0272)) (q (w 0x1974326860b08a2 0x198c4e7865f130a 0xb642a8309046e 0x165428e82bf0b85) (w 0x172c242836117b2 0x3cc42a84a9042a 0x197c3268985005a 0x215418482370cba))) (q (q (w 0x117a016c8510272 0x2d7447f84b70b32 0x273c2908ddf0b92 0x197c3318933130a) (w 0x10c42a982370032 0x13ac42788550612 0x1ecc4288849005a 0xac04f81650d96)) (q (w 0xd142428226805b 0x14423341658686 0x108c06c82850082 0xd944de41ef89f2) (w 0x69c0ca42158a06 0x1d740c18be2832b 0xfb41f9814702c6 0xf415286c10676))))) (q (q (q (q (w 0x1cdc1268251049e 0x5fc1848d6513fa 0x1efc44788ab1b66 0xebc00c80510272) (w 0x13c413d8b6282c7 0x5fe1fb82550382 0x65448281bd02c6 0xab410a801900a2)) (q (w 0xb40f784ed006a 0x10320b1c09f0056 0x7b406c83f712aa 0x29920c1c1bb0952) (w 0x26f41a681830852 0x134a0c1c52b0686 0x1b0419d83ef028e 0x27f4128824f054a))) (q (q (w 0x223c4558db30612 0x23820a3c0510f7e 0x1440a383f70782 0x8a44b58938828f) (w 0x1b7432e820d0652 0x93c27082a50642 0x10544fe86c704a2 0x22ac6d9841d0612)) (q (w 0x1443df888f1146 0x1440bf81470952 0x58c1b581830032 0xd427f82ad09da) (w 0x27c015802d03de 0x13840188398828f 0xe5436386850522 0x12ec25b8415048e)))) (q (q (q (w 0x251c6ef85c91476 0x193438b8985139e 0x197432f86630cca 0x21541848da5046e) (w 0x51c427884910a2 0x13fc015802d09da 0x296a015c09f091e 0x300c04f402d85ba)) (q (w 0xac42f80318056 0x16a46018034828f 0xa1406c4163901e 0x2240da417f8846) (w 0x132426e871905b2 0x165407786868113 0x164c2c684a304d6 0xd2422c81888307))) (q (q (w 0x12c027813d077e 0x2d9c4b48d828313 0x4fc5a384590c1a 0x388459941959546) (w 0x6240ca80a508ae 0x12dc25d8183081e 0x154c66086fd0952 0xc2404484e71136)) (q (w 0x10402287331b02 0xfdc44387bb1376 0xc401a8c3b0b52 0x27c0a3802b02c6) (w 0x1161a687428063 0x30ea044c05102fd 0xd402889bb07ee 0xac01880190112))))))) (q (q (q (q (q (q (w 0x76a018c09f028e 0xc44268089805e 0x2682015c02b028e 0xc604f8c4f0b7e) (w 0x3bc3bb823910fd 0x5042978921014a 0x6440282551a72 0x197430588d90062)) (q (w 0x22044428309046e 0x211c404809f0272 0xac6b486cb0056 0x1654214874e8063) (w 0x261451085c90952 0x8dc32e865f0c9a 0x220444285d10612 0x51e40484ed10fe))) (q (q (w 0x51c43e81db005e 0xae04f802b0062 0x572018c4e902f5 0x37820a3c25d0442) (w 0x1045e3824b0a8a 0x13ac142846b08d2 0x1fa401487f9084a 0xddc25b800482c7)) (q (w 0xcc4a9855d081a 0x70412a87c10162 0x5fe184845100a2 0x9414a8409007d) (w 0x21405e84a314aa 0x1094142846b0082 0x58c5c7833f0272 0x51c390817f0032)))) (q (q (q (w 0xa43fe87f9194a 0x27c3f487e30f56 0x1b2c2d3802b09fe 0x96015809f0062) (w 0x1674113808514a9 0xc621187cd1336 0x295405480ef1545 0x12241088747007f)) (q (w 0x108c07b803108e6 0x3bc24e40bd83c6 0xfc3b040f794aa 0xc423984890422) (w 0x1b0c551403f8846 0x295436080ef119a 0xc42398211196e 0x108c06c83f7007e))) (q (q (w 0x29542f18e5a807f 0x9b41138715055e 0x266c2ca859d0b92 0x51e18484230f9a) (w 0x122410880f70e99 0x21541848da5028e 0x1a427280bd007e 0xac04f842303c6)) (q (w 0x3a242e1403f804a 0x233c3608521119a 0x6240ca8457196e 0x12ec5f2840f0b0a) (w 0x330437e84a9096e 0x1394314834f0aa6 0x1ff418487ab0fe2 0xd44dd87e30ff2))))) (q (q (q (q (w 0x1ada05ec7e9194a 0x46c2068595166e 0x14e425140f78952 0xc243fc80f70852) (w 0x2b8a07bc7e30ffa 0x233c20e852106d6 0x6240ca845702e6 0x12dc25d8183081e)) (q (w 0x154c66086fd0952 0x1eac3f880f70c52 0x1f8c3fc87fd0612 0xd44dd804b009e) (w 0xa92025c7e9194a 0x1bf43608259099a 0x18a42398553196e 0x10402584e5017a))) (q (q (w 0x32943f880351376 0x1fa43fc87fd0612 0xfc01a85ad0fc6 0xfe012802b013e) (w 0x72025c1e318a1 0x7659e84b50af6 0x13e26b85a10b1d 0x1ff425785630ff1)) (q (w 0x12041c240bd881e 0x3a07bc4ff0c7a 0x135c07f86c10bfe 0x2e1c26f400f94f2) (w 0x46e0de835d03aa 0x204a0b1c0d51141 0x201c391881701aa 0xe7c1e3890881ab)))) (q (q (q (w 0x169421c417f9752 0x6820c4c0290307 0x10940b5419584ae 0x201c0ca8722834f) (w 0x70671086da832b 0x104412b804715a1 0x7b65a580f683ab 0x7be2a984bf1615)) (q (w 0x620ffc1ff0031 0x8cc02e42038406 0x836122801880bb 0x620ddc1bb0031) (w 0x90c00c405580aa 0x16e02d8018842b 0x620dbc1b70031 0x152c00c421784c6))) (q (q (w 0x8865098018843b 0x104a113ca150031 0x232c00c42298466 0x8e61198b348463) (w 0x62121cb4f0031 0x334c00c42458c96 0x92e1f58018848f 0x6212bc9330031)) (q (w 0x8cc10242599a02 0x96e1e48018840b 0x38b2131c2331c3d 0x38cc00c42698466) (w 0xa4619f8018851b 0x246a151c2330dc9 0x2f1400c42a58466 0xade5c88018855f)))))) (q (q (q (q (q (w 0x1bba06dc0db0031 0x180c00c42bf8466 0xb2e1708018858f 0x62166c97b0031) (w 0x8cc51a42e19ab6 0xbae2da801885c7 0x62190c2330769 0x48c00c4325885a)) (q (w 0xc9e11984d08247 0x9820a6c14d0031 0x61400c42618466 0xcbe119832e830b) (w 0x62198c3b70031 0x64c00c40b98172 0x92612480188327 0xe02174c2e90031))) (q (q (w 0x132400c42338466 0xb601680188673 0x6215ec2bd0031 0xd5c00c41b5836a) (w 0x16602c80188677 0x6219fc5410031 0x2c01a40198856 0x11cc23c84388693)) (q (w 0xd6e56c8ca886af 0x46a00ecb5f0039 0x7c399435d8906 0xdb630f816e86d7) (w 0x6fa1b7c5ad0691 0x1c921bcc30d0082 0x4144ef4381803e 0xe165ef87e08707)))) (q (q (q (w 0x1e320ebc1d70351 0xe563ff8809004a 0x9121ccc51108d1 0x5a41ca43af8226) (w 0x9e613c879882d3 0x1b7a1dac5510199 0xf2c3924327864e 0x207c1dd81bf0802)) (q (w 0xede410882d1052 0x3c41ec821d0379 0x87627287d304b6 0x25c2d382ad064e) (w 0x1ffc01f880884b7 0x207c27c8942864f 0x208441681710776 0x169c27c86de8777))) (q (q (w 0xab41dd8003012e 0x33fc12d832707f2 0xe04b85a70a62 0x169c00180e10dbd) (w 0xb8c0de4003812e 0x159c10240f181e2 0x1f4c078821c840b 0xdbc001425b89ca)) (q (w 0x8cc0ce82048007 0x8e41d181bd0a56 0x69a102c4e50936 0xdb453441a78912) (w 0x129a119c05502aa 0xc4c0664239831e 0x10042dd40cd8aa6 0xe6a171c8290e4a))))) (q (q (q (q (w 0x1d1c02083cb1cb2 0xd8c244848103f2 0x204c3ff83270c7a 0xab46c585ad006a) (w 0xdb602d81ec83f3 0x1dac1d1c109040d 0x19c25484bf100e 0x233409240679982)) (q (w 0x97425e82cf0de6 0x7c1c187230e8e 0xdb44018067006e 0x169c40481f90f1a) (w 0x204c40b85530ffe 0x16b401a80031022 0x201a033c2ad1b16 0x5fc23984890516))) (q (q (w 0x16b401a84490c7a 0x169c1568097064e 0x19c40b880904aa 0x201a092c7ff1026) (w 0xdc25484af0746 0x111c40187c11ad6 0x1e342d68d8b006a 0x202440b8553024a)) (q (w 0xc40885a7055a 0x19e03388130ffe 0x11c1fd853507b9 0x19a092caf1097a) (w 0x4240c9406786de 0x7e622386de8327 0xeda145c29f1109 0xe2c0bf87490152)))) (q (q (q (w 0xf0c3a4429f8892 0x81c239848901de 0xd6a018c0070062 0xc440f8335095e) (w 0xa7c40d817102f2 0x25c23089430f1e 0x209c03385a7055a 0xa7e410882d0006)) (q (w 0x1304245841f089d 0x2c4a143278b3a 0xa7e156829f06b7 0x207c2d088df0ad1) (w 0xe2c0bf84730e92 0x207a1c1c4490c7a 0x31ac0bc80310532 0x250c09c838302e2))) (q (q (w 0x20b4410829f012e 0xab42d380670006 0x1cac1c081788063 0x1e3c223881b02e2) (w 0xab404b89430062 0x209c41480670b4e 0xa7c410882d0006 0x1cea018c2ad06b6)) (q (w 0xb3c0548041029e 0x1d840bf811f0676 0xfc1c5844906c6 0x25ba09cc0030f4e) (w 0x384c4b9872d071a 0x10400783ed0802 0x5fc08f833b08e6 0xe2c22483630c7a))))))))) (q (q (q (q (q (q (q (q (w 0xc42d38003007e 0xab42d68035012e 0xcec13c400f80ce 0xc224836302fe) (w 0x16b401a80970b4e 0x29aa0a7c06708c2 0x51c1c684730382 0x23ac034890909b6)) (q (w 0x53c3c98cc10952 0xc240078cff06a2 0xc42d380030272 0xd40338461012e) (w 0x5fc030400f8b5a 0xe2c224875d00c3 0x3c45587a3007e 0x25c23085ad006a))) (q (q (w 0x3e01880670b4e 0x1d4c0bf81fd1185 0x19c2d3838b0892 0x3bc4614139910a) (w 0x1224108875314aa 0x4e404f8423028e 0xd423080810f32 0x3c2e888851352)) (q (w 0xc03385a7055a 0x1041cd400f8062 0xd8c3b087a7023e 0x2061c584470892) (w 0x10cc3af81611a81 0x10342aa88d906ee 0x23fc569815d196e 0x1b04379808110aa)))) (q (q (q (w 0x1f0c44b8de70cae 0xc03385a7114e 0xc412a809709fe 0x47e2d68035001e) (w 0x1e840bf856910e1 0xe2c22384490eb6 0x369c02283a88273 0x4ac3048377096e)) (q (w 0xfdc65b840d07de 0xfc42788ff19fe 0x26bc4e789470272 0x198c332888b0c16) (w 0x47c5f48e690cba 0x169c12a85ad006a 0xc007803100ce 0x1843d14045812e))) (q (q (w 0xe2c22384490eba 0x18645580310b4e 0xe44439809d00d1 0xfc3d1801f0f02) (w 0x16b401a806110a2 0x228c6d98e69143e 0x169c04b80451156 0xc007803100ce)) (q (w 0x2204145887e808b 0x19c001800f008a 0xc9c21f40038062 0xe1b78002801f) (w 0x86a018c65d099d 0xa543b8404580b6 0x19e082824480c3 0x106204bc00300c9))))) (q (q (q (q (w 0x6a40208be903fe 0x12bc00b81750266 0x22843cf886f0612 0x166c2d1880f104a) (w 0x1f6c2748b23005a 0xce40c5409d9ad2 0x91c16f811f85b2 0x1f6c062815100ce)) (q (w 0x1cca04ec09d00b6 0xf9c11583ed01a6 0x26842408211073e 0x195426680948257) (w 0x4ac43788dd095e 0x203c45083090aa6 0x238c0694095904a 0x1e7c04a83cb0e66))) (q (q (w 0x203c41288a110fa 0x36dc6f4885f0b46 0xeba04ac7db013a 0x74011409d818a) (w 0x203c450886f00ce 0x27442f85a30196 0x1d1204ac7db012a 0x4a4068823106ba)) (q (w 0x197c35b8bb50b42 0xde4257830b014a 0x25462881e30fda 0x1ff4184878b0fde) (w 0x4ae00187e50fc6 0x24740fa800d00a5 0x12bc13781cb0caa 0x154c3f68893037e)))) (q (q (q (w 0x4ac27387f702f6 0x1fc43d5809507aa 0xc243c587ef0ff2 0xc3f287e30ffa) (w 0x18240f187ec801b 0x1c8412e840118a2 0x1fbc3fe800d0796 0xc3f287e30ff2)) (q (w 0xb7c411400d812a 0x21c4345872c80a7 0x10a449682c28257 0x22ba09cc28714b2) (w 0x166a09cc13909ce 0x2540068139024e 0x4e641f859a801b 0x47a0a3c0970019))) (q (q (w 0x14c123806300ce 0x92a02dc05b018a 0x51c04e805b024e 0x2fa2006c095001a) (w 0xc0c4405b8266 0x1b2a04ac00d00cf 0x5da04ec4eb1826 0x39745ad840b05b2)) (q (w 0x2a0a08fc1bb005a 0x271c0528d191c4e 0x204c3c6872304ba 0x51e0dd817c8267) (w 0x13d20a7ca590579 0x83412689c70032 0x24c0dd81a903fe 0xd40a782790082)))))) (q (q (q (q (q (w 0xb7c16c8133028e 0x1041e581770592 0x6ec0168093023e 0x6ec04e800d012a) (w 0x1b2a00cc00d012a 0x66006801906da 0x1d3c1c68b1b0ca1 0x9c3b48295093e)) (q (w 0x151c2c884db04d6 0x1eac1a2859d083e 0x100407240278fe2 0x25600187f90e42) (w 0x3b43f6802700b1 0x2541e581ed006a 0x1f8c3f287fd0612 0x8743fb87ef0ff2))) (q (q (w 0x1104001800d0032 0x9742b240278006 0x2024391855300a6 0x37a02cc811102e) (w 0x2761438429125a 0x39640b8009100d 0x9c0dd821d0435 0xc2099c019001a)) (q (w 0xb2405281430c16 0x9e414380df07c2 0x39409980410796 0x2740e180350126) (w 0x11400680270032 0x6401381bb043a 0xb0419c400d801a 0x6649187030796)))) (q (q (q (w 0x9e11980c502a1 0x3409b81550032 0x16941a440198006 0x1160aa80628063) (w 0x22bc031c3ab13b5 0x139c49183cb0062 0x4dc0058019008a 0x5da00cc003001a)) (q (w 0x1c0c1e5833905ae 0x9e0aa80271246 0x4dc013833f1245 0x8cc10d40458006) (w 0x640dd8027008a 0x36001800d026e 0xe3a00cc00b10bd 0x22c13840278842))) (q (q (w 0x9c2022c0cb124a 0x57a045c0c5050e 0x24b204ec04100ae 0x37e14387290852) (w 0x5bc1e680bf1c81 0xc2c3f640bf82aa 0x2fa4628865f03c6 0x1f8c3ed87fd0612)) (q (w 0x1fe412a878b026e 0x4ce00680030fca 0xc099818904b5 0x10c400187fc8267) (w 0x1f8c3f281330fee 0xc3fc81370fe2 0x4ce00187ef001a 0x21bc45084af00b5))))) (q (q (q (q (w 0x9a46f485a304aa 0x329c6b4800d09d2 0xd202dc4431b9e 0x4cc40785a9024e) (w 0x129417b414780b6 0x132c574854d03ce 0x155c077810d006e 0x3641438429004e)) (q (w 0x9e00683a5162a 0x1c7a086c5b900e9 0x16c01380750422 0x15320a7c1470266) (w 0x3ac21d873b0bca 0x8f20afc3a1068e 0x153431b8551032e 0x24740f386f30c1e))) (q (q (w 0x57c0208d1b04f6 0x1e9c450889710ee 0x59a0afc2550742 0x10ec396854d03ce) (w 0x5861d0834701d6 0x141c2a68551079d 0x1044fe895303ce 0xe84185886f02c2)) (q (w 0x197446c865f0612 0x1c7a0b0c25517d2 0x5843cb835308e6 0x57c12a80750266) (w 0x1040754075801a 0x21a40fe891d0182 0x197430580750f32 0x9540af830917d2)))) (q (q (q (w 0x4cc013800d021a 0x1d60a7805b028e 0xc3402080eb142d 0x1e8c44088ab10e6) (w 0x9c086814f00ea 0x4cc006805b028e 0xe841e9805c804f 0x169401a844903da)) (q (w 0x3c202dc027001a 0x16c03ac4e50fa6 0x6f2013c00d004e 0x841b4843706fa) (w 0x2ec07180990142 0x248c4bc800b02aa 0x9a010c70305be 0x3401080750062))) (q (q (w 0x28da010c0270266 0x373c6f48db70b46 0x4ca013c021001a 0x9c01084e7115e) (w 0x2864a38a4480b7 0x1d7c283850b13b9 0xa6c26940c184aa 0x38e35a870b077a)) (q (w 0x84013805b0271 0x10c43d340278266 0x1e8c3cc87a100b7 0x3c63c6879b0f1e) (w 0x6ac0a0890f13f5 0xc1c6098041066a 0x3427588b103da 0x1dc2086c8270ffe))))))) (q (q (q (q (q (q (w 0x7bc5c0876d0952 0x16546a687170e16 0x10a426d8591105a 0x20b209cc287115e) (w 0x1040f6803501da 0x43409c881f038a 0x1ffc41488271042 0x3401081330006)) (q (w 0xa4c06640ed804e 0x12a401e8134819b 0x20c269830100ba 0x1a740fe82370892) (w 0x29434f8a83039a 0x19740a0814301de 0x18e446c85e1128e 0x11cc0d580410552))) (q (q (w 0xd431e8c1301ee 0x3427585a50fa6 0x4cc010802701da 0x29ac0808b8080bb) (w 0x1c8a041c6dd0e2a 0x9ec24c8041087e 0x205c2ca859d0106 0x22bc21484db0b22)) (q (w 0x1eb40068255050e 0x70c01a40839016 0x2044404808301ca 0x17401380210266) (w 0x1dc43bf408381da 0x26142e584a9097e 0x229c1848be90cbe 0x2643b040e590fe)))) (q (q (q (w 0xdc18480ef0122 0x27f449480a50156 0x10c439740918242 0x10c21f87310e76) (w 0x3940f880910082 0xd42c885950b3a 0x9540e182870852 0x21ac2184091801a)) (q (w 0x21fa04cc0ff1bca 0x119418740ab84fe 0x66c25684ab08b2 0xc0c1828ab902e6) (w 0x21dc02680490896 0x24a45ff87c3112e 0x7c4129809915f6 0x2440e180350156))) (q (q (w 0x8409982550106 0x1740768027001a 0x3640e680f8804f 0x84078805d004e) (w 0x9e0188021801a 0x1c0a02ec37f0691 0x9c099802100a6 0x238c239806c8043)) (q (w 0x10402b8d5101ba 0x954065804504e2 0x37a442f887d104a 0x1f6c010800d0b46) (w 0x11619e876c804f 0x82036c42706e1 0x340458083812e 0xb8a013c0270042))))) (q (q (q (q (w 0x209c41681ef008a 0x8400687ff1052 0x9c033825a808b 0x275c050863880cf) (w 0x6c0d582c90642 0x10469f8e2715ba 0x7b41398a8308e6 0x169401a863d0196)) (q (w 0x19c0108027001a 0x19e013800d00ea 0x2ca03ac0cb1505 0x1c2c022408b806e) (w 0xdc17640458dce 0x27461480ef020a 0x8bc02288d90c9a 0x8400687ff104e))) (q (q (w 0x15c2d28058808b 0x44c1838c29006a 0x9c03380830036 0x12bc04540578042) (w 0x15c0ca8807067a 0x6c00688171022 0x19c04180450042 0xd42d280de80af)) (q (w 0x2b7202cc021060e 0x20fc03a84eb1926 0x379c70185a080eb 0x251c3af88b303e2) (w 0x242c32e866511b2 0x267416482df0356 0x15c02c85a50e52 0xd400d800d008a)))) (q (q (q (w 0x9c033808300ea 0x77439440458042 0x221412a85a50612 0x20243dc882110fe) (w 0x6c03a8035008a 0x9c27f80670106 0x36010800d0006 0x4dc0aa8cc3017d)) (q (w 0x36010800d0006 0x1f943c580250fdd 0x373a010c00d0006 0x2a1a012c021045a) (w 0x26bc1ef834d03f6 0x8dc08f865d0082 0xfdc18485a30f3e 0x1e4c3d187990f4e))) (q (q (w 0x8400683950056 0xfc0254025804a 0x1f943c587ef013e 0x222013c00d0006) (w 0x9c1168825001a 0xbc626403f804a 0x340158ad5001a 0x9601f8025004e)) (q (w 0x207c23f84251161 0x5c4635882d0532 0x5a43c7881b1042 0x3ca01fc00d004a) (w 0x1e5c4a3840d0952 0x25d45f486090cca 0x1e641fb82550f4e 0xfc01587930f46)))))) (q (q (q (q (q (w 0x3401281690042 0x1162118284807f 0xd44168299103e 0x20840b88c6b1376) (w 0x1ffc414878f1036 0x12e01f800d004a 0x19943cb894709b1 0x1e9c6268be90c12)) (q (w 0x1e6456a83f704aa 0xac3c687930f46 0x9401f80270096 0x24c6e74025801a) (w 0xcd44d2881e807f 0x233a025c00d1036 0x11cc4d040338066 0x12c41685530066))) (q (q (w 0x31ac4dd85a31162 0x20844138171007e 0x1ebc414878f1036 0x15e00680250042) (w 0x25d40dd82090e19 0x1e7c12b81770b82 0x15c01584eb0b46 0x16c010800d004a)) (q (w 0x1e6c3d187990f42 0x841ca80570056 0xba010c00d004a 0x34015802f8126) (w 0x24c41285a9006a 0x84013800d0056 0x12a43b888ea80af 0xc242848cc10ec6)))) (q (q (q (w 0x1e643d083f70f4e 0x1e343c787930f46 0x84006802500ae 0x12c022803480af) (w 0x209c0b88c6b1376 0xac414881b1042 0x84013800d004a 0x9402b80f100ae)) (q (w 0xc01f87e48043 0x25400f834e804b 0x8400680030ffa 0xc0328020804f) (w 0x7a403b886e8057 0x228406582a10592 0x2ed41648adc807f 0x11cc65b86c1119a))) (q (q (w 0x168c40788a1007e 0x3451183b3113e 0x84065802d004a 0x18244bb403f8056) (w 0x2dc126880310aa 0x7fc239834d041a 0x6a4153846b08e2 0x47c1748e270082)) (q (w 0x94006803f0376 0xac01080cb005a 0x15408f889e807f 0x3401f83f712be) (w 0xfe365802b0042 0x26bc19e86fb02b9 0xa3c3dd8c8b0362 0x11401d89b0808b))))) (q (q (q (q (w 0xe4c04689250082 0x203c0658a2310de 0x257c44f85a31b6e 0x300c046892500aa) (w 0x3401f80251446 0x9601580210196 0x95c10485c108d5 0x32c01281bb04b2)) (q (w 0xfc275802b0042 0x96010801b0d96 0x9400183250fdd 0xcbc3b640258042) (w 0xee00687ff003a 0x5e4395833d0e49 0xec153881e807f 0x840128825105a))) (q (q (w 0x98201dc5a30056 0x84012800d0226 0x3742c340458056 0x103c0e788028097) (w 0x258c4a3846b081a 0x291c32e866508e6 0x344e980371a6a 0x114197805784aa)) (q (w 0x3401280cb0076 0xee36580210056 0xee01d801b0041 0x389c2518a550695) (w 0x221418489530356 0x202408989250082 0xc3f780cb1042 0x1ddc00e8884808b)))) (q (q (q (w 0x2024022832f10d2 0x8400187ef001a 0xec440882104aa 0xba00ec6cb004a) (w 0x7400187e5001a 0x1f94049882503b6 0x108c51140258006 0x74093802a805f)) (q (w 0x6d402a81ac8077 0x7a412e82c90e66 0xfdc06f886f0c12 0x16a46c0880f109a) (w 0xac0068035004a 0x116010801d0076 0x34c70281930e65 0x21342a983f717a2))) (q (q (w 0x16a46fd8d81101e 0xec01a8025001a 0x330202ac0450042 0x203c4268309095e) (w 0x16a46fd8d8110ae 0x94006804500aa 0x84062803b006a 0x8401580b90056)) (q (w 0x18243fe4025803a 0x32940f182550fda 0x3400187e50fc6 0x34065802e8057) (w 0xdc1208682805f 0x1c9419e876d02ae 0x1adc4bf85e303aa 0x20b4257840d0d82)))))))) (q (q (q (q (q (q (w 0x206c412802f103e 0xac00680210ffe 0x215201dc01d004a 0x3440188450c12) (w 0x1b040b1886e808b 0x11402380dd0426 0x15c19e895f0c46 0x32c01d8255005e)) (q (w 0x9400e80210056 0xbe61c802b801a 0xea201dc00d18cd 0x32dc5cd847708aa) (w 0x1f04332855d128e 0x5741848be9135e 0x1eec44384310c12 0xfdc2d48d81101e))) (q (q (w 0xd401782550076 0x397a015c0250056 0x77c19e8d3f1ace 0x209c1bd881f005f) (w 0x1f940b880cb056a 0x3400187ff1036 0xac07080268077 0x2152013c021003a)) (q (w 0x2124022c84f0862 0x4aa02ac00d1006 0x1bcc35f80d50c12 0x11c06e86930d82) (w 0xfdc02b833d0c46 0x32c1bd82b500aa 0x8401d8255004e 0x74015800d004a)))) (q (q (q (w 0x209c01f882c804f 0x9400e802109da 0x1f9440d87ff0056 0xee00681710006) (w 0x3440d802f0ffd 0x1db2017c0030fca 0x1c944b1833d0962 0xe342068e8f0d6a)) (q (w 0x1f7c4168223095e 0xbc41384e51562 0x1ffc0158025003a 0x1f9400681711036) (w 0x207a017c0210006 0x1fb2017c02f0076 0x10c430487f7040a 0x1f8c3f88ca50ffa))) (q (q (w 0xac00e800d0006 0xee012802f04aa 0x2fa41c684530d51 0x2154429822306a6) (w 0x13b455887df108a 0x200c424804509ca 0xd400e802b001a 0x940178255004e)) (q (w 0xb24394403f8076 0x13b440384af1af2 0x38e43a34045902e 0xdc38088070212) (w 0x35ac3e08947095e 0x204445485530de2 0xde1fb8817008a 0x26bc4bf823902b9))))) (q (q (q (q (w 0x1c6a022c2550d26 0xf6c1a684550346 0x2ac43ef8223071a 0x2fea02ac3f709ca) (w 0x95422a804b0082 0xec01f802107ee 0x940138035005e 0x2fa46f3875e80af)) (q (w 0xb14466897f0356 0x3a465b82c90d82 0x15412a805700b3 0x13fc0108037008a) (w 0xd4017803b007e 0x74012802b004e 0x1e243aa843080af 0x8202dc4791bae))) (q (q (w 0x188a033c03b018a 0x10402381510302 0x95422a805b0096 0xdc022805507ee) (w 0xec01f84ff0042 0xac0138035005e 0x15c00e8025001a 0x154033805900ce)) (q (w 0xec01f8037008a 0x9c01a802f04aa 0x84012802b09fe 0x96010801b003a) (w 0x49c01281db10f9 0x7400180250fde 0x1fbc05c8020804f 0x9c00e8003004a)))) (q (q (q (w 0xbe18488848057 0xbc1f18d8511d9 0x1ee4276887f03e2 0x2f7a017c4ff0fde) (w 0xde12a88ed03ce 0xdc0d583a71291 0x1f7c55883090446 0x10ba01bc4e5110a)) (q (w 0x221412a8be913c2 0xbc434803710fe 0x344238809003a 0x95401380030fde) (w 0x9441088810056 0x8401287ef018a 0x14c018800d8006 0xc00681370e06))) (q (q (w 0x8616f8cca803b 0x554010833d0799 0x84661816e8043 0x74001813702aa) (w 0xfbc2434003801a 0x761728002801b 0x8600184e905c1 0x8408b82cd0005)) (q (w 0x9f400140218006 0x9e18c8002804b 0xa015c2010005 0xa24001402f8406) (w 0xee08b8002806f 0xa01fc10f0005 0xbd40014045822a 0x12e1788002808f)))))) (w 0xa029c1070005 0x42c00140558222 0xaf 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,186),(2,31738066279019207557824551),(3,8523391177982414659698),(4,5829734127279257632800),(5,1761313),(6,1010265462141132823406800273433),(7,571994494476128783730333565042),(8,977381185301667894),(9,1022662088029581465168818470943),(11,14429905077),(12,15435980833),(13,1302640),(14,59),(15,118208171581585),(16,129208053096494),(17,1277980),(18,1482931),(19,12685058205),(20,119309226369078),(21,15772000427),(22,12282306606),(23,15771983918),(24,942113),(25,153825576495253248389362498283154331402271),(26,1753174),(27,1466482),(28,10994750418568285085706),(29,1794203),(31,14698127515),(34,14698143899),(35,12013887643),(37,12685041819),(39,106393515834313753963986976),(41,10671595675),(42,1302683),(43,1286299),(46,15436333089),(48,120409946300530),(49,8634112174271495790734),(50,12215115830),(52,124259512541298),(53,247617327592064447122667290630),(54,14429888626),(56,118210050277488),(57,2535581007247682051848164851703840),(60,1044953323332116595),(61,12987489691780497276944),(64,571993285550160528867609468976),(77,15052993577442018426905),(81,29319661219454987001913369),(86,55918980662457585532928014),(87,963870386419859479),(88,874050957662197947152369704974),(92,1040432129907769390),(94,522465706282301162934956720154),(96,747749939867752461023859564586),(102,61147023387113378019977310188389924898),(107,102816619135090),(108,1794160),(109,102816619036718),(110,1072111387911702669827462397966),(111,120408805466226),(112,1058472920454783090),(113,560806112185615229008011314614460590981152),(116,279803768576604373966018437152),(117,1058459725644046478),(122,102815948431406),(125,34155954793723863614480398),(140,129208120172658),(141,968390482010407065),(142,62264291878107022088200209),(144,14508844018487257410486286),(145,118210050646062),(146,7464753769368126177029977337618449),(148,12987327562194717425696),(150,1058448728111824942),(152,127006881947694),(157,121510599155912),(162,14362787999),(164,15089589791725851959306),(165,12215115891),(166,68613440102104832433602606),(169,32342455257719094366240774),(172,579410950266383153657041829919),(173,12987471681782182281295),(178,1040451924875878514),(181,118761685926041),(182,1058472918575366190),(184,113256207884352),(189,126459005591734),(191,8523382168583600185458),(193,127008090218611),(194,8671005645374336647214),(200,765690009562390577),(205,14905419600110310195234),(208,309519165923789312967666040849),(210,70730646931614497103020064),(211,14698602649),(212,12081004712),(217,10847144912192706764806),(219,127004935774254),(221,127005875298350),(222,14228750536),(227,102816619053134),(232,411078048925822023393198867443441444667426),(233,8782530966035846037480816169443342),(235,101716906573991),(236,842273745968218226),(240,968376736504078400),(241,986406528108871734),(246,127008023109774),(251,2292152473388800892537029227970585),(252,1040445324047302711),(259,990912328974418034),(261,134154915864690),(262,96768433111086),(264,14564384972),(265,34155954793723862473629710),(266,94019452526638),(267,97318121644078),(268,7159938197743712403565036066562062),(271,8276094665860160089355107862577177),(272,103915459821614),(275,93469830922286),(276,69520134538887692943245359),(277,954876934013198478),(289,1040428282355720238),(292,833264898251276334),(299,1044962122311065646),(303,842273747042017394),(305,1035946124346056751),(306,12214525985),(307,127008761389254),(310,37783211994006760236449824),(312,1035928531555762223),(314,1378164162030895155),(315,932347937874485393),(317,1072086299564922611997035716622),(320,12148170866),(322,542281209981927381692559122446),(323,12282388594),(326,1058448729051447342),(328,127008760995886),(331,15637864614),(333,7707625168855826912316079257256008),(334,4169401060404111015953),(336,70125667499463421895819379),(337,1053945129088532527),(338,1053945127477592111),(341,9002857884217955819673),(343,1058449279075696686),(347,1058448728715903022),(351,1053962723153895471),(355,1040455770146414638),(357,1103511113872875566),(362,247605237042488134778759692312),(365,846779546632380530),(368,129207784398894),(371,309519165923793816569373777949),(373,1040434330541932590),(375,8523382168583801094294),(391,1837523629186318408),(395,827014676446789690431554240526),(398,6899906535768945041562),(401,7362824205291480153206371719323709),(408,581897712522198550910600110126),(409,118761685434482),(411,1002817873374779577945752330262),(416,12322785372643577421855),(420,704545),(424,1053929182612791326),(426,4612122915974116933661),(427,1040445319886348313),(428,100617260703894),(430,7933032308978427805810),(435,8377382952218088548518203918508046),(437,8486470635247989735440),(440,14094344306),(441,510086307623468329112218894367),(450,71032915316054894205812850),(451,986399382491603098),(452,1049459124130234482),(453,127008023109785),(459,118211795632242),(460,8597223194671640666322),(461,2398324453952106733582),(462,129205167038621),(472,14942272545964605792262),(474,7464513551878353782900970876141602),(476,1630361895557537869),(478,15200626076826045120544),(485,113809185431598),(486,10470228001),(488,4442129982848297215513963608137742),(498,1040445326933696657),(500,8080516178031825715357),(503,12987070831176561827872),(518,12987016787981905813536),(525,118211795902578),(529,120410953375858),(531,14430134386),(532,14698569842),(538,927827290380312637),(548,127008023109836),(549,1823983689890258959),(557,12987485171139580911648),(561,279803768244540444497489870862),(566,1010265462141132823407404638240),(577,968391028141899890),(582,8296297847301297351307029624668192),(585,3925101312742167678799194081404364583195639833),(587,710642567847198789508945674266),(592,34155991687204313848209440),(595,1360122824748253219),(604,113254932553775),(610,7933054828629254611086),(611,824258247879999602),(620,871575984278145038657843224608),(626,129208120270962),(627,15705358563),(628,15436898419),(629,15705333875),(660,1621353597059530792),(665,309519165923762285324668370958),(667,7708172341677700124820318760296474),(676,102815746965618),(712,134154512908402),(718,16443416690),(719,16443154546),(720,12987070831177367224352),(728,103366643654770),(744,15704367200),(750,15089887040847405711394),(756,19647110820264355939172366),(757,109412398870107956041179215),(758,71032952232058840738758770),(759,1035946125620854898),(766,8670987648019868516524),(767,8043600154838469697559),(768,3318043),(770,8154429267762761384050),(771,14362239088),(773,3383583),(776,114856586867443558987186241),(777,3547423),(778,842268247806033966),(784,3186983),(787,3350823),(788,128657223237738),(793,34154552733070276633559054),(795,3481903),(797,34155991687194967395319822),(798,127008090284239),(803,3383607),(816,23878683261842879380979743),(819,106390084321065885076414496),(822,1837531326975754294),(839,3481935),(844,309520072839559989372977274906),(856,124259243876466),(862,3023201),(866,1062978720179241074),(868,309519165923766780676683456544),(869,1753203),(870,986406529451376754),(875,3416427),(879,1753143),(880,842273746773524594),(886,13614206068893428342816),(890,86871082672158),(894,34156139261156903793066016),(896,12986944724889504055321),(897,10604445729),(899,86441110935733452277014553),(907,3383659),(924,85770296361021),(929,986407080079966322),(940,120410080764018),(947,127008023109787),(952,120960977182834),(953,124257364779122),(954,124259512311922),(956,103366643630194),(958,134153036587122),(978,846779546565165170),(992,279807093454649707523289243680),(995,842274297670320242),(1002,1017916332539568242),(1003,124257364795506),(1005,15436529779),(1006,1058466321506164850),(1057,117661569540174),(1065,981897974974750798),(1071,15436791923),(1074,747675611052908593),(1082,927828392173494287),(1098,34155069282443883503075345),(1103,126457662562382),(1106,309520072249192106574746091552),(1108,111225787599529898595065903),(1111,124259512279154),(1112,14362239040),(1117,117657945636953),(1119,309519165923766780675810918429),(1123,12617998487),(1126,3547457),(1132,3383599),(1133,12986944725439260139551),(1136,279803768724178316658479456278),(1139,12617998506),(1140,15167873138),(1141,119857371389982),(1142,19647258394225192691089440),(1145,34155069282441135797829663),(1151,111229809408576032768532528),(1157,11806425149669892284448),(1160,8634062633025789968498),(1169,10604380193),(1171,842273747041992818),(1174,115461137514610),(1176,14508844000472858901004302),(1178,19647258394216945615552526),(1183,1058472920119394418),(1185,14362787904),(1186,14362787964),(1187,3514721),(1190,12987192428367373336655),(1192,1032495794575179479080858001434),(1193,19647258394225192422604814),(1199,13825605713),(1201,3383643),(1208,119861130215514),(1210,117658348314654),(1212,10604478497),(1214,117659959279646),(1215,3547439),(1218,3416445),(1220,100617260572822),(1221,100617260621977),(1227,990912329042026610),(1236,12214599767),(1239,3383631),(1251,19647110820264355939139598),(1255,3481969),(1257,14631010397),(1259,19647110820272602746191886),(1265,1053962723422486682),(1266,1035913683047817277),(1275,13577312604387119996975),(1279,12550840477),(1288,120960977658043),(1293,7416487435123968778406),(1300,13577366650333239574576),(1309,111234162421339913628229664),(1315,29319845722916825407553568),(1320,6715263390866586460175),(1321,10588994101595125514272),(1322,120410617782426),(1326,103366643785774),(1328,927828391167139870),(1331,11806479192865420607517),(1333,13356005721448725102666),(1336,11806479192865420779552),(1367,34156139337730741036646417),(1373,118761685926067),(1377,819738702581866553),(1382,134155989614649),(1385,111225344855148633803726895),(1386,1058472916629209118),(1390,14161477815),(1397,118210050850999),(1403,117269494144196338226946082),(1417,123617277192009961460531234),(1422,1630427866926506058),(1425,129207784661199),(1429,1288108110657085466),(1436,2974049),(1437,1044962122311327951),(1440,819708464737247286),(1451,1288112508703596558),(1453,96768164479022),(1458,14020088509750865256508),(1474,10551929453568162258958),(1476,14497276102),(1478,6715317473095985897526),(1491,122105197422654854925770786),(1493,102816485294234),(1494,2398346971400487747601),(1504,14020088509750529499165),(1507,124807925784691),(1515,100066162270238),(1523,10551947455322220896270),(1527,102816619479190),(1536,103915862761628),(1550,96718234826095207838384153),(1553,1058470169796755610),(1556,100615985512590),(1558,12349530278),(1563,15435751488),(1567,15436529728),(1568,126457663111246),(1569,15436529760),(1571,15436529776),(1576,15436791990),(1582,126454440845342),(1583,126456052301854),(1585,15436529788),(1586,12322934001327489499150),(1589,927828388952268815),(1594,113259362132049),(1597,102816753819818),(1602,119857237205085),(1606,12322906976431257542670),(1613,127008760971369),(1618,927841585306673206),(1619,126454441336862),(1624,981871586695684126),(1626,7600878300365559554063),(1627,12987016787981637378080),(1632,309519165923789313519502458912),(1648,124806650757288),(1654,990912328102273181),(1658,12214730839),(1660,100065759387672),(1679,1035926881885814886),(1692,10551893420373096783894),(1696,197919140020263),(1698,23878056036510077672480790),(1699,2398328957001978265617),(1716,15435980896),(1717,279807093454708262015361998880),(1724,279803768724178326555694850080),(1725,126456052187152),(1727,309517351944682983435171766286),(1735,113261912186958),(1736,11806618804453869215776),(1740,23878388113937700028153887),(1742,166029410197518),(1747,1053962166686457949),(1748,15435563063),(1755,128658296430698),(1756,129204831371294),(1762,126456052252696),(1767,15435980864),(1769,927827291655610446),(1770,85769423954013),(1773,128656685768782),(1780,15435980912),(1821,85768417288256),(1831,13577312604388730609711),(1843,126458468417626),(1845,128658296979562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa02cc2f90005 0xbec001405b85fa 0x1d617f800280cf 0x40a03bc01d04e9) (w 0x3d40014083803a 0x22e14180028113 0xa048c31b0005 0x1b84001409385e6)) (q (w 0x25e1148002812b 0xa04cc7590005 0x308c001409d8a92 0x2863b98002813f) (w 0xa055c7750005 0x1df400140b391ce 0x2fe5f78002816f 0xa065cc7b0005))) (q (q (w 0x1e9400140d3863a 0x3963e3800281ab 0xa076ca5d0005 0x27fc00140f18faa) (w 0x3d63ee800281e7 0xa07bc6150005 0x2bac00140f984c6 0x406146800281ff)) (q (w 0xa081c5b10005 0xa9400141058546 0x4266768002820f 0xa085c9270005) (w 0xadc001410d855e 0x4461f48002821f 0xa06dc0db0005 0xafc0014113825a)))) (q (q (q (w 0x2600e8008822b 0xa08bca110005 0x764001411f838e 0x4ae4638002824f) (w 0xa096c6b10005 0xb8400141338596 0x4de3eb8002826b 0xa09cc1e10005)) (q (w 0x2eac001414785d6 0x7600e8038829f 0xa01cc7790005 0x48c001415184ee) (w 0x5560b680028247 0xa0a6c14d0005 0x614001415784be 0x57e1ce800282bb))) (q (q (w 0xa0b0c3310005 0x1c400140d781ae 0xe16d800280e3 0x4261c684a90211) (w 0x1a20b1c2270351 0x31443ed802109ce 0x59e0058c5080d3 0x22bc0d4801710bd)) (q (w 0xb401084e70112 0xec03a402180d2 0x86034808b0042 0x572034c03700b1) (w 0x318c73384971656 0x2140778db918a2 0x1f6c010802f013a 0x139c0968c5082bb))))) (q (q (q (q (w 0x310c0b387db02ba 0x18e1e58062825b 0x6820aec3cb01ed 0x347c0ae873304ba) (w 0x21bc4508825002e 0xb442f85a31b6e 0x59e06d84e9026a 0x18e00580631245)) (q (w 0x8540d482d91859 0x59a0b4c02d0112 0x4b4274813500c6 0x1252031cd690042) (w 0x1ad42f589630afe 0x12bc660840d0646 0x21bc45088250726 0x36c2d1889f1b6e))) (q (q (w 0x13a409a80630042 0x6600c8d69025a 0xcac031c0410321 0x25443cb881f0282) (w 0x1b0435b88cd0c26 0x3bc18089d3081a 0x3540ab80d70046 0xa1c08f802f021e)) (q (w 0x139c09b416781b6 0x64010816702db 0x18c5f34167825a 0x254432f860d0656) (w 0x35c01180ef0602 0xbc08780d502ae 0x20840b680db050e 0x840b3879910d2)))) (q (q (q (w 0x532010c12d0032 0x844bc813700ae 0x66096802d0032 0x8600c812318a1) (w 0x404273885f026d 0x15400c80210246 0x10944f140198032 0x10a44f14021805e)) (q (w 0x24401381a880c7 0x1c9408e881e81b7 0x44a080c827105a 0x44e121821700be) (w 0x476042808d08e1 0x1b2a008c5a70021 0x13ac00c82671712 0xd8c365412d805e))) (q (q (w 0x1b2a096c019025a 0x1fba010c12d0042 0x1fdc3fe87e91982 0x274c2d3814d8ff2) (w 0x19c180812d0042 0xa440d4802501e6 0x22400c802f09d6 0x962bb86988043)) (q (w 0x11aa010c0310041 0x21404686cb0022 0xbbc36540218042 0x6403a8087011e) (w 0x68438e402f8042 0x1bd43cc87a10f2e 0x18f2033c7a30f4e 0x4636580190022)))))) (q (q (q (q (q (w 0x1d60af81610351 0xb1c02d80910351 0x8400c807509d6 0x1b2a02dc011005e) (w 0x30041068bc708e2 0x43c086808f010e 0x1d602d8021026a 0x5646bf804101ed)) (q (w 0x1ff43f687690fd2 0x169c5eb81a90fee 0x1d427582c7010f 0xbc010801900b6) (w 0x46010814f0022 0x4400c87670d95 0x2f1c08e86ca805f 0x44c6708225041a))) (q (q (w 0xbc00c81350166 0x21a02dc0210022 0x16c27582c700ae 0x4401d802f0032) (w 0x2f41cc405b8042 0x1fa43f780350b86 0x169c2d280290fda 0x3bc09a81330196)) (q (w 0x12d401282e680eb 0x1ff43f687690fd2 0x169c5eb87f90fee 0xec02d805700ea) (w 0x6400880ef005e 0xf2c0b140118042 0xc4008402182ba 0xf2c10b8b5a8023)))) (q (q (q (w 0x25140048970804b 0xd8c01a80610013 0x64008813106be 0x2d6c037812e805f) (w 0xf610b803d03ca 0x199444a894700f5 0x219437e832b1bb6 0x17c033895f0202)) (q (w 0x6f4052807d007a 0x24b42d9859d08d6 0x181421383610b22 0x14b40db813100e2) (w 0x2d040a6403d8032 0x26a418085ad12e2 0x18c1d6803d006a 0xdc180831f005e))) (q (q (w 0x6a400881550072 0x1fba017c0190112 0x257c03385ad06e6 0xf62d6814c8073) (w 0xbe008802f0139 0x182c35a85ad0251 0x274c07380af027e 0x61c49685b300ce)) (q (w 0x23403f80b70076 0x940818035010a 0x6dc04980ef06c6 0x4c40088155008e) (w 0x85c50d40258032 0x11ac01a83650072 0x2dc01d892d0b66 0x24c0aa8085011a))))) (q (q (q (q (w 0x640db8131008e 0x2240d48011004a 0x15c18f4025805e 0x40a01cc03700b2) (w 0x2f044a140478122 0x5043068985128a 0x16444e980670b2a 0x884020808d0076)) (q (w 0x8c07781550096 0x643b38011008e 0x44010803901da 0x1a2010c025005e) (w 0x145c08e4023863e 0xe600c820d11d2 0xd2023c22501d9 0xe44e98301007a))) (q (q (w 0x8c023803b0166 0xbc00c815500ae 0x860088021004a 0x84011c2650691) (w 0x2600480348043 0x841b8806d0852 0x9c15540258022 0x167c01289790e06)) (q (w 0x4600880210502 0x43c08680d31801 0x13ac14b82568043 0x42c016820d0042) (w 0x30b416c824902d2 0x8600880190376 0x440108085028d 0x48c36540118032)))) (q (q (q (w 0x48c0a240218022 0x8405c40258022 0x4600c8011004a 0x660c784a70f5d) (w 0x197429088d906cd 0x8612a890b0942 0xd2012c153047d 0x1fa414285a5084a)) (q (w 0xc5437e40278ff2 0x9c3f7402d84aa 0x32940588666804f 0x1fb42d280350fde) (w 0x1ff401487f9004e 0x1e2c0088cb50fd2 0x169c01481830b4e 0x23404f40278fb6))) (q (q (w 0x11bc235802b0a2e 0x5c1ac85bf0352 0x22c06480bf01fe 0xb740dc8c2c802f) (w 0x1b2c00b80268053 0x2fc05680fe802f 0x5c07c402f8192 0x5c42f80270022)) (q (w 0x12a408b881e802f 0x11cc058840d0cce 0x20840b885530066 0x13fc41687af104e) (w 0xa82019c45100a2 0x294290894708b6 0x8f4498863b0c72 0x841648c2d0356))))))) (q (q (q (q (q (q (w 0x8612a805107ee 0x9544a980cd0c65 0xb24589826c8073 0x72461685970da6) (w 0xe40d580051a82 0x27dc72783f507e2 0x21fc442827b0de6 0x843dc88790ba2)) (q (w 0x13fc156803304aa 0x171a010c6cb00a2 0xff40028597096e 0x23fc4fb8a3b0072) (w 0x9ec36086f30e2a 0x454035804e800b 0x14841fe80790e9a 0x1b0437988ff13ee))) (q (q (w 0x376c002804d0092 0x213c1568849108e 0x1ecc42a881b0972 0xb2407f403389fe) (w 0xcc466890b0077 0x8442180111036 0x8600b8011004e 0x228443e85530009)) (q (w 0x36dc2d187bb110e 0x227c12a82ad00a2 0x4401380211b9e 0x14546164005802e) (w 0x1d7423782df00f2 0x223c236809b08e6 0x30c3ae40219102 0x223c236809b0042)))) (q (q (q (w 0x21ca010c88107de 0x177406c859916ca 0x1b0438a80211626 0x220445587bf111e) (w 0x444148251049e 0x40d9823e8067 0x123c088808303ce 0x541d84001855a)) (q (w 0x26bc0008873062e 0x8430086210d6a 0xc445898ba715ee 0xca46c881430282) (w 0x23344bf861314ce 0x21443df888f0066 0xa427f88811156 0x6008882904a2))) (q (q (w 0x1e4061851508dd 0xec00040158912 0x30b400a875c8003 0xcb458982c905a6) (w 0x84009865d0656 0x44000827b0d82 0x22ac42887bf111e 0x21d43038de91052)) (q (w 0x5c0088027000a 0x184c5ab80dc8003 0x242c0f381d0800b 0x1d8c466897f0222) (w 0x1bcc47583110626 0x22a46b587c1005a 0x298401487a70aa6 0x1e6c3c382ad0f32))))) (q (q (q (q (w 0x95400b87a10f26 0x43d180270f1e 0x465384ff0022 0xc040f380588003) (w 0x29404589350242 0x944249848c802b 0x197435a800d049e 0x6cc0f9823e8043)) (q (w 0xb605386270292 0x2bdc31081b30049 0xb44538402584a2 0x3436088cd004a) (w 0x34e40538251005a 0x236402880210c16 0x393c44740258042 0x3fa016c4f109e6))) (q (q (w 0xce31e8b3b0b82 0xee2d188b1104a 0x393a017c02f0021 0xe42a981ab1936) (w 0xbc43388610f6a 0x4412a80050de6 0x13ac01d85a30b4a 0x140198862800b)) (q (w 0xd2002c4eb0b4a 0x1694002804103da 0x160138001002e 0x217c01380f90021) (w 0x13ac0194005800a 0x25d40008027002e 0xc40028ca7000a 0xfc1f283868003)))) (q (q (q (w 0x5e0a58000800b 0x22c2013c4bf117d 0x10416486330272 0x2fc61482c30356) (w 0x44045801b018a 0x402a80170002 0x3bc09340018062 0x4469c8141014a)) (q (w 0x440288001023e 0x28a00bc001023e 0x208440d874902e2 0x271c2d68cb48037) (w 0xbe057803504aa 0x2e144e3860b0041 0x223c3df88ab0ff2 0x21d444088510eba))) (q (q (w 0xbe0578035005e 0xa4c4e783b50d89 0x183c0c681e7041e 0x34e46a28121126a) (w 0x95427f800100a2 0xb3c3f440318022 0xc456140338e9a 0x4400d802f0066)) (q (w 0x464057803515aa 0x32017c7030002 0x318c6218dc50026 0x251c32e82551882) (w 0xb462f890b0cca 0x198c46c89cf0032 0xbc61f890b0cba 0x403887030022)))))) (q (q (q (q (q (w 0x1fd46528212801b 0x9540288d991886 0xcc008800100e2 0x1cfc167878a8027) (w 0xbc0068c3f0026 0x360178c510e06 0x139449f80f115b9 0x207a009c001050e)) (q (w 0x207403884d90cce 0x5c30586b50b52 0x47c3c78821104a 0x34009800101ae) (w 0x79c0ab40198e06 0x6740d5831f047e 0x25c0728003033e 0x252016c0110002))) (q (q (w 0x79c11f81ab0256 0xb24194830101aa 0x182c31b865d005a 0x47c02880170c1e) (w 0xb600980110002 0x47c23c80e90f45 0x265a017c0110002 0x3a425488eb08e6)) (q (w 0xbc3ca80711af2 0x1cfc000811f0022 0x79c476402f8f32 0x1e8c18f825502ae) (w 0x67c0ce81ab0602 0xb2404b80e50006 0x1c0c00c802d005e 0x3400980110002)))) (q (q (q (w 0x11cc3a1881e801b 0xd0426b8c8d069a 0x660b880010022 0x3441388211286) (w 0x1ad4307868f18d6 0x1f943c787070c16 0x1c0c00887491036 0x329429987ec805b)) (q (w 0x1fdc3fe87ef03c6 0x4038825511e6 0x13a017c01100a2 0xff448888530536) (w 0x4fc5148a3b01de 0x182c4c289cf128e 0x197432f86630cca 0x1c425c8ddb183a))) (q (q (w 0xb438180010022 0x213c42a88471092 0x1fa43a680a9001a 0xb4381800d005e) (w 0xb4c0f58492805f 0x182c4e381210d6a 0x1d143f78143004a 0x1eac3f88cb50fd2)) (q (w 0x2bc4a286290b5a 0x3427f802f006a 0x9601687030022 0x96012802f18a1) (w 0xd4403886ed15a5 0x1e9c017c0010022 0x1e643c98703001a 0x1cfc016878b059e))))) (q (q (q (q (w 0x96012897d004a 0x8f416481ab01c9 0x400882551216 0x208400c8826805b) (w 0x47c0088051001a 0x1ad4307868f0002 0x9438180170c16 0x6401680708033)) (q (w 0x408f801100a2 0x182c32e860f0c6e 0x660128703002e 0x64008801b1039) (w 0x5401f81268037 0x56c02780211baa 0x1d7445d8881111e 0x646ce86b501ae))) (q (q (w 0x182c32e801b005a 0x14400b860f0c6e 0x943818001023e 0xc0400140158022) (w 0x1c401787c10592 0x408f801106a2 0xe00080d70f32 0x1e8c56986bd196d)) (q (w 0xc3ca847906a2 0x5439f878f0f32 0x34008870301ae 0xe0008025023e) (w 0x36a4006c00101c1 0x5e0228910802b 0x319429e82351451 0x1aec4d78717139e)))) (q (q (q (w 0x207c1c986670d6a 0x5c44168553002e 0x4440d800100e2 0xc00a88270016) (w 0x41a00ac8210fca 0x400883cd00a6 0x5600a89428033 0x6e00a81390005)) (q (w 0x30da010c00101bd 0x2532012c0150026 0x136c25785eb1672 0x35c0108137103e) (w 0x44148025104e 0x11e400a881b0006 0x1d24410801b103a 0x6e0628270802b))) (q (q (w 0x4001800d0bdd 0x2aa010c003018e 0x3144012c00109ca 0x14b42f6402d8042) (w 0xac2fe81a90686 0x13941c284e50142 0x4010802d18a2 0x16745668d788043)) (q (w 0x29540de84a90276 0x1b340b282070712 0x400880450846 0x49403d402d8016) (w 0x26bc4e78947003e 0x19946d38c8511b2 0x242c6bc865d0cc6 0x1f02017c3f70016)))))))) (q (q (q (q (q (q (w 0x1ff433685531626 0xb4c3d587f10fee 0x2c2288011059e 0x1d42018c00100e2) (w 0xc43b0875b00e6 0x2c008802d005e 0xb627f800100e2 0x12a44e98045040d)) (q (w 0x1cbc00f87390d92 0x23644d789cf024a 0x221460e865d0cc6 0xb43a987ef10fe) (w 0x4038800b0022 0xb600180150042 0x31d400f8dd30c21 0x198c4c289cf1452))) (q (q (w 0x21544278c1d0cbe 0xb4423874d0fd2 0x95400580210006 0x4400a800100e2) (w 0xbc1678dc48017 0x19400b8c431882 0x5400180710016 0x2e00080210022)) (q (w 0x273c3fb8a290ff9 0x1c0407486bb059e 0x33e41fb825508f2 0x6467a89a91b1e) (w 0x54001800b006a 0x2792005c0210022 0x154082401586d6 0x5e00082870022)))) (q (q (q (w 0x4414380130035 0x2c00180170002 0xf5408f8c3e8007 0x4e00080030017) (w 0x20b40548a530285 0x1d243f28821103e 0x8642d040178f1e 0x1d543a087510033)) (q (w 0x44040839b0ea6 0x104000844902fe 0x6e31e847303da 0x1fb43f780190ff9) (w 0x4400d87ab0fe2 0x11240bf83d5023e 0x11cc0f680410002 0x7dc3cc40198c7a))) (q (q (w 0x6439f878b11d6 0x104239801704aa 0x7b431e807102fe 0xf5408f80110892) (w 0x2c8a00bc0010006 0x1af446d401989ca 0x1c5c071401b9152 0x136c3b88a6b0952)) (q (w 0xe3400d83ff0156 0x2abc3b48721000a 0x9541ab855306aa 0x1fe43f787f70ffa) (w 0x47c36f87f10e8a 0x44000801907aa 0x47c00b894312fa 0x24000800307aa))))) (q (q (q (q (w 0xc1ea811f002e 0xe9404c40178002 0x7e00180198002 0x7c010c4e702f5) (w 0x400183d5023e 0x5c009401f802e 0x106c55d83968027 0xb60758211098a)) (q (w 0xe6c6a380410e66 0x371400885ab059e 0xbe00083d5023e 0x271c39080410059) (w 0xf5408f80111a8e 0xef410f40318002 0x74c3058b130d82 0xce12a8143126a))) (q (q (w 0x44020802d14a1 0xb600083d5023e 0xb4c01680330fdd 0xbc3d587f10062) (w 0x47c6318dc51cce 0x4412a800107aa 0x18bc00e823a805f 0x3f41d888d91c9e)) (q (w 0x18cc2f4865d0a0e 0x1fba00ec255065a 0x1bcc00e80d10b42 0x1fd401681d30d82) (w 0x29c05487ab0fe2 0xbc2ff8c631b8a 0x14c400f83d5023e 0x403882550006)))) (q (q (q (w 0x36e400880170026 0x400183d5023e 0xaec0cc8076803b 0x1b441ba8d410a52) (w 0xcdc5148e4f0c86 0x198c3058647139e 0xb3c60e87bb0cba 0x95400080a90b56)) (q (w 0x1b22016c5530022 0x66c53583110922 0x393c0f585010a4a 0x273c09f83370182) (w 0x198c30588d90e2e 0xca017c5530cba 0xc4c3f7819b0896 0xcb419582d305a2))) (q (q (w 0x1eac0088255005e 0x12dc29b402f8fe2 0x10c09e83110806 0x275c0a98695061e) (w 0x141c29281490772 0x393c0f985230a02 0x26144e780c11452 0x198c46c89630e2e)) (q (w 0x954196865d0cbe 0x393a018c0a70aa6 0x1b5c373853b0a02 0x54c060863511b2) (w 0x29c01882d305a2 0x1eac3f887f5005e 0x37147338553005a 0xf5408f8e6b18c6)))))) (q (q (q (q (q (w 0x317c00880010006 0x4c6288071003a 0x400183d5023e 0x4e381801f002e) (w 0x47c00981f900c9 0x5e000800307aa 0x291c2ca84730415 0x95414e8015114a)) (q (w 0x310c62384af059e 0x31446318dc50b56 0x1946d480191cce 0xc1ea811f0022) (w 0x6600080170026 0xc00b80010015 0x4402281068017 0x7600980190002))) (q (q (w 0x68425780150d91 0x39ac6318c511886 0x95400e8e670032 0x4c1ea811f188e) (w 0x2c00b80010006 0x1b2200ac5ab0022 0x6942578151171a 0x647358c631886)) (q (w 0x311c12a801d1cce 0xc00983d5023e 0x4400580170002 0xf5408f8023002a) (w 0xa12001c0010006 0x38ec470400b80a2 0x69c00140139036 0x407a802518a2)))) (q (q (q (w 0x36a44798c40802b 0x5e00080710022 0x32d43fa8ca501f5 0x310c00b87e50fd2) (w 0x317c008800100e2 0x240008118802f 0xac44e34019802a 0xdc1cb401d9262)) (q (w 0x35ec00fc0eb0236 0xc00e80410086 0x311c12a8c510002 0x8ac6bd401d8022) (w 0x18cc14e83a10082 0xacc15c835d0906 0xc008801d014a 0x766238c510002))) (q (q (w 0x6bc188831305a9 0x444988935138e 0x2942012c003019e 0xc0128041003e) (w 0x1fc43d580110002 0x294199401f8fea 0x30fc12a801d003e 0x399c2448017095e)) (q (w 0x31446318c471886 0x400a80030022 0x262200acdb90032 0x414380030176) (w 0x5aa00ac015002f 0x660008003084e 0xa00ec0230029 0x131c0eb401f8176))))) (q (q (q (q (w 0xac00f80950586 0xc000828702ae 0x5600a8979003a 0x31ac40d80b507a1) (w 0x44000801302e2 0xe2c4a140139052 0x81a009c0030026 0x1e01f8001000e)) (q (w 0x30fc41080131286 0x2e00580108027 0x10d46e986c910a9 0x108c038800b109e) (w 0x4400180010716 0xe2c423400b8dbe 0x9544d48661006a 0xc008800b1102))) (q (q (w 0x238408484628017 0x1c36f401d80a2 0x5400980210016 0x1c84020800e8017) (w 0x40088bad126a 0x3c52840138006 0xc00080110082 0x9ec37980cc801f)) (q (w 0x1fa4009800f138e 0x13fc3f887ab003a 0x44013876904aa 0x2ac36e8b1c8027) (w 0x3c002827b071a 0x6c5578ca50e42 0x9c3b4801308ae 0x1fe412a87fd0aa6)))) (q (q (q (w 0xd400887f70fe2 0x31443f2800103c6 0x400587ef03c6 0x122400c4005802a) (w 0x14004800b8006 0x1e4c6588d6a800b 0x25f43b1838b000e 0x1e8c3d38351004e)) (q (w 0x1e643c780110006 0x317400a80050f42 0x1600b80050f16 0xa402e40078046) (w 0x4aa004c005000e 0x25e4001898901b6 0x40038287000a 0x340a240058012))) (q (w 0x1540834007800a 0x1c00280010022 0x1c0058c50800f 0x1c143898a800f) (w 0x18001000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h67 h69 h73 h96 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4051,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1058,Z2031,Z3447⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z4137 u112 112) u120 120),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u73 Z1271 73),(R u124 Z2252 124),Z3661⟩,⟨Z638,Z1500,(R u59 Z2596 59),Z3855⟩,⟨Z808,(R u98 Z1827 98),(R u59 Z2927 59),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z4070 u96 96) u112 112),Z185,Z185⟩,(R u82 Z1108 82),(R u73 Z2100 73),Z3498⟩,⟨⟨Z498,(R Z4157 u126 126),Z498,Z498⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3724⟩,⟨Z707,Z1617,Z2647,Z3901⟩,⟨(R u82 Z909 82),Z1881,(R Z3016 u126 126),Z3976⟩⟩,⟨⟨⟨Z300,(R Z4101 u126 126),Z300,Z300⟩,Z1161,(R u98 Z2148 98),Z3559⟩,⟨Z545,(R (R Z1389 u95 95) u123 123),Z2362,Z3764⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2732,Z3920⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),(R u124 Z3117 124),Z4011⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4119,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1211,Z2198,Z3616⟩,⟨Z610,(R u124 Z1436 124),Z2512,Z3816⟩,⟨Z783,Z1780,Z2776,(R Z3939 u126 126)⟩,⟨(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),Z3337,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4056 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1074 u69 69) u81 81),(R (R Z2058 u112 112) u120 120),Z3458⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4142,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u73 Z1280 73),(R u124 Z2259 124),Z3670⟩,⟨Z648,Z1504,(R u59 Z2608 59),Z3868⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1839 98),Z2948,Z3963⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4075 u96 96) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1115 82),(R u73 Z2109 73),Z3517⟩,⟨⟨Z518,(R Z4162 u120 120),Z518,Z518⟩,(R u82 Z1332 82),Z2329,Z3733⟩,⟨Z715,(R (R Z1629 u31 31) u64 64),(R Z2671 u60 60),Z3906⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1901 u69 69) u97 97),(R u63 (R u59 Z3035 59) 63),Z3981⟩⟩,⟨⟨⟨Z314,Z4106,Z314,Z314⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3579⟩,⟨(R u73 Z554 73),Z1394,(R (R Z2379 u112 112) u126 126),Z3774⟩,⟨(R Z771 u95 95),(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z377,(R Z4124 u112 112),Z377,Z377⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3827⟩,⟨Z787,(R (R Z1796 u67 67) u97 97),Z2875,Z3944⟩,⟨Z1025,(R (R Z2009 u111 111) u119 119),Z3352,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),Z2065,Z3465⟩,⟨⟨(R u73 Z455 73),(R Z4146 u120 120),(R u73 Z455 73),(R u73 Z455 73)⟩,(R u18 Z1297 18),Z2285,Z3686⟩,⟨(R u73 Z656 73),Z1513,Z2623,Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R (R Z2961 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u34 Z2126 34),Z3525⟩,⟨Z529,(R u59 Z1350 59),Z2333,Z3741⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2700,Z3910⟩,⟨Z935,(R u34 Z1906 34),(R u128 (R u124 Z3108 124) 128),Z3989⟩⟩,⟨⟨⟨Z320,(R Z4110 u120 120),Z320,Z320⟩,Z1187,Z2170,Z3594⟩,⟨Z575,Z1406,(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨(R (R Z775 u95 95) u111 111),Z1752,Z2753,Z3930⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3318,Z4024⟩⟩,⟨⟨⟨Z400,Z4128,Z400,Z400⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3637⟩,⟨Z620,Z1479,(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z792,(R u34 Z1803 34),(R (R Z2883 u55 55) u64 64),Z3949⟩,⟨Z1038,Z2014,Z3399,Z4042⟩⟩⟩,⟨⟨⟨⟨Z150,(R Z4065 u96 96),Z150,Z150⟩,(R u18 Z1094 18),Z2091,Z3491⟩,⟨⟨(R u73 Z486 73),(R Z4152 u126 126),(R u73 Z486 73),(R u73 Z486 73)⟩,(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3703⟩,⟨Z671,Z1532,(R (R Z2641 u119 119) u123 123),Z3895⟩,⟨(R u18 Z891 18),Z1874,Z2972,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4091,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3542⟩,⟨(R u73 Z539 73),(R u59 Z1361 59),Z2342,Z3760⟩,⟨Z724,(R u34 Z1715 34),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨Z952,(R u34 Z1917 34),(R u124 Z3113 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z336,(R Z4115 u112 112),Z336,Z336⟩,Z1197,(R u59 Z2184 59),Z3604⟩,⟨Z588,(R u124 Z1424 124),(R Z2461 u64 64),Z3806⟩,⟨Z779,Z1768,Z2761,Z3934⟩,⟨(R u82 Z999 82),Z1971,Z3325,Z4028⟩⟩,⟨⟨⟨Z404,(R Z4133 u112 112),Z404,Z404⟩,(R u73 Z1264 73),Z2230,Z3644⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨Z796,(R u34 Z1814 34),(R u59 Z2915 59),Z3953⟩,⟨Z1046,Z2020,Z3424,(R Z4046 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4053,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1064,Z2033,Z3451⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z4138 u112 112),(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u73 Z1273 73),Z2253,Z3663⟩,⟨(R Z643 u9 9),Z1501,Z2598,Z3857⟩,⟨Z814,(R u98 Z1828 98),(R u59 Z2928 59),Z3958⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4072 u96 96),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1109 82),Z2102,Z3500⟩,⟨⟨(R Z511 u66 66),(R Z4158 u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3725⟩,⟨Z709,Z1620,Z2653,Z3902⟩,⟨(R u82 Z910 82),Z1886,(R u63 (R u59 Z3029 59) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z308,Z4103,Z308,Z308⟩,Z1167,(R u98 Z2151 98),Z3560⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),Z2364,Z3765⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),Z2733,Z3922⟩,⟨Z970,(R u98 Z1937 98),(R u124 (R Z3121 u123 123) 124),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4120 u120 120),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1214,Z2200,Z3617⟩,⟨Z612,(R u124 Z1440 124),Z2513,Z3817⟩,⟨Z784,Z1789,Z2778,Z3940⟩,⟨(R u82 Z1012 82),Z1997,Z3339,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4057,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R (R Z2061 u112 112) u120 120),Z3460⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4143,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1288,(R u124 Z2265 124),Z3680⟩,⟨(R u73 Z650 73),Z1507,(R u59 Z2609 59),Z3873⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1841 98),Z2958,Z3964⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4076 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R u34 Z2119 34),Z3519⟩,⟨⟨Z519,(R (R Z4164 u120 120) u126 126),Z519,Z519⟩,Z1337,Z2330,Z3735⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),(R u124 Z2681 124),Z3907⟩,⟨Z917,(R (R Z1903 u69 69) u97 97),(R u63 (R u59 Z3036 59) 63),Z3983⟩⟩,⟨⟨⟨Z315,Z4107,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3582⟩,⟨Z557,Z1395,(R (R Z2381 u112 112) u126 126),Z3784⟩,⟨(R Z772 u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2749 u119 119),Z3926⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R (R Z3200 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨Z378,Z4125,Z378,Z378⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3828⟩,⟨Z789,Z1799,Z2878,Z3945⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),Z3373,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4061 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),Z2070,Z3467⟩,⟨⟨Z475,Z4147,Z475,Z475⟩,(R u18 Z1299 18),Z2294,Z3688⟩,⟨(R u73 Z657 73),Z1515,Z2624,Z3878⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4083,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u34 Z2128 34),Z3536⟩,⟨Z530,(R u59 Z1351 59),Z2335,Z3756⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2707,Z3912⟩,⟨Z941,(R u34 Z1910 34),(R u128 (R u124 Z3109 124) 128),Z3993⟩⟩,⟨⟨⟨Z323,Z4111,Z323,Z323⟩,Z1190,(R u59 Z2173 59),Z3595⟩,⟨Z581,Z1411,(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨(R (R Z776 u95 95) u111 111),Z1753,Z2755,(R Z3931 u112 112)⟩,⟨(R u18 Z986 18),Z1955,Z3319,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z401,(R Z4129 u120 120),Z401,Z401⟩,(R Z1259 u9 9),Z2223,Z3639⟩,⟨Z621,Z1481,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨Z793,(R u34 Z1810 34),(R (R Z2884 u55 55) u64 64),Z3950⟩,⟨Z1039,Z2016,Z3417,Z4043⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4067 u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1095 18),Z2093,Z3493⟩,⟨⟨(R u73 Z488 73),Z4153,(R u73 Z488 73),(R u73 Z488 73)⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3706⟩,⟨Z681,Z1534,(R (R Z2642 u119 119) u123 123),Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),Z1875,(R Z2989 u60 60),Z3973⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3543⟩,⟨(R u73 Z541 73),(R Z1362 u31 31),Z2343,Z3761⟩,⟨Z726,(R u34 Z1716 34),(R (R Z2722 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨Z961,(R u34 Z1918 34),(R u128 (R u124 Z3114 124) 128),Z4005⟩⟩,⟨⟨⟨Z346,Z4116,Z346,Z346⟩,Z1200,(R u59 Z2186 59),Z3613⟩,⟨Z590,Z1428,Z2488,Z3808⟩,⟨Z780,Z1770,Z2762,Z3935⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3327,Z4029⟩⟩,⟨⟨⟨Z405,(R Z4134 u112 112),Z405,Z405⟩,Z1265,Z2236,Z3647⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3850⟩,⟨Z797,(R u34 Z1815 34),(R u59 Z2916 59),Z3954⟩,⟨Z1048,Z2021,Z3434,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4054,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1070 u69 69) u81 81),Z2041,Z3452⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z4140 u112 112) u126 126),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1274,(R u124 Z2257 124),Z3665⟩,⟨(R u73 Z645 73),Z1502,(R u59 Z2602 59),Z3861⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1829 98),Z2946,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4073 u96 96),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1113 82),(R u73 Z2103 73),Z3505⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3726⟩,⟨Z711,Z1623,Z2654,(R Z3903 u96 96)⟩,⟨(R u82 Z912 82),Z1892,(R u63 (R u59 Z3030 59) 63),Z3978⟩⟩,⟨⟨⟨Z309,Z4104,Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3561⟩,⟨(R u73 Z550 73),(R (R Z1392 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3767⟩,⟨Z752,(R u98 Z1736 98),Z2745,Z3923⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3197,Z4017⟩⟩,⟨⟨⟨Z353,Z4121,Z353,Z353⟩,(R (R Z1232 u96 96) u120 120),Z2205,Z3618⟩,⟨Z613,Z1447,Z2525,Z3823⟩,⟨Z785,(R (R Z1794 u67 67) u97 97),Z2789,Z3941⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),Z3341,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R (R Z2062 u112 112) u120 120),Z3462⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4144,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u18 Z1290 18),(R Z2271 u112 112),Z3682⟩,⟨(R u73 Z651 73),Z1509,(R u59 Z2614 59),Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R (R Z2959 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4078 u96 96) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u34 Z2122 34),Z3521⟩,⟨⟨Z521,(R Z4166 u126 126),Z521,Z521⟩,Z1341,Z2331,Z3738⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),(R u124 Z2682 124),Z3908⟩,⟨Z922,(R (R Z1904 u69 69) u97 97),(R u63 (R u59 Z3037 59) 63),Z3985⟩⟩,⟨⟨⟨Z317,Z4108,Z317,Z317⟩,Z1182,(R u98 Z2160 98),Z3589⟩,⟨(R Z563 u67 67),Z1399,Z2446,Z3793⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,(R (R Z2750 u119 119) u125 125),Z3928⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64),Z4022⟩⟩,⟨⟨⟨Z379,Z4126,Z379,Z379⟩,Z1236,(R Z2220 u123 123),Z3633⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),Z2541,Z3829⟩,⟨Z790,(R u34 Z1801 34),(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨Z1032,Z2011,Z3385,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),Z2076,Z3488⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4148,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3696⟩,⟨Z660,Z1516,Z2630,Z3879⟩,⟨(R u18 Z887 18),Z1867,Z2965,Z3970⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4085 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,(R u34 Z2131 34),Z3538⟩,⟨Z531,(R u59 Z1356 59),Z2339,Z3758⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2710,Z3913⟩,⟨Z948,(R u34 Z1911 34),(R u128 (R u124 Z3110 124) 128),Z3995⟩⟩,⟨⟨⟨Z334,(R Z4113 u126 126),Z334,Z334⟩,Z1191,(R u59 Z2178 59),Z3596⟩,⟨Z586,(R Z1418 u60 60),(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨Z777,Z1763,Z2756,Z3932⟩,⟨(R u82 Z997 82),Z1958,Z3321,Z4026⟩⟩,⟨⟨⟨Z402,Z4130,Z402,Z402⟩,(R Z1260 u9 9),Z2224,Z3641⟩,⟨Z622,Z1490,(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z794,(R u34 Z1811 34),Z2912,Z3951⟩,⟨Z1043,Z2017,Z3420,Z4044⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4068 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),(R u73 Z2094 73),Z3495⟩,⟨⟨(R u73 Z489 73),(R Z4154 u120 120),(R u73 Z489 73),(R u73 Z489 73)⟩,(R u82 Z1316 82),Z2307,Z3716⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z3897⟩,⟨(R u82 Z906 82),Z1877,(R u124 Z2994 124),Z3974⟩⟩,⟨⟨⟨Z288,(R Z4095 u120 120),Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3546⟩,⟨(R u73 Z542 73),Z1370,Z2344,Z3762⟩,⟨Z735,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1922 34),(R u128 (R u124 Z3115 124) 128),Z4007⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4117,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1202,(R u59 Z2190 59),Z3614⟩,⟨Z591,(R u124 Z1429 124),Z2499,Z3809⟩,⟨Z781,Z1777,Z2767,(R Z3936 u120 120)⟩,⟨(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3328,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),(R Z4135 u112 112),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u73 Z1267 73),Z2241,Z3651⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3852⟩,⟨Z804,Z1824,Z2922,Z3955⟩,⟨Z1051,Z2025,Z3439,(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4055,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1072 u69 69) u81 81),Z2044,Z3456⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4141,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u73 Z1277 73),Z2258,Z3668⟩,⟨Z647,Z1503,(R u59 Z2603 59),Z3866⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1836 98),Z2947,Z3961⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4074 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1114 82),(R u73 Z2106 73),Z3506⟩,⟨⟨Z517,(R Z4161 u126 126),Z517,Z517⟩,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3729⟩,⟨Z713,(R (R Z1628 u31 31) u64 64),Z2666,Z3904⟩,⟨(R u82 Z914 82),(R (R Z1900 u69 69) u97 97),(R u63 (R u59 Z3031 59) 63),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z310,(R Z4105 u112 112),Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3572⟩,⟨(R u73 Z551 73),(R (R Z1393 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3773⟩,⟨Z761,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨Z361,(R Z4123 u126 126),Z361,Z361⟩,(R (R Z1233 u96 96) u120 120),Z2211,Z3619⟩,⟨Z614,Z1455,(R (R Z2537 u81 81) u97 97),Z3826⟩,⟨Z786,(R (R Z1795 u67 67) u97 97),(R (R Z2805 u120 120) u126 126),Z3943⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),Z3343,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2064,Z3464⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4145 u120 120),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u18 Z1293 18),Z2276,Z3684⟩,⟨Z654,Z1510,(R Z2617 u55 55),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R (R Z2960 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4079,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3524⟩,⟨Z522,(R u59 Z1345 59),Z2332,Z3739⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R Z2696 u120 120),(R Z3909 u112 112)⟩,⟨Z924,Z1905,(R (R u59 Z3042 59) u60 60),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z318,Z4109,Z318,Z318⟩,Z1184,Z2166,Z3591⟩,⟨Z565,Z1400,Z2450,Z3794⟩,⟨(R (R Z774 u95 95) u111 111),Z1751,(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3317,Z4023⟩⟩,⟨⟨⟨Z384,Z4127,Z384,Z384⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z791,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨Z1037,Z2013,Z3395,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4064 u126 126),Z113,Z113⟩,(R u18 Z1089 18),(R Z2088 u9 9),Z3489⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4151 u126 126),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨(R u73 Z663 73),Z1525,Z2636,Z3881⟩,⟨(R u18 Z890 18),Z1868,Z2971,Z3971⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,Z1135,(R u34 Z2132 34),Z3540⟩,⟨(R Z536 u9 9),(R u59 Z1357 59),Z2341,Z3759⟩,⟨Z723,(R u34 Z1714 34),Z2719,(R Z3914 u120 120)⟩,⟨Z950,(R u34 Z1916 34),(R u124 Z3112 124),Z3997⟩⟩,⟨⟨⟨Z335,Z4114,Z335,Z335⟩,Z1192,(R u59 Z2180 59),Z3602⟩,⟨Z587,Z1423,(R (R Z2460 u47 47) u64 64),Z3803⟩,⟨Z778,Z1764,Z2757,Z3933⟩,⟨(R u82 Z998 82),Z1962,Z3323,Z4027⟩⟩,⟨⟨⟨Z403,(R Z4132 u126 126),Z403,Z403⟩,Z1262,Z2228,Z3642⟩,⟨Z626,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z795,(R u34 Z1813 34),(R u59 Z2914 59),(R Z3952 u112 112)⟩,⟨Z1044,Z2019,Z3422,Z4045⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4069 u96 96),Z184,Z184⟩,(R u82 Z1107 82),Z2096,Z3496⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3721⟩,⟨Z695,(R (R Z1552 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨(R u82 Z907 82),Z1880,(R u124 Z2995 124),Z3975⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4097,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3553⟩,⟨Z544,Z1375,Z2345,Z3763⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3919⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),(R u128 (R u124 Z3116 124) 128),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4118,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1205,(R Z2192 u47 47),Z3615⟩,⟨Z604,(R u124 Z1430 124),Z2511,Z3813⟩,⟨Z782,Z1778,Z2768,Z3937⟩,⟨(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3335,Z4031⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4136 u112 112),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1268,(R Z2247 u60 60),Z3654⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),Z2594,Z3854⟩,⟨Z805,(R u98 Z1826 98),(R u59 Z2926 59),Z3956⟩,⟨Z1053,Z2028,Z3446,(R Z4050 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
