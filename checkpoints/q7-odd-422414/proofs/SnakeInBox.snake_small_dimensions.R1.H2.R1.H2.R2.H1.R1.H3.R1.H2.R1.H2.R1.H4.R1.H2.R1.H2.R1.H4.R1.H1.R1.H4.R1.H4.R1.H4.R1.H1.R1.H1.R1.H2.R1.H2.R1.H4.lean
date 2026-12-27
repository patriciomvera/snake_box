import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2565088 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524493969) (lf 12839352759550854397980) (lf 3244411)) (node (lf 10537345173) (lf 4094124075) (lf 62129722712141) (lf 10604118046)) (node (lf 1302559) (lf 7047159881) (lf 3449251) (lf 917568)) (node (lf 3825541159) (lf 6241853525) (lf 3162439) (lf 3825541159))) (node (node (lf 2885804043) (lf 133603213631667) (lf 133606435250403) (lf 9664593936)) (node (lf 118209782161559) (lf 35738222026797) (lf 64329148424243) (lf 983075)) (node (lf 35736342749209) (lf 99740291233316286277107722) (lf 3440927) (lf 15369683030)) (node (lf 58827831894059) (lf 1540279456911474710) (lf 3490135) (lf 58827831894059))) (node (node (lf 25840603750407) (lf 16443154581) (lf 1612345848116297766) (lf 10201464856)) (node (lf 1269787) (lf 1441187618913386528) (lf 16443662549) (lf 12214337590)) (node (lf 88521156264080) (lf 183623811153990) (lf 3326251) (lf 15435874400)) (node (lf 7315234829) (lf 66526426882073) (lf 3359079) (lf 7315234829))) (node (node (lf 7674638256168252850312) (lf 35737953558581) (lf 108807751456828358694338600) (lf 10469900316)) (node (lf 14698143899) (lf 5839069255) (lf 2007261) (lf 12483035194)) (node (lf 30239724216359) (lf 1728595) (lf 3473723) (lf 15435956326)) (node (lf 96768768688270) (lf 6107586587) (lf 3506545) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 97318323159184) (lf 14832803997) (lf 85771570872336)) (node (lf 30238650343447) (lf 3959775259) (lf 15906480301) (lf 12214255651)) (node (lf 1288047087694561294) (lf 14564270279) (lf 3383707) (lf 14630469699)) (node (lf 7046897705) (lf 7852433429) (lf 3342667) (lf 7046897705))) (node (node (lf 24740957888523) (lf 3825639475) (lf 1876069) (lf 86871619387416)) (node (lf 118209782210711) (lf 11658617006051033448476) (lf 13651113095330339110962) (lf 11677491246)) (node (lf 53330676293663) (lf 1679437) (lf 3178789) (lf 133055269191766)) (node (lf 129205167038635) (lf 118761685926086) (lf 3375457) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 1396146674501828630) (lf 127008828350631) (lf 95667980976156)) (node (lf 50031738724379) (lf 680003) (lf 1693419988130267224) (lf 12214599734)) (node (lf 811043) (lf 1712209) (lf 3506479) (lf 983136)) (node (lf 12685025453) (lf 53332287234073) (lf 3539303) (lf 12685025453))) (node (node (lf 1728661) (lf 66524816023607) (lf 7315742819) (lf 95668115193886)) (node (lf 33537051025429) (lf 5839052807) (lf 1810621) (lf 128655343566906)) (node (lf 88858040197222780681601030) (lf 120410953392339) (lf 3408193) (lf 133056611369066)) (node (lf 35737416622125) (lf 121510733373595) (lf 3277173) (lf 35737416622125)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 1585320401323098192) (lf 102264245534736)) (node (lf 47830836371463) (lf 102816351084699) (lf 1657386792527921232) (lf 14362001443)) (node (lf 87971601793174) (lf 15638143177) (lf 3293461) (lf 15435874371)) (node (lf 15637749927) (lf 14832836821) (lf 3457359) (lf 15637749927))) (node (node (lf 112161729937549) (lf 7852204085) (lf 958565) (lf 10201071640)) (node (lf 84628054252200188107210760) (lf 12685107373) (lf 134156727894226) (lf 11677769774)) (node (lf 53328528777233) (lf 7315529805) (lf 3309861) (lf 15369715802)) (node (lf 128655344107691) (lf 118211594469526) (lf 3490145) (lf 128655344107691))) (node (node (lf 1187857) (lf 101717107859607) (lf 127008761233574) (lf 10469531676)) (node (lf 10404369013426366930954) (lf 1679561) (lf 942187) (lf 128655075131446)) (node (lf 1417385) (lf 7583965257) (lf 3309875) (lf 15705350250)) (node (lf 1433647) (lf 119311374647496) (lf 3244397) (lf 1433647))) (node (node (lf 1466523) (lf 66524816023593) (lf 130307900334283) (lf 10603749406)) (node (lf 103914654638221) (lf 14362935495) (lf 134156258083004) (lf 548928)) (node (lf 127005338443943) (lf 14698586323) (lf 3522881) (lf 16241328242)) (node (lf 35737416622097) (lf 120960977551514) (lf 3375481) (lf 35737416622097)))) (node (node (node (lf 110511187435657) (lf 12550840499) (lf 1859683) (lf 119856431841296)) (node (lf 12282175639) (lf 846779546229620890) (lf 1990771) (lf 15435874339)) (node (lf 1318945) (lf 6107537483) (lf 3522841) (lf 983107)) (node (lf 15637881001) (lf 1761367) (lf 3342675) (lf 15637881001))) (node (node (lf 3154255887) (lf 16443154611) (lf 2007269) (lf 10201333784)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 2007157) (lf 11677859886)) (node (lf 88521357631641) (lf 15906480331) (lf 3309863) (lf 133055537627226)) (node (lf 7315234859) (lf 53332287348809) (lf 3228003) (lf 7315234859))) (node (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 66527500755017) (lf 10469810204)) (node (lf 12550643867) (lf 1876173) (lf 876603) (lf 12482773050)) (node (lf 1876141) (lf 62128917192781) (lf 3473719) (lf 16242221170)) (node (lf 1360113478899384334) (lf 6241869899) (lf 3375473) (lf 1360113478899384334))) (node (node (lf 29139004497941) (lf 101717040857256) (lf 129758144512170) (lf 10604027934)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 3285391) (lf 827456)) (node (lf 126455515512999) (lf 16309248211) (lf 3227973) (lf 126455515512999)) (node (lf 35737416572945) (lf 53332555817037) (lf 3506553) (lf 35737416572945))))) (node (node (node (node (lf 548875) (lf 97318457409704) (lf 14832853205) (lf 3342715)) (node (lf 14295441557) (lf 4094124059) (lf 13429720636300764741676) (lf 133051511095326)) (node (lf 17044242358287) (lf 5973286921) (lf 3482023) (lf 16241279040)) (node (lf 2751782921) (lf 7852466261) (lf 3211591) (lf 2751782921))) (node (node (lf 5033287691) (lf 16308953267) (lf 128658297356515) (lf 133050571571216)) (node (lf 12282224791) (lf 35738222026781) (lf 7718330451) (lf 100067235512366)) (node (lf 53328528793625) (lf 129207314784459) (lf 3473695) (lf 126458199326806)) (node (lf 90068884532266470469812234) (lf 1540279456911376406) (lf 3539287) (lf 90068884532266470469812234))) (node (node (lf 2080497671) (lf 1499191) (lf 1612345848116068390) (lf 133051108442136)) (node (lf 17044376608779) (lf 1441187618644951072) (lf 16443662517) (lf 12214362166)) (node (lf 319523) (lf 183623811153934) (lf 3359023) (lf 15704342624)) (node (lf 11879686315) (lf 66526963769429) (lf 3424615) (lf 11879686315))) (node (node (lf 7674638256168252833928) (lf 66524279136309) (lf 128108608430249) (lf 133051376877596)) (node (lf 120409073901723) (lf 6912811079) (lf 2007229) (lf 12483076154)) (node (lf 30239724199943) (lf 50033618231379) (lf 3277117) (lf 133056342933606)) (node (lf 96768768655502) (lf 6107521051) (lf 3539313) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 14832738461) (lf 86871082516496)) (node (lf 47830836387863) (lf 11584825526706189451290) (lf 1067481769849749676) (lf 12482723875)) (node (lf 1288046537603203086) (lf 15638012103) (lf 3326217) (lf 786499)) (node (lf 11879653543) (lf 14564368595) (lf 3391821) (lf 11879653543))) (node (node (lf 42333143932939) (lf 4094074931) (lf 827491) (lf 95667712540696)) (node (lf 1253401) (lf 103916399665309) (lf 134706483716307) (lf 117659421818926)) (node (lf 35736342732825) (lf 6241755211) (lf 3195173) (lf 14362280022)) (node (lf 129205167055019) (lf 972895731106496662) (lf 3408225) (lf 129205167055019))) (node (node (lf 10604380303) (lf 1396146674501730326) (lf 127558852821190) (lf 100066027552796)) (node (lf 32437673615371) (lf 811075) (lf 1693419988130267192) (lf 12214640694)) (node (lf 434217) (lf 6510223437) (lf 3522863) (lf 15435874405)) (node (lf 15906250925) (lf 66526963769369) (lf 3211625) (lf 15906250925))) (node (node (lf 1269911) (lf 66524279136297) (lf 7315742795) (lf 100066161770526)) (node (lf 51131384569883) (lf 6912794631) (lf 16443613405) (lf 12483166266)) (node (lf 88859811084653856798556166) (lf 133605092925651) (lf 3440961) (lf 15704457322)) (node (lf 62125695688749) (lf 120410684874907) (lf 3309941) (lf 62125695688749)))) (node (node (node (lf 4765048839) (lf 11289920815357093109794) (lf 1585320401323098144) (lf 9664200720)) (node (lf 47832447049751) (lf 103366643826858) (lf 1657386792527921200) (lf 14630469667)) (node (lf 87971601793166) (lf 15638012041) (lf 3326229) (lf 15704342595)) (node (lf 12416589993) (lf 16443449557) (lf 3490127) (lf 12416589993))) (node (node (lf 112161730035853) (lf 7852236853) (lf 1876195) (lf 10201096216)) (node (lf 101715631349909) (lf 12685107357) (lf 134156727894194) (lf 15369355310)) (node (lf 53330676293661) (lf 7315628109) (lf 3326245) (lf 126458467762266)) (node (lf 128655344124075) (lf 1777753) (lf 3514795) (lf 128655344124075))) (node (node (lf 44532435656719) (lf 828762948696850582) (lf 1908841) (lf 117658213859356)) (node (lf 10671595675) (lf 1745097) (lf 942171) (lf 12214730806)) (node (lf 1482921) (lf 7584096337) (lf 3326259) (lf 917605)) (node (lf 26941189316623) (lf 119311240331416) (lf 3309933) (lf 26941189316623))) (node (node (lf 1728667) (lf 66524816023577) (lf 130307900137643) (lf 117658348077086)) (node (lf 103914386137229) (lf 15436677319) (lf 3162371) (lf 14362001472)) (node (lf 127005875314855) (lf 133605361377491) (lf 3547567) (lf 127005875314855)) (node (lf 62126769446959) (lf 120410617757850) (lf 3424633) (lf 62126769446959)))) (node (node (node (lf 110512261177481) (lf 133603213615283) (lf 63229100089443) (lf 9664462864)) (node (lf 14429659287) (lf 102816283967642) (lf 7852679267) (lf 15704342563)) (node (lf 18144022470681) (lf 5167996939) (lf 3244315) (lf 119861129461846)) (node (lf 15637749897) (lf 48934106587207) (lf 3359063) (lf 15637749897))) (node (node (lf 25840603750411) (lf 12685090997) (lf 1892455) (lf 15369175064)) (node (lf 7969822186296669536392) (lf 35738222010417) (lf 66528306159701) (lf 133052584837166)) (node (lf 88521357631633) (lf 13758980237) (lf 3326247) (lf 14630715482)) (node (lf 4094042157) (lf 66526963769431) (lf 3260771) (lf 4094042157))) (node (node (lf 7674566190327676371080) (lf 101167352037526) (lf 66528037642313) (lf 15369207836)) (node (lf 14698127515) (lf 1876181) (lf 745531) (lf 12482797626)) (node (lf 1876149) (lf 62128917192777) (lf 3506487) (lf 983141)) (node (lf 1360112928808026126) (lf 51133398212635) (lf 3441009) (lf 1360112928808026126))) (node (node (lf 46731190542357) (lf 101716906541208) (lf 129758144315562) (lf 15369224222)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 3293443) (lf 1876032)) (node (lf 126456052383911) (lf 5973385299) (lf 3260741) (lf 126456052383911)) (node (lf 62126769446953) (lf 53332555816989) (lf 3539321) (lf 62126769446953))))) (node (node (node (node (lf 1161964990027087878) (lf 97318457409680) (lf 14832853197) (lf 3416479)) (node (lf 99516339658901) (lf 3959840811) (lf 15906726093) (lf 10604183582)) (node (lf 1288047087694594070) (lf 7047028745) (lf 3514795) (lf 983104)) (node (lf 3825606697) (lf 7852499029) (lf 3162443) (lf 3825606697))) (node (node (lf 2885902347) (lf 16308986035) (lf 133056343867619) (lf 9664659472)) (node (lf 14429708439) (lf 35738221977629) (lf 7718199347) (lf 102266258800686)) (node (lf 35736342749201) (lf 14631403723) (lf 3490079) (lf 128657222615126)) (node (lf 102816082665643) (lf 1540278906820018198) (lf 3244381) (lf 102816082665643))) (node (node (lf 3154239495) (lf 30239992635415) (lf 1612345298024710182) (lf 10201530392)) (node (lf 32437673631771) (lf 581699) (lf 1103514964915290292) (lf 117659958689846)) (node (lf 352291) (lf 183623811121166) (lf 3440943) (lf 917600)) (node (lf 12684992683) (lf 53332287332377) (lf 3457383) (lf 12684992683))) (node (node (lf 1237141) (lf 35737953558569) (lf 128108407095464) (lf 10469965852)) (node (lf 14698373275) (lf 56630687899719) (lf 1941725) (lf 15369453626)) (node (lf 56628540203047) (lf 63228026216531) (lf 3350935) (lf 15436021862)) (node (lf 96218677297294) (lf 121510733439179) (lf 3359091) (lf 96218677297294)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 995415378645057692) (lf 95667175669776)) (node (lf 47832447000599) (lf 103916399648939) (lf 62129722695729) (lf 524323)) (node (lf 87421577519247) (lf 13490512009) (lf 3457297) (lf 827459)) (node (lf 12416524455) (lf 14832804051) (lf 3359055) (lf 12416524455))) (node (node (lf 95118293082253) (lf 7852171315) (lf 860261) (lf 100065759117336)) (node (lf 48930482233367) (lf 12685107381) (lf 134706483585203) (lf 119858445107246)) (node (lf 53328528777241) (lf 7315497035) (lf 3227941) (lf 14630518874)) (node (lf 102266259734699) (lf 118761685926038) (lf 3440993) (lf 102266259734699))) (node (node (lf 11678122127) (lf 1396146124410372118) (lf 127558852821158) (lf 102265050841116)) (node (lf 50029859659787) (lf 696397) (lf 1693419988130136120) (lf 15369420854)) (node (lf 434221) (lf 7583965261) (lf 3162419) (lf 15436914790)) (node (lf 15906218125) (lf 119311441764505) (lf 3342697) (lf 15906218125))) (node (node (lf 1466519) (lf 66524279136281) (lf 7315742763) (lf 102265185058846)) (node (lf 85835946946058649289785356) (lf 98531217821732469624815622) (lf 16443482301) (lf 133053390143546)) (node (lf 88859811120682653817520134) (lf 14430150867) (lf 3473729) (lf 16241279088)) (node (lf 35737416622121) (lf 120960977617098) (lf 3342709) (lf 35737416622121)))) (node (node (node (lf 9740205152083657170950) (lf 102816619602099) (lf 1585320401323032608) (lf 9664225296)) (node (lf 47832446984199) (lf 103366643826842) (lf 1657386792527724592) (lf 786467)) (node (lf 87971601760398) (lf 8560262142083443769480) (lf 3375385) (lf 917571)) (node (lf 11879653513) (lf 16443482325) (lf 3539279) (lf 11879653513))) (node (node (lf 1171471) (lf 12416622771) (lf 1908965) (lf 117657945423896)) (node (lf 119309428072601) (lf 12685058205) (lf 134156727763122) (lf 126455514972206)) (node (lf 53330676293657) (lf 100344827939109294114947084) (lf 3162407) (lf 128657491050586)) (node (lf 1417261) (lf 53332287348821) (lf 3539297) (lf 1417261))) (node (node (lf 82209907429036952849072140) (lf 101167352135846) (lf 66528037642343) (lf 119857237147676)) (node (lf 102815008792731) (lf 1876169) (lf 942139) (lf 133053121708086)) (node (lf 1876137) (lf 6510223377) (lf 3359031) (lf 1876080)) (node (lf 1360113478899417126) (lf 1794139) (lf 3342701) (lf 1360113478899417126))) (node (node (lf 1728691) (lf 101717107974297) (lf 129207851638955) (lf 119857371365406)) (node (lf 121506572181645) (lf 1646665) (lf 3187075) (lf 14630469696)) (node (lf 127005875364007) (lf 14698602707) (lf 3178821) (lf 127005875364007)) (node (lf 62125695688721) (lf 1810525) (lf 3449251) (lf 62125695688721)))) (node (node (node (lf 5033271307) (lf 16308936883) (lf 106993846205060452603936802) (lf 15369109520)) (node (lf 100615985504407) (lf 1548349) (lf 7852679251) (lf 917539)) (node (lf 35736342749213) (lf 7181393995) (lf 3391773) (lf 14362083414)) (node (lf 1400875) (lf 48934106488855) (lf 3424599) (lf 1400875))) (node (node (lf 2080497675) (lf 12416622741) (lf 57731273252903) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 1441187618913452080) (lf 66528306159669) (lf 11677925422)) (node (lf 88521357598865) (lf 14832771277) (lf 3162411) (lf 827488)) (node (lf 7315267629) (lf 53332287348761) (lf 3309923) (lf 7315267629))) (node (node (lf 7674638247921714299016) (lf 100617260679318) (lf 66528037642281) (lf 126454307012636)) (node (lf 120409073885339) (lf 125358554317000) (lf 1702423338423107642) (lf 117660227125306)) (node (lf 125356406571176) (lf 62128917192721) (lf 3522871) (lf 1876088)) (node (lf 96218744414351) (lf 6241869851) (lf 3457393) (lf 96218744414351))) (node (node (lf 1243039680132481045) (lf 1531963) (lf 129207784521898) (lf 126454441230366)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 3326211) (lf 15435874368)) (node (lf 1384489) (lf 6241820755) (lf 3293509) (lf 1384489)) (node (lf 62126769446929) (lf 53332555767837) (lf 3187075) (lf 62126769446929))))) (node (node (node (node (lf 1006706695) (lf 97318457376912) (lf 14832853149) (lf 3383707)) (node (lf 1237015) (lf 3959840795) (lf 15906726061) (lf 11677319203)) (node (lf 1288047087694594062) (lf 14027399367) (lf 3547567) (lf 14362001475)) (node (lf 7046832169) (lf 6241820693) (lf 3244363) (lf 7046832169))) (node (node (lf 5033517067) (lf 1482805) (lf 133056612303075) (lf 85772107743256)) (node (lf 14429905047) (lf 35738221912093) (lf 63228563054643) (lf 11677466670)) (node (lf 53328528793617) (lf 15705145547) (lf 3522847) (lf 14362214486)) (node (lf 129204361732267) (lf 118211661586583) (lf 3318163) (lf 129204361732267))) (node (node (lf 3154370575) (lf 1396146674501828646) (lf 128108608643239) (lf 86871887822876)) (node (lf 50029859676187) (lf 614467) (lf 66527500640313) (lf 119858981978166)) (node (lf 417827) (lf 183623408467982) (lf 3457327) (lf 16241279072)) (node (lf 15906218155) (lf 66526963769417) (lf 3506535) (lf 15906218155))) (node (node (lf 1466517) (lf 35737953558553) (lf 1925227) (lf 10603487262)) (node (lf 1286173) (lf 6912925767) (lf 1941693) (lf 126456320278586)) (node (lf 56628003266567) (lf 12470512453668838203458) (lf 3375425) (lf 15704391786)) (node (lf 1450033) (lf 121510733439131) (lf 3178869) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 63225610018867) (lf 53332287299617) (lf 100065222246416)) (node (lf 30238650327047) (lf 103916399583387) (lf 62129454063665) (lf 548899)) (node (lf 720663361889681550) (lf 14564335817) (lf 3522833) (lf 1876035)) (node (lf 11342766217) (lf 16443416787) (lf 3440975) (lf 11342766217))) (node (node (lf 112710479126669) (lf 4094107701) (lf 893029) (lf 102264782405656)) (node (lf 84628054252200188107210772) (lf 103916399599773) (lf 133605898215603) (lf 11677728814)) (node (lf 35736342732817) (lf 6241787981) (lf 3260709) (lf 14630559834)) (node (lf 128654538801323) (lf 118761685827734) (lf 3473761) (lf 128654538801323))) (node (node (lf 11678236815) (lf 101717107957911) (lf 127558852591782) (lf 10469507100)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 1693419987324829752) (lf 126456051843126)) (node (lf 10773348927599370633250) (lf 6510223433) (lf 3277107) (lf 15704342629)) (node (lf 8707709976289488486540) (lf 119311441666201) (lf 3178861) (lf 8707709976289488486540))) (node (node (lf 1728663) (lf 66524816023605) (lf 7181262891) (lf 10603724830)) (node (lf 103914386186389) (lf 127008023060679) (lf 15906611389) (lf 12483231802)) (node (lf 100617059377319) (lf 133605361361107) (lf 3506497) (lf 983152)) (node (lf 62125695688745) (lf 120960977617050) (lf 3252619) (lf 62125695688745)))) (node (node (node (lf 92919001391241) (lf 133602945179827) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 10671562903) (lf 103366643761306) (lf 1657386792259289136) (lf 1876003)) (node (lf 87421510402190) (lf 1663051) (lf 3490073) (lf 16241279043)) (node (lf 15637815465) (lf 9003002018649834406036) (lf 3293523) (lf 15637815465))) (node (node (lf 2080514063) (lf 12685058227) (lf 1941733) (lf 119856968712216)) (node (lf 6789122479188201341064) (lf 12684992669) (lf 133605831098546) (lf 128654538260526)) (node (lf 53330676293649) (lf 14832738507) (lf 3211559) (lf 14630649946)) (node (lf 4094009387) (lf 66526426882133) (lf 3162467) (lf 4094009387))) (node (node (lf 82209907429036952849072136) (lf 101167352135830) (lf 62129454243913) (lf 10469769244)) (node (lf 120407194837147) (lf 1745101) (lf 876635) (lf 12214796342)) (node (lf 1482925) (lf 7583965201) (lf 3424567) (lf 16241279077)) (node (lf 1360113478899417102) (lf 6241869907) (lf 3285391) (lf 1360113478899417102))) (node (node (lf 945853788618670228) (lf 101717107875993) (lf 129758144512202) (lf 10603986974)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 3227907) (lf 786496)) (node (lf 100067236446375) (lf 16309215443) (lf 3195205) (lf 100067236446375)) (node (lf 62126769446957) (lf 53332555817045) (lf 3473785) (lf 62126769446957)))) (node (node (node (lf 1812062219) (lf 12550856883) (lf 106994141370980030466244642) (lf 128652524994576)) (node (lf 118208171548823) (lf 35738222026805) (lf 7852679219) (lf 16241279011)) (node (lf 53328528793629) (lf 6107521035) (lf 3359007) (lf 14362124374)) (node (lf 32438747504683) (lf 1540279456911474758) (lf 3473751) (lf 32438747504683))) (node (node (lf 3154239499) (lf 16443187381) (lf 1612345848116297798) (lf 128653061865496)) (node (lf 7969822190145161560200) (lf 1441187618913452064) (lf 13724904574675183108148) (lf 102266795671606)) (node (lf 88521223381137) (lf 15906611405) (lf 3309867) (lf 1876064)) (node (lf 7315365933) (lf 66526426882121) (lf 3342691) (lf 7315365933))) (node (node (lf 7674638256168252850316) (lf 1515577) (lf 108807456308923179341512744) (lf 128653330300956)) (node (lf 12550660251) (lf 1630279) (lf 2007277) (lf 119859250413626)) (node (lf 1368103) (lf 14027423944) (lf 3440955) (lf 128658296356966)) (node (lf 96768768688294) (lf 6107586635) (lf 3482023) (lf 96768768688294))) (node (node (lf 1243039680132513813) (lf 4094124083) (lf 1941613) (lf 128653464518686)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 3350935) (lf 15704342592)) (node (lf 3288670247) (lf 7852433491) (lf 3342661) (lf 3288670247)) (node (lf 97318524526737) (lf 53332555702301) (lf 3219847) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a3b9c3730751 0x7f43534775885e 0x7cc309477783ea 0xd02306c7770c1a) (w 0xc3c16e477786a6 0x1dee30385c08ef3 0x1dfe222877d8ace 0x159c28fc6070a3d)) (q (w 0x15123c1c1050f03 0x1e1e2e187858bea 0x1e263a084550e91 0x11543c5c3cb0c79) (w 0x1e3e30385668f1b 0x1dbc3a283cb0c81 0x132c28185f68f23 0x141c2b847938b8a))) (q (q (w 0x14823cac2c30ae3 0x1d023cbc5c30bea 0x15ba3c5c7650f16 0x1e6629282c30a0a) (w 0x17ca3cdc0c10529 0x1e7e2b5879d8bea 0x17d42ed47a18996 0x33c37047a38be6)) (q (w 0x1e9e210844a8f4b 0x150a3d4c3cf05b9 0x17d42d647ab8c0e 0x1ebe20b87ad8be6) (w 0x4a420b47b1899a 0x1ed622a84c88f67 0x4243dbc51f0b51 0x1eee30385f08f73)))) (q (q (q (w 0x17c23dec6070b51 0x1ed421f87bf8ef6 0x140c2e247c188aa 0x1e3e3c785428f87) (w 0x11023e2c7bb0aa9 0x97c12b47938f26 0x1f260c884648f8f 0x95a3e5c6070bb1)) (q (w 0x9723e6c0990446 0x1f3e11184b70892 0x1742293c5070a4d 0x120c29687d18bde) (w 0x120c3e885788a5b 0x6ac0f247d1859e 0x1f560b281d48fa7 0x11da3ebc22104ad))) (q (q (w 0x17623ecc3ed0956 0x88414947db8f56 0x1f7e0f982c28fbb 0x1f8639b83fb0cc1) (w 0x1f8e2a385df0a45 0x44a3f2c2a30cc1 0xa523f3c11500d6 0x1fae11287e981be)) (q (w 0x1fb626b84d90dbd 0x9523f7c0e107dd 0x1fc60b9844f0332 0x1fce09481250c35) (w 0x18d41fd81390ca5 0x10541dd83cb0e36 0x125a3fac119082e 0xb0c263c417098e))))) (q (q (q (q (w 0x1fde2b385a90bb2 0x45a2a6c5fd0a99 0x9a412347f98152 0x7bc22e84928ff7) (w 0xc1c18783ae83df 0x1ff63e585c0860f 0x41a3ffc7a30925 0xa743cd48018fc6)) (q (w 0x159c29182bf020e 0x150c2a385090a06 0x48c04481088a13 0x200e0ba844c8a87) (w 0xb04402c7810211 0x202615986d8900f 0x19a4355809f0221 0x20362d985b09017))) (q (q (w 0x204620a880f8ade 0x164a2c8c5df0b21 0x204e2a485938b66 0x105240ac5010aad) (w 0x36c36f48178f6e 0x2044160481981b2 0x206e27f857e9023 0x1ea240ec533059e)) (q (w 0x140c2a347a9879a 0x207e2b681d90a8f 0x1332410c6070aa9 0x20842b348238f3e) (w 0x209e282855a904b 0x1672414c5250496 0x20ae290859d8bea 0x181c2cd482d8746)))) (q (q (q (w 0x1482418c5f1105f 0x141c2f14833902a 0x209c1264835892e 0x141c2a548378a4a) (w 0x20e62ce858e8a0f 0x1bcc36282690e55 0x20f60ba825c9077 0x1b5a41fc40505b9)) (q (w 0x210636486c50776 0x1492421c82f0b51 0x9a43a445058a0a 0x153a292c6c90dee) (w 0x13e6297821309f2 0xb3a2a7c72102b9 0x13fc29948458aea 0x1c414944ff829e))) (q (q (w 0x211e0d28533852e 0x37c424c0970221 0x213621c84b29097 0x203c160484f8866) (w 0x214e1ba83ac90a3 0x11ea42ac1ab03bd 0x14b40a748578356 0x216621084788a5b)) (q (w 0x163242dc81f0581 0x217e2d4885d8c0e 0x108425b4861868a 0x21962e1844290c7) (w 0x2192433c5910a45 0x1e142ab45018a02 0x1e1641681088aaf 0x1fb437484db0e69)))))) (q (q (q (q (q (w 0x21a62fa858e90cb 0x792435c175089d 0xa8c32e486d82ea 0xa8c376486f8dce) (w 0x115422148718cc6 0x21d63cc810890e7 0x21de21984390961 0x21e60ec87e30211)) (q (w 0x26443dc21f04ad 0x21fe28185dc90fb 0x220635583bb0d79 0x220e24887a3099d) (w 0x4422f2c6070bc9 0x221e04f88858272 0x9e60a8815704f1 0x674444c20b0525))) (q (q (w 0x223606981109117 0xa52447c5f1099d 0x76a448c2350476 0x17f427945578aae) (w 0x53c00285291127 0x225e22984ca912b 0x133244cc4bb0999 0x9a437f489b8796)) (q (w 0x1e3c160489d8ed6 0x13cc002489f83ae 0x1f1426744f389ea 0x70c0d844f58496) (w 0x99c13486448363 0x1a8c13486a68f8b 0x228e07183ee9143 0x226a452c26d0999)))) (q (q (q (w 0x594222489b84da 0x10962198424914f 0x11e2454c5030ab1 0x133a455c19d08fe) (w 0x1f2c2c648ad88aa 0x15b2457c4970f97 0x19ba281c5dd0a06 0x100c41f48b184d2)) (q (w 0xfca459c3ed107f 0x131245ac0e506ea 0x209412448b78726 0xfba45dc2bf1173) (w 0x7240f048bd81ca 0x62c0f048bf838a 0x171645485c49183 0x16123edc7db03ad))) (q (q (w 0x38439d45858bfa 0x1ae40f886209153 0x20bc2ec48c38c1a 0x231e1368704918b) (w 0x170a464c37307e5 0xe4416e48cb8bea 0x233e18483ac919b 0xfba3ddc7bb0b19)) (q (w 0x38408b48d1866e 0x23560a8827a91a7 0x81246bc3c10999 0x92a102c20702a2) (w 0x132a103c4430b8a 0x1f6c24a48d98972 0x152e41a854a8fb7 0x95c41ac18d02f1))))) (q (q (q (q (w 0x1c446ec25d11b7 0x125a46fc0a30222 0x224c2ba48e18bb6 0x12ca449c2cf000a) (w 0x88412e48e38832 0x239e110829a91cb 0x108a40ec81d029d 0x6c16e44238866)) (q (w 0x2144209401b82aa 0x23a61ae841690a3 0xeb2475c5b30bc1 0xc8c1f848ed86e6) (w 0xe5425848ef880a 0x1ad2478c36f07de 0xef420948f385ce 0x233e46783b091eb))) (q (q (w 0x92447bc8250585 0x13e627c814e91f3 0x1cda47dc22d093e 0x135426d876d06e6) (w 0x41441583a091fb 0x24063db841291ff 0x23441f94903820a 0x241611084b691a3)) (q (w 0x422483c32707d9 0x1312484c2491066 0xafa256c239095a 0x38c14a48239046) (w 0x243623a829a9217 0xd4c1a1885f0821 0x24464218416921f 0xd8c44949138746)))) (q (q (q (w 0x245e3db8416922b 0x3140824919820e 0xf2c3d784ce9237 0x23040f247af88aa) (w 0x247624284769183 0x16c248fc13d0229 0x88425948eb91d6 0x248e1a984949243)) (q (w 0x1052492c0d70225 0x24a62d4892786a6 0x24ae20b885f0681 0x1922413c8270b41) (w 0xa7414b492d87f6 0x24c64198248925f 0x1242499c9170209 0x20b4082493586a6))) (q (q (w 0xd3c20b482d8126 0x16f420f843e926f 0x24ee26d86a49273 0x24f61fd82b30c91) (w 0xb3a49fc25f1045 0x1304258457f8afe 0x18aa4a1c4211283 0x1ef42aa49458142)) (q (w 0x11541a988828aab 0x11fc351826d0d72 0x88449d47bd8c56 0x1abc25a86bd0f7a) (w 0xea41d98393079a 0x4d448943cd8d6a 0x46408847bd811a 0x12443fe843e9107))))))) (q (q (q (q (q (q (w 0x16823fec45506a6 0x1ff435c45a18b66 0xb9c26084b10832 0x1abc35e86ab08fe) (w 0x1ad435682f3079a 0x24ee17983a8879b 0xf361e6840307d9 0xf361e684711281)) (q (w 0x11543da87a30921 0x1572238c6b50d72 0xd4c238455d8ae6 0x23ac20844718d72) (w 0x1f2c24847a38922 0xf324a0c3530eee 0x121416e43cd9286 0xf3635983cd128f))) (q (q (w 0xb9c24888c5073d 0x1aac44088c586a6 0x115424282dd06d6 0x11fc35986b90d7a) (w 0x1abc35a83cd06c2 0x252e04981049293 0xb3c2db85fd0ae9 0x15f42d385ea8aeb)) (q (w 0x10fa4a6c2cf097e 0x15e4167494f88aa 0x254635989468af3 0xe7a4a9c2f10895) (w 0x177416f85df0b3e 0x11940c8849108a2 0x22041a9895308a6 0x1acc4a8836b0d56)))) (q (q (q (w 0x10841e6836108fe 0x11421e6c6b91292 0x1aba2eec44b0f92 0x169c49c43cd879a) (w 0x1448a84fb08ae 0xe7c1d1831f0016 0x16342cd8777068a 0x16a42d986070b8e)) (q (w 0xd4c17384110b62 0xe8c421841088af 0x15f62be82ce8b37 0x16c625c84190961) (w 0x1f26167881b0a75 0x163c20883d90eed 0x170c30385f50b52 0x23822e0c3530b82))) (q (q (w 0x17cc24185f5037a 0x17f426484710b9e 0x107c25885b70972 0x1ac434386a90832) (w 0x1ad422a84670932 0x10fa238c6b906a6 0x1ae435a84550b82 0xb7c04d83b08907)) (q (w 0xecc1e984710906 0xb7419486af1276 0x22ca2e7c6bd0d66 0x11c424145f38646) (w 0xca435a888105ce 0x17cc35586ad0d7a 0x1ab42e786af0d66 0x11c635982dd0be6))))) (q (q (q (q (w 0x13222e7c1bd0fa1 0x26c31545f38f5a 0x17d61d983cb075a 0x202c33480d30c91) (w 0xe6408c81290266 0xd0c42f84149017 0x23861ec83429037 0x1dda430c861082d)) (q (w 0x92249cc6070b1a 0x1eec3da49498126 0xb9c24147bb8eee 0x106435788810d6a) (w 0x120e35586bd0962 0x120a4a8c32508ed 0x1ae2241c4710982 0x25124aac6b5129e))) (q (q (w 0x251635388a104e6 0x120a4abc3931275 0x1e7c15f49599276 0x9cc09a895b899e) (w 0x1ea4278862b053a 0x11544ac83b30722 0x130435c86af0d4e 0xb5c1e686b30906)) (q (w 0x120e35a86bd08e2 0xd4c32481331255 0x1a9c18b80ef05ce 0xe5c1f683ef09e2) (w 0x1ad41e686b90806 0x1ab435586af1102 0x11c426084710906 0xe5e43485c281df)))) (q (q (q (w 0x170e35c89550eee 0x1064357831705ce 0xe4c1c884b107da 0x11c435a86ab01de) (w 0x3be24186ad0d7a 0xe44434c07107dd 0x120c35680ef1276 0x3bc4ab84b508e2)) (q (w 0xb9c3bb40ef88e2 0xa340e281ac88e3 0x220422984c88907 0x3ba4abc6bd12a6) (w 0x3fc49649439286 0x17d403880670822 0x181c2d485f112ae 0x177416f87770b1a))) (q (q (w 0x1ae41a986b30d7a 0x12dc24184b10972 0xc8c19b833b0d5a 0x1acc357894305ba) (w 0x21642108477062e 0xe7a077c3cd01de 0xdc08343cd9062 0x181e16f83448b1b)) (q (w 0x1312496c2670585 0x10dc24544c58872 0x119621a84648917 0x12b245bc439116d) (w 0x10b422f44ad8872 0x12fe21884be88bf 0xc82176c2c505d9 0x5140d14321858e)))))) (q (q (q (q (q (w 0x118621684608347 0x5a2109c1470425 0xb241b341698286 0x5b60a1816c86cf) (w 0x10720b5c14302d5 0x52420f441d8292 0x23ee21888fa883f 0x1ef248ac2c91229)) (q (w 0x13ec00247bd877a 0x13f627e800489f7 0x53a002c4f70009 0x14ac0a744f78a52) (w 0x14ae297814e8a53 0xb3a0a7c531029d 0x15ec167452f8aee 0xcd62c58334859f))) (q (q (w 0x1372298c60109b9 0x181428e44dd8c06 0xcd630283348a3b 0x145a286c5df0a19) (w 0x15cc28745178b66 0x14662b985188a1f 0x16022b9c5fd0b6d 0x17f429a45778bfa)) (q (w 0x14f62fe853c8a6b 0x14ba294c5ff0a51 0x17bc2dc452f8bfe 0x162f780048af7) (w 0x16ea2bcc5ef0af1 0x175c29545818bae 0xb3e2eb82ce8a57 0x165a288c5a70a21)))) (q (q (q (w 0x169c27d458b8b4e 0x15f62d3857c89f7 0x144a285c5650a15 0x159429d45138aca) (w 0x15062b285408a77 0x13f22a9c5650aa5 0xb2c20e44fd8aca 0x107e165841e883b)) (q (w 0x107a20ec42b0839 0x10cc213441f8856 0x10ae1c784ac884f 0x15f2256c14711f5) (w 0x1ed22b2c3bf076e 0xa8c15f43cd879a 0x169e03788dc8b2f 0xa6c14a81c5035d))) (q (q (w 0x12522dbc0730b67 0x15422dcc2c10a06 0x20c41d0455189f6 0x31c4a545bb899a) (w 0x177e43381068baf 0x35414a45ef868e 0x17fe16f85dc8bfb 0x133a300c4fd0b7d)) (q (w 0x113a301c2c30f3e 0xb7c229860582be 0x177e2ef834291f7 0x238a4a1c03706ae) (w 0x28c12b48e38416 0x2342dd49578446 0x256605486688b77 0x11da4aec781057d))))) (q (q (q (q (w 0x177435a495f88fe 0x258e04683a092c3 0x117a2ddc26d0b75 0xfc222fc5290b96) (w 0x259e334896581c6 0x25824b4c06b0759 0x258635982df05ce 0x25ae1d6806b07dd)) (q (w 0x4424b6c5650b79 0x3041f8496f810e 0xfb24b9c31712e3 0x125a4bac361062e) (w 0x169a4bbc2c30a06 0x1acc0ae45a780ea 0x25ee099885092f3 0x1ddc4bec00f05d9))) (q (q (w 0x11324bfc3530686 0xb724c0c45302be 0x1652204c4090816 0x160c4be49838ae2) (w 0x261629783430682 0x18aa4c3c135057d 0x2542405c1351016 0x25f41a0498985a2)) (q (w 0x202c353497d8686 0x262e21084769017 0xc5c16885ff0eed 0x17fe210847712a2) (w 0x26362678231097d 0xdae260836b0961 0x12ca4c6c98d0991 0xcac1a0498f8986)))) (q (q (q (w 0x2c27e4991865e 0x264e1a283410046 0xe7c1d183670b32 0x265e19c8326932b) (w 0x10062bc85a50801 0xd141a080230641 0x125c19985ce8af3 0x25aa2d2c4550922)) (q (w 0x13fc2e645cf86e6 0xafc40784128b9b 0x1e9c18883a892d7 0x20fa4ccc0ef05de) (w 0xfd445e499b85de 0x267e12f887c933b 0xfa44d0c21f0529 0x268e07283f287d3))) (q (q (w 0x135435284e907d2 0x114c30287fa87d3 0x228426684cf093e 0x22f41f486058d46) (w 0x1e742da855d0d4e 0x1a944ce84110b5a 0xfa635c835309aa 0xb7c3bb83171345)) (q (w 0x10442d4885d07d2 0xd4c26a86a5133a 0x38c08843e98d72 0x1ecc04381190cd2) (w 0x269640683a1082e 0x269e2f885f9105e 0x1fc411d81c512f1 0x1d443e82950536)))))))) (q (q (q (q (q (q (q (w 0x16844d247f180e6 0x181630286a68b43 0x135435286bd0fe2 0xfd44b347f18d76) (w 0x1ddc20887b3062e 0x167c2ce85910b5a 0x156c3f882df073e 0xfa41b089a70b42)) (q (w 0x1aac44086b906a6 0x135435286a70d7a 0xac19a43e98d76 0xaa427983ff0636) (w 0xe7c2b1857d05d2 0x116c27b852b029e 0x6ec0fd848d093a 0x133426788990466))) (q (q (w 0x20bc3ce82bf0586 0x16a42d585ad0ae2 0x4d413984170b6a 0xd4c35383e90c56) (w 0x1a1c35486b10d72 0x135444086ab0d7a 0x12743da402b8d76 0x16b4417879d073e)) (q (w 0x1f0c4aa43358b52 0xe7c1e6859f0936 0xcd4208899d06c2 0x1ad417386b906a6) (w 0x220435586bd0056 0xae35d84d50d4a 0x131219ac9930b11 0x114c3d343e98472)))) (q (q (q (w 0x21fc1cf849105be 0x12362d485af105e 0x12da2d0c225096d 0xac1bc842110d2) (w 0x1144185844c8b57 0x108427084b08fe3 0xac2d5837910d3 0x136445e86a48b57)) (q (w 0xac1bc85ab0d6e 0x47c480894a92cf 0x240606080e30cd2 0x1a8c480832707e5) (w 0x1aac27084b50442 0x1364352802b1102 0x101c324840507ea 0x24062d586b712ce))) (q (q (w 0x25e625a84ed0529 0x8844cec4e90529 0x228446182c2934b 0x44408c813d0d4e) (w 0x234049862b0cd2 0x15c441783a1010e 0xd4c20885b50b52 0xf9c4d286a30d72)) (q (w 0x259c1fa890106c2 0x16ac35b84d90d4a 0xac44086ab0d7a 0x170c2d887ba87cf) (w 0x1ad41f683170d72 0xac1f386b505ce 0x16ae35e86ab1102 0x26541cf837f0f69))))) (q (q (q (q (w 0x16b442e882f0f3a 0xb9c1a984110b52 0x1eee06e82948b63 0x1ae2450c2a312f5) (w 0x1ad42d583f50b62 0xf54015849907ce 0x1a1c35e86ab1102 0xde401543e78d52)) (q (w 0x137c4a8402b87ce 0x3bc16884210962 0x10443d6898c87cf 0xd8e26983d706c6) (w 0x16b4278893d0821 0x23142ce84b908fe 0x179c1b1839f079a 0x170421f841f0ae6))) (q (q (w 0xf9c35a82e708aa 0x136c35286b906a6 0x135c35b84d30d76 0xf6420843638d5a) (w 0x16742c885ad0682 0x12ca1f3c39f0b3e 0x254426f85ab80ea 0x1aec210896105a2)) (q (w 0xf9c26b86b709a6 0xd8c1b086b906a6 0x220401586ad0d7a 0xd4c1f388f30d56) (w 0x1af41b183610d72 0xac35688810d56 0x17fc27584b086c7 0xc6423844eb8842)))) (q (q (q (w 0x217427586b508ae 0x1ae41a984110b52 0x1a1c35486b10d66 0x134c35d88810d56) (w 0xac35684d70d6e 0x254222bc36307ea 0x13ae210898b066e 0x1ad4275847f0919)) (q (w 0xd4c20883e705ce 0x1aac22b83610d72 0x1adc26986bb1102 0xfd401586ad09ae) (w 0x21c1d8402b86c6 0x47c495893305be 0x38c18b86490cd2 0xfbc1f680c101ba))) (q (q (w 0xf9e1ba88bc86c7 0xac35d84d50d4a 0x123603583b088af 0x136435b80ef0612) (w 0xd8c1a986b88b63 0x1a941b985cf0766 0xdcc2e783ef0b62 0x26321b1c02b08ae)) (q (w 0x17542f68775059a 0x6f40c2823109fe 0x1e7424b87b5099e 0x1e8c2d785ad10fe) (w 0x4120c2c4550822 0x31408f81bd902e 0x18ac043809f0cd2 0x6141d983cb075a)))))) (q (q (q (q (q (w 0x1ad432486b906a6 0x1adc1b98869080e 0x1ac426a84d90d76 0x922118c3f50d0e) (w 0x25643024457893e 0x1ebc07486b51266 0x251431582bf015e 0xec435383cf010e)) (q (w 0x1ae41a9880b0752 0x1ad424d87b48b63 0x16c416f82ef12aa 0x14642ae877b0f3a) (w 0x16d42d485ad0ae2 0x17d435c83530822 0x20fc203864906ea 0xd8c1fa86b30d76))) (q (q (w 0x9222d8c6bd0056 0x82c11086a304da 0x170427084b48b83 0x104431585b50aba) (w 0xec41d983cf010e 0xea61a983f50752 0x1e8c23584690b85 0xd4c34386b1030a)) (q (w 0x17d435c86b508aa 0x20fc1d482df05de 0x16c424c83730d72 0xd8c1fa82310d4a) (w 0x8c601586bd0d66 0x176c2f5879d1319 0xfe41fb85a50afa 0xd4c2fa8455030a)))) (q (q (q (w 0x266417a86b50d72 0x1a1c35486b101de 0x3be35d86b70d5a 0x616261821b0965) (w 0xac35e837701dd 0x1ab426b84d30d76 0x1c412b402b8462 0x114c16f844a81df)) (q (w 0x8c603a85b68437 0x2fa1b1c22104a9 0x2fe05e806580ca 0x2112015c02b0d5d) (w 0x12521d4c5790b0a 0x5dc22645b18f96 0x170612f82c28b6f 0x45c1d780350c0d))) (q (q (w 0x17562c483208b87 0xcf61c8833d0ef1 0x24722f3c0db07dd 0x114c22545f58646) (w 0x181618b895e8bff 0x972315c2df0eed 0x1a1e0538669843e 0x25c2352c379096d)) (q (w 0x88414a46ad87ea 0x15d62ba841e8d63 0x13da2d5c5ab0961 0x6b2359c41f0ae6) (w 0xef44b146b5838e 0x1ae647584948d6f 0xe7a3bcc42b09e1 0x20c03b47a3905e))))) (q (q (q (q (w 0x1eb63d684128107 0x13fa3e5c2d30819 0x922405c1f703f6 0x24c08444a18942) (w 0xe841f0810490d3 0xddc05383ac9103 0x23ce1bc89a2918b 0x16d2480c3770759)) (q (w 0xb5c1e847958f2a 0x12e425a43d185a2 0x24f6112829a923b 0x105a4a2c57d0bd5) (w 0x2566248895591d6 0x179a4afc3bb082d 0x17cc20b496186f2 0x258e47584968be7))) (q (q (w 0xe824b3c35d11d2 0x34c087436586ca 0x25ee112829492e3 0x24224ccc0a30221) (w 0x1ae447449a38112 0xd4c24b46b986ba 0x17724d3c87f134b 0x25c31649a98842)) (q (w 0x26ae09481350cd6 0xc6418f89150741 0xba418b83f30d8e 0x20bc1a2834305c2) (w 0x1a2420b85a910ba 0xd4c36943198d96 0x18b41de8319063f 0x1bc05280970d8a)))) (q (q (q (w 0x26ac0438035021a 0x1afc26d86c6821b 0x26b614b86be8633 0x105a4d7c4d70da1) (w 0x105a4d8c2730f2a 0x26ac44649b3863e 0x4cc094864b0cd6 0x74402649ab8232)) (q (w 0xc62028c051136b 0x26b24dbc0e101be 0x75c14e82a3033a 0x16d42b885070582) (w 0x18b432583bd082e 0xd4c088813d0276 0x1b4c0f989ab021a 0x1443078035136e))) (q (q (w 0x6ac49e40518d92 0x26b636886d5021b 0x9c40df801d1129 0xb0402a82e904de) (w 0x143c1a283430586 0x1fdc2da885d0ae2 0x7f44d584170d72 0x1b5c36986c906ba)) (q (w 0x210436586890d86 0x1243078399006a 0x7636080510d46 0x4c408880d30c95) (w 0x9cc36b40518232 0x9c4117814e80ab 0xb0c24a84fb037e 0x21fc01380130582))))))) (q (q (q (q (q (q (w 0x7641a283430ae2 0x21742da85af03ae 0xd4c3fb84170f56 0x7cc36586890d86) (w 0x1b5c36986c11356 0xf2c36b4027806a 0x4444da813d0c5a 0x9c1d983ad00e6)) (q (w 0x9e00e86c5014a 0xdd436a84d30d8d 0x9c36442e986ee 0xecc16f8860804f) (w 0xa6a287c3ad0762 0xba428746b98356 0x183c01a835500a2 0x9c35180a50092))) (q (q (w 0x76364801d0d8a 0x1b12013c42108f9 0x25c052862d077a 0x12d424e86d480a3) (w 0x1e741d084cd0972 0x105c2d485ad105e 0x1b5c369827306a6 0x1b040898119010e)) (q (w 0x1b24028806d00de 0x29436280970c5a 0x7600e89b7022e 0x1461e5827312d5) (w 0x13f2174c78f03ad 0x7b427b49ab8196 0x7b40a749b783d2 0x38c1f949b983d2)))) (q (q (q (w 0xa5c11b829a9377 0x26f6366815c846f 0x12c24dfc0dd052d 0x244a1c5c3930716) (w 0x6ac14b41038206 0xe2e210838a9383 0x3844e1c097022d 0x210e42187b2938b)) (q (w 0x6c60f181b103c9 0x271e1f8807307d9 0x11323c2c08b0f09 0x7433549c982e2) (w 0x223e417888e9397 0x11f423c83390649 0x1df63be8440939b 0x26324e7c85f0685))) (q (q (w 0x11543014945928a 0x1efc221460383e6 0x89435247bf899e 0x27460b881de931b) (w 0x12fa4e9c0c7020d 0x12422f5c22d0bd6 0x164c1a68341065a 0xcb63bd85d90b8e)) (q (w 0x13d24eac83f07dd 0x112c228845302be 0x27661c883ee93af 0xb722a5c54b03b1) (w 0x234a4ecc8d113b2 0xc2417948d3814a 0xdd44edc3b1075a 0x277e1b984b693bb))))) (q (q (q (q (w 0x96a4f0c1b71129 0x6440bb49e382ea 0x18da0bbc44b08a2 0x1ad423b49e5826a) (w 0x29408846b588fa 0x27a6052863493cf 0x91a4f5c2ef05b9 0x7cc49642118422)) (q (w 0x1e3e3c781d4925b 0x27b62b38821048d 0xec41d682ef13b1 0x27be17783ae93b3) (w 0x27c6070806f022d 0x27ce06b840707e1 0x12d24fac1650e81 0xd408b49f780de))) (q (q (w 0x27ee25c882293f3 0x27f623c833908f9 0x25624ffc2e70689 0x27d4364495986a6) (w 0x28061ab861a93eb 0x273e1a989cf082d 0x184a501c0930741 0x49e37b866f024e)) (q (w 0x2422502c08910e9 0xd4c1a14a078126 0x1406280858e9413 0x19ba505c2e708e2) (w 0x16c43bb4a0d808e 0x11f423c831708fe 0x128c21f45b186a6 0xb9c417877b073e)))) (q (q (q (w 0x283e071829a887f 0x19f2508c0e11091 0x19ec0ae4a1385ce 0x285e1588846942b) (w 0x57250cc1a502b9 0x37c08b4a1b8df6 0x1eb42664a1d812e 0x28863f882f0943f)) (q (w 0x1bca511c42108a1 0x1132512c6fd05ce 0x8ec1494a278842 0x64c0c681de9453) (w 0x28b63bd84409457 0xc9a517c2b10a65 0x1d4518c3f311a2 0x28d617387a29467))) (q (q (w 0x69c51bc48708f1 0x69445f82969473 0x28a611a8a28917f 0x189a51dc353082d) (w 0x18da51ec6650796 0x193251fc73b0796 0xd0a520c6e107f6 0xc741a14a4390ba)) (q (w 0x29161bb89da863b 0xa5a4f3c0df13cd 0x1b414a4a4781c6 0x292e15682929493) (w 0x243a4e6c1ab1399 0x1d414a4a4d877a 0x52527c0e507e6 0x124a004c3030012)))))) (q (q (q (q (q (w 0xc0e0f9801588aa 0xd02528c0190171 0x26fa41cc39f1072 0x134c33a49bf8566) (w 0xc442324a538d06 0xc243d34a558332 0x11942db43118622 0x19d252bc151034e)) (q (w 0x1fc417884db13b2 0x19ec50a81ad02e2 0x295a52cc66d0842 0x5440d385b70616) (w 0x88c038806d14b2 0x8942108075043a 0xb441bc895094b3 0x296425b837705e2))) (q (q (w 0xc9252cc42108e6 0x204c0ec4a5b86f2 0x296c26f84b094bb 0x108452c89fd08f2) (w 0x251c210836a94b3 0xbc452c898b0cf6 0x296e10b898e928f 0x18a42ddc3c10b75)) (q (w 0xd8403780690176 0x19ac35a8225096e 0x28540c6817302e2 0x11f44c581c70986) (w 0x19cc2d584b90842 0xc24177830d0fe2 0x10843428a59128e 0x16ae26185aa928f)))) (q (q (q (w 0x6440e38a59942a 0x251c3d3842108a2 0x16ae21085aa94bf 0x1192530c22302ed) (w 0x12dc1bc8a5f1312 0x16ac50a81a714c2 0x1e9c21084510322 0x7440bb45ab928e)) (q (w 0x262626d867482ef 0x11440c8848714b1 0x16ac23c89470f4e 0xf0431741918842) (w 0xf0431c45ab8dde 0xef43a449478776 0x18d252cc9470c8a 0x18a252fc71d0796))) (q (q (w 0xb9c2214a618796 0x1caa532c77b14c7 0x952533ca5914be 0x29ae12d8a6980da) (w 0x19da0c8c1910d05 0x182e3f9860b026e 0x20423f9c0470211 0x49a408c2a30266)) (q (w 0x251c52f41278c16 0x260c180088c17 0x1420c1c49f0bd5 0x1b940ae4051826a) (w 0x251e17887a68bd7 0x182252fc01302d1 0x34c4cc4a6d86aa 0x28c111825c94df))))) (q (q (q (q (w 0x133c53285f094e3 0x193a539c45514cb 0x1fc42324a75825a 0xc5c5044a77889a) (w 0x28c077899894f3 0x1dec173887294f7 0x29fe04e811094fb 0x5a2540c1ad08f1)) (q (w 0x173423041698a6e 0x2a0e16f844e8b9b 0x1daa172c2e51229 0x57248ac75f08aa) (w 0x28842284a858eba 0x3be05180ee9443 0xeb23d6c7ad099d 0x1ac14a4a87871e))) (q (q (w 0x2a2e05082569513 0x572546c43302b9 0x14ac2b14a8f842a 0x158e22a84ca8a57) (w 0x12c2548c1ab0a65 0x30c27e4a9386e6 0x2a5e4068926952b 0xa6a54cc0dd07e1)) (q (w 0xc244664a9b80d6 0x28ea466c3ad0762 0xb9c1d24a9d901a 0x5a62948168953f) (w 0x952550c0a704ad 0xb9c2224aa382ea 0x26561738994888b 0x9b41e0808d09e9)))) (q (q (q (w 0x28a45158a8c954b 0x2aa61568294954f 0x5724f4c39913d1 0x1e1c0ec4aab8ea2) (w 0x33c06286548f0f 0x135426886e8955b 0x24c0448634955f 0x81e0b282069563)) (q (w 0x191a559c0870759 0x1b12064c0c9019e 0x2ac6558862d0116 0x2ad60b280890c79) (w 0x57255bc3cb0821 0x1d340ae4ab98e7e 0x75c40983428e9b 0x1b5c0b287649027))) (q (q (w 0x234446683ee9577 0x11c3dc4abd86e6 0x11c1a34abf924e 0x2b0e049824a9583) (w 0xfb2562c07113bd 0x107a563c4b109c2 0x253c3da834d12da 0x16443e1879d0682)) (q (w 0x1c742b0855f05ce 0xc5c0ce8ac50516 0x1cb43a18ac708f2 0x1cf438584db09b2) (w 0x12e425b820b0932 0x1d2425884df0182 0x57c535428b8e8a 0x110c12f85250abf))))))))) (q (q (q (q (q (q (q (q (w 0x1d243ce88cb0996 0x158621d87450f12 0xa841608119017d 0x9bc138880b029e) (w 0x1dec2f884cb04be 0x15fc2de841f129e 0x182c1db85650032 0x1a5439e870b0766)) (q (w 0x10ec3c486f70e92 0x130419182dd05ea 0x28041a6856b0e7e 0x1cb42b0858f0682) (w 0xb9c25c874309b6 0x13643a283170e3a 0x124a05fc4d50e8e 0xa7c150880b0eea))) (q (q (w 0x16fc2bd828b0ba2 0xd8420c841f07de 0xd3405f83cd0f82 0x15842c785db0682) (w 0x1d2434a873d062e 0x1e2437b84db0e5a 0x138425c843b0e8a 0x1d1c26c871d05ce)) (q (w 0xb7c24640bf89aa 0x12e43a287490f82 0x106405f837307de 0x1d0c26f84e10fb2) (w 0x1d1c26d872d09b2 0x25a41d98ac509aa 0x1f6405f837307de 0x13543a384df09c2)))) (q (q (q (w 0x13643a184db0e5a 0x1c40368abc817f 0x1cb41b984b50e7e 0x2fc26a874709b6) (w 0x57c0ef86ae8517 0xaf43fd81e703e6 0x253c2e485710aba 0x101c32b82e70546)) (q (w 0xfbc364852508ea 0x1d24038822307e6 0x13643a184db0e5a 0xa2c38e87450dee) (w 0x12d410584b10832 0xde405f84d50e8e 0x136c39684d50e8e 0x2fc11286e0817f))) (q (q (w 0xf3603986b88517 0x7cc0b2877d0579 0x106421183cd0d5e 0x10ec14584b3096a) (w 0x1d243a284550dee 0x138c14e85250d92 0xaf2145c0bf0dc2 0x1abc0f981650f1e)) (q (w 0x1d0c23c819d0356 0xa2c3a3842509a2 0x1b8421d829d09ce 0x1b243a286f7017e) (w 0x126c220428b8a4a 0x1e7446583cd8996 0x7544558492891b 0x1d0c24685450bb6))))) (q (q (q (q (w 0x10ec3a3842509a2 0x1bdc0f9874908aa 0x11e43a145618e8a 0x110423f846d0832) (w 0x156443f87c30926 0x674149820b048e 0x1d2422a80bf0dc2 0x1bdc0f9828b0a4a)) (q (w 0x159636481650e8a 0x1fec22084b911c5 0x1e7440a88cb0996 0x15940ea85450ba3) (w 0x1bdc0f981650ac2 0x1b243a4874508aa 0x3944bd45618a4a 0x135c268872d0e8e))) (q (q (w 0x15843578a910e86 0xa2e05f86e10516 0x1cb43a383791209 0x119c26b84d10846) (w 0x95c0c68ab88ac3 0x1ac15682b104ba 0x1d0c0d586b90a66 0x180a2b0c21f0ac2)) (q (w 0x28da2b2ca670242 0x21f431c460b8352 0x19da3bec25f04e6 0x299c05186030242) (w 0x21f455082570c72 0x10ec3a285610d5e 0x1bdc145877d043e 0x1f0605f86e10e92)))) (q (q (q (w 0x28c05385650ced 0x20d433480990c72 0x1584357877d0f82 0x1d2437b87450516) (w 0x2fe05f86e10876 0xde414d84751209 0x1102145c0e511e6 0x11c33b45618b8a)) (q (w 0x17160f982c08acb 0xafa357c32308f5 0x95a3bec2670242 0x27da3e0c22313ee) (w 0x11c43c47c380da 0x154e2a985ec8fb3 0x80a455c1930405 0x16e02f805b032a))) (q (q (w 0x24b202fc2210969 0x23520cac2671172 0x299c4d8420382ae 0x22e631a871d0e56) (w 0xc0e39383030de5 0xaf246ac273130d 0x15d23cfc4cf0f3e 0x132c24b849b06b2)) (q (w 0x15ac2b6879d10fe 0x15d61e383c3057a 0x6ac20f84d50db9 0x11fc2be84790b7a) (w 0x21fc24b849306b2 0x106438f87070ada 0x29ec33948e38e4a 0x23ce16081190252)))))) (q (q (q (q (q (w 0x15d412f883b11c6 0x1c7c38383c3078e 0x1c9c39584550e3a 0x11544d3856c91c7) (w 0x25b638e872b0e4e 0x1e7c12f883b11e6 0x1cac393845511c6 0x1243f348e38e3a)) (q (w 0x4dc33986170fcf 0x26fa30bc1190252 0xa8435948f38356 0x21f436e46b389aa) (w 0x2a4436e49a78d66 0xb0c138826f0d66 0x238c14e896d0c2e 0x1c94348871f0e3a))) (q (q (w 0x237c33946b38e56 0x292408848e38252 0x1e7a4fbc0d51363 0x46447145758aea) (w 0x1e7c4b682c08f3f 0x1c1c38e85751076 0x1c9c22a843b0e3e 0x132a471c6b30e56)) (q (w 0x2c30047ff8ffe 0x764125841f0042 0x141c2ae848d03aa 0x26940b285e30bb6) (w 0x25b4161879f0d8a 0x10ec34887070e3a 0x1aac395872708aa 0x269c31a400b8d66)))) (q (q (q (w 0x9c441d827304de 0x1c7c471800b04be 0x1052005c72b0d22 0x15fc246c3590b4a) (w 0x15f2300c3c3078e 0x126c20f85bd091a 0x133c26583c3078e 0x15bc3ce887f101a)) (q (w 0x115415f856b0ada 0x11e42738532891b 0xa7c246449b8356 0x107c2df84ff04de) (w 0x185c24d86dd09aa 0x7dc0fd86ab0e3a 0x1c7c383800b03e6 0x1c9439584190d22))) (q (q (w 0x133a005c6f30e4e 0x17b2246c2c3081e 0x8cc2dec4bf1016 0xafc26784cb0786) (w 0x19cc4fb86528d67 0xa7408c81290266 0x2412471c2bd0586 0x97c41d87d700de)) (q (w 0x124c28188e292db 0x15c43ce86b28a07 0x185c49a85e30bb6 0x25b428181f30d56) (w 0x1bcc26c84690dba 0x1a4438f84550e3a 0x106c394872b0832 0x212c339400b8016))))) (q (q (q (q (w 0x18d408c81290837 0x1c9a234c8d5057e 0x840d1400b8016 0x7540ce85b08043) (w 0x1e7e30b879e8b63 0x860ea802103b1 0x1b1249bc3c7126d 0x106c31a49a594de)) (q (w 0x106e08c81350252 0x269633989a50ca5 0x7540eb800d02d9 0x269e53489e282db) (w 0x200c0ba8a770332 0x2c3918419146f 0x13fc0da854e9493 0x1fec105820d131e))) (q (q (w 0x1174226815f02e2 0x13542ba872908a6 0x1064348871f0e0e 0x1b1439587270e46) (w 0x2084005841d0b7e 0x292441d82c30ace 0x12fa0dac71d0c2e 0x132c0af83c30422)) (q (w 0x5f422e8a77099e 0x6d4150829f09fe 0x159c2b588210f3a 0x1064348871f0586) (w 0x185c39587270e46 0x292441d86c50e3a 0x10742c085e90b7e 0x440b541b58016)))) (q (q (q (w 0x20843fd82490423 0xa7c10682bf0ace 0x14ec0da81fb1016 0x1a4438f841d0b7e) (w 0x74439587270016 0x20ec362871d0c2e 0x6d636e84d91492 0x112c0af82df0b61)) (q (w 0x2c3918419089a 0x1dd2225c7270e3a 0x67c27f45818372 0x9bc134827102da) (w 0x1eac22584530aea 0x1c74348871f0e0e 0x1aac0f986dd0e56 0x14ec3928727036a))) (q (q (w 0x16c6005841d0b7e 0x4a409982691349 0x159c16082bd0232 0x7cc395871d0b62) (w 0x16c639381b50d56 0x159c2ec848d092d 0x7542a287ab0f3a 0x117453b815f0502)) (q (w 0xa7c27f817d04e2 0x10742df85b10542 0x1c8c20c86910e3e 0x1b74395871d0016) (w 0x1c9c0da86ab03e6 0x126a0dac6dd09b2 0x114c22545b18832 0x1c7438f87070aea))))))) (q (q (q (q (q (q (w 0x16c435587ab0e56 0x112e39381b50e4a 0x13fc0af817d14ed 0x11322bac5410042) (w 0x15d40af8233112e 0x752010c5410042 0x6fc0db85031302 0x15ac3ce844b0042)) (q (w 0x1064348871f0586 0x106c13e872b0e46 0x2c20e85bf0e3a 0x6d439285b10d56) (w 0x18d2005c7ab0e4e 0x20ec010c27310fa 0x6d4395800b04be 0x10761a987f68017))) (q (q (w 0x106c39587270016 0x1aaa005c71d036a 0x1c9400581f30936 0x2e0da87270832) (w 0x112e394898d0e35 0x6d420c84d109ae 0x4cc4d2400b8016 0x13fa0dac1190252)) (q (w 0x19ca24dc26b04c6 0x6645354503808e 0x1bca2a0c44d14ee 0xf0c200400b8016) (w 0x249c20b82a30666 0x15c440682e30582 0x21742f185e10eee 0x136c1a987f7092e)))) (q (q (q (w 0x11dc0d583170dba 0x1c7c383847f08f2 0x15d638e861708aa 0x11042afc25f0abd) (w 0x17642b8877b0586 0x2c2ba84930bc6 0x1c7430b872b08aa 0x1e822d8ca370e46)) (q (w 0x25b449088e30972 0x136426886dd0e52 0x115438e85b10e4a 0x1bcc3958a370e46) (w 0x1ddc10d84968b63 0xc5c2ba872306a6 0x159c42e847f08ee 0x185c161856d10fe))) (q (q (w 0x21fc49187250e3a 0x1c7430b82c30ada 0x135c22586dc8437 0x86c26c844b89a2) (w 0x1bcc2d8872b1076 0x8612f80208437 0x150424b843d0e45 0x7540af83530eee)) (q (w 0x11e423b819d062e 0x153a21ec85d0f56 0x1c8c10b854102e6 0x121c26f83030966) (w 0x1354394843d08fe 0x1c72181c72b0e3a 0x248a21ec6ab087a 0x21fc21e854188fe))))) (q (q (q (q (w 0x90c0da82c10ada 0x29dc39145758e3a 0x7540a8815f02ca 0x1aac23c819d035a) (w 0x16c63158450835b 0x7540af81650e46 0x11e423b819d062e 0x150442e87ab0e3a)) (q (w 0xaf42a0c56d10fe 0x1bcc2ba86c51076 0x15d610d86ab0e3a 0x21c04e81050ce5) (w 0x97c139825b0c6a 0x178c0af85710fbe 0xa0c140830303aa 0x6d43d5851f0e56))) (q (q (w 0x238a181c71d0486 0x862f185710042 0x10f6395871d087a 0x11fc01089230e39) (w 0x1aac18186dd087a 0xb72010c72b0e3a 0x5941b787230fe2 0x1ca43fd84b102be)) (q (w 0x9fc24284df0e36 0x1b740d684db09aa 0x6b639586ab0e42 0x20ec0d6854111c5) (w 0x20842ba80210d8a 0x86c35586f30f56 0x6d420e40218e3a 0x1cac38e8243035b)))) (q (q (q (w 0x10f606988488607 0x4d433986530c6a 0x1f7c08c81290266 0x842b383031076) (w 0x1c7410d86ab0de6 0x21c47240218e4a 0x19cc0ea810502be 0xa4c3f580c1033a)) (q (w 0x248411084e3052a 0x136426886dd0e52 0x5b2181c7ab0a3e 0xc0a2a0c4f70a6a) (w 0x1c743558243036a 0x7540af85b08607 0x1aac491846b08da 0x1b74471856d10fe))) (q (q (w 0x11022bac71d09b2 0x16c6391845502ca 0xc0c362883b0aea 0x2c3d5885d0ef6) (w 0x1cac10d86ab0de6 0x6b438e421b8042 0x136436e41ad8e56 0x6b413488e30607)) (q (w 0x1cac010821b0ace 0x5a2010c6f30e3a 0xb0413782710542 0x125c2f185710586) (w 0x253c220801306a6 0x1ca4210872308aa 0x2c348871f09aa 0xa4a009c6ab0c2e)))))) (q (q (q (q (q (w 0x139c2438197151e 0xc5c16f885710d6 0xd41a98a09068a 0x1c840ba886d03be) (w 0xd8a0b4c1ab0e3a 0x1104158815f154e 0x1c8c21284550fba 0x4c36e81ab02d2)) (q (w 0x2c121871d0e56 0x1aac392877b10ba 0x125c22a87228027 0x1ca40b4c3530842) (w 0xc5c4bf41ad89aa 0x11fc42288570aee 0x10541ff83fd08b6 0xd4c3298497092a))) (q (q (w 0x134c21d871b11e6 0x1c7c3838729084a 0x1c7439581ad0dba 0x15bc43f880d02d2) (w 0x20ec30b82c30ada 0x1aac009871d0e56 0x1c9442e80210de6 0x5a621085b08027)) (q (w 0x14ec2e9858102d9 0xf0c199857f0afa 0x105c20a845d08b6 0x21fc4068497092a) (w 0xb0a0d6c56d0ade 0xd4c45c81ad133e 0x109426a843b0dba 0x1cac38f87070e52)))) (q (q (q (w 0x6b638e8243036a 0x75c12d809d0a05 0xb04161828104be 0x22e424b85e30ae2) (w 0x1c7412181b506a6 0x180c04c8a668437 0x1b74472836304be 0x1154220815f0436)) (q (w 0x6d40d684210e46 0x1dec3d5800b0486 0x6b6395871d0e4a 0x75400682ed0751) (w 0x1dd40df81b9113e 0x15f442285d30aee 0x105422d83c30666 0x1c1c24b8495082e))) (q (q (w 0x10ec42e87ab0e3e 0x21fc40683530836 0x1b74471856d0ade 0x1ca421284d509a6) (w 0x20ec0b4872b0e3a 0x4c39581ad0d8a 0x1dec01086f30016 0x285c2a740138e4a)) (q (w 0x22e20b4c27504ee 0x5d41b1816906a6 0x106c0108423084e 0x5b20b4c71d0de6) (w 0x117422d83c30f92 0x125c20b848108da 0x15bc43f880d092a 0x267c471416d8ada))))) (q (q (q (q (w 0x1c7c38388b902da 0x106c39584230876 0x136436e82430e3a 0x5a4355835308ce) (w 0x1b7401084670f56 0x1c74379801309b2 0x6b61bc88bc82db 0x11ac22d83c31309)) (q (w 0x125424b84170902 0x108c21d871f0e0e 0x1cac38e835308ce 0x15b42b7887f101a) (w 0x106c0b6883b0586 0x1bcc38e84d90dba 0x4e010801310ba 0x14b20b6c06b0b65))) (q (q (w 0x9c43cf82c10542 0xd64246883b04de 0x1c8c22a84970926 0x1c7c26a87290842) (w 0x159c01086f30d22 0x1c7400985f10bb2 0x10720dac7250e56 0x1cac0da86dd0836)) (q (w 0x6d600986f30e3a 0x8840b6421b8606 0x97c41d87d702d2 0x1bcc38e821b11c6) (w 0x119c21380130ace 0x44a009c021036a 0x297c22040218092 0x253a0b4c455129e)))) (q (q (q (w 0x1f420b6c00b05c6 0x69c42c41b58666 0x263c259854f09be 0x57c0b887fb0416) (w 0x6d42488453089a 0x105420b83c3078e 0x15bc410887f101a 0x1c7c38385670ada)) (q (w 0x86e38e86170e4a 0x194c171c40712c1 0xd4c10d82bf0546 0x136c26a871b0e52) (w 0x7dc51b86c51076 0x1aac38e86170e56 0x86e00986f303e6 0x1802181c3c30369))) (q (q (w 0x20340b484cf0a76 0x15bc3bd879d10fe 0x11542b3856b0ada 0x1dec29a81688837) (w 0x1acc14f85f109ee 0x7cc0fb841b057e 0x105a20dc45503f6 0x20342ec841d8c02)) (q (w 0x14d40b485c70ef6 0x106c137880b09ee 0x5a60fd81f303ee 0x133c24883030829) (w 0x1e7443f880d02da 0x15ac2b6856f0ef6 0x115438f87070ace 0x21fc406841c82db)))))))) (q (q (q (q (q (q (q (w 0xa7c2fb85f91016 0x9a40b682bf0d66 0x115426a835302d2 0x1c7c383821b0e46) (w 0x1cac0fb800b0d22 0x7cc355871d0c2e 0x1ca210dc6f30026 0x106e210830389aa)) (q (w 0x1cac0fb835302d9 0x4c0f986ab0c2e 0x86c20d87230de6 0x28ea20ec7250e3a) (w 0x202c43f880d0c02 0x1acc14f85f70bf2 0x1c7c383841d057e 0x7cc35586170d22))) (q (q (w 0x1cac22a86f30026 0x86c20d872309aa 0x5a220ec7250e3a 0x135420e826906a6) (w 0x1c1c10d841b0e46 0x1c9400586910e3e 0x1aac38e86170e56 0x2e379801303e6)) (q (w 0x1c8c41d816d08d1 0x153c0b8816f06a6 0x77c14e82b1055a 0x2c36e81ab0a66) (w 0x79c395871d0c2e 0x4c0f986ab03ee 0x1364005c7250de6 0x5a6005844b0027)))) (q (q (q (w 0xde407289790359 0x1b7426b871b044a 0x119c0b484270026 0xfca005c7270016) (w 0x32c279401388ea 0x5a60af824c8197 0x24a20b6c03503c5 0x23c279421b8a3e)) (q (w 0x10761a987b28837 0x1c92225c53509ed 0x2a5c2b7446989b2 0x12361a987ae8903) (w 0x12fa281c3c70821 0xec27d45358bd2 0x67c0ea453b8082 0x160655886728aeb))) (q (q (w 0x28822d8c7e303ad 0x5d44d345d38842 0x17de2108a5a8bd3 0x29aa300c2230d49) (w 0x9a4325461782de 0x15462a882128c57 0x1dba31ac7b9082d 0x146c0684691924e)) (q (w 0x1f8c0ed40d1800a 0xb241d2451b8212 0x78c01546a5858a 0xd40af81d30d57) (w 0x51c2a846b383ce 0x24c498894a8aa3 0xaa629582a88d8b 0x229a295c3d711fd))))) (q (q (q (q (w 0x10c068471f85ce 0xd3c4894721807a 0x5a23bac2e10772 0x18823cfc521102a) (w 0x240a3dcc35506a6 0x155412447c9818e 0x99c04688ba8aab 0x1f5e0ff81e08fa3)) (q (w 0x11c0ed47e3834a 0x2126023866a9077 0x1563e280550c59 0x21ae3e288c70c61) (w 0x18a244bc15f1505 0x22e61cc8ab1011a 0x78a463c08b0fe5 0x1da2471c20102de))) (q (q (w 0x16a2481c4d309ae 0xa9c0a74929945a 0x1f7c160827104de 0x8b42a8493183e6) (w 0x1f261fd87c892db 0x1d0a43bc8770eb1 0x1d640ae497989ae 0x260601c862292ff)) (q (w 0x265a4c2c3fb10a1 0x13443b6447388e6 0x265e0f98922931b 0x184a4cfc3530e01) (w 0x13443a849a58072 0x249c4758934934f 0x285e0f98a0c91d7 0x258e1a98963124d)))) (q (q (q (w 0x28b6493880f0fbd 0x8bc0db81810551 0x296e2ca88e09493 0x297e39b84d30ed9) (w 0x29a61ff83fd0afd 0x29ae38484d70e25 0xafc2bf82a509fd 0x2a5e27e8a689507)) (q (w 0x27fa221c7870885 0x13223c3c16514ba 0x96a218c431085a 0x764161815f04be) (w 0x1c6c04986c684b7 0x20964128ac294bb 0x2202295c3dd0a55 0x16d42d48527105e))) (q (q (w 0x220429584129103 0x1cd426887388a57 0xb407e47359206 0x240e06786be9103) (w 0x3ea440c2b71101 0x932562c085056a 0x134434145578aae 0x4cc09b8608958f)) (q (w 0xd3e1a785029593 0x2652281c88b0ff5 0x298a445c85d105e 0xeec2674a6382ca) (w 0x135c39b4acb84d2 0x15cc4db4acd8ece 0x120624082c08ae7 0x1cea315c62b0cc9)))))) (q (q (q (q (q (w 0x9a45424acf84d2 0xad42f54ad1937a 0x1c2440e4ad3856e 0x207256ac72f0d26) (w 0x207634e87530e2a 0xe8a56bc18f0179 0x193a172c3a105ca 0xfec3274ad9823e)) (q (w 0x2b7626a86d895b7 0x2aaa56fc1c302b9 0x1da2570c5eb09b2 0x2b8e55786ed09b2) (w 0x2b9639484d10e49 0x1b9c37585630ddd 0xfec40b89d295cf 0x1bbc26c876a902f))) (q (q (w 0x19fc26c866c93a7 0x1dac26b873a95d3 0x1afc26c86d095d7 0x1bac0d0876695db) (w 0x2bbe023866c8343 0x205a578c4d50d05 0x26243364af386a6 0x67423f87da9313)) (q (w 0x134c26d86ec8fb7 0x4a4091863095eb 0x1b7c26a873895ef 0x4d43144af995ea) (w 0x136c3174afb8252 0x134c3214afd8c6e 0xef42954aff8c6e 0xad450d452b8116)))) (q (q (q (w 0x2c060458722856b 0x245a581c75502b9 0x1d82463c8c706a6 0x231c3c2891785ce) (w 0x11c57948c7808e 0x2b1e563867e95e7 0x1bba582c73102b9 0x18740ae4b078796)) (q (w 0x2c2622a86fc8c3b 0x1e42583cb070c5d 0x2c2e209841506a6 0x2c36320812d0cc1) (w 0x1baa587c0d5052d 0x1e12588c76709b2 0x48c4634b1385ce 0x11c58948c7877a))) (q (q (w 0x1b9c26c875e9627 0x2c1426d85ea962b 0x112622483b0962f 0x1db216bc2d707a5) (w 0xd543114b1986a6 0x2c7602389ce9637 0x18d602383530c69 0x290e2d483551485)) (q (w 0x1cca234c4690db9 0x199258fc65d0f92 0x2bce3b7873b15e6 0xf4a47ec8fd0dd5) (w 0x2c861d683b10612 0x1312520ca410dbd 0x1a0245bc8b7150e 0x10fc2d44a8786a6))))) (q (q (q (q (w 0x1b7a21fc353082e 0x7d44b34b23818e 0x200640081d692cf 0x1c9a592c65b02b9) (w 0x2662593c641077a 0xe43124b2981c2 0x27a604f89e89657 0x22e221ec1390879)) (q (w 0xacc56948b98486 0x2a260368a8895a7 0x1732145c2250515 0x10bc0da45cd885a) (w 0x25162188944836b 0x1f22596c4210961 0x47c40b47c9823e 0x2cbe1aa8342902f))) (q (q (w 0x184205fc0bf0e81 0x2cce3118b3189aa 0x190c59ac4d50c5d 0x18fc26c862e966f) (w 0x184426d86189673 0x2cf6269872c9677 0x1d1a59fc5ab0db9 0x46c48d4b3d967a)) (q (w 0x1a9635287068237 0x2d0639283c10c7d 0x1b8242ac16f10a9 0x1b8236ec6dd0776) (w 0xfb23d6c6ef0f5a 0x136c3994b4386e6 0xeec55c4b458dce 0x19b25a3c54f150a)))) (q (q (q (w 0x13544bf4af195e2 0x13543a345eb8bd6 0x13543754b498dc2 0x1c9c1dd87449697) (w 0x13543774b4d8ede 0x1b725a8c771169f 0x2d245a883bb0606 0x2d4e36e86ee8607)) (q (w 0x2cfc4e984d91681 0x2d5626c8742967f 0x2af439d4b578dc2 0x2a8610f8aa096b3) (w 0x253a5adc3530be5 0x13643704b5d85be 0x12d41c98b2096bf 0xddc4628223014e))) (q (q (w 0x2d8605388529643 0x19ba5b1c2730c05 0x5e25b2caf715f6 0x3c402e4179831e) (w 0x285c0ed405d80c2 0x37c4cc40f183aa 0x18ba50bc11916ca 0x23925b3c6d9026a)) (q (w 0x12325b4c22111b6 0x4ec4cc4b6b84e6 0x87c05388dc96db 0x2dc654e856e96df) (w 0x26443e88350cd1 0x2dce09e884a906b 0xa5414e8b710581 0x2dde08c884a96eb))))))) (q (q (q (q (q (q (w 0x9725bcc049123d 0x236c3344b7b80ea 0x1240a048db843e 0x285e5bb8a1696fb) (w 0x2dde54484e30f85 0x1bca5bfc4d30de9 0x28c33780a7118e 0x1bca463c02b0c62)) (q (w 0x2da43818b6f087e 0xf2c37e8455118e 0xacc4d8443f8c62 0x2d9432788c781be) (w 0x18c421f8119025a 0x2dfe5bf8702887f 0x10fa5c0c2b31341 0x11fc278443f906a))) (q (q (w 0x7cc10f8b749707 0x18da5bac02b087e 0x1f2631486270f92 0x9cc3018b1f0cf9) (w 0x2c0433e47c98f92 0x1f2457f82730c06 0x39406c80df16d2 0xac5ba8b6f00d6)) (q (w 0x2dbc53347c9887e 0x231c31347c98f92 0x464099813516ca 0x227a21fc43f0f92) (w 0xa543e4c19d053a 0xb9c4954b018536 0x10fe41a843e963f 0xfba4d3c9a70eb1)))) (q (q (q (w 0x1441fa87e10b4e 0x1e3e3c782c096eb 0xacc5ba88350c81 0x10fc38089a1053a) (w 0x3945b48a5e96eb 0x10fe21f8b7500d6 0x1b6452fc4db0de9 0x25564aa849696eb)) (q (w 0x2e1622a81f306a6 0x21425c3c4d50e05 0x2e261fa840710de 0x1bfa5c5c3171639) (w 0x255c3814b8d89b2 0x18c43d7825f09aa 0x45c026813d06a6 0x2e3e36c89990146))) (q (q (w 0x2c31880a110a5 0x214e1d983bb0796 0x13541f983790e05 0x214c50689cf062e) (w 0xac5c784db0dea 0xad407d48538db2 0x5c00c84091102 0xadc07b42b58df6)) (q (w 0x9d413b815d005a 0x193c04082b5016e 0x49c3378099023e 0x214c08c899916ca) (w 0xad621f86fb0dfa 0x53c283853b03b1 0x104c42882a70b6a 0x1b6c3718a410c9a))))) (q (q (q (q (w 0x4fc05b48538d16 0x67c56a4a418102 0xa8c450878f07fa 0x290442984db0caa) (w 0x26412c815f02f2 0x2be459d8afd0446 0xaa0bcc02b1312 0x231457c419f970a)) (q (w 0xecc1dd800b16c2 0x2314005419f833e 0xfbc5c483b30776 0x1354399876306f2) (w 0x10fc0cf86e709b6 0x67e01582b503e6 0x2bc212cc9991311 0x266412c885385c6))) (q (q (w 0x4a44cc864704b3 0xad40cf81190266 0xeb4005419f887e 0x2d6a15ac3b30776) (w 0x135438184b50972 0x1c40358073056a 0x2b5637e84550db2 0x36c56ccad90cdd)) (q (w 0x1b6456a8a5f01c2 0x9bc077817894bf 0xd6c12f827304e2 0x259c4aa860306b2) (w 0x1ac0398455056a 0x3be01581f3168a 0x3844e38b8b0cf9 0xac0f98b851712)))) (q (q (q (w 0x1ac03982b482f3 0x67c52f80ef02f2 0x36c32340ef887e 0x4cc09488df1312) (w 0x67c52f80ef0232 0x28d42d440ef887e 0x67e27083ee82f3 0x88c4b3c379096a)) (q (w 0x135439b876d14bf 0x208a56ac6eb09b6 0x198425c82a30f8e 0x1cdc3b680db096a) (w 0x1cc15a84db09aa 0x1c0456a807100d6 0x10fe077843f0dd6 0x4a43308a6f0d01))) (q (q (w 0x10fc3e3c1190266 0x2bf2077c0ef0e02 0x87c14d443f96d6 0x5bc0ae4b5b8356) (w 0x248403784390cd2 0x13443814b6b920a 0x13443214b898dfe 0xfd40288b8b8c7e)) (q (w 0x2e3e04c806f117a 0x2e3c129825f12b5 0x5bc5c483bb043e 0x1cd457289a702ba) (w 0x108c14e82b116d6 0x87c5ad89a11552 0x10fe04c843e971f 0x95c0af825f14c9)))))) (q (q (q (q (w 0x88c5ba843f04ba 0x10fe1dd845515f2 0x1b6426a8a5f0e05 0x108c3008ae294cb) (w 0x16a442e84709723 0xc5c1fa84131727 0x2e5603a83f307de 0xb9c4ac86051255)) (q (w 0x259c302c42506a6 0xeec21f8b91172a 0x10fe22a8b8f0016 0x5bc0ae8b6b134d) (w 0x19a455484230562 0x29c10f8b5b1342 0x29c5228af892cf 0x2e3e053896713ba))) (q (q (w 0xac42688b6b0ec5 0x268455484230ebe 0x1d8a5c8c21f16b6 0x1b9c5a284d514be) (w 0x3bc5c7843f1722 0x297e56d86f4887f 0x5740b78a2b04a5 0x11e415682b1086e)) (q (w 0x109439a81ab0a66 0x6ac271853284a7 0x94c482805f0846 0x1cc035807101ca) (w 0x97c20c879284a7 0x95c25b84b902be 0x2a3c9c4b504ba 0x1e4c4ed8ae30c0a)))) (q (q (q (w 0x24fa302c2b508aa 0x21bc25a82570972 0x2d1426a80db0ec6 0xad430286fd0dce) (w 0x1c4035807304a6 0x191a21fc0ef087e 0x181656c81330252 0x19f2437c40707dd)) (q (w 0x181249fc6fd0252 0x11543c94ad981b2 0x3843c9caf9168a 0x2664038806b00e6) (w 0x2dd250bc119142e 0x2e0412c812914ca 0x2dd212cc6050232 0x36c3c94a658252))) (q (q (w 0x2b64038806b00e6 0x10fc50b860504b2 0x1e4e26d873684b3 0x2dac4c64a178dd6) (w 0xab415884230ece 0x3bc56a89a116b6 0xeb45a64ad584b2 0xb9c3bf4ad98766)) (w 0xeff 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(4,1188999232510689289),(5,1753174),(9,8670992152169519866010),(10,13577348635934797389872),(13,954875282531164297),(14,12215115830),(16,788217906391629969),(19,1094503917571096746),(21,1425454),(40,4464548965583463874585),(42,100065759207481),(45,62870562861605474578579596),(46,62871116281940435107168392),(47,1099011913835569335),(50,7969822190145161584776),(65,7859258829188887683222),(95,1884256),(100,711654509138894875),(101,117570471193471488694116358),(104,222849156487367541195838406662),(119,1035928531287089249),(120,11142545051387255144486),(129,1967611635298214628990811881299983),(134,1094503914618085530),(141,10551803339584254976022),(147,10604380193),(167,14905419600110310195234),(180,1396207697397170198),(181,10847144907794660253702),(182,96768768655375),(187,1040455772025569327),(188,1589827299216908370),(193,222109201236019),(194,133605830910133),(200,1058472916629209118),(202,279794095952431733781381193750),(207,134704872964250),(208,1053944574902657067),(209,10994736881380184383498),(214,133605428519099),(216,1053944579131490446),(218,32947139713123221101887532),(222,29319845686869884500394006),(247,13577348635934796931113),(257,12416557208),(258,11879694480),(259,31435871654542306642878486),(264,10847144907794660253719),(265,1378164162030895155),(269,1292595221972615200),(280,128657021952174),(283,102816485294234),(297,1035930730914767003),(300,1035928527730253921),(301,6491118844266153468700924303376398),(316,12416630957),(325,1094503916765667511),(340,247606446115881701997610811420),(346,945838393240854617),(359,14794739153262386675778),(363,119310770569368),(369,16309248157),(370,465523393786755840861655188370248951742470),(372,1445681871819456526),(374,12027736550504451858438),(385,133055269781593),(387,118211527385238),(392,1094503917571219657),(396,119859251167286),(398,1504261105521393678),(399,100062068351030),(400,12175328519691929477130),(406,1616854395612930118),(410,100957518042724789337210903),(414,125359158403281),(423,1585333595798208585),(433,1094477526137757862),(434,12618090910408166268950),(435,1522279352254496851),(437,133605831139541),(453,1094503917571219669),(459,2941263),(468,55497419007053436558229601451265015874),(486,931039112868091513011654033446),(488,14564376781),(499,120960977658043),(500,134706416484531),(512,247616118703174372530829410332),(516,125359158263965),(525,117570471175457090184601610),(526,12987016787981637263391),(527,194621209395299),(529,15705358563),(530,16242229475),(531,16242262243),(533,16443400371),(536,206716307021912),(542,10671595673),(543,8486326499166240120864),(545,31435871654537908059422734),(546,1612345298024849446),(548,8523418197380820164758),(549,10884029392041627942946),(555,11437508310082001494038),(559,2271889873848535090615370251567138),(560,13282196222757367775272),(562,15638003880),(564,128657223270486),(568,12322934004627232448586),(569,15906463915),(576,34155733486830477711376416),(577,103915862737067),(581,130307833036972),(582,36574175471427282584993817),(589,123617129618052973334986786),(592,93696068076206599713513494),(598,526953045662466088),(607,1675403390463148084),(610,134706416484532),(611,7464798280505647068122456495882272),(622,1837531327244222522),(629,8966180598543021744346),(633,1751936541212622854),(634,36573843362457421347078166),(635,14315123789751604543522),(636,282280554242613596177798856738),(637,1823994135250550790),(638,1842008533760032774),(639,15089887040847405711394),(640,1508763056686546982),(641,767579650770084912868771586086),(642,3514655),(643,3547439),(644,750248187656341085507639566350),(645,3350793),(646,3481873),(647,64987511112390551940628494),(648,3318037),(649,3350805),(651,3514649),(652,3547417),(653,14206428078128464511811598),(654,3416349),(655,3383583),(658,12214599737),(659,3547423),(660,14499591230488700059682),(661,3579078225696647274521),(662,269902968788123804504984715298),(663,14499591248083033849922),(664,1783488131715776570),(665,12617998506),(666,1801504180029521972),(669,14942159963120948469775),(670,3186987),(672,411078048925814595148352666896638757109794),(673,10551974489564368805902),(675,3481903),(677,34155991687194967395319822),(678,3186995),(679,963869287847886934),(680,34456821090472030252384262),(681,3055923),(682,1589801458478759958),(683,16624574905800796888285198),(686,3547447),(687,12281389095),(688,1400676665629884454),(689,13872496542763753201720),(690,86867861430287),(696,3547457),(697,107295856132375647535620130),(698,11142099159290017587238),(699,3187015),(700,100957481266341228285886534),(701,3252579),(702,14942313105852063088706),(703,15052993570294320398402),(704,7896026205551489368087),(706,3187019),(709,3318099),(710,1288047087694594065),(712,3481935),(713,3514703),(715,11806208973589243494429),(717,29319845722928921377816598),(718,3449175),(720,133605831098555),(722,500915750973232424705161973518060919259202),(723,126457998663854),(725,837753099548024890),(728,1292559484488859662),(729,1053945129088696474),(731,8560329705972183711912),(732,34156139261156903793066016),(733,4464634531228745654297),(734,2373324208112046637570627813646370),(736,1441253589946597408),(737,100953275899622720009322576),(738,11806425149670160719904),(742,297137347494716228791800496162),(743,1094495670428696791),(744,8539496118570289373311757392994342),(745,1094503917571195046),(746,15053020595190619529226),(747,86441553801710807428620317),(750,1040456873416392902),(751,2951812335760220307470),(754,3383667),(755,120960977617053),(756,127005942538415),(757,1089973376486047912),(759,2730433392477196206094),(761,36574286156395326617550880),(762,129207784661197),(763,1094503917570941109),(766,846779546229530781),(767,127008761233513),(768,133605831172279),(769,299615645461891771489036132384),(770,86871888371745),(771,183631797157902),(773,129207784399021),(774,95667176218673),(779,101167352111273),(782,810742502202146832),(789,819740898450939932),(794,34155733468806181718056982),(820,102816619479190),(835,118210050842790),(840,1585333046042394656),(850,188030850195478),(853,96768164479022),(854,120410079993883),(855,1062978719374221482),(856,1094478076094898330),(857,3288653839),(858,1058470170803519662),(859,12618009843415447429145),(860,1058448728716075162),(866,26296202859679909463449626),(878,963872582959571002),(911,13208332681419566800943),(912,222849156487367542845173096463),(922,16242262234),(934,1035926881885814886),(953,1094495120471548102),(954,436896997509955606),(955,1504264404458881094),(956,1062970472500002995),(957,3383655),(958,11806208974138932191257),(959,1445712111812141094),(960,2629919),(961,1445673074652561430),(962,26599578080260235488075790),(963,31133049948863736691679246),(964,126451421356128),(965,126454038577241),(966,69518842983037269615321177),(967,19647258394225192691089440),(968,10201464921),(969,14630649915),(970,1589806406348177440),(971,2941215),(972,1292568830941724704),(973,103366643826715),(974,3449209),(975,1292624905967648790),(976,1445722008624889912),(977,1860035030454779974),(978,837722313356206107),(979,1094503917638443206),(980,1026940026482163865),(981,3383599),(982,56218887949227136333053984),(983,299615645461932312132019552281),(984,36574286124865180886564896),(985,12986944725439260139551),(986,13872496542763753201752),(987,2892063),(988,9664471121),(989,986391685037965469),(990,29319661219450040407744537),(991,36573843430029008950460454),(992,134156727550135),(993,16376553623),(994,83567246254135),(995,824220310970048545),(996,57128054056024804384047118),(997,995415378108162204),(998,133603012305049),(999,8966158066798841749654),(1000,26296534923593984359268377),(1001,1058448728514674830),(1002,11142297321521979711530),(1003,788225053955334286),(1004,1771099121151472033814),(1005,71635164107590728847581198),(1006,1094478076094898346),(1007,11806425149669892284448),(1008,981870488190722141),(1009,842269349196734606),(1010,702623118883528763),(1011,96218006151313),(1012,103366643826847),(1013,133603280773279),(1014,14631256171),(1015,120960977617055),(1016,127008761258150),(1017,1288055334098952214),(1018,871575682010008341325995057232),(1019,1020099166546597742856454406176),(1020,968374535870169230),(1021,11437526296992653131814),(1022,36574175493948582075834438),(1023,36574286196933771651383344),(1024,14508844018487257410519054),(1025,1044962122311065775),(1026,1445673074652528654),(1027,19647258394216945615552526),(1028,103914385440826),(1029,123616834470152191827386402),(1030,3514721),(1031,2892097),(1032,29319845686888028321480733),(1033,2951812344557387202574),(1034,3449143),(1035,3579078221848289452046),(1036,86322065391674),(1037,3579082725450802528270),(1038,33853022344527157685223464),(1039,1445681871819423758),(1040,3383607),(1041,36574286084320138514333728),(1042,11843201539279130247199),(1043,2810167),(1044,1292563883072208918),(1045,2810143),(1046,26599578080272879938953242),(1047,3383639),(1048,3088727),(1049,2547999),(1050,1035930730914758809),(1051,1292563332980850710),(1052,3247018815225808371782),(1053,1360112928808026143),(1054,1040432131183337622),(1055,125359158419656),(1056,117659958714422),(1057,12654903332112488210463),(1058,14315123807345938333762),(1059,103366643802285),(1060,819741997224288271),(1061,102815075917977),(1062,133606032556210),(1063,16309330098),(1064,29319845722916825407553568),(1065,986390583580008478),(1066,8670811988390934077609),(1067,1062978718233223343),(1068,1094504467595583658),(1069,19647258394225192422604814),(1070,3383631),(1071,2892111),(1072,3579064711052024610830),(1073,1094503917571162290),(1074,15705260218),(1075,2744607),(1076,10551929453568162258958),(1077,10201014327),(1078,1040432130981970062),(1079,120410617389210),(1080,8929061886975671803965),(1081,13208413754460270542886),(1082,19647110820264355939139598),(1083,15369650290),(1084,14508844000472858901004302),(1085,102816686727318),(1086,102816686727321),(1087,3481969),(1088,8117346603139205382289),(1089,87421510402081),(1090,716158662750707862),(1091,968361341596418201),(1092,103366643761203),(1093,68623707732133950399835851584589807650),(1094,87971601817750),(1095,1544801199621603384),(1096,102816753819802),(1097,247613398103517356855681695750),(1098,247607957051759260403119505414),(1099,127558851551271),(1100,13872496542212319518776),(1101,13872496542762679066649),(1102,128649974456375),(1103,19647258394225192691040270),(1104,29319845722916825340444701),(1105,990912328639144095),(1106,13872496542762075086873),(1107,13208332681418425950255),(1108,87421577265242),(1109,101716705263788),(1110,13872496541113814548536),(1111,1508768004556062768),(1112,711635265403674654),(1113,1026941125658230984),(1114,120410953302203),(1115,1103514964042612886),(1116,711652309847171095),(1117,19647258430258388293386262),(1118,120960977617083),(1119,842269349196808334),(1120,96218677321870),(1121,95667175825457),(1122,133605160050871),(1123,102815075917981),(1124,1094495120404332698),(1125,3449191),(1126,8412710711340798935190),(1127,118211594494102),(1128,120410617782426),(1129,120410952949902),(1130,11806461196059701379097),(1131,13872496542762007986201),(1132,1693488158186733624),(1133,1035930730914758806),(1134,1035928531555958934),(1135,1035928531287408799),(1136,1504253408939999246),(1137,824254950418817166),(1138,1094477526070509718),(1139,1094477526070542490),(1140,12987016787981636993041),(1141,4169450606599229636640),(1142,1094495120471548054),(1143,129207314784410),(1144,1094498968963555482),(1145,1058466321506099357),(1146,12986944727638752886809),(1147,1400655221998616608),(1148,19647110851799450076315670),(1149,127000640020519),(1150,118211661480048),(1151,26599578134303431016529942),(1152,133605160050838),(1153,6863008500583537827867),(1154,1094498968359362743),(1155,1053963273782313164),(1156,16926990841650492131688462),(1157,986391685037965471),(1158,8670992143371883397274),(1159,4169401060405654667278),(1160,1544788004408262688),(1161,29319698144468883111936022),(1162,1053968764226060393),(1163,126451354099783),(1164,29319698112917294823981070),(1165,10551803340134145040406),(1166,133604757094517),(1167,716156463458951310),(1168,1099011914909311159),(1169,1657386792527863856),(1170,986376289995956366),(1171,1585329197751697440),(1172,1589827849979445286),(1173,3579064711052293357600),(1174,96718234826095207838384153),(1175,102815746965565),(1176,67132504457827065467285634022837059613),(1177,29319698112917294823981078),(1178,1657386792527921249),(1179,1585333595798052896),(1180,1860048775021150278),(1181,1035946675981140168),(1182,133603213525146),(1183,1035914782559707169),(1184,4169450606599229489222),(1185,4169297444625050714129),(1186,7626485626920758319577906935300162),(1187,8966176093294126874824),(1188,11437373169657520209951),(1189,10551929453568162258970),(1190,289712427268365160154757873716),(1191,13208413754460270772294),(1192,1062978719844090060),(1193,1044962122311319752),(1194,34155991763778153507848224),(1195,133603012305055),(1196,4169450606599229603872),(1197,36573843362462369485094944),(1198,1292568831210225696),(1199,12987052816778589241376),(1200,133605428519069),(1201,4169432588352093552672),(1202,990912328102273183),(1203,8486470650642897952922),(1204,118761685926043),(1205,29319845722916825407619104),(1206,35365286378646173804216326),(1207,87971601793047),(1208,720663362091008142),(1209,120960976511003),(1210,120960976576587),(1211,34155991687204313848217632),(1212,15704260699),(1213,133603280773274),(1214,100957333674372041076719688),(1215,1089970077414260850),(1216,1089950282311655439),(1217,2744641),(1218,240187873930679730081385152541),(1219,11806353092076122865689),(1220,119859250970654),(1221,1094504467595583690),(1222,16241262699),(1223,133605830860978),(1224,183624683593798),(1225,123624987840963528620261399),(1226,465561775529117575924051373723523234676770),(1227,13577312604388260847663),(1228,100616052662426),(1229,8523422704279586791623),(1230,121508585685146),(1231,6510223424),(1232,103366643867802),(1233,16926990841650492131713038),(1234,79169132552207),(1235,16242262245),(1236,8966176092744169619654),(1237,123615100291544634567647238),(1238,56523997470041349030756406),(1239,128655075008566),(1240,846779545021571226),(1241,12987327536355925737504),(1242,9664847919),(1243,117269494144196338226946082),(1244,122105197422654854925770786),(1245,986403780672577695),(1246,819754099772031030),(1247,120409073991837),(1248,1058449279075868826),(1249,87421510426766),(1250,120407194804366),(1251,14765744330),(1252,1044962122311000233),(1253,12214255646),(1254,1058470171877269679),(1255,4169401058205691543566),(1256,1040428282691272873),(1257,15704998008),(1258,1026941125658214554),(1259,571996609764109550677930729494),(1260,69823878784448976383066262),(1261,126458267320470),(1262,126458535796886),(1263,1094498968963571890),(1264,2028404386888390116774549011906566),(1265,1040432681274695830),(1266,8043465016613079097377),(1267,118210050654367),(1268,118208171532312),(1269,8523422700980582056135),(1270,1445686270402904102),(1271,1040450275608436886),(1272,120410684514446),(1273,120410080534685),(1274,1035927976296177703),(1275,846779545021571229),(1276,87421510402063),(1277,74051170959814380025741344),(1278,129207784546474),(1279,1504258906229702670),(1280,79172421288017),(1281,12617969311018801094687),(1282,160949132097932079029763121166),(1283,26296202859679909463449614),(1284,1504264404458881038),(1285,34155991790804699544371238),(1286,86865713946639),(1287,986391134678106271),(1288,120407261962393),(1289,1035914781552861214),(1290,810742502202261534),(1291,14631256176),(1292,8412557569709665771688),(1293,98967590600768),(1294,102815008759950),(1295,36574286124867380446691360),(1296,127008761364646),(1297,1094503917571063974),(1298,126458199072832),(1299,1094503917638443174),(1300,102816753819818),(1301,101716571013289),(1302,34155733486830477442932768),(1303,12550774954),(1304,128657559011482),(1305,128657558757530),(1306,1860043276859138130),(1307,127008761110703),(1308,129207784300717),(1309,1585329197751664672),(1310,702645111263797276),(1311,981868288160776281),(1312,6789108968389319205000),(1313,1589823999741927438),(1314,133606099574934),(1315,986391685037899935),(1316,247606446115904219445924741148),(1317,102816485359786),(1318,34155733486842573278617614),(1319,120410080772283),(1320,65289410570967669760229521),(1321,133055537987614),(1322,15638143161),(1323,71032915316044996990574763),(1324,10201276503),(1325,1945606172422307854),(1326,8043744286519219970071),(1327,981870487184056384),(1328,5829855740962542395422),(1329,13208337187767973240879),(1330,981886979857981471),(1331,14362542169),(1332,123314123386407213708361757),(1333,15705260099),(1334,702640713217220636),(1335,100616052662429),(1336,133602945056927),(1337,36574175471422336863240230),(1338,702614872478982169),(1339,127008760987814),(1340,1504313883556061198),(1341,101167351988383),(1342,15237555602568321359910),(1343,824246703410593945),(1344,8707921672960638042284),(1345,29231147898225489307122973059942490050185186770973),(1346,98967590600824),(1347,86867928817694),(1348,12617998487),(1349,968375087236792473),(1350,124806650757288),(1351,8412557571359201657000),(1352,129205234262191),(1353,1099011914909573335),(1354,123615100178952994481725446),(1355,2028481148842970340611067096416262),(1356,990912328102273181),(1357,102816283967639),(1358,1932106369059192864),(1359,1540287703248683030),(1360,118210050850999),(1361,1040432681274720431),(1362,4464580488031405129753),(1363,8375664084311025746090),(1364,102816485359770),(1365,1053941280395296874),(1366,981870484633411611),(1367,15704998003),(1368,963870386016215063),(1369,118761685925911),(1370,69518842685763405895426071),(1371,12987052816778924785689),(1372,98967590600800),(1373,1035927977906790439),(1374,8966144560948835467414),(1375,34155733486820580227538966),(1376,1504242962169978911),(1377,11437373169657520111647),(1378,8117382631936224346265),(1379,133056611729438),(1380,702640713217089569),(1381,113643491624268673533354039),(1382,15705260144),(1383,981834201152561207),(1384,6715425585332478287929),(1385,103915124400186),(1386,1035928529944911969),(1387,65288783422209257534333078),(1388,115458788163673),(1390,12483190848),(1391,1026919682966642856),(1392,1053944579467083944),(1393,16242262202),(1394,133056612188246),(1395,13872987473606244515896),(1396,128655343992862),(1397,15705260152),(1398,128655344189494),(1399,837756396002205711),(1400,133053390503966),(1401,65892213093633572154376223),(1402,16241868891),(1403,83569393541151),(1404,16242131130),(1405,711652310518341665),(1406,119859250921496),(1407,133055537938456),(1408,463043377573595008880301309966),(1409,98967590600816),(1410,981883686357368922),(1411,837753100084912186),(1412,1035894442332856384),(1413,1585350638228439072),(1414,702645112270495777),(1415,846779545692659869),(1416,15704998000),(1417,31133086873872682381991961),(1418,128658297012326),(1419,981886985429156008),(1420,133048558166097),(1421,1089950282312065105),(1422,34155733468821026131673119),(1423,31133418919791602235424800),(1424,133605092679832),(1425,8043618117555973234715),(1426,810742502202245148),(1427,963853890657984601),(1428,120408805474463),(1429,79172890648591),(1430,1099011915513651410),(1431,1504255606821888014),(1432,102264246001680),(1433,133053390389264),(1434,102264782872600),(1435,133053390454808),(1436,128655343943704),(1437,119859250855952),(1438,16242131040),(1439,1053959973032362073),(1440,8634040080387332194393),(1441,1094495670428688586),(1442,126458468450406),(1443,963869287847886937),(1444,16241868896),(1445,12483190896),(1446,14362214489),(1447,12483231859),(1448,16241868920),(1449,117660227149882),(1450,15704260667),(1451,15704997984),(1452,73450656225244926266245210),(1453,1058448729051619482),(1454,13208765039629923311714),(1455,12483125344),(1456,120411020517559),(1457,299615645461891771488432029721),(1458,86871619936289),(1459,837753100084658209),(1460,8966153550553756844182),(1461,73450582312183786793984172),(1462,824246153520562321),(1463,1035946124346056878),(1464,1445717609303179296),(1465,102815008759953),(1466,14631256128),(1467,16308986007),(1468,788217356233130129),(1469,116010759012502),(1470,6457085592759994351759),(1471,16242131008),(1472,102816619405466),(1473,134155184078957),(1474,299615645461932316530670166048),(1475,16240869435),(1476,16242262080),(1477,133056611680280),(1478,15703998523),(1481,13023910279428195409994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565088,get4 s2565088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e412f82a31045 0x12d412b8ad90cc2 0x1c4035807301b6 0x136c26a87370eda) (w 0x3bc56a82530dd6 0x1c043e382590e02 0x299c4c240ef84b2 0x1af441a866503e6)) (q (w 0x26845ad8b81053a 0x1cec57584db0dde 0x13f44c885d484b3 0xfc173892708e2) (w 0x159c2b7885d101a 0x1e3c23382c102ce 0x1af40d781f31602 0x1cac3b287190d42))) (q (q (w 0x59e14d819d07aa 0x13443b882ad16d5 0x59c5ad84230ed6 0x87c14e829b038a) (w 0x1dbc38282591342 0x2e4c493416781de 0xfbc1f983f5062e 0x9640b38b5106f2)) (q (w 0x1c143b2876f0e56 0x259c5b7416781de 0x2d4426d8b5884b3 0x59c05382590dde) (w 0x20d20b3c0ef0eba 0x1cac295864504a6 0x1cec0b380df0d0a 0x94c5b7425981de)))) (q (q (q (w 0x59c072816704b2 0x57c3bf82be84a7 0x1cac12b825d04be 0xa8c4ed87650e0a) (w 0x36c25b86650832 0x1cec038806b00e6 0x94c3778b5109b6 0x59e077870502ce)) (q (w 0x4a43328a6f0d09 0x1c140b381190266 0x169c4ed40ef81de 0x94e19b832482cf) (w 0x2ee184830d0175 0x9663b184d10ebd 0xc360388073096d 0x2622192c3911275))) (q (q (w 0x2e1c36c452b94ca 0x193c09886128b4f 0x4a437d45d59592 0x29c55e46bd8cf6) (w 0x7940c98a188ebf 0x38c3fc477f83c6 0x1fe61bb84b68f8f 0x87c2d948358446)) (q (w 0x1f7c0f9881e9277 0x259e0f98492903f 0x1fea2c0c8b90b01 0x38c4d848b982ca) (w 0x1b4c45c8760930b 0x240605289009173 0x1dca4c8c3790fdd 0x21ac36049eb93d6))))) (q (q (q (q (w 0x19d426b867e9433 0x1d0c09486fe94cb 0x2b5609486f49593 0x2b6630c81370de9) (w 0x19fa56acad50ce9 0x47432a4adb9592 0x279437a4b598cea 0x1bfc09a863e93cb)) (q (w 0x2d9c04f888c96d7 0x9b44eb4b6f8232 0x1df4044878293af 0x290e52184149703) (w 0x1cb25c3c3550072 0x99c4c34b8f95aa 0x2e461a98736930f 0x10cc0aa84350b6d))) (q (q (w 0x2dae5b587429727 0x1bdc32b811d0ced 0x9f44324b958c0a 0x2e664148104972f) (w 0x2e6e040809b0171 0x10325cec4e509d5 0x13ac210833f06d6 0x2e7e26d872c89d7)) (q (w 0xeba3e5c2d10f95 0x6f404382f385e6 0x19d4556873706a6 0x13ac3e5890109b6) (w 0x2e865cf8b9707ea 0x3d413c88ab00c5 0x4e43f340f5817a 0x7f401586371676)))) (q (q (q (w 0x11544b18a2d0f5e 0x1cec134873706a6 0x2d145ba84db0632 0x9f41fa8b9d01de) (w 0x22ae5d08b9f172e 0x32c15f826f09ed 0xebc04381bd0506 0x10644a782df05d6)) (q (w 0x7dc248847f12a2 0x15c43bd887f03f6 0x16d42d485af12c6 0x1cdc1a9892708aa) (w 0x1cec37a87330cea 0x136c384872f0d26 0x22ac5ce840b07ea 0x32e5cb8b9f1742))) (q (q (w 0xbae37a81330ca9 0x12465cf80cb09b6 0x22ae20489010d79 0x2e2480c1f30579) (w 0x1f9c077830701ea 0x2b6456a809f0032 0x22ac5ce84db13ca 0x4645cb8b9f0922)) (q (w 0x253c33e40cb8196 0xc1e26b875081eb 0x10fa248c7e50e01 0x9a436380a113c6) (w 0xac2b882bf04be 0x228420981f30b6a 0x195439b81330546 0x136c39d86f50e5a)))))) (q (q (q (q (q (w 0xecc1fa87cb07a6 0x21921c8c0cb0722 0x9cc3d787330622 0x1ea41a989e50c6e) (w 0x1bd439687370812 0x102c26d87310e76 0x32e065827d0722 0x20021c8c0550585)) (q (w 0x8942d943d3833a 0x102e01681ae8813 0x19b221fc0d90d61 0x1b64370812916de) (w 0x228606c897a8fcb 0x258a455c0d90529 0xe34192495183e6 0x2b6614e8532864b))) (q (q (w 0xcdc42b4b6f857e 0x9a42e8433f867e 0xe341ca805e8ba3 0xe56092858c871b) (w 0x16363b081650da5 0xf0c1e385711505 0x1eb42da81f703f6 0x1bac22a892712c6)) (q (w 0x1b8c34583f50652 0x193409986ef0db6 0x32c27586e70dc2 0x1eb4192840c8f5b) (w 0x9a443287cb09d6 0x32c37786bf0db2 0x2b9c11982a88f5b 0x15c43ce82bf1507)))) (q (q (q (w 0x16d42d681f703f6 0x1bac22a892712c6 0xfd45ce86e70fca 0x1b8443286e30d16) (w 0x1bbc35f86d904d2 0x1eb63d680e70196 0x1fca183c3070e61 0x135c37f47e59052)) (q (w 0x2b9e27487ea9053 0x1bd25cbc1330e85 0x2b9c3d64ba19052 0x7ec15284f695cf) (w 0x106c16182bf03ee 0x205c2da803d0ae2 0x31c1a98927037a 0x1d3c32f867f0ece))) (q (q (w 0x9a44bc84d70d36 0x29ac5ca882915d6 0x1fec35981069053 0x15344bd82130182) (w 0x7ec14e82a509ee 0x157416182bf03ee 0x249c2da85710a4e 0x19d439b872d04d2)) (q (w 0x1a4c32a873b0dea 0x20a45ca84990e5e 0x1eb406583f515ce 0x20a64d786c68a9b) (w 0xf0c449454d8a9a 0x11642098045007e 0x1eac2e8880d03b2 0xb0c2b3856b0ade))))) (q (q (q (q (w 0x1bfa22cc26902ca 0x20724d7c65f0266 0x104c1a782a50786 0xd3e2b585ad057e) (w 0xecc256c4ad0999 0x22e4125808705e6 0x7a41a7879d102a 0x9a40b2845903da)) (q (w 0x1c5433087610e8a 0xfd43b787530d3a 0x5942e843298652 0x1f7c3a087890ad6) (w 0x247a1a7c269145a 0x2bcc3424459813e 0x76401a8b2b08b2 0x249c43585b50a0e))) (q (q (w 0xd3c3a48abb145a 0x32c1fa832903e6 0x11544a843298f96 0x1b5c36486cf0da6) (w 0x4cc3a243298652 0xfd4194434f8cc2 0x4644f38b948653 0x103419f802b0652)) (q (w 0x153427587cb064a 0x27a417943298f5a 0x3c42088ab70766 0x17242e38507101a) (w 0x59422a83530882 0x1c1436086f70e02 0x67420c83290dfa 0xcfc23d84770056)))) (q (q (q (w 0x1394192840d066e 0x153427587ad07ea 0x25e439642f38f96 0x1d240948684864b) (w 0x1b24094866a8653 0x1eb415988a0866f 0x106449442f385e6 0x18fc26b863688b3)) (q (w 0x4445be81168a9b 0x13841bb805e8f5b 0x3ba3e5c2f310ca 0x1f2c17986e1173a) (w 0x1e042e240cb8196 0x22e614e88069143 0xcfc59080a116d1 0x1f2c1c684eb081a))) (q (q (w 0x10fa19fc2f30196 0xbcc065833f0566 0xbce053825c8197 0x19aa19fc1e10055) (w 0xe921c6cab10b02 0x281c367440d9056 0xaa21fc7230cfa 0x1cc08844eb96f2)) (q (w 0xf141e4857e8b03 0xf264078416878b 0xafc12f85e90055 0x1e0408347cb8b8a) (w 0x24a60238344923f 0x3fa4a8c8671411 0x314083497980d2 0x16c62d8810893d3))))))) (q (q (q (q (q (q (w 0x224a535c18103a9 0x6044f04387870e 0x7640eb80250022 0x149c2838109020e) (w 0x9427e4181845e 0x41c0ec81d70022 0x11c28f87ab0fe6 0x17360c485cc8023)) (q (w 0xb022a0ca6b0a81 0x6062b882c30302 0x96e2b8850704b5 0x198a449c4531595) (w 0x4a43418133111a 0x1a0c32180970232 0x22363818129026a 0xcf605c833d00c5))) (q (q (w 0x28ea446c88d0e8d 0x4ec01849e18b52 0xfa61f484f094d7 0xac460c1ab1181) (w 0x121c26284f09563 0x29ac07d4ab782ae 0x149c0844a6b81fe 0x2bce5b887de95cf)) (q (w 0x7641618a490581 0x148c28f85470ace 0x7cc02381071002 0xade15b8ab69493) (w 0x1b54321813d14f5 0x1f7c12f826904e6 0xd4c20b85b50ae2 0x29ee35d8771111a)))) (q (q (q (w 0x160401a86070755 0x217404f813d022a 0x7cc44683530fee 0xeec1e587290c86) (w 0x1aec3b88a7b0766 0x16061a987468757 0x3041f183f10e71 0x1da423d819d1002)) (q (w 0x11fc18b888d08d6 0xf8c14484dc88d7 0x440eb810708de 0x178c2ec85070a4e) (w 0x1a7c38b846b092a 0x2182008c343111a 0xa745c1446b86a6 0x15c443f82c1132e))) (q (q (w 0x7cc20b85b50b5e 0x154c109446f86a6 0x7cc3b64213897e 0x148440a8ac289bb) (w 0x181e10f82548aa7 0x1d644bf8a8f1495 0x21861e087048ed3 0x2a6a1b2c3650de9)) (q (w 0x1bc5184a4b843e 0xd545214a7b81ca 0x2a3e13a82569487 0xaa54dc40d0215) (w 0x25e41f74ab783b2 0x234360497981b6 0x15450c4b218c62 0x2cae401802a9433))))) (q (q (q (q (w 0x16441d28975068d 0x24c29085230b3a 0xfd420a497590d2 0x2df60908b8096e3) (w 0x2dba5c0c1f312ed 0x69c3eb4b838356 0x1e663cc81068faf 0x133c161848f082d)) (q (w 0x147c3ce85670b52 0x11c0c04b9d8a42 0x2dbc01a88049747 0xba23f1c1a50fc6) (w 0x20160f987df008e 0x10525b7c17b03bd 0x8ac27c4ba586ba 0x12141918856974f))) (q (q (w 0x117e0c3845e9753 0x41c084808f1529 0x142e2858a689757 0x1bf25d6c1af0525) (w 0x22b43674baf929e 0xd342bf48ad8dae 0x1b435c434d86a2 0x135c26989ac86a3)) (q (w 0xb3419a8578935b 0x136c26c885d1116 0xcd617384170b52 0x1d12445c11d0b2d) (w 0x2ece0ba8bb181de 0x77c51581c91605 0x9dc5814bb58476 0x2ecc3344bb784ea)))) (q (q (q (w 0x25725dcc0a31767 0xd45448109053a 0x97c04387550efe 0x19045dc86810242) (w 0x2edc5d982510e02 0x1dfc11d8a888eff 0x1e0c15f477f9766 0x6945da82928f07)) (q (w 0x2ecc128824f0efe 0x9465258bb2849f 0x5d403784231209 0x26343bfc1ab06c6) (w 0x6ac3b38bb3049e 0x2d6437a424f84a2 0x1bbc13486d884a3 0x1cdc06786ea92bb))) (q (q (w 0x1dc413487de931b 0x1bda5acc6d50e06 0x1f0c59e4af795ee 0x1ac27484e307de) (w 0x1b4370829500de 0x7cc0ea4b3d80d6 0xe941bd83669767 0xa043ea4bb58746)) (q (w 0x2ede2b885070582 0x20064008283113d 0xa04144891f0581 0x20060f980471002) (w 0x29aa488c9110741 0x2a6248fc4f1090e 0x101c4e34a99880e 0x21ba5ddcaf91773)))))) (q (q (q (q (q (w 0x2ef657c80db06ea 0x1b5435d817516f5 0xe8434180931002 0xd4417876313e2) (w 0x20e44e785a905ce 0x1c0c3a38303082e 0xd8439486ed15f2 0x1db42c0876d00de)) (q (w 0x2ef45dd8317111a 0x29423b1caf910de 0x36c3b14a51827e 0x9cc3d8476395f2) (w 0x20625ddcb37160e 0x20644774bbd95ea 0xdc44374bbf85ba 0x1d8c26a8af9177a))) (q (q (w 0x2be45718af5177e 0x2efe3b184d50dca 0x2ef25e0c0b9166d 0x1afa5dec76309aa) (w 0x2df45e04bc396fa 0x1afc079830f00de 0xd4471805900ba 0x2ccc2ef801b0402)) (q (w 0x29244a183530056 0x39c5a481290dd6 0xb4c168868b0dc6 0x2b4c404829d177e) (w 0x2ef41f8831710de 0x1d8c26a8af9080e 0x2cdc4718bc28037 0x2ccc2ef813f006a)))) (q (q (q (w 0x29244a183530056 0x1b8c07386eb1692 0xa7400d81190d16 0xfc418b8ad31012) (w 0x135457c8407177a 0x203c3d9401b8ec6 0x2d4459b8b0711aa 0x1c8418189ce80b3)) (q (w 0x1bac5a4812906ea 0x1b6c57a80e70036 0xc5c43788090d16 0x2be42038bbd07e2) (w 0x235200dc76309aa 0x2c1c1a98b670792 0x2cdc3758b4916a2 0x202400d8af1087a))) (q (q (w 0x6e3b184d5053a 0x2eea02ec0d714d5 0x3ec018813f06a6 0x2bc40948b5101fe) (w 0x2d4202ecaf900ba 0x206402e40f39776 0x12e436c84c50482 0x6c27886eb1692)) (q (w 0xb443b184d515ea 0x2b8c5df82d3056e 0x137c00dcaf9080e 0x3ec09f803080bb) (w 0x101c437806912f2 0xadc57a881905a2 0x2be42038bbf05a6 0x139c3b184d515c6))))) (q (q (q (q (w 0xcbc20040318036 0x2c1c02880591132 0x135436d86e315ea 0x9cc15f856b0f3a) (w 0x16659b812116a2 0xaa42b881f70585 0x105c22e84bd0b6a 0x1b8c1a9895901e6)) (q (w 0x2cdc5a882730d16 0x4a402c84d5160e 0x39c0188b490db2 0x1bac23f8bbf05ea) (w 0xc63b184d50036 0xb442038069123d 0x35c437805d177e 0x2be4571803115e2))) (q (q (w 0x2c1200dc01b09ce 0x1052018c97f09a6 0x674409405991c2 0x249c0c085b480bb) (w 0x2822034c04703e6 0x149c42e810707c6 0x1db449385b50b52 0x2812079c04709a6)) (q (w 0x165400840ff84ce 0x1c5c34f80470302 0x205a008c88d0eae 0x2a4415986631632) (w 0x2be439a87470e72 0x9a447b87fa8483 0x1dc436a820b056f 0x55c15687690526)))) (q (q (q (w 0x79c46087470252 0x1f4c0af81ab03c2 0x2be439a8241006a 0xc3c517815c861f) (w 0x1d6412080351182 0x90657c87350356 0x1202187c1ab145d 0x198c3b681e707f6)) (q (w 0x109414e82b313a2 0x188c4e681370a66 0x1d1c39c88c10092 0xf2657c87350356) (w 0x1cd457c830f0061 0xc3c1568532861f 0x6ac12086830792 0x75a120c73515f2))) (q (q (w 0xd743fb87ab1302 0x1d1a187c623026e 0x1dc418782410756 0x90401584dd0e8e) (w 0xc3e3b6819d0d06 0x16d42b88ad90581 0x2be4120802b09ba 0x16043b643c9861e)) (q (w 0x11761598b0e887b 0x4cc1e4843d0829 0xc3c22e866307f6 0x1d1c39c8af90d06) (w 0x2d642af81d4861f 0xf262b885070586 0x90401584dd0021 0x2dfc21e876d061e)))))))) (q (q (q (q (q (q (q (w 0x11e44e884248483 0xab415884ef12fe 0x2dfa187c1ab1522 0x79c187802b09ba) (w 0x1206120873515f2 0x10f420a83c90b69 0x12041fa87470eda 0x674120830f0056)) (q (w 0xc3e5bf873515f2 0x904272825308f5 0x294a187c30f0e6a 0x94c42b40f381e6) (w 0x8141d580f284a7 0x1db45bf82530056 0x1cd457c830f09ca 0x9041fa87470e72))) (q (q (w 0x117432a40f3911a 0x496092812f0cea 0x18645c780df0041 0x6ac07984d3024a) (w 0x2dfc08c8af90e6a 0x274421289cc824b 0x2a42102c1ab0402 0x282418b885709ce)) (q (w 0x2dfc1a987f710ba 0x1cdc57c8735024a 0x3cc269873b0e5a 0xac40184241806a) (w 0x1b1a018caf9055a 0xa4c10582b7043e 0x23043e9815f0062 0x4945bf81ab0482)))) (q (q (q (w 0x134c39d8af90e6a 0x814018412581e6 0x4940fe8a910c32 0x134c57c8b7f0e6e) (w 0x13c018c73501e6 0x81610f8af8824b 0x1cb2120cb730099 0x13a41d9873708de)) (q (w 0x1f4438d88b7075a 0x2dfc015824115fe 0x86410286c70416 0x1c4036888300ea) (w 0xa7407984d30062 0x90657c81250a66 0x1eac2b38acf0fbd 0xd401581f303ae))) (q (q (w 0x67410286c716fe 0x904148806d1106 0x3cc269803115f2 0x49407984d30e6e) (w 0xa4c06083d2840b 0x36407b42419602 0xa74450810684a7 0x7cc58082410182)) (q (w 0x18640f88b008483 0xac06f8b731106 0xbec2858008861f 0xd1402b8415082e) (w 0x2174286880d03b2 0x159c2b6856f0f56 0x25c187400986aa 0xd401880f309a6))))) (q (q (q (q (w 0x2be4092820516fe 0xbee4f2872c80af 0x2c02187c2b30bf9 0xbec39b81f301be) (w 0x2dfc102812500ae 0x3cc2698af9006a 0x1cda02bc0310056 0xc5c23d847f092a)) (q (w 0x3cc26987350686 0x134c1a9872c824b 0x37c57c420581e6 0x127c46b873a8757) (w 0x1c6c36387d104ce 0x134c08b80a50146 0x7cc160856b0f3a 0x270c57f82fb0e6e))) (q (q (w 0xac07984d30756 0x2dfc14e80570062 0xf2624e83a08757 0x28721e9c06d022d) (w 0x45a21ecaf900ae 0x15c05187e90522 0xeac2998af90756 0x28fc54e43ab95f2)) (q (w 0x2dfc496872d0ade 0x134c08a81190e6e 0x15c018802b01e6 0x16ea02bc43d15fe) (w 0x1b1a240c49f094a 0x3cc26983ab00ae 0x129441786b680af 0x2dfc49681950ace)))) (q (q (q (w 0x2bfc018802b0e6e 0x21c1d586c7087a 0x134c02b80a50e36 0x3cc269872d01e6) (w 0x3cc26982fa80af 0x49202bc057087a 0xd4c0c085950bc6 0x1a4c384872f008e)) (q (w 0xc401580f309a6 0x4965bf805714a6 0xc417dc7f30055 0x14145c7805714a6) (w 0x59402b824b0ab6 0x2dfc13480310056 0xeae07984d30d8e 0x180a21ec4550e6d))) (q (q (w 0x2e3c1d787370766 0x9a41d5808714ba 0x294c018802b0e76 0x134c3638b7f00ae) (w 0x127c26643ab81e6 0x2eca252c9490776 0x114c0dc844f02be 0x125c1c083c7036a)) (q (w 0x81420a87b3092a 0x15bc3d5887f101a 0x9a43ef85670ada 0x119c396873b15aa) (w 0x294c07984d30e12 0x2dfc0f9873500ae 0xaa102c0310056 0x15c5298031008e)))))) (q (q (q (q (q (w 0x1ccc10286c689bb 0x1cdc07984d30756 0x24a2102c0f309a6 0xb0c2b3885d06a6) (w 0x1cb439d8ad504d2 0xb7c363805714a6 0x134c39b81f3040a 0xc40158b7f01e6)) (q (w 0xeae2f18496840b 0x1cbc0c085b50839 0x7cc52986930e12 0xc40158b7f0e6e) (w 0x1cec1dd805715aa 0x11c07984d30e5a 0x15c52980310056 0x15bc406841c89bf))) (q (q (w 0x294c13983cb0586 0x2dfc39b81f30e76 0x1cb456a80310056 0x107607984d300ae) (w 0x11fc1fa828d09e1 0x22dc4cb8069024a 0x9040c082150bc6 0x107457f80a109ba)) (q (w 0x7cc56a84df0e36 0x2dfc10287370e5a 0xc4015805714a6 0x134c39787090d26) (w 0x1ab2018caf901e6 0x249c0838057862e 0x16542da851f1412 0x11c1a9825b0fee)))) (q (q (q (w 0x6ac01540a183e6 0x9d410a825681e7 0x79c0f986aa824b 0x15742f884a4840b) (w 0x287a10ac5a3105e 0xd8424e83ef07ea 0x252c06082151406 0xf3210ac3bb173a)) (q (w 0x21a21e6c5c90bf6 0x2bda20ec093081a 0x2d9431c86770242 0x1c0c1b286f2894b) (w 0x1376593874486cb 0x137e3f988671581 0x1cfa272c0470cf9 0x28043a2450b8d7a))) (q (q (w 0x304497450d8f72 0x16ee0d584788abf 0x17322fec06b1079 0x183a355c49305fa) (w 0x22440ae4037806e 0x2341d1460f831a 0x97235bc3bd0d5b 0x8843e187c10c1e)) (q (w 0x1cc35888e7038a 0x71454446bd80be 0x2a34426471b9496 0x239c0e2860f0e43) (w 0x1ac411d818d0442 0x716110825704ba 0x4ac33f8a7f0c7d 0x1f7a11dc119023a))))) (q (q (q (q (w 0xeec3da47338f42 0x1d6602382408e73 0x1f7a3b1c0e51275 0xb9c12c476993da) (w 0x16042ee88390f43 0x269c21382d105e2 0xc5c1f783610eda 0x1d1c1dd80e507e2)) (q (w 0x1cd457183e715ca 0x3941f883270ee2 0x293a2eecae30e6a 0x101457184e9064e) (w 0x104a193c5dd0e6a 0x20bc1e445dd8776 0x4740718ac68793 0x197c5c487350476))) (q (q (w 0x2b8c19384d10566 0xb4c1b489d48477 0xfd4028874285a7 0x2b8c3b1873480a3) (w 0x2aac0b786868ec7 0x1d8c57182ad0562 0x21f2343c32709a2 0x13441588aab04ee)) (q (w 0x1f0657182ad064e 0x133c22988030f41 0x15ac417879d073e 0x208c15f849d0ace) (w 0x1f045c58b4104e6 0x109c11d868715ca 0x13443b58b89053a 0x1daa11dc763064e)))) (q (q (q (w 0x1b4457287d10902 0xacc32f812b0476 0x2e2414e832709a2 0x1441f3448195c6) (w 0x134439a84810ed6 0x2b8c5c4829d064e 0x1206226825880a3 0x1202118c2311145)) (q (w 0x133c0af816508a6 0x15ac410879d0ff6 0x208c15f849f0ace 0x197c14e8427023a) (w 0x8ec36882690566 0x2b8c5c4832709a2 0x1d0c099896a8903 0x197c5c4829d07ea))) (q (q (w 0xc9c2688ae30566 0x12041188ac68d0f 0x9a434387350056 0xc9c268823b0da2) (w 0x1d0a240cae31712 0x2de401a861f165e 0x22ec42e8087022e 0x208c15f849f0ace)) (q (w 0x1204028863f053a 0x1cd44b2831701c6 0x8ec36882690d0e 0x2b8c5c4832709a2) (w 0x1f401480ec8903 0x144c27f8a9509fa 0x1ecc20982fd14d2 0x203404784cf0e86))))))) (q (q (q (q (q (q (w 0x2b1c45d851d0f3a 0x12ec2b4856b0ade 0xafc240849f097a 0x1dac1348b971046) (w 0xa74389869b0e9e 0x5f4159865f1712 0x2b8c15682b11556 0x1344028823b0da2)) (q (w 0xb9c4ba4029864e 0x8ee04387f280a3 0x1d0c1dd83e70015 0x1cd401484e90ed6) (w 0xa619384d115c6 0x6745638ac91009 0x1b44299823104d2 0x1dac0148ae30e6a))) (q (q (w 0x13443b38b890056 0x8ec0504231864e 0x28428f87f68143 0x2b24050c1f306a6) (w 0x2e243a1876b0e6a 0x8ee19384d10ece 0x10ac0d781c709e1 0x38c52388a3052a)) (q (w 0xac118823b158e 0x71e0148ae30e6a 0x10ac27883390915 0xa541f783f1034a) (w 0x28dc0774231852e 0x71c07282308477 0x71e0148ae30e6a 0x2c54483751199)))) (q (q (q (w 0xa457189a7042a 0x197c09984050ece 0x1d0c39a81c7080e 0x13443b586d104d2) (w 0xa5210acb89064e 0x85456380e31466 0x8ec0148ae30e6a 0xc9c2688743084e)) (q (w 0x962118c763042b 0x7543ea815f0fe2 0x6743ef85670f56 0x8c4368853304d2) (w 0x4cc10a802b03e6 0x71c41f84070cbe 0x2b8c4d38735084e 0x1dac3b38b890052))) (q (q (w 0xa619384d10e86 0x95a0e3c0e50529 0x8fc35e42158efe 0xa43ee8bad042a) (w 0x85615681570ea2 0x8c63928b410741 0x8ee21184e30965 0x239212cc28f0b65)) (q (w 0xa3e014818d1496 0xa3c1b181730475 0xa412c82b11556 0x17f4211423b842a) (w 0x96611d8029061a 0x20bc02f83610461 0xafc41185670972 0x1dac31f81211682))))) (q (q (q (q (w 0x9dc33f82f30dfe 0x2aac051825f0c1e 0x239c04381a50efe 0xa7411d8259038a) (w 0x17e10a87510052 0x2aac0b78a8911c9 0x17c3ee8215034a 0x11c28442158052)) (q (w 0x2b2428442319076 0x67437f804703b6 0x2a24472815f04be 0x17c10a802b0fba) (w 0x37c33f42158052 0xa402f86b1042a 0x8ee5448256842b 0x6ba02fc05f042a))) (q (q (w 0x108c0ba8a4b0e36 0x95c014806f120a 0x1e0a10ac02906c6 0x94633a86f504a2) (w 0x57212ccb770051 0x3940e2428f8e42 0x2c12193c02904b2 0xce63ee8a290562)) (q (w 0x57c12f82310055 0x63419c819d0cea 0xa412c821511ca 0xc9c02f84d70dea) (w 0xa3c211898e8463 0x23940c681a502ea 0xa3e10a802904b2 0x1bd411881290e59)))) (q (q (q (w 0xc9c19c828f0cea 0x85412c88e5031a 0x37c014805f09ae 0x17e0148259038a) (w 0x2d4a10acb8d0db1 0x8c600583bb16aa 0x96601483b3118a 0x277c1b984490845)) (q (w 0x12d4070819e851f 0xde402f88650052 0xc9e02f802910ca 0x3a434586db01a1) (w 0x2bc141801f000e 0x146415f81090162 0xe842d185710a4e 0xce6045812111fe))) (q (q (w 0x1c074868b01a1 0x2c40578283003e 0x149c28c81050212 0x274c26688230bf6) (w 0xd8416484b50972 0xf54014808b0672 0xc9c574812110ca 0x634179408b80be)) (q (w 0xdcc25a823f04f6 0xa410a808b0016 0x97c02f8b3910ca 0x10ae46280288673) (w 0x17c19c83b3167e 0x2cfc139808a8673 0x8544e98b3908d2 0x1f7c588408b80be)))))) (q (q (q (q (q (w 0x17ec2b885e90056 0x12d41d984b9099a 0x277c1b9842b0846 0x85409082730116) (w 0x2ba4432802913a6 0xce402f8b39064e 0x13041b784b48117 0x7640f981a08673)) (q (w 0x21bc5ca41a183b6 0x4241b080c106df 0x167428283a10216 0x11c0d085450a92) (w 0x57c04384690462 0x2ba412a82571516 0x22c10a89d3064e 0x2a8c015805f10ca))) (q (q (w 0x4a45af41a18846 0x187a12ac2151592 0x274a215c61109b2 0xc5212cc05f04b2) (w 0x111c00c8063016a 0xb7c41e825d1186 0xe841cf81cd010e 0xdcc255846909e2)) (q (w 0x10cc16e890706c2 0xa7450f83f50846 0x2d5c3d883491046 0xb0c0f385f1105e) (w 0x96426685fb0ae2 0x9dc13a8ae104aa 0xa419c825f042a 0x22c0d0886513a6)))) (q (q (q (w 0x6602f832715d2 0x73c043883d0365 0x22cc060833b020a 0x122427884ab13aa) (w 0xb0c0f3801905a2 0x17ec14e85710a4e 0x287c266882307ea 0x2d5c12a84230866)) (q (w 0x85413b827515c2 0x274c01481a104be 0x21941938ae90116 0xaa00cc25900be) (w 0x2d5c12a883d0142 0xc9c57489d3042a 0x17c43284231622 0xe8441789e080c7))) (q (q (w 0x2d5c12a8063010e 0xd8412c832715d2 0x12e425a837308d2 0xa44328b110032) (w 0x29f42f8401980be 0x97c0af84550996 0x95c12e8b11162a 0x12cc25c89d3107a)) (q (w 0x219400c89df08d2 0x104a031c05f0052 0x16a4083834700ae 0x167c41785270b22) (w 0x2d5c118839f0b46 0xd844e98b1505ce 0x644ef8469096e 0x2ba4023802910ca))))) (q (q (q (q (w 0x18c015805f064e 0x41c4b9834680af 0x168c2cf85270b22 0x17fc264408b873e) (w 0x2c7458840a18be2 0x41c06083f1062e 0x22c16f80a10a3e 0x8c4270804710ca)) (q (w 0x12cc25c89d316ae 0x277c23484b706c2 0x2ba401488650032 0x18c015805f064e) (w 0x2caa02bc08700ae 0x2843f982f10616 0xe842d1882f0a4e 0x274c5ab823101de))) (q (q (w 0x8c4488406388d2 0x18a045c46916ae 0x277c1938ae900ae 0x12cc25c805f10ca) (w 0xa400c84b706c2 0x17c1938ae904aa 0x168c293810a8033 0x9544c88ae880af)) (q (w 0x197a02fc8650052 0x2192031c64d09b2 0x2ba40968b391422 0x17a050c119023e) (w 0x21940508063080e 0xacc3dd405f96ae 0xa5427481ac8143 0xa40508b9501c6)))) (q (q (q (w 0x135c4d740b580be 0x135c56d41a185d6 0xc940d0830f15aa 0x2db202fc0b500be) (w 0x48407f40b581a6 0x6ce16d82d281ff 0x1a20e6c42d08bd 0xe400440698252)) (q (w 0x73e0d581e08013 0x220b3c0a702cd 0x344b640098262 0x7c5618949099a) (w 0x95627184b48263 0xe8404689ad0d8d 0x6401484b506c2 0x12e44178aeb0782))) (q (q (w 0x2e8415f88230ace 0x17c2a68aeb0782 0xa5400c8a19053a 0x9d61bc8a3084b3) (w 0x84a12cc02904b2 0x2bc124822d0712 0xf04046826d114a 0x17c42d1855d0a32)) (q (w 0x37c12c4213905e 0x15c44968acc84b3 0x12d425c84cd0bf6 0x84c1d08ba106c2) (w 0x126457583c104da 0xac13e805f0052 0x64414808d04b2 0xac40d742d38a9a))))))))) (q (q (q (q (q (q (q (q (w 0x38c485829b035f 0x9d212cc25905a6 0x1fd213ac02901c6 0xafc2b7880d0f72) (w 0xa745d0832504d2 0xe6402f82950222 0x9d457580191052 0x25c06f825916f2)) (q (w 0x1fa40d7825984b2 0x2bac1dd846e835f 0xc9427184e9159a 0x2e8412c802b00be) (w 0x6be0d7829304ea 0x184212cc0d71109 0x15f213ac02b16f2 0xe1417e814f0db6))) (q (q (w 0x5fc13f822b065e 0x10c426684cf0286 0x17c412582490826 0x168c417855d0b52) (w 0xeec1cc808b0742 0x13ac215408b8376 0x1d3c26c86e285a7 0xafc04582c285b7)) (q (w 0x9a41d085a30ae2 0x136436d408b8776 0xa2185c71305d7 0x1fba18ac86506f2) (w 0x12d425c8a1f07ea 0x17c01483bb062a 0x2bb44e9826910ca 0x6bc5ab8019035e)))) (q (q (q (w 0x287a0d7c1af042a 0x22c5ab43158776 0x2ba4049805f06c2 0x85400c8aed035e) (w 0xc9e1cc82308117 0x3c0a1822b1129 0xe8c0dd817f003e 0x252c434824b0492)) (q (w 0x149c2ae882f0586 0x13342fd85f10ae2 0x12d425c83271046 0x17c01482690116) (w 0x24c10a830b05b6 0x6457681af15d2 0xab4546408b93a6 0xde457543278562))) (q (q (w 0xb4448343398052 0x22a19dcaeb09c2 0x1d74575883f035a 0x2544084442b8052) (w 0x2bac2708906888f 0xb440148339096a 0x22f404543398856 0x1126458866a8857)) (q (w 0x10aa0e6c1e90399 0x10ae01484b509c2 0x2a7a22fc80f0bb9 0xb9c0b544698126) (w 0x52c56183a50a72 0x1544410882f09f6 0xafc45d8567028e 0x10c0608295053a))))) (q (q (q (q (w 0x1fcc434894b003e 0x10aa0a5c09304fa 0x19da215c02906f2 0x28ec380446f9476) (w 0x7c00685508903 0x252c5618949054a 0x149c2ae82bf10d2 0x5fc15444898ae2)) (q (w 0xafc161822b0376 0x2e644a5851f0ace 0x1e6a0ddc0930d8a 0x197c0ddc1bb0566) (w 0x9a4045827d00be 0x6bc53283391742 0x1a6c00c842b1052 0x13e2115c4d70e9e))) (q (q (w 0xa94153817f82fe 0x147c2b382bf0586 0x31c2eb86c51732 0x135c34d874f0456) (w 0x9f402f80290932 0xce45d082690116 0x20a40d78a650126 0xb0a115c0190856)) (q (w 0xa9c28f856702fe 0x1b145cc894b054a 0x1cbc349809304a2 0x2b0a128c26901ce) (w 0xeec192448b8d66 0x1c2424485fb095a 0xa424c827d04d2 0x10c15288948957)))) (q (q (q (w 0x9a425589091176 0x1cbc38486930126 0x1f8c554815c8957 0x7e40f686190056) (w 0x9a4045805f02fa 0x299404983391742 0x1cc400c8829035e 0x21a20fcc42b0456)) (q (w 0x159c2a8851f0086 0x53415382bf1176 0x2ed20a6c0c30126 0x1664098814b0736) (w 0x159c54a851f1042 0x24c43a82c30086 0x9a424485fb0b46 0x7e4255413184fa))) (q (q (w 0x304061814d0262 0x17c014849904a2 0x20a4134808b04fa 0x299419c8ba10032) (w 0x8ac3848693035e 0x6ec32a41318856 0x22c13e805f0262 0x299419c8ba104d2)) (q (w 0x1a4c00c8829035e 0x22e215822b0e5e 0x12fc1c284130649 0x13fc25a85ed06e6) (w 0x133c26681870972 0x2c24c85a90be2 0x17c16180290116 0x10ec21187f88263)))))) (q (q (q (q (q (w 0x14dc12381d302d6 0x2c24c852909f2 0x78a0a5c0290116 0x7b40158acd051e) (w 0x23c01a814b03f6 0x20840828107010e 0xa9c0f381310a3e 0x17c15f82c3054a)) (q (w 0x4c6014808b0016 0x24dc1fd8709152d 0xdcc01e83250826 0x133404784b9096a) (w 0x1e744068105020e 0x159c2b5856f0a3e 0x22c005805f0262 0x39455e41318052))) (q (q (w 0x4140a6c0870297 0x1cbc0d7c52702d7 0x1b8c21884d70bf6 0x213c02f81310e9e) (w 0x4c6014808b0016 0x219441183731239 0x2c02f827d0546 0x17ea0ddc0290116)) (q (w 0x12d425c84cd035e 0x4c435f882906e6 0x2c427805f0376 0x4c601480190116) (w 0x108c177806b13a9 0xdcc4ef8773075a 0xa4045800b109e 0xa9415384f8835f)))) (q (q (q (w 0xafc161842d030e 0x20542b384cb0492 0x414290851f0f3a 0x5b60f3816c830f) (w 0x12d425c8ab3030d 0x22c005805f0932 0x9f400c88290052 0x4c41d981af10ca)) (q (w 0x2c1bb80288263 0x1a2a098c1310116 0x136404386930296 0x1a2434d8b9909ae) (w 0x213c02f81310286 0xa400c808b0016 0x52e41f83e68263 0x2bb441481af079e))) (q (q (w 0x2c4278a1904d2 0x61e01480190116 0x5fe125817f0491 0x53433c86670aba) (w 0x53624c890b0cd6 0x5fa0e9c0e11579 0x2ba434581d3010e 0xb0c0a68aed05b6)) (q (w 0xa9415385710aba 0x133441185fb053a 0x12d41d984b90376 0x17c24c8373035e) (w 0x64045800b109e 0x5360c381310052 0xddc25a84e30fd5 0x2194045800b0052))))) (q (q (q (q (w 0x61c098814d14ca 0x197c26b86548263 0x5fe432830f029b 0x74a0ddc86f00c5) (w 0x213c0bf81d3814a 0x5fe014808b0016 0x7b601482e300c5 0x7b4050816b0c8d)) (q (w 0x12e426685fb0a4e 0xdcc0d784b50766 0x22c005884f00be 0x4c40bf81870052) (w 0x219415988aa82d7 0x4c60b58131029a 0x138c0e3814d9742 0x22c0058373096a))) (q (q (w 0x4c410a814d0052 0x213c19d814a8263 0x2c1b989d3096a 0x2bac0a5c0290116) (w 0x21943cd81318262 0x5341bb8254829b 0x536014808b0016 0x2bc37b80e9057d)) (q (w 0x195c31c85710a32 0x17c2668a1f0bf6 0x21c1d9886f0296 0x1ea41f783f5157a) (w 0x4c406088d1109e 0xdcc25a84b9035e 0xa4045800b029a 0x6bc46887a91432)))) (q (q (q (w 0x4c4060814d06e6 0x64045800b109e 0x884432405f8052 0x2ab459140198032) (w 0xb9c28089fe81d3 0x52e5b386e08263 0x53631782730ddd 0x5ae4e4819713a1)) (q (w 0x249a0bfc1a716dd 0x16820c3ca0910be 0x8a42a841af86ee 0x46407e8b94838f) (w 0x7b6194870481fb 0x1afa0fcc4490d09 0x9a43b7422b92ba 0x1eba128c6d30e02))) (q (q (w 0x123438042db84e6 0x1bdc37e87050c62 0xce604d8a408653 0xd8a19dc7a91735) (w 0x5be0b788550326 0x12321b1c0470d01 0xb9c1cf439b84da 0x4a44fb8a648857)) (q (w 0x2e8443281190342 0x68643281a10566 0x2194218c22500bd 0x3bc37b44898062) (w 0xd141cb88728957 0x1b3c049867c895b 0x1afc26a86d4897f 0x5540ac85ea8983))))))) (q (q (q (q (q (q (w 0x136c37244c982b6 0x23431e44e18e62 0x13ee21583a10d9e 0x195c37b812f0c35) (w 0xd41a3412f8baa 0x14de1a986ea8a03 0xea229cc1231625 0x15361a0832b058e)) (q (w 0x2bf409a8b9f0295 0xb9c25f414b96ea 0x28ea25fc3a1073e 0x136c39d417982f2) (w 0x4e449245a18dde 0x18a413986848bab 0x95c54580a90baf 0x214c4c445eb84be))) (q (q (w 0xacc5ca45ed972a 0xa22fec5ed1522 0x17b42fe85ff8862 0x94e04082528bdb) (w 0x17f622a88af13fd 0x18661738093040d 0x7d601c81f50f0d 0x2e605e823d0171)) (q (w 0x1b7c06380c90c99 0x82c02f40c7955a 0x113c16f89288193 0x18fe48186c68c37) (w 0x19d616f89a91449 0x198207aca1301e9 0x42a33fc681023a 0x149c2ce83a507c2)))) (q (q (q (w 0x1252085c5950b1e 0x9cc327468783e6 0x1ac609987488d37 0x1892359c8c90195) (w 0x9ea35ec749026e 0x266403b80b3047a 0x255c051825d031a 0x2ce34d862680ef)) (q (w 0x9944db857509ed 0x12841d0423d84c2 0x6d213dc82f1042 0x108418645758602) (w 0x18e409986308d37 0x4ac32b46d18c4e 0x1b9617f83868257 0x1bfe14d81a90c1d))) (q (q (w 0x120238dc5dd0e09 0x282438044818776 0x16a44cf84148e43 0x1aca392c72110ba) (w 0x77402646b381c2 0x2894013842108a2 0xe92013c2df0d66 0x23241b086f312de)) (q (w 0x46409780d707e6 0x21742ce85a9082a 0xd401383450b1e 0x1bdc309835507ea) (w 0x290c203812e804f 0xd43098027062e 0x1c02013c6f707ea 0x2af437983bb121e))))) (q (q (q (q (w 0x1c7a228c6fb00da 0xe5e3798721072e 0x1bf41cb80a51579 0x1b0425b84190842) (w 0xc5c382845100ee 0x384015837907e6 0xd437d80270092 0xde41f786f707ea)) (q (w 0xf8c54d402781c2 0x1bdc302872480ef 0xfbc1f983f5062e 0xb8c013803506f2) (w 0xfd438d86f6872f 0x147c18b85a9138e 0x2e5436c89e90bde 0xe643378035144a))) (q (q (w 0x304072864f0876 0xb8e01382e3072e 0x5c442c84871435 0x2884027823903ba) (w 0x10841bc8b2d096e 0x9c1cc82e30dfa 0x1b434d8abc809f 0x1bcc37d842113be)) (q (w 0x1ac4ed41dd809e 0x77402786f306e6 0xf2c5b28a1e83bb 0x12e43828a190dee) (w 0x1b43af8631096a 0x2af41f783f50136 0x13c379837303ba 0x11f2013c6fb004e)))) (q (q (q (w 0xb72027c4770fb6 0x17fa0eec38b0622 0x257c3a04239839e 0xc2171c7230eca) (w 0x2d8c31c40198032 0x56416c80328623 0x5540ac8ae08067 0xe5e0f989548717)) (q (w 0x712228cb9f0dc1 0x1816482807300de 0x1932309c4d30ca9 0x67c25846b389b6) (w 0x25ea0cfc30d06f2 0x136c32684b189c6 0x195418680750966 0x89435944e3833e))) (q (q (w 0x67c32a84e3096e 0x19560fe897689c7 0x666226819914ed 0xc4e189819b08c9) (w 0x189a218c43100c5 0x29404d8b950736 0x192c32e8665148a 0x21a2226c66101de)) (q (w 0x149c2ae82c30916 0x1f3431544658ae2 0x122e332825f0166 0x19941dd844d0015) (w 0xb9c32946b38cae 0x253c21d8657089a 0x1acc26785f10ef6 0x1064332843b08aa)))))) (q (q (q (q (q (w 0x1084218444d89c6 0x122c271844d0cba 0x1f3c1d844318c9e 0x10c4330444d86ee) (w 0x10c41ba80308863 0x28f4005809b056a 0x122e32b86650776 0x198c271c4d50c99)) (q (w 0x183c33446538862 0x80e43d820301be 0x2c9410f81a50535 0x49443d827701be) (w 0x1bfc2d941258146 0x37c10f887d0cd2 0x80c092865b0146 0x198c27180a30cb6))) (q (q (w 0xd6420041258862 0x133c20b841305fa 0x15bc3ce880d1132 0x7cc16184d30ad6) (w 0x189c5088612834b 0x19840d28119026a 0x199432886590cae 0x18ac24584310cc6)) (q (w 0x4ba101c64f024a 0x80c32481190fce 0xb0c0fe866084ef 0x29b420b85b50ae2) (w 0x16ce24580490c12 0x19340718351022d 0x198c018802909aa 0x195c13b85b30862)))) (q (q (q (w 0x192432781250c56 0x2a7432b41258406 0x194c0148b830ade 0x193c330848b0862) (w 0x18ac43e84e28407 0x1994101825f0166 0x80e32784310cc6 0x2cc315887d0ca5)) (q (w 0x2ce327866504be 0x194432c81a50cc1 0x122c21886630cca 0x80c32480b30cae) (w 0x2ce0928b950c9e 0x1d22092c43303a5 0x6963648639154a 0xd9a0e9c2b30fb9))) (q (q (w 0x1aea101c1830b16 0x1c0c139813515e6 0x9ce321876d0796 0x1dc213bc0890fe5) (w 0x42139c74704e6 0x1a7c1a9806907ea 0x7cc3a387570e2e 0xe8a008c6bb0e06)) (q (w 0x206a1a8c2e70776 0xfcc1f7831707ea 0x16a45b883ec8863 0x41c2ef851f062e) (w 0x1db21f6c4310182 0x4f450840118022 0x122e008868304e6 0xe0418080090801))))) (q (q (q (q (w 0x2e9424b88e90666 0x20343b6835d0b72 0xb042b6856f10fe 0xf54245862303e2) (w 0x1aec3ab87170062 0x22343a382730156 0x6fc2ba40098e06 0x23a434384970702)) (q (w 0x7c42da85e3174a 0x6c43840ab86ba 0x2744c0825a89c7 0x1a0c446827316b2) (w 0x1c0c31181f10022 0x1db405585710d76 0x22343a3871708ce 0x1c0c24586230012))) (q (q (w 0x2601880290d76 0x1bb2008c7f70ee1 0x3944e040ab9382 0xa7401884e303e3) (w 0x14b2139c0090e06 0x9b4125448b8662 0xf061e086ac8a5b 0x1d1c33183531021)) (q (w 0x1c0c3b683f5080e 0x1f407645758062 0x29a41e581c10a26 0x203449b8a3b036a) (w 0xff42b4856f0a3a 0x21c440882c10b72 0x1d5c38b801b0cc6 0x119c11387030eda)))) (q (q (q (w 0x16043a3827d0ee2 0x79c4bf80290eda 0xe3c3f7868280fb 0x15d427884c51286) (w 0xa423d83170062 0x7240ff81cb0c46 0x2403e81570386 0x190a03ec1e70eda)) (q (w 0xe3c18182b50136 0x12e426288231136 0x11fc27882690f3a 0x16e415c86d50ad6) (w 0x9cc00d86170582 0x1d1c0a881530012 0xd743b687710e06 0x64c0f3876d0e8e))) (q (q (w 0x9f400482010c46 0xa403e81e70aea 0x82c3cf810880fb 0x6ac35c803503be) (w 0x2aa076c0290472 0x30400480290506 0x8044bf40ab853a 0x20f20abc00903fe)) (q (w 0xf2c3b841c1846a 0x17a407741c38c86 0x3ba113c0090397 0x4190423582ea) (w 0x15dc2c282ed12fa 0xffc2d288450752 0x105c20a89370786 0x15bc42e887f101a)))))))) (q (q (q (q (q (q (w 0x61a985670ada 0x97c13481cb0da9 0x444680090b2e 0x1bb400d86630ee2) (w 0x119c44687570e2e 0x1c0c01883d50052 0x1d421841cb8732 0x39401a86b906a6)) (q (w 0xc444681cb039e 0x72e3b680090052 0x165c13482270da9 0x223451d4227911a) (w 0x16d42b882268473 0x198c376876d0472 0x8e2113c7710036 0x97c15f856f101a))) (q (q (w 0x1db4271888d044e 0x89e0e587030606 0x124341809301d9 0x1d421886d51636) (w 0x39401a829b16b6 0x1ca411381cf0356 0xa4018888d0396 0xab40ab41cb8012)) (q (w 0x54c10441578396 0x29e442b41538392 0x16e4008847f10ba 0x25fc4608703006a) (w 0xa4446800902a6 0x55c0e4829d03ce 0x7c43b681cb1632 0x2601880290012)))) (q (q (q (w 0x79c44682c10e05 0x27c2e140118396 0x105c1d983030386 0x159c2b7885d101a) (w 0x223406080ab0022 0x223403e8b190012 0x4600486ed0396 0x4434180c500f9)) (q (w 0x198c37681cb111a 0x113a004c0090036 0x1d1a008c1970316 0x16645da40098012) (w 0x20f403586b880fb 0x7fc02540ab843e 0xd94067805682a7 0x12d42d340578dea))) (q (q (w 0x1bc0a98a1b047e 0x21b40ef8a2b0146 0x20f455180ab02ea 0xbcc0098a20819f) (w 0x33c035806f02ea 0x21843794013907a 0x54c431805682a7 0x21c05586d90026)) (q (w 0x19bc037817505e6 0x20f404c86310146 0x4c5bf4057806a 0x64c0ae823f165a) (w 0x69c037805703c6 0x20f40ba86fb019e 0x2ac2d382231546 0x15e01480138d4e))))) (q (q (q (q (w 0x4c02b822300bd 0x15e51180088027 0x2ae1fb83f91089 0x2bec08c88c70295) (w 0x33e1ea86d10c72 0x35c088806f10dd 0x1b4408c80cf0c6e 0x22067c63915f6)) (q (w 0x11540d2415393be 0x1d244fa87410e8a 0x190404686d282af 0x15142ce82e4834b) (w 0xb141638ac0834f 0x220e4c5910387 0x106425381cb896e 0xc5c02e41cf86c2))) (q (q (w 0x7d202ec47708f2 0x218c02f41f186ae 0xac454241f58062 0x24c10080ec8413) (w 0x2304342804b0e56 0x1d2445183e70266 0x13bc3328a850e0a 0xa423c89bf145e)) (q (w 0x1d449e84250062 0x14cc10f86d70432 0x82414b40ed8536 0x22fc5424209846e) (w 0x89e0d582371182 0x1d22104c1ab0411 0x1d444180310862 0xd414d804b00da)))) (q (q (q (w 0x5c40cb8a27044e 0x804312876f06ae 0x6ac10480ed13a2 0xc2113c0710413) (w 0xa4c03980e504aa 0x82610481ab044e 0x24f400442278bfe 0x95652280088473)) (q (w 0x89418684b10965 0xae6067863084e7 0x5140a381430aad 0xbb648a8766828f) (w 0x22179cbaf0e01 0x2984342435790b2 0xdce1b9800886cb 0x2210bc2170011))) (q (q (w 0x130c004421d843a 0xea62598008871f 0x2223bc4b50011 0x89400444218842) (w 0x109e24c8426844b 0x2223dc4af0011 0xddc004437986f2 0x886110800886ef)) (q (w 0x22111c2230011 0x126421244a79192 0x12be4788008884b 0x22258c8e50011) (w 0x1e9c004436b86d6 0x12d64c580088967 0x2225bc7730011 0x25ec00444c392c2)))))) (q (q (q (q (w 0x138e4a38008898b 0x22277ca930011 0x1f7400444f19242 0x14764c780088a27) (w 0x222abc8ed0011 0x6140044569957a 0xa2e1458008830b 0x222bac5f70011)) (q (w 0x2cb400441ad835a 0x160624c8b488aef 0x222c2c8350011 0x1264578458b8c02) (w 0xc0e24c83028b4f 0x22186c30d0011 0x2d0c00440cb8196 0x16e64f580088b67))) (q (q (w 0x222e1c5d10011 0x239c00444098812 0xfa624c83e88ba3 0x222fbca270011) (w 0xa3c00441c5838a 0xc624c8030851f 0x22014c4990051 0x173c0044601909e)) (q (w 0x130624c84c08b9f 0x2200dc4990035 0x2da400441af835e 0x126624c84c88c13) (w 0x22264c6750011 0x74c004416f82de 0x183e34d800883a7 0x22226c44d0011)))) (q (q (q (w 0x9c00441dd83ba 0x4360868008804f 0x22092c1250011 0x67c00446058c0a) (w 0x184e5388008833f 0x222e9c5d30011 0x183455b400984e6 0xc6413485a084e7)) (q (w 0x185e0dc87d48c1b 0x4ba248c4910dd5 0x13a41f3462381a6 0x17fc08689c10062) (w 0xdd44ec462581be 0xeec39d462781c2 0x1aac24a46378e5a 0x19261a9892a8c87))) (q (q (w 0x1ea40188ba90051 0x436446538d9a 0x134c2688b830da6 0xe6436186cb0052) (w 0x1894335811d0dae 0x1b0432980550c96 0x196624286ae8ca7 0xe442a087a9033a)) (q (w 0x7cc3ef82a5054e 0x141c36986c10b8a 0x16d401880290ae2 0x1b3434486cb0826) (w 0x194c015864b0766 0x6638876 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436942665992095992667242488635774046830621),(2,1787965338231586822),(4,15168135282),(5,1753174),(8,127006882013353),(9,127005874454574),(10,13577348635934797389872),(12,15705260215),(13,12483534963),(14,12215115830),(16,788217906391629969),(19,1058466318552809536),(20,1917043),(21,1425454),(24,1785971),(25,15369207949),(27,819734300642762767),(39,581900130225930512271197724686),(40,544759809774612344493396189198),(42,100065759207481),(43,1058472919313989746),(44,106397794988027802357596174),(45,62870562861605474578579596),(46,71335294344835264269377550),(47,1917106),(49,128655343976476),(50,7969822190145161584776),(52,2292159902540341457798651953037343),(59,225331384312119664761597247502),(62,123323051687098434535866390),(65,7859258829188887683222),(69,15704932439),(80,120409074057373),(85,117269494288334069109948482),(89,1277980),(90,100615985537169),(92,7969808679346279465096),(93,7416487435122425118868),(95,1884256),(99,8043618172539943247899),(100,1916979),(101,121510666362994),(103,83567246057496),(104,222849156487367541195838406662),(116,8043618171432042995739),(118,8486344543255389225080),(119,15436537953),(120,11142545051387255144486),(121,129205167022126),(122,886434587192676242981433040926),(126,8117414156033902870561),(127,2398324453952106733582),(129,1967611635298214628990811881299983),(133,101250895091998261088796686),(134,1058448728514576498),(141,10551803339584254976022),(146,1022437526366052466),(147,10604380193),(149,702614322790277145),(151,10470162465),(152,3837386685927330725902),(163,247723820377620494),(165,119859250921505),(166,837753097937174585),(167,14905419600110310195234),(169,1017933926738837618),(171,8486322012607902048303),(179,126458267099310),(180,1396207697397170198),(181,1040455770481967273),(182,96218407903247),(183,8670811988390866919538),(187,1040455772025569327),(188,34155954870290006558785568),(191,71032878224385271357874344),(192,71946493676246668789299004826024402958),(193,222109201236019),(194,124257364779122),(195,4169401060404714799118),(200,1058472916629209118),(202,279794095952431733781381193750),(204,127008761127078),(207,15168397426),(208,128657490976801),(209,10994736881380184383498),(210,819738702582046743),(211,412439344547089440561368749610893110755334),(214,120960977428594),(215,124259243876466),(216,1053944579131490446),(217,120410953392282),(218,32947139713123221101887532),(221,8634062630275668721692),(222,29319845686869884500394006),(224,8523229028602338467990),(225,183622938517535),(226,842273745968218226),(227,34456821090474779031453702),(228,233650717581343),(229,124258908258418),(230,2271889873847502041422045460684834),(231,97863179329587),(233,842273747042017394),(238,8671010171516301705330),(246,10604183585),(247,13577348635934796931113),(248,4169428079252425007121),(250,127008224460978),(252,100066161795102),(257,4317051573089216389171),(258,747675611052908593),(259,31435871654542306642878486),(260,129205167054968),(264,10847144907794660253719),(265,849263441162063704976221536281),(266,15704997952),(267,100617462112370),(269,1292595221972615200),(270,12148170866),(272,102816619585650),(273,12282388594),(274,12550824050),(275,12550791288),(277,102266795671609),(280,1053959973032108121),(282,100617059360865),(283,102816485294234),(284,102815746965618),(285,846779546632380594),(286,64473683330876377718920003313610309666),(288,463043376060961994285355622414),(295,102816619552880),(296,12214730809),(297,6936818032816577257612),(298,126458266828914),(300,986375740105891990),(301,1072111387911702669827462397966),(313,11142617126028152455182),(314,56220917365828906513711120),(315,10551785333982039891993),(316,12416630957),(317,1022573837773095336522956595222),(325,1058466321506164850),(327,70730241089731879131857010),(340,247606446115881701997610811420),(346,945838393240854617),(347,36572404367797585294180384),(348,10200817688),(359,14794739153262386675778),(361,70729023352407690131652624),(363,119310770569368),(365,299615645461932312132623532057),(369,12987543773460409483296),(370,465523393786755840861655188370248951742470),(372,1445681871819456526),(373,12483125315),(374,128658296356969),(377,13208904651217364893760),(381,1288125153087315990),(385,117660227362905),(387,15705350362),(389,15704997955),(390,15167873138),(391,102816283877533),(392,3083225875400515832252913238269984),(393,1908873),(394,36574286124867380379582496),(396,119859251167286),(398,1504261105521393678),(399,100062068351030),(400,12175328519691929477130),(402,15705260128),(403,124807254859944),(404,1035911481474351136),(406,1616854395612930118),(410,155185875094005305429377068496044394020887),(411,819741997962543137),(412,7932928700348474990728),(413,68916704736807853516595336),(414,37887480728195765903539943364824760456),(415,96768432914478),(422,15053052125886106181698),(423,85769423691809),(424,12618117938603604238358),(427,1062978720179241074),(433,86868935172111),(434,711652310518538270),(435,1522279352254496851),(437,124259244089458),(439,986403777719517217),(441,120410953375858),(443,14430134386),(444,14698569842),(451,2028471240184721324206693374050310),(453,128658229903540),(454,963870386419859479),(455,16443154546),(456,11806735945873540644896),(458,1288065229636452369),(459,279805884528870633537433624608),(461,36574175471427282517884953),(468,134155586650226),(469,1945617168411000880),(480,12618117929805699014681),(482,123314123386405014953541657),(484,15237537589268316872726),(486,130568453148416927244681254),(488,14564376781),(489,98416962257038),(499,120960977658043),(500,8707854111269780349043),(502,66196436693305051794628622),(512,247616118703174372530829410332),(516,1053945128820097138),(517,8633859946850014077069),(518,1292580927314640918),(525,117570471175457090184601610),(526,26297162157928485549760526),(527,194621209395299),(528,129208120270962),(529,15705358563),(530,15436898419),(531,15705333875),(533,1540287703315832914),(536,66196436950019579624816654),(542,981851246267523162),(543,4665484102188652763256395961466894),(545,31435871654537908059422734),(546,1612345298024849446),(547,34155733405747540530479118),(548,819742001720664094),(549,10884029392041627942946),(550,1040449723704721522),(552,14631256160),(555,11437508310082001494038),(556,1589895470011703334),(558,102815747006621),(559,11843354684208932642848),(560,13282196222757367775272),(562,130869429999517199419834399),(564,12618036865013211652127),(565,4169401058205423108110),(567,12987219458760961687582),(568,12322934004627232448586),(569,15906463915),(571,134154512908402),(573,124808731189362),(576,12987052816778589110304),(577,103915862737067),(580,1917146),(581,269902968788146322503121567778),(582,36574175471427282584993817),(584,102265051283517),(588,15369453683),(589,123617129618052973334986786),(592,93696068076206599713513494),(594,10604445729),(595,986406529451376754),(597,15436537920),(598,36574175471417937675730958),(599,1017933926604423282),(600,842273746773524594),(601,1058473471284658290),(602,1062978720179503218),(603,986407080079966322),(607,103371643899066700337438802),(608,102266796138550),(609,120960977182834),(610,103366643630194),(611,7464798280505647068122456495882272),(612,71032804581537354640580672),(622,117657945636953),(623,2730433400723600564246),(624,15369715898),(625,8671014676764995158130),(626,1035914782559297551),(629,716156463458951214),(631,1099002568590942322),(632,1099002566443196530),(633,1751936541212622854),(634,36573843362457421347078166),(635,14315123789751604543522),(636,282280554242613596177798856738),(637,103371643899063401802555474),(638,1842008533760032774),(639,15089887040847405711394),(640,183628039012422),(641,767579650770084912868771586086),(642,3514655),(643,3547439),(644,750248187656341085507639566350),(645,15369224225),(646,1179729),(647,64987511112390551940628494),(648,3318037),(649,846779546565165170),(651,3514649),(652,3547417),(653,14206428078128464511811598),(654,124256962101362),(655,3383583),(658,12214599737),(659,3547423),(660,14499591230488700059682),(661,981886983952146465),(662,11437526291493953937430),(663,14499591248083033849922),(664,1783488131715776570),(665,12617998506),(666,1801504180029521972),(667,102261091606586),(668,31133418919791600020480025),(669,14942159963120948469775),(670,3186987),(672,411078048925822023393198867443441444667426),(673,10551974489564368805902),(675,3481903),(677,34155991687194967395319822),(678,6774587281134563412350251209130054),(679,963869287847886934),(680,34456821090472030252384262),(681,10588822942266880737311),(682,1589801458478759958),(683,986407080079573106),(686,3547447),(687,102815746203675),(688,1400676665629884454),(689,13872496542763753201720),(690,86867861430287),(692,8412701704137785655410),(696,3547457),(697,107295856132375647535620130),(698,1058472918307479666),(699,1099007517198532722),(700,100957481266341228285886534),(701,3252579),(702,14942313105852063088706),(703,15052993570294320398402),(704,12483190880),(706,124259243843698),(709,124259512279154),(710,1035927977369919527),(712,3481935),(713,3514703),(715,11806208973589243494429),(717,29319845722928921377816598),(718,3449175),(720,14631256184),(722,500915750973232424705161973518060919259202),(723,102265185525790),(725,837753099548024890),(728,14508844018487257410486286),(729,990912328974811250),(731,8560329705972183711912),(732,571997215002210520882378014834),(733,1062978719843836079),(734,2373324208112046637570627813646370),(736,1441253589946597408),(737,1042382087290659613793833115686),(738,11806425149670160719904),(742,297137347494716231541116469282),(743,990912329042026610),(744,842273747041992818),(745,1058472920387731570),(746,986375740105891982),(747,711652308370792478),(750,12987052816778924843040),(751,2951812335760220307470),(754,3383667),(755,120960977617053),(756,127005942538415),(757,7932924208287813410846),(758,96217870901278),(759,2730433392477196206094),(761,36574286156395326617550880),(762,129207784661197),(763,1058473471284396146),(766,36574175471421786637598734),(767,1917115),(768,15369388146),(769,299615645461891771489036132384),(770,124257364795506),(771,102816686727334),(772,8486344547653704138866),(773,129207784399021),(774,981886985562497081),(775,129208119681138),(777,100616455315570),(779,91277921235013572783104045),(780,31435871731103500308176927),(781,100953866267494516076699679),(782,810742502202146832),(785,87421577461793),(786,118210050777247),(787,8523422703179806269590),(789,819740898450939932),(794,34155733468806181718056982),(795,119852807954519),(799,8043618185727237677083),(801,61146921975065661993044060364001869858),(804,4169401058205691854880),(809,537330963712561360541651460150),(810,34155991687204313848086545),(812,129207314784426),(817,314456966705513915454893220988849695932448),(820,102816619479190),(831,711654510548230177),(840,1585333046042394656),(850,188030850195478),(856,65975060013085),(858,1058470170803519662),(859,12618009843414642122777),(860,1058448728716075162),(862,79172890796065),(866,26296202859679909463449626),(878,963872582959571002),(882,16617236411973846406574649498386112518),(911,13208332681419566800943),(921,299616552525263421529146122272),(924,113643491678320666228826199),(934,1035926881885814886),(940,56523849616816649693036575),(948,279794095989347741577211330592),(954,436896997509955606),(955,1504264404458881094),(956,1062970472500002995),(957,3383655),(958,11806208974138932191257),(960,2629919),(961,19647258430245742634549270),(962,26599578080260235488075790),(963,31133049948863736691679246),(964,126451421356128),(965,126454038577241),(966,69518842983037269615321177),(967,19647258394225192691089440),(968,10201464921),(969,14630649915),(970,1589806406348177440),(971,2941215),(972,19647110820264355939172366),(974,3449209),(977,1860035030454779974),(978,837722313356206107),(980,1026940026482163865),(981,3383599),(982,6457076583911337951382),(984,36574286124865180886564896),(986,13872496542763753201752),(987,2892063),(990,29319661219450040407744537),(991,36573843430029008950460454),(994,83567246254135),(995,8080642281021287686286),(996,57128054056024804384047118),(997,96722588789153246367678496),(1000,26296534923593984359268377),(1001,1058448728514674830),(1002,11142297321521979711530),(1003,1058442131310518414),(1004,1771099121151472033814),(1007,11806425149669892284448),(1008,981870488190722141),(1010,16926990828142991851642902),(1014,14631256171),(1015,120960977617055),(1016,127008761258150),(1017,1288055334098952214),(1019,1020099166546597742856454406176),(1021,11437526296992653131814),(1022,36574175493948582075834438),(1023,36574286196933771651383344),(1024,4169256927072885145631),(1026,34154552733070276901994527),(1027,19647258394216945615552526),(1029,123616834470152191827386402),(1030,3514721),(1034,3449143),(1035,3579078221848289452046),(1038,33853022344527157685223464),(1039,34154552733070276633559054),(1040,3383607),(1041,36574286084320138514333728),(1042,11843201539279130247199),(1043,2810167),(1044,128657491673142),(1045,2810143),(1046,26599578080272879938953242),(1047,3383639),(1048,3088727),(1049,2547999),(1051,1292563332980850710),(1052,3247018815225808371782),(1055,125359158419656),(1056,117659958714422),(1057,12654903332112488210463),(1058,14315123807345938333762),(1059,103366643802285),(1060,819741997224288271),(1061,102815075917977),(1064,29319845722916825407553568),(1067,1062978718233223343),(1069,19647258394225192422604814),(1070,3383631),(1074,15705260218),(1076,10551929453568162258958),(1077,10201014327),(1079,120410617389210),(1081,13208413754460270542886),(1082,19647110820264355939139598),(1083,15369650290),(1084,14508844000472858901004302),(1086,102816686727321),(1087,3481969),(1088,8117346603139205382289),(1091,968361341596418201),(1092,103366643761203),(1093,11806208973589243486237),(1095,1544801199621603384),(1097,113647623771502378138214455),(1099,127558851551271),(1100,13872496542212319518776),(1101,13872496542762679066649),(1102,128649974456375),(1103,19647258394225192691040270),(1106,13872496542762075086873),(1107,13208332681418425950255),(1108,87421577265242),(1110,113647513365766309310562358),(1113,1026941125658230984),(1114,120410953302203),(1116,57124143269711187126960142),(1117,19647258430258388293386262),(1118,120960977617083),(1119,842269349196808334),(1120,1058448728514699406),(1123,102815075917981),(1125,3449191),(1126,8412710711340798935190),(1127,118211594494102),(1128,120410617782426),(1129,120410952949902),(1132,1693488158186733624),(1133,1035930730914758806),(1134,1035928531555958934),(1135,1035928531287408799),(1140,12987016787981636993041),(1141,4169450606599229636640),(1143,129207314784410),(1145,1058466321506099357),(1146,12986944727638752886809),(1148,19647110851799450076315670),(1149,127000640020519),(1150,118211661480048),(1152,11806425149670160793647),(1156,16926990841650492131688462),(1157,986391685037965471),(1158,8670992143371883397274),(1159,4169401060405654667278),(1161,29319698144468883111936022),(1163,126451354099783),(1164,29319698112917294823981070),(1165,10551803340134145040406),(1169,1657386792527863856),(1170,986376289995956366),(1171,1585329197751697440),(1172,1504246260704862239),(1173,3579064711052293357600),(1176,67132504457827065467285634022837059613),(1177,29319698112917294823981078),(1178,1657386792527921249),(1179,1585333595798052896),(1180,1860048775021150278),(1183,1035914782559707169),(1184,4169450606599229489222),(1186,7626485626920758319577906935300162),(1189,10551929453568162258970),(1190,289712427268365160154757873716),(1191,13208413754460270772294),(1193,1044962122311319752),(1194,34155991763778153507848224),(1196,4169450606599229603872),(1197,36573843362462369485094944),(1199,12987052816778589241376),(1201,4169432588352093552672),(1202,990912328102273183),(1203,13577312604388730609711),(1204,118761685926043),(1208,720663362091008142),(1211,34155991687204313848217632),(1214,100957333674372041076719688),(1217,2744641),(1218,986391685037818015),(1219,11806353092076122857497),(1220,119859250970654),(1222,981886980864598043),(1225,123624987840963528620261399),(1226,465561775529117575924051373723523234676770),(1227,13577312604388260847663),(1228,100616052662426),(1229,8523422704279586791623),(1230,121508585685146),(1231,6510223424),(1232,103366643867802),(1233,16926990841650492131713038),(1234,79169132552207),(1237,123615100291544634567647238),(1240,846779545021571226),(1241,12987327536355925737504),(1242,9664847919),(1244,122105197422654854925770786),(1245,986403780672577695),(1246,819754099772031030),(1247,120409073991837),(1248,1058449279075868826),(1250,120407194804366),(1251,14765744330),(1252,1044962122311000233),(1253,12214255646),(1254,1058470171877269679),(1256,1040428282691272873),(1257,15704998008),(1258,1026941125658214554),(1259,571996609764109550677863374870),(1260,69823878784448976383066262),(1261,126458267320470),(1262,126458535796886),(1265,1040432681274695830),(1267,118210050654367),(1268,10551803340134145040398),(1271,1040450275608436886),(1272,120410684514446),(1273,120410080534685),(1274,1035927976296177703),(1276,87421510402063),(1277,74051170959814380025741344),(1278,129207784546474),(1279,1504258906229702670),(1281,12617969311018801094687),(1283,26296202859679909463449614),(1284,1504264404458881038),(1285,34155991790804699544371238),(1286,86865713946639),(1287,986391134678106271),(1288,120407261962393),(1290,810742502202261534),(1291,14631256176),(1292,12215058489),(1293,98967590600768),(1294,102815008759950),(1295,36574286124867380446691360),(1296,127008761364646),(1298,126458199072832),(1302,34155733486830477442932768),(1303,12550774954),(1304,128657559011482),(1306,1860043276859138130),(1307,127008761110703),(1308,129207784300717),(1309,1585329197751664672),(1311,981868288160776281),(1318,34155733486842573278617614),(1319,120410080772283),(1320,65289410557456870878118033),(1322,15638143161),(1323,71032915316044996990574763),(1324,10201276503),(1325,1945606172422307854),(1327,981870487184056384),(1329,13208337187767973240879),(1331,14362542169),(1332,123314123386407213708361757),(1335,100616052662429),(1337,36574175471422336863240230),(1338,702614872478982169),(1339,127008760987814),(1341,128657558823063),(1343,824246703410593945),(1344,8707921672960638042284),(1345,511822898926746058105587992600947309428764),(1347,86867928817694),(1348,12617998487),(1351,824258249557745814),(1352,129205234262191),(1356,120410080764061),(1360,118210050850999),(1363,8375664084311025746090),(1364,102816485359770),(1367,15704998003),(1368,1058448728111824942),(1370,69518842685763405895426071),(1372,98967590600800),(1373,1035927977906790439),(1375,34155733486820580227538966),(1376,1504242962169978911),(1377,11437373169657520111647),(1378,8117382631936224346265),(1381,113643491624268673533354039),(1382,15705260144),(1384,6715425585332478287929),(1387,65288783422209257534333078),(1388,12550750269),(1389,128653464518689),(1390,12483190848),(1391,1026919682966642856),(1395,1950076232918024206),(1396,128655343992862),(1398,128655344189494),(1399,837756396002205711),(1401,34155733468816078933450784),(1406,119859250921496),(1408,463043377573595008880301309966),(1409,98967590600816),(1411,837753100084912186),(1412,1035894442332856384),(1413,1585350638228439072),(1414,702645112270495777),(1416,15704998000),(1418,128658297012326),(1419,981886985429156008),(1422,34155733468821026131673119),(1423,31133418919791602235424800),(1424,819738700904136727),(1428,120408805474463),(1432,102264246001680),(1434,102264782872600),(1436,128655343943704),(1437,119859250855952),(1438,10134224954),(1442,126458468450406),(1443,963869287847886937),(1445,12483190896),(1446,14362214489),(1447,12483231859),(1449,117660227149882),(1451,15704997984),(1453,1058448729051619482),(1454,13208765039629923311714),(1456,120411020517559),(1461,128653061865505),(1465,102815008759953),(1466,14631256128),(1468,788217356233130129),(1469,116010759012502),(1472,34155991687204313848209440),(1473,96722736381154319414001696),(1474,299615645461932316530670166048),(1475,3579082722150455705617),(1479,119857371365409),(1480,119853277724753),(1481,127008962429102),(1482,10604478497),(1489,8782530966338704686193726175051807),(1490,12987016787981905428497),(1491,282280554353321082217820389410),(1493,8296213649545309759541139105619982),(1496,15436537968),(1497,11142342363015744405542),(1499,1072087206259336866963938205728),(1500,14698496157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565088 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d622d835b12a9 0x19d42be80011261 0x134436986c103e6 0xecc36186890d96) (w 0xffc1fe86d70732 0xac325866307f6 0x4cc36046638ca6 0x198e364864b0cc6)) (q (w 0x1b040998b850da5 0x1b5c33186cf0d92 0x192c1d986530056 0xb4416b46538982) (w 0x198e1d989b285af 0x1254153845b0369 0x29a222dc2c1092e 0xd427f846b05c2))) (q (q (w 0x2e0c0d581e104de 0x7cc0fd81f70056 0x1b4c1a9845b03ce 0x1b0c34486cb0dae) (w 0x1b041fe800b0766 0xd44ff86ce85c3 0xac0d581e113a2 0xa20f0c1e703e6)) (q (w 0x134443f86bf05c2 0x16d42d7857109aa 0xb8632586530cc6 0x4b43358a110c59) (w 0x1b1c1708119023e 0x2142096c64b07f6 0xb860d583b315b2 0x78454882ad1379)))) (q (q (q (w 0xac0d58a2f05c2 0x1b2c369835300d2 0x16a442e86c30d12 0x4cc01484c10826) (w 0x1b041d986530016 0x1b244e5864b025a 0x7419b86c0825b 0x1c14358866483c3)) (q (w 0xb8635e8704855b 0x2dd422881371675 0x193409986e0866f 0xd6420843fb8db2) (w 0x924108824689ff 0x4ae09a812a8423 0xae40958a750ded 0x1bf4099865c8257))) (q (q (w 0x61c37b46538e82 0x12e4277418787ea 0x1b3c4a787b50832 0x1b3425b85b905be) (w 0x1ea450c88ac8b73 0x101436985b903ba 0x16a43bd86cd0806 0xfd420985ad0f3a)) (q (w 0x15a2201c6d703c2 0xc360a9830d00da 0x6c435145b98d9a 0xa3c2f780351092) (w 0xc241c982dd0646 0xec42ab847705be 0x38403580710cd6 0xfbc18b80c1035a))))) (q (q (q (q (w 0xdcc36681e10b66 0xc26366883f051f 0xecc364840314f5 0xa3c18482d1119a) (w 0x192a1c9c6cd06e6 0x46c4e54403880e 0x16d429384070c96 0x7841d986c91476)) (q (w 0x233404383cf0c5a 0xdcc147830905a2 0x1b4c1c986bf0d9a 0x46c03585568237) (w 0xf427e83c48613 0xd1c209834b0086 0x147c2c885a90682 0x246c201434b8a46))) (q (q (w 0x1fcc351810d0d7e 0x1b0c34486cb0696 0xb7c14783f503c2 0x18b418b84b7010e) (w 0x129c052866b0136 0x1b2408d85570612 0x16e44cd84228613 0xa3c366811b096e)) (q (w 0x21043d1411b8612 0xcac1b389270b52 0x16242cc8321059a 0x1ddc1a289930046) (w 0xf540f086c30d12 0xd4c233811b0016 0x16a44208a3a851f 0x46c0f0828f10ba)))) (q (q (q (w 0xb361be842a851f 0xa3e364828f0da5 0x17cc25c83790aed 0x1b4c36b86c906a6) (w 0x12cc229839d03c2 0x46c00582e70d9e 0xaa2147c28f05be 0xe5c0df8189045e)) (q (w 0xd4c4cb87df0b8a 0x16bc43f85b50ae2 0x1a8c36081899476 0xa401888f30da6) (w 0x1b2c1d984c109aa 0x4b407381e10d12 0x10d44a9412d8d92 0xc2621982a985aa))) (q (q (w 0x2ea190c5c113c5 0x443d682f1154e 0x11740368067064e 0x6ac35c89c103be) (w 0xac06f8a21084e 0xc9c27385ba8023 0x5c401481ab0a66 0x1c02008c02b0022)) (q (w 0x9a415f40bb830e 0xbc616f846a830f 0x61a1a5c6250055 0xc4278436788be) (w 0xdf627084330872 0x2b441c9c16514e5 0x1b343a6875d168e 0x13bc278854f09c6)))))) (q (q (q (q (q (w 0x286c21a843905aa 0xac0ac815b02aa 0xe7621b84330b76 0x4f402d88c70065) (w 0xd4023863b0cf6 0xb9c3c3861d0f7a 0x90c5c9874d03e2 0x10cc2dd802b03e6)) (q (w 0xb641af8a1b086e 0x1d5439f835305aa 0x5540ad81590a9e 0x16e01a84308067) (w 0x10cc2dd80a311b5 0x165449441f1886e 0x10a42858a151746 0x55450d870f0d2e))) (q (q (w 0xb9c0f8815902b6 0x10cc2dd802b0e9a 0x56c0ac854f086e 0xcc36682a902aa) (w 0x10cc2dd802b03e6 0x56c0aa8a1b086e 0x1d5439f835302b2 0x11c3e3867a8067)) (q (w 0xac0f9805d006a 0x286c21b84330b76 0xd4c0ac815b02aa 0x141c1e6405d8e7e) (w 0x6740f8c4550faa 0x59423c875d15a2 0x1743668b930e9a 0xac0f9839d0066)))) (q (q (q (w 0x286c21b84330b76 0x1d540ac815b02aa 0xc5c4f9865a8067 0x5e441c81330a16) (w 0x138c1a9874d05ce 0x21dc2a78b4706c2 0x10cc019849909de 0x286c21a843905aa)) (q (w 0x1cfc0ac815b02aa 0x26c428540338eaa 0xadc14682910232 0x7cc0b2875d08f2) (w 0x2e4c105802b0e9a 0xdf430085bb0d9a 0x10cc019803109c2 0x56c0aa8a1b086e))) (q (q (w 0x17c2019c75502b2 0x2d1c22a84cf146a 0x153c50d875d15a2 0x1d340aa815b02b2) (w 0x56418384ef0eaa 0x13c443b836102aa 0xe2c21984390052 0x13bc184815b0066)) (q (w 0x10cc01983070052 0x4a438040338872 0x5562ec849680bb 0x2a0acc8430741) (w 0x21c16f83a7074a 0xcc16e415b86c2 0xaa601987a8851b 0x22ca0aec03302b9))))) (q (q (q (q (w 0xcc4ea42b78066 0xb6601989d885ab 0x15a216ec0331199 0xcc19e43078066) (w 0xcf60198ade8613 0x7721afc0330991 0xcc31341dd8066 0xcee019833a86fb)) (q (w 0x14b2019c0330619 0x1b94058430d811a 0x1a921c5c32f015e 0x11da1cec7070126) (w 0x1fc414643c589da 0x100e26d8708879f 0x1c2a213c45311b1 0x261433884298252))) (q (q (w 0x1f7c15e8119053a 0x10ae38a86f103e6 0x1c5416382c50eed 0x10d649c85668867) (w 0x10de42e84330e15 0x9a421b85670855 0x135c38487190de2 0xb2c16288a68857)) (q (w 0x117644487fa8873 0xb1422fc7770e15 0x7242b64479858e 0x1c540f984290586) (w 0x46421a82c28393 0x7cc16382c5130a 0x159c42e8ac0886b 0x10d433884290586)))) (q (q (q (w 0xb1c16280310e16 0x1c64134871503e6 0x70e42e81c2886b 0x91401a88d30d49) (w 0x283c0ce8bb303ae 0x12a410581c30ce2 0x1c540f982c90596 0x70e2f2882f0f56)) (q (w 0xb140718501022d 0x19c2122c031058e 0x92404382450392 0x208442e81c3093e) (w 0xa7415e80310ace 0x7cc38c8269086a 0x70e35486f10e2a 0x24043ea829d0a05))) (q (q (w 0x17242b885070aba 0xb2c1628165129e 0x726134871503e6 0x13dc22982330ffd) (w 0x1c340af81610bee 0x1820b0c7150d1e 0x17dc2db818b031e 0xd2402984530c2a)) (q (w 0xd443f84950926 0x90c22e81d90ab2 0x464210871503e6 0x724388835708fe) (w 0x7bc5d3418b8d52 0x1eac40a85d9048e 0x14f40b0818b0a8a 0x6dc1ab81a308fe))))))) (q (q (q (q (q (q (w 0xc347870d033a 0x9a438a81f304fa 0x1aa438981c90e22 0x63456b4003853a) (w 0x2b42fb85b70c66 0x132c26684530766 0x21c10583a90972 0x1084121824b048e)) (q (w 0x58640a879d0232 0x125c267840f0e15 0x5840af85f708a6 0x15143d5879d0bb2) (w 0x2b4319418b8e2a 0x56c10580bd0492 0x12e41d985770752 0x20542ce84cb099e))) (q (q (w 0x2b608c84210f3a 0xd2402980610c29 0x65c05685db092e 0x29dc0cc84530626) (w 0x57c01a80570bee 0xc0c581d503ae 0x1084134871503e6 0x1aa438c81c90e22)) (q (w 0x2b2001c1190e26 0x17dc0cc84530626 0x15ac0b0815f00ae 0x1c540f98003057a) (w 0x724388842104d2 0xe38986a90e32 0xc16184370acd 0x1bc40f9871904d2)))) (q (q (q (w 0x70c354842b0e2a 0x171c2c9845e8007 0x1084388843900a7 0xb1c16284030066) (w 0x1c4c36d87150d52 0x1b6c26a800305d6 0xeec38540038006 0x1c1c16482c5073e)) (q (w 0x167c2c8845e80c3 0xc38c8061015b 0xe38a82c7058a 0x1c64029c053129d) (w 0x1c4416582c7058a 0x2b41ce415b8e2a 0xb1c16280110ce2 0x28bc0ad81d10e2a))) (q (q (w 0x260c5c140ad8006 0x1c6438582690eee 0x189433886f10852 0x1c5416382c5015a) (w 0x135436d80290356 0x5ac0ae40ad8006 0x10840d581850c16 0x167c2c8847882c3)) (q (w 0x1c64384803300c2 0x10840b086db09b6 0xc2a001c0030e2a 0x56c05680030bfe) (w 0x18621080328007 0x20e4056c3bb0e31 0xb2416382c506a6 0x162a0b5c70b0e0e))))) (q (q (q (q (w 0x29c361418b8842 0x113438a816b0006 0x1c420cbc0030d86 0xb1c162819700a6) (w 0x5ac38a87190596 0xf2c49540538e2a 0xb1c162871906aa 0x185408c88870c66)) (q (w 0x2a406981110276 0x24920b5c0030d86 0x4ec1a38031006a 0xd542cf86150b22) (w 0xb1c1628839073e 0x14c0b587070592 0x27412c8030832f 0x1b0c0cb83bd0c66))) (q (q (w 0x14c0b587070006 0x65e09d802082d7 0x1c520b5c16b0e15 0x4cc16382c50c92) (w 0x1b6a056c0ad0de2 0x1b0c02984d5043e 0xac40ae41c38006 0x1b6c071890b1552)) (q (w 0x63402984d50062 0x2a40e1825704ba 0x5ac32880ad0e0e 0x2b638580030d86) (w 0x5ae12d81f30e29 0x149c161816d0211 0x157c160416d8ae2 0xd40f385710bde)))) (q (q (q (w 0x10cc3e981df0b2a 0xb1c16281750356 0x1bc405686710252 0x1b6c0ad80290e16) (w 0xc361805309aa 0x1654043816a80a7 0x1aa456084df008e 0x2b4338812900a6)) (q (w 0x1bc416382c50e16 0x2d6a001c0030d86 0x12742f9405381ca 0x2b61a9845502f2) (w 0x41a03ec4fd00f9 0x1baa0adc03d019a 0x97c303416b849e 0x77c01a81e70f32))) (q (q (w 0x74400981ab0fa6 0x14c01441c382ea 0x3bc2c040538062 0xc82029c0530393) (w 0xd40438571040a 0x28ec48c89330b6a 0xd4c0ba81d10026 0xecc5b0830283ab)) (q (w 0x70c0b5858103aa 0x1354014803100a6 0x7cc1fe845a80a7 0x2d2c326806906a6) (w 0x2d3c268801b0b02 0xc26a86e30d16 0x148c28f887f0ace 0x40456e8aef020e)))))) (q (q (q (q (q (w 0x14e029802b09aa 0x1e7440a84570995 0x48413387e482d7 0xdd405382d88387) (w 0x1e043be41df82ce 0x1552090c12104ee 0x48c50f8413093e 0x27e20f7c26d0112)) (q (w 0xb72102c03101c2 0xc44e3840506ea 0x9661f282dc848b 0xec415a82df0c91) (w 0x16045a58b4f06ea 0x91418b801b172a 0x5ea102c031040a 0xf9a0bdc7d31182))) (q (q (w 0xa4018832304b2 0xc410288b5040a 0xf9c2748a88840b 0x7ba122c2050062) (w 0x2cd41fa85810796 0x26c1f784c10cda 0xdd403580a7014a 0x91426a8031169e)) (q (w 0x196401841ef840a 0x8dc0ae42058052 0x9160d588c1117e 0x7bc1a983750861) (w 0x2a8412842b58062 0xc4072825f056a 0xaf617482c2856b 0xfa4084808704b1)))) (q (q (q (w 0x152428485050906 0x23bc0d981ab03de 0x1632162c0310052 0x76c0af87f101de) (w 0x11d40f98681058a 0xc40d988ef051a 0x6ac01581ef033a 0xf9a0d9c2b50052)) (q (w 0xaf2162c3170176 0xac01882c50366 0x7bc15a819d0356 0x6ae01888b50052) (w 0xc40d584731169 0x6ce1bb83ac8357 0x20a0e1c1c30e01 0x5440bf408386da))) (q (q (w 0x2b0c00f81c682a3 0x15744a58869049a 0x23d20bfc0030a4e 0x1e545d241c78aaa) (w 0xfdc4a642b5826e 0x1da15ec00307f2 0x11c085834707be 0x17dc21383a880ef)) (q (w 0x82c0af805f0842 0x20543ce82490496 0x17c03883068217 0x17d40ee42c58912) (w 0x27ba163c4210aae 0x2da164c28d03ba 0x4644e4819b14aa 0x295c3248a8102ba))))) (q (q (q (q (w 0x87403382df142e 0x16140e583b108a2 0xc5c1688377035e 0x27f40d982d70766) (w 0xb241638485096a 0x19e162842106d6 0xc022803f09e5 0x4ee09d8970816f)) (q (w 0x66e25d84bd1039 0x6ce1d782df10e5 0x1a62162c38f0aed 0x5260a18149088a) (w 0x252c01a80c10489 0x6940e342c790d2 0x4120e3c6d30c82 0x1d12164c2491066))) (q (q (w 0x2c42165c3f50bba 0xb46014805f0442 0x19c110824f11b9 0x23f44ed42d7814e) (w 0xb5e053806705ae 0x2d2c12780e503bd 0xa620efc2d70062 0x2ec090829d0356)) (q (w 0x26c3408b950c82 0x9640158745014a 0x23bc35c886f062e 0x1b4c07288b507ce) (w 0xdd40f7803103be 0x16340e140bb8062 0x1a0435c86410056 0x21c052806b0136)))) (q (q (q (w 0xddc0e5842104aa 0x8940ef86d30176 0x2d2a05dcacd0062 0x183c02f412181ca) (w 0x1ac0e888dc8357 0xe5431041c380e2 0x147c4f480350fae 0x6340ae888b0ace)) (q (w 0x95c12e825f047e 0x70c015423f8e02 0x162c2118477047e 0x1cc038806b0182) (w 0x198407286eb0d02 0x36c07087010cfe 0x9520e1c0e51696 0x10c03e423f80d6))) (q (q (w 0x14842ce8917007a 0x8fc39380931296 0x1a0406083d50d3a 0x4840e186d301c2) (w 0xb2c028407d8006 0x14412a872680a3 0x41c28f85a90ede 0x1a0403580c100fa)) (q (w 0x70c369876101c2 0x36c0708b950242 0x1a0408f874480a3 0x6ac028406b8cc2) (w 0x1460728b4b00e2 0x1dbc3a28791143d 0x19043b7826d07ea 0x1a04091874480fb)))))))) (q (q (q (q (q (q (q (w 0x190423b84b900fa 0xc1c052809b00da 0x1f61bc805107de 0x47e1bc805110dd) (w 0x1ac48d87b70bb9 0xfd43a2811f0cc2 0x1bac1bc805107de 0x1c9c34080930ede)) (q (w 0x21bc248406b80fa 0x1dbc369870106ce 0xde402883ef07ea 0x1b4c03e87450e4e) (w 0x21bc586874480fb 0x1ac1bc80511422 0x1b4c121807d0232 0x3bc210805e80d7))) (q (q (w 0x1ac111858b0e8a 0x89448681ca80d7 0x1441bc83f300d6 0x1ae1bc80511462) (w 0x143420a407d9696 0xb2c23285b4823f 0x233c3b782510e4e 0x1c0436982d506de)) (q (w 0x1b416e41218d02 0x14403a88d1117a 0x13a44e041ab80fa 0x4f412881c68387) (w 0xfd410581210222 0x198438087450266 0xac5c3862110de 0x1d1438081330386)))) (q (q (q (w 0x6ac393886f0cc2 0xfcc1fa83171462 0x1d403e88bd043e 0x22f2090c05100da) (w 0x4ce0908051133a 0x1b4c077817304b9 0x1bc090876f06ce 0x6ae14e83750e4e)) (q (w 0x2d340cd826f1045 0x2c040f489b90ede 0xffc2be8845016e 0x5f43a281ab07fa) (w 0x6a414e86611606 0xa6c14a80a11552 0x1ae401587530d3a 0xbd41ba87010242))) (q (q (w 0x23bc0998371051a 0xc03585ff00a2 0x2841a7870080a3 0x14603e812100a2) (w 0x4e43a287e1023d 0x1444258b730232 0x1ac0288a1680d7 0x1f618e876680d7)) (q (w 0x1f408684db0dd5 0x2de408b80350a1a 0x217404b80510e6e 0x2dcc0268a1c80fb) (w 0x16a403e8051142e 0x136028806b0062 0x14402680df142d 0x1ae0ba8612809b))))) (q (q (q (q (w 0x104a03ec0a500cd 0x1d1426e87e1161a 0x4860288792823f 0x48437580510175) (w 0x28c01881c48177 0x48437580df00a2 0x15c44c387008267 0xa74187811f0b6a)) (q (w 0x1b4c0188225098a 0x1443a280bb0266 0x1bac06f804d0c82 0x594186404d8242) (w 0x1ce03981f4823f 0x1334209822d0579 0x147c17b879d0b52 0x20b449986c50a42))) (q (q (w 0x4a4090c0931296 0x1b4c3a9870104a2 0x26c1d641338ede 0x1600180048273) (w 0x10020cdc0030b49 0xc16741ab8006 0x71e00188448387 0x14ba0e5c0030afd)) (q (w 0xc27941e98006 0x93e00189aa83eb 0x265212cc0031289 0xc29d425d8006) (w 0xb2e001841a857b 0x29a20dac0030369 0xc06842cf8006 0xb5e001855081a3)))) (q (q (q (w 0xe1a0c0c0030301 0xc5d542d98006 0x1a6001806885bb 0xcd2174c0030699) (w 0xc5d142eb8006 0x6001800085ef 0xe2a055c0030155 0x79c0f140038006)) (q (w 0x39c074430b8056 0x31e08080c681cf 0x14e2074c0a70899 0x10344a5431d877a) (w 0xdcc1f743218126 0x71e0fa81c6866b 0x88411d43479132 0x9a425084cc8443))) (q (q (w 0x1c1fc82d88477 0x2bc209841705fe 0x156c28b880d0162 0x268c12482c9003e) (w 0xa16cc0890246 0x104c20b8007019a 0x203405881050a86 0x22409185170a0a)) (q (w 0x1fc28881828007 0x8b409180af0712 0xbf41a382d6800f 0x105c066800d07f2) (w 0x16d408285430826 0x1c28a85190a3e 0x226c267824b045a 0xb6400185f90ab6)))))) (q (q (q (q (q (w 0xe1e581230112 0x4ea003c09716f1 0x174340400d812e 0x1b64094866c80bb) (w 0x3361a983ec80ff 0x21c1264123808e 0xb9c1de87848277 0x8b6052837c8307)) (q (w 0x28ec11783010b99 0x159c2d482c10586 0x7060e089e285b3 0x22e2123c15f048d) (w 0x6d449a42fd810e 0xbfe0fd81f708c2 0x3c17c81f50155 0x56c1ed83410686))) (q (q (w 0x2ae04d8556801f 0x1d020adc2ef0519 0x1fc37042f9927e 0x7940c9833c80ff) (w 0x14ac22841e383c6 0xdd406d836e867b 0x47433640db972a 0x1743a2411d8c9a)) (q (w 0x95604d82548683 0x6c1a3c4070669 0x12940a5812b01ae 0x27c03382548297) (w 0x13541fd409f8296 0x2b7204fc09f0036 0x47600d84d5023a 0x27e04f80db0679)))) (q (q (q (w 0x21604282ab01ed 0x46401682af04a5 0x49c5ca84a5013e 0xce40c98308805b) (w 0x21407c815d002e 0x46406c809b0102 0x49c5ca84a5013e 0x8640414085805a)) (q (w 0x294400b828d02ba 0xcec06c809b0102 0xb4042802f0552 0x4642528b95024e) (w 0x4644f34017813e 0x2daa00bc09f002e 0x4640d08adb1422 0xbe0cd8926805b))) (q (q (w 0x14d2041c08700cd 0x1e4182832f0386 0x104c45284cf00f6 0x17c405780b1082e) (w 0x156c4108517101a 0x17c014820b0492 0x73a03cc3cb04da 0x59438f824d0416)) (q (w 0xc541e485a880f7 0xa84160408591ea 0x2be1758912813f 0xaa058c10b0b59) (w 0xb1c17d40db848a 0x167411d83a081ef 0xaa07cc79d102a 0x2e0c015414b82c2))))) (q (q (q (q (w 0x64e3d2872c82c3 0x66e16387811705 0x76a048c09103e9 0x278a0e1c1450286) (w 0x7fc0a841cf83c6 0x78e049828e82a3 0x73a0ffc55310d1 0x72a0e0c1750382)) (q (w 0x19c00541cf8786 0x70210cc0870126 0x2dec287423b814e 0x5d411d8035014e) (w 0x8ee16584f6814f 0x9161a982d9092d 0x28da129c1c10055 0xf642ef428f8842))) (q (q (w 0xac577806907ba 0x1b841a98865051e 0x136c08086e30d16 0x2004147802a8557) (w 0xaac36f8865055f 0x249c0078a3a8557 0x14842d6858f020a 0x1b841a982190216)) (q (w 0x1a2c37786bf0456 0xaac26d80310dc6 0x412007c031142e 0x15ac29081870506) (w 0x1b1c13482190216 0xaac00786df0e76 0x3e5ba8a170062 0x136c007810100fd)))) (q (q (q (w 0x3e0078101171e 0x5740ce848706ad 0x15d40af81731766 0xb061e086308557) (w 0xb1e161825f0bd1 0xaec27b809102d9 0x29c00582c703f6 0x16d4015857102ea)) (q (w 0xa94075892700d2 0x19340618353054e 0x1a2c37580530036 0x20344af40538dc6) (w 0x1f2c000c56f0002 0xf5400d864d00a6 0xd4c37786e308ce 0x2029c6eb0dc2))) (q (q (w 0x10c573400186a6 0x249c16581f50b6a 0xb3a048c0eb0186 0x29e0de8933078e) (w 0x246418d83c7039d 0x29c165803d0bbe 0x7ec40584f70122 0x61c16182a7054a)) (q (w 0x6c32680010123 0xf5402986bf0456 0x1a2c3718467001e 0x1bac37083530dde) (w 0x29e2ec824480a7 0x2822029c4d500a5 0x13c0c083170b2a 0x1b8c0808aef03e6))))))) (q (q (q (q (q (q (w 0x257a027c3530d16 0x3ae00582190162 0xa3c03086bf0456 0x1bac1a9804f0056) (w 0x108400786ef0dc2 0xa0c4a5404f80a6 0x5b62b58521030e 0x3a0e7c2690216)) (q (w 0x130a0c5c0530316 0x31433281f5880e 0x159c04f80a6848b 0x83413088ba813f) (w 0x7ec2e58529053e 0x21fc04f82ff03ee 0x6f4291851f076a 0xd4c122894b1266))) (q (q (w 0x1d6c35086d70ede 0x6f63ba84670876 0x192a106c051001d 0xa0c2b8886f030e) (w 0x16d41b080c1018a 0xd4c51d81591266 0x2c0de83bb041a 0x78c00784210066)) (q (w 0x3c0c580330016 0x56602780530842 0x2a0c5c2af0e89 0xcc10c810b02da) (w 0x1d240c586c90a4a 0x1084007804f02b2 0x14e56e804f80a6 0x141c02b815f01e1)))) (q (q (q (w 0x24642da82df0512 0x2c1dd895f08d6 0x4040098061141a 0x267c38286d9001e) (w 0x14c02787010dee 0x15740b480568027 0x24cc2da82df050e 0x2c1dd895f1226)) (q (w 0x4c36080330432 0x3c4cf80530842 0x13c37b87050db2 0x108430784ae8027) (w 0x61c085856a809f 0x4c080811c80a7 0x130c2038b9480af 0x4c0808b95001e))) (q (q (w 0x1774348401380ae 0x10b4217893480af 0x566009802880c3 0x6c20b4c01313a5) (w 0x2bbc015816d82ea 0x4041b983ed006a 0xac01a816c8317 0xfb20b6c6350212)) (q (w 0x70401a8a2108f6 0x7cc0c041b182ea 0x21c0d8802b008e 0x17c2da852702da) (w 0x62c0058b5312be 0x1a2c37086eb06a6 0x3c0ac80130dc6 0x3140dd416d82d2))))) (q (q (q (q (w 0xb4423d81d50182 0x3a400583bb00be 0x200416840e9946e 0x4c00780e90056) (w 0x2d5c0b6816902b2 0x136456d40e98026 0x404074807f80fe 0x23c08440e98026)) (q (w 0x62e04981ce82db 0x2c1a0d8c3070015 0x42a055c3b30156 0x28ec03385ad010e) (w 0x8ac35f80ab0377 0x8ac375835301d6 0x5a40ac800f0d7e 0xa0c02940ab81d2))) (q (q (w 0x19c10580870592 0x3ae08d826900be 0x3ac005818b15d9 0x5a40ac800f0156) (w 0x4c5ab801301d2 0x3e009810100fe 0x1fe0a18bb30d39 0x3e009800f0429)) (q (w 0x72435f822b0121 0xd4c00d864d0002 0xc45a783d508ce 0x3c375868b0dc6) (w 0x2ae0fe82b48123 0xa42c084d50121 0x125c0df848a8123 0x9bc13882bb002a)))) (q (q (q (w 0x24456e40e988aa 0x1e7454181868123 0x16d42d681f70ae2 0x1a2c371892712c6) (w 0x2b144408b1702fa 0x18bc59d813f0196 0x1afc11580030156 0x39c060809101de)) (q (w 0x263422a868b0dc6 0x168406386df07ba 0x5e2001c00f168a 0x2d14001800b16a6) (w 0x1b7c1f0898d001e 0x3bc0c940038dc2 0x2d741d740ab801e 0x133c2df83b3083e))) (q (q (w 0x23c3bd879d049e 0x22ec2b3856b010e 0x2ac31f860d030e 0x1fb4048873708aa) (w 0xa1c0078b450b42 0x23e26d86930506 0x64c31b8b91015d 0x1a4c047800b05ce)) (q (w 0x3c5a2800309b6 0x10c22340038122 0x119c29886eb000a 0x193406180330846) (w 0x21bc04383170dc2 0xf541b98307094e 0x1772047c68b0182 0x40c23540ab8b52)))))) (q (q (q (q (q (w 0x1b84061c3bb06a6 0x2c37382e70dd6 0x24400186ef011e 0x3bc05f408f801e) (w 0x6c2065c00f018f 0x192c45d80870126 0x164423840e78c56 0xe942cf874901d7)) (q (w 0x1dbc36b809305ce 0x257a081c3170eca 0x16a40c3813f863e 0x12fc2d1882f0ae2) (w 0x2c08180bf0776 0x21bc1f8833506c2 0xa0c06580e7080e 0xc04780c5050e))) (q (q (w 0x24400781010182 0x21fc406802e8007 0x15b42b783c3078e 0xd4c22a818712b6) (w 0x2c5a98120805f 0x1b8c1cd862f04aa 0x1bac06386bf0dbe 0x23e05f86e70dde)) (q (w 0x23a073c35d0ca9 0x24400180c70456 0x85c547408f801e 0xa7c2de8a168207) (w 0x133c0c384cb0706 0x147c3ce8567087a 0x168408387990a42 0x48626d872f0d26)))) (q (q (q (w 0xa840fd823b0591 0xbc4bb827f053e 0x136c39786931722 0xf450b80bf08aa) (w 0x183409085a10fda 0x3c5a280c70632 0xf60488003011e 0x23e3c1827f0591)) (q (w 0xada090c23f060d 0x3343a441598646 0xfd42e741698ede 0x5f651d89270766) (w 0x233c32281590551 0x41404380890aae 0x1d240be85b50a4e 0x1baa0acc3730ede))) (q (q (w 0x21c04786e102fa 0x46c13485a90242 0x41404389da811f 0x46c0ac808f0a3e) (w 0xd4c2a6408f86e6 0xdec3a480570eea 0x1b5c1738321105a 0x3c3ad87650ede)) (q (w 0x1644065803d07aa 0x41428f85a90a46 0x28ec3b041218006 0x48405f83bb06a2) (w 0x148428f859d0b52 0x23c00581e3020a 0xf40658003001e 0x2a047c4670122))))) (q (q (q (q (w 0xcc10582690d8a 0x108c4e9805f15da 0x5662b885968243 0xf4065808f0241) (w 0xe048800f0006 0x2894061403d96ea 0x31432783470016 0xbca047c6d90182)) (q (w 0xcc1d8841905be 0x149c3bd8105010e 0xdcc0be85b50b52 0x1c04048803d011e) (w 0x30e0018705001e 0x3161dd82eb1265 0x23c06280c30015 0x1a340488701133e))) (q (q (w 0x3c37e87050db2 0xe00186f7007a 0xc094800f017d 0x4740fa400f96ea) (w 0x3c0018101172a 0x141c0e181808007 0x9940fd82c2801f 0x10e021816c807b)) (q (w 0x56a047c60f07dd 0x2461d683af06d2 0xf440ee40c38552 0xb60168742818b) (w 0x934125822905ad 0x7e00f81650082 0x149c2ae81050212 0x40644783c08197)))) (q (q (q (w 0x1532082c26d099d 0xd4c49382e700c2 0x4e208ec3b9076a 0x1164019412186ea) (w 0x474005413982fa 0x80c124411d82fa 0x157408f415b86fe 0x494019411f8b46)) (q (w 0x2be17380ae824b 0x9b4046815b1135 0x2bc27d863d0eca 0x20bc3bd879d0292) (w 0x16d42d485ad0aba 0x5260058a67082e 0x41631781050ddd 0xaa0adc1e50055))) (q (q (w 0x124015416d82ea 0x5c60b8802a8093 0x16da0bac2010055 0x215c015418b83a2) (w 0x6c60e886b48327 0xaa0dec9d10055 0x211c01541bf939a 0x70e0e888de8383)) (q (w 0x10220e4c7ad0055 0x74420541cf83a2 0x86010802a83ab 0xaa0b3c1d102cd) (w 0x1ae401541dd9382 0x79651c802a83c7 0xaa0fdc5bb0055 0x17b401542019522))))))))) (q (q (q (q (q (q (q (q (w 0x8360e886088407 0xaa0b7c16f0055 0x3b4015410d821a 0x85e113802a81db) (w 0x9ca104c2090055 0x8d401541d183a2 0x5ee0bd802a844f 0xaa035c06b0055)) (q (w 0x66c0154197832e 0x1e003802a8337 0x2a015c1510055 0xfd42cd4151802e) (w 0x38408883ef010e 0x23ec186422986f2 0x18bc2d581050782 0xb3412e41058dde))) (q (q (w 0x203451d841102a2 0x17c42fc885d105e 0x191a11ac455099e 0xbc2e782a3080e) (w 0xecc1dd81510ce6 0x2a1c4c484db046a 0x19b423386810b4e 0x1a1433b86790cce)) (q (w 0xc0fc866f0cfa 0x57c18542358486 0x4f407080208477 0x1f7c0738b351662) (w 0x19341fd80010736 0x1154018801b09a6 0x1b8c37086e70dd6 0x119c26a8add04d2)))) (q (q (q (w 0x15aa11fcb4f046a 0x1b643ef82458b86 0x1bbc22a82430456 0x9c4e2424f82ca) (w 0x1c041cd863116ea 0x184212ec6fd0dee 0xb6c073862f000e 0x996373853708aa)) (q (w 0x15743fd823b0585 0x256c2fd827f0ae2 0x234c00583bb1596 0xde4218423b84d2) (w 0x124286826d81c2 0x8ee22a823b006a 0x17542da81590cb9 0x8fc469814905c6))) (q (q (w 0xd4c26d82350486 0x56401a826c82b3 0x9a4132823b06a6 0x56611a823f04ba) (w 0x39c04b84eb1675 0x2d14246845515fa 0x8fc12e826902b2 0x299c0804159846a)) (q (w 0x2fa080c71d0c72 0x56611a804d02b2 0x28941dd822916e9 0x5c08c86f7133e) (w 0x13ac19b422982a2 0x4d406780971422 0x13ac311423b8232 0xb9c08080970222))))) (q (q (q (q (w 0x8ec3a087450f12 0x5c0a8822904d2 0x8d411f81590232 0x271446981488203) (w 0x22a41bc8431006a 0x16843b7874906a6 0x90c11a823f09b6 0x16820a4c1010dde)) (q (w 0x4d402480cf0baa 0x1d240a482e1055a 0x40611a81010e0a 0x4e437983bb015d) (w 0x267c22a816516ea 0x1a3437e86f70e02 0xa143b441398db2 0x7cc0b2824f0faa))) (q (q (w 0x5263ef85670f56 0x2d141a9817d05c5 0x1f7c2b7880d0292 0x8d40268101047e) (w 0x40411f813904d2 0x1d040a4874482b3 0x8fc09c826902b2 0x142c341398202)) (q (w 0x171c19685930af2 0x21cc26d8023008a 0x11540b28a0b0262 0x1bdc380899f144a) (w 0x1636c868d0dfa 0x8e1dd82690725 0x11632981f51689 0x8d402280230099)))) (q (q (q (w 0x4e400b8151000a 0x8e233823f0202 0xcb41db83bf038d 0x298c3df8095007e) (w 0x7cc17382070886 0x1d043a289f50f12 0x9a401186950e7a 0x4e400b8151000a)) (q (w 0x1608084670486 0x16d42f1811d1475 0x168426d8bb70b2a 0x7cc3b286ef08ce) (w 0x32011c7050ede 0x4d43c380cf006a 0x8c0a882e1055a 0x1dbc3b2835303e6))) (q (q (w 0x40400287050e92 0xb02002c23f046a 0x15c41e6400d944a 0x65a011c4550fbe) (w 0xfec09b861101a6 0x21201fc6e10db2 0x2c1f7808707ea 0x27c40e48a67166a)) (q (w 0x1240708007045a 0x416181fd1662 0xc400d84d30c9a 0x1b6411586eb0cda) (w 0x119c37186e10dde 0x1412184d50026 0x1400985a6800f 0x11426a803e808b)))))) (q (q (q (q (q (w 0x43704007800e 0xfe37786e308ce 0x1932022c08d01f1 0x1f7c00d84d3007e) (w 0x90c36c822b0dd6 0xfea003c4d5000e 0x1e26a80070036 0x1c009807d0321)) (q (w 0x1d428e403f800a 0x28840b8815d058a 0x1401f842103ca 0x2d4c5794049800e) (w 0x8ac37586e1007e 0xfe02482430db2 0xea43f8820b048d 0x17d425c855d051a))) (q (q (w 0x2dd43d885b5009e 0x1084380899f1476 0x1f400586f70776 0x1400380130322) (w 0xe8c16f8176810b 0x26940e84095810e 0x57c04a8115027a 0x141c417828d0fe2)) (q (w 0x16a402785f5004e 0x286451d8b750b6a 0x1c0437b83bb010a 0x12403e800b0842) (w 0x90c00280130322 0xa143c74085800e 0x33e0f9876904fe 0x133419783850355)))) (q (q (q (w 0x17c420b85dd0b2e 0x156c410880d0ace 0x9fc4fd83a881a7 0x2d3406987fb0416) (w 0x57c06787530e8a 0x17d414682f50fe2 0x2c21083d5009e 0x4c0c8804900fa)) (q (w 0x9a401f8005000e 0x224c2fb40d3810a 0x33c2b5815f0f3a 0x34c50b84510fbe) (w 0x1f4005808504d2 0x1c00981910092 0xf3a01fc03f000a 0x33c02785f502be))) (q (q (w 0x10843b786ef0b42 0x1c140248005000e 0x8f405b81d8810b 0x27c3f887ab02be) (w 0x168402785f5051a 0x1dbc3a481f3010a 0x1bbc38286a10eb6 0x124210843b007e)) (q (w 0x1baa01fc005000e 0xfac087404f95e6 0x108404781b100de 0x20bc04a8114810b) (w 0x2141fa84110b52 0x4c0c88027133e 0x1421080490232 0x1bdc1dd80070486))))) (q (q (q (q (w 0x17da042c03f02a2 0x62a047c15f08a6 0x108418985f7031e 0x1c140428b74816f) (w 0x33e0c6815c810b 0x2e605e80b904f2 0x21c04a88270495 0x34e121815f0172)) (q (w 0x2f456588310129 0x34c2fb819908a6 0x108409a83bb0572 0x90c05b81510232) (w 0x25c05c409584d2 0xfc08c80130322 0x140038049016e 0x25c05e40d38486))) (q (q (w 0x4c0c880d30332 0x108405b803f0232 0x90c00280070092 0x4ac0fa84508027) (w 0x31402480950026 0x1c002803f002e 0x4c15c4049810a 0x2140248749026a)) (q (w 0x1c01f8017018a 0x11fc3214005800a 0x4e0028aae800f 0x3ea01fc14500fd) (w 0x257a024c4070102 0x2b2c2fc880d0a6e 0x108c22a80330016 0x1bac36c8013162a)))) (q (q (q (w 0x1437487ed13a6 0x41447482748103 0x1e74406800b16a6 0x15bc0338821105e) (w 0xafc04385670ad6 0x274c37086d900a6 0x19b4121822b000a 0x4c09240858006)) (q (w 0x8440fb844a812b 0x15c42ae803d0586 0x28ec3d885b50466 0x21404a8b530a6e) (w 0x8ac33680810876 0x274c3f6820b0006 0x1a2c12186e100be 0x1b6400286e90dc6))) (q (q (w 0x13a01ec0130dd6 0x19b43f6809516a6 0x1ba412180030456 0x1b8436c803d000a) (w 0x140fa81a0807b 0xf400986e107f6 0x18c06b8196807b 0x8c430f895b0546)) (q (w 0xb4019814901ce 0x2c54574826905da 0x2d5c58884d910ca 0x14211821513a6) (w 0xce0018013007a 0x21c59c88e905a5 0x15bc02987d1101a 0x7d432f85970546))))))) (q (q (q (q (q (q (w 0x82c01e84d91622 0x219404a800b00be 0x4c002821504d2 0xb404a823115e6) (w 0x13644328ae904d2 0x8544e98b571622 0xf400280030066 0x1d045338310800b)) (q (w 0xc2d340138e8a 0x19dc0c880ee805b 0xb400280030cd6 0x76444b8344805b) (w 0xb40018ae88067 0xb600284c08007 0xec402683b305e1 0x94c5bd8035075a))) (q (q (w 0xf607780a902da 0x3841298b7b00b5 0x14dc05686e70146 0x13540188303044e) (w 0xb401e800b169e 0x72016cb4b0006 0x160201ec003000a 0x131c3ef402d805a)) (q (w 0x96c00085b50bc6 0x7bc37185370c9a 0x135400d84d309a2 0xb456e81f3169e) (w 0x6e01e80030152 0x266409e89b51389 0x2bcc0a6803101c2 0xb400184d50606)))) (q (q (q (w 0x2d2c56e801b007a 0x3bc01e401b8b02 0xf40358002805b 0xc62016c01b005a) (w 0x3bc01ec0050236 0x210405740538036 0x1afc344831f0d9e 0x14c005801b000a)) (q (w 0x2a4033405381de 0x14c00d8003007a 0x16e210819e807b 0x6c029821516ea) (w 0x57c1408bb280c7 0x1eac2b885f70b8a 0x1fdc2da845315da 0x210436b8a3b072e))) (q (q (w 0x6c00286bf063e 0x18c0f9803d00a6 0x4f4308406b805a 0x96c01a8039022a) (w 0x13c0a6895f0b6a 0x7cc00586ef0dba 0x18c03583530006 0x22a01cc02d007a)) (q (w 0x2c00d805b0446 0x13e029803d00d6 0xd4c3fb86a1013d 0x219415585d28103) (w 0xe402780810f56 0x1ac0f9843b0036 0xb4029803d00c6 0xa8414085408073))))) (q (q (q (q (w 0x141c2e2803f045e 0x5342da842d0ae2 0x29645798a3b072e 0x1ac1a98039013a) (w 0x14c21d8003000a 0x18c0f9803d0016 0xb6001804d005a 0xb45ab4039817e)) (q (w 0xf402d8450807b 0x6e00d802d0072 0x1142016c0ef0ced 0x3bc0e1802101c2) (w 0x6c0f080030232 0x29bc0974021800a 0x1400d81e10232 0x8600180210073))) (q (q (w 0x29fc594807100e5 0x8408c80b50256 0x1400d81e10006 0x6e0b9815c800b) (w 0xe00280390005 0x7bc16e400584fa 0x178c51282cf0a4e 0x24d44a088eb078e)) (q (w 0x2c2437c868d12b2 0x1bdc3608b950c9e 0xc5c380866f0e0a 0x7ec23e847f137e) (w 0x8600180f3084a 0x11043bd899f02a9 0xcfc20f815f03ce 0x9c2bd845502b6)))) (q (q (q (w 0x1c0438286f70dfa 0x3cc23383d50a62 0x12ac01080050006 0x2c0f78a088043) (w 0x25042ec82e710ba 0xba2013c455126a 0xb741a185630976 0x7bc28f885d0f3a)) (q (w 0x58400585670ad6 0x1a5432b85250336 0x9c36486770e7a 0x3b2013c003172a) (w 0xc5c028802701ca 0x26fc0fd847f08fa 0xc01080f3084a 0xe60008160804f))) (q (q (w 0x1d0401ec65d04d2 0x9c36787650e96 0xf544df8b9500a2 0xc01080f308ce) (w 0xecc25b800a804f 0x1ff44ac82df05ce 0x66c393403f88aa 0x1b4c05d868104a2)) (q (w 0xe4059404f8006 0x119c1ea811b04d2 0xeec58f40398006 0x64c18b80390016) (w 0xfc1a9847f085e 0x3cc4df82090006 0xf201cc003009e 0xe436787650e96)))))) (q (q (q (q (q (w 0x15ec20f804f017e 0xf544df8531172a 0x9c01080f308ce 0x8606380050006) (w 0x101c43784730ef1 0x3741598a990142 0x6a400140278006 0xf607980028073)) (q (w 0xa01fc2250005 0x374001405381ca 0x1ae071800280c7 0xa038c2910005) (w 0x37c001407381aa 0x21606c80028103 0xa04ac2930005 0xa640014097852e))) (q (q (w 0x27e14a8002813b 0xa050c2b30005 0x140d140a98536 0x2ce10f8002815f) (w 0xa05ac2b10005 0x12c400140bd90fa 0x34e45e8002818f 0xa06ac2390005)) (q (w 0x287400140d78cd2 0x3760df800281b3 0xa06fc9bf0005 0x293c00140e18a26) (w 0x396554800281c7 0xa073c1c10005 0xa2c00140ed830a 0x3e60d6800281e7)))) (q (q (q (w 0xa068c00501a1 0x268400140fb96e6 0x4160e780028203 0xa087c5d10005) (w 0x77400141158a66 0x4960f18002823b 0x2cf2097c9650005 0x7ec0014131800a)) (q (w 0x4e61008002826f 0xa09ecab10005 0xc9c00141499376 0x5563058002829b) (w 0x13e20acc1c50005 0xc3c001415b800a 0x5c6120800282db 0xa0b9c0050425))) (q (q (w 0x28bc001417d8eb2 0x5860b08002830b 0xa0c5c1af0005 0x5bc001418f841a) (w 0x436086800282df 0xa0c9c6050005 0x2400141978bfe 0x66611b80028013)) (q (w 0xa0cdc2170005 0x140c4419f941e 0x6861a580028313 0xa008c0110005) (w 0x74c001414b8296 0x5ee0bd80028347 0x5fa06dc0db0005 0x884001417f800a))))) (q (q (q (q (w 0xe07b80028353 0x32a00fc005003d 0x840cb4005800a 0xa4111805e8043) (w 0x1a1423487648197 0x2c25f88410776 0x6ae01e802881ef 0x12220d6c0210061)) (q (w 0x1c020d7c03d0042 0x6bc06a404f809e 0xd40bd41af835a 0x297c493417b820e) (w 0x4e414e80a1030e 0x5ec28f85670b52 0x87404a41b18182 0x4f4015814d137a))) (q (q (w 0xae01e8035006e 0x177c08383d90435 0x6c418f86c70056 0x4e2015c0dd0182) (w 0x7e4337802f053a 0xac33586790cfa 0x840cd804f08ce 0x8424481ad035e)) (q (w 0x167c1ec80ea8057 0x80c04983510b36 0x1741dd835305ce 0x5440f682f9171e) (w 0xae010802b03c2 0x1bdc28f856702c1 0xc94060817b0a4a 0xbc0428b94805f)))) (q (q (q (w 0x840d7802b0cee 0x8421280dc8057 0x3840a680dc805f 0x8401e802f02de) (w 0xac01080190056 0x57405a80e68033 0x4dc273811c8043 0x64212802900d6)) (q (w 0x204086402b8062 0xf0200cc02b0032 0xfc02f402f82e6 0x45a00cc0190056) (w 0x10c0bf402b8146 0x158412640378126 0x3600687048087 0xc2027c12500bd))) (q (q (w 0x61c3b7405d80d6 0xfa042c6d30e02 0x12a01fc04f0356 0x6401081bd02ea) (w 0xa401f819901b6 0xafa010c03f01aa 0xf1407c403f904a 0x14c010404b86f2)) (q (w 0x14c244404f8062 0x13c00c814b0042 0xf601e81968043 0xf40d081850021) (w 0xf406a80210032 0xa008c0210102 0x149c2e2866f0126 0x2c07b85a30ae2)))))))) (q (q (q (q (q (q (w 0x1b3c42081788033 0xd841ba800b0032 0xa7427480bf07de 0x6600880a1172a) (w 0x1eac00581ef03b5 0x1c041288567007e 0x1a04369858d010a 0xa740508b950032)) (q (w 0x243a00cc19d0022 0x128c07a83bb008e 0x1dec07880f71576 0x16d42d48507105e) (w 0x276c00580bf00ae 0xdbc069831707ea 0x27c03a806d01c6 0x6600c819d0022))) (q (q (w 0x2894337841d0d81 0x142010c00b141a 0x6601480310032 0x7cc0eb87d509c9) (w 0x232c15481b2807b 0x24c2a286310016 0x146c07880870112 0x1c143608a0d02ca)) (q (w 0xfe008866f0dfa 0x274023807502d1 0x17143ef829d04d2 0xc401e87ab0ace) (w 0x227c2f180e8809f 0x1b5c42482f7100a 0x13c34486cb0d9e 0x7c2027c1f308ce)))) (q (q (q (w 0x19ac342844902ca 0xfc0f9804f0cfa 0xfe00c8011040a 0x1eac14e85670109) (w 0x16341b181db012e 0xfe00c8011007e 0x334027c0750151 0xc43378a0d0dee)) (q (w 0x1d0202bc0190022 0x94068874b0002 0x207c3cc816502c6 0x7cc0a282690fbe) (w 0xa7408a40018022 0x119c0008abb10b6 0x134c023801103e6 0x4402b803f0032))) (q (q (w 0x125c18f80be804b 0x21240c084550bc6 0x9436586cf0dae 0x15c0f9803f028a) (w 0x59401140258022 0x19f433586850892 0x1440088057004a 0xdba011c0290062)) (q (w 0x640118031009e 0x8e05080488033 0xc2012c07b0749 0x1a3200cc01900a6) (w 0x11ba01fc14500fe 0x25a416a40498766 0x114c22782ef074e 0x124048808702d6))))) (q (q (q (q (w 0x15bc406856b0062 0x126008866f0fbe 0x13e33b8a8712bd 0x67410280490ce6) (w 0x57c3d5880d03ae 0x1f7c40f85670ade 0x1a040f981f90d0a 0x12600880190cde)) (q (w 0x114c3d5885d0065 0x7cc3ef8b810ace 0x15bc406804e80af 0x19bc0fc86850fbe) (w 0x4434081ef0ce6 0x23bc06140498092 0x1d60288030809f 0x18e403dc2050185))) (q (q (w 0x15c4028353033a 0x44043808900ea 0xc040e640758062 0x83c3ce816b099a) (w 0x242429081f3093e 0x1d4084814710ea 0x1ea03ac0110876 0x21d40ce8645010e)) (q (w 0x1dbc0f9880501fe 0x1d6018801100ea 0x23bc102807102f9 0xaa409040718062) (w 0x1d412887c500e2 0xa402480310022 0xefc0e640758032 0x83c3b784cd0996)))) (q (q (q (w 0x281c43a87df093e 0x159c290879d0126 0x1d2203dc8690a3e 0x17142d881b7014e) (w 0x1ec128826903e6 0x21a40a3851f0ace 0x10ec03a800b0126 0x1d600880490032)) (q (w 0x2243188053009d 0x123c30d404f810e 0x1f940b5815f08a6 0xf0c19581ca80a7) (w 0x2afc31a8447126e 0x7ac029849b0dee 0x1c0437c868d0022 0x148c2c885210e0a))) (q (q (w 0x14e084851f0b52 0x114c01983530ded 0x16442a3852102d6 0x12400881090a46) (w 0x26c06140338032 0x674102803310d6 0xc402780530b62 0x1c1438080110092)) (q (w 0xce00c802900ea 0x147c2d484810ded 0x1c14019800b10d2 0x124023804900ea) (w 0x48402a40338022 0x1c4048808710ea 0x126008803103e6 0x124005813f0d91)))))) (q (q (q (w 0x1b4c0f981810b6a 0x1b043658689025a 0x4442480110dae 0xcc00c80290cd6) (w 0xa629f80ae8033 0x1bdc00583750199 0x77c0f780b302e2 0x38a019c0110016)) (q (w 0xc5c06083f109d2 0xd4c0238b1d1232 0x13e059817c8093 0x4402483bb0e0a) (w 0x9e01380de8093 0x159437b80b302e1 0x6401980110092 0x17aa019c03100a2))) (q (q (w 0x2a1c0f780570166 0x6433780110cee 0x175a024c0330d02 0xeec579825f017a) (w 0x19bc34086770d0a 0x6401980490ce6 0x59c00840498022 0x14e1dd80ac80a3)) (w 0x9c0130e91 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,313079884432874388943078833223691330117646),(1,86446866464004035779485718),(2,1072090532207275337998464704534),(3,61149295034321960945753504327458455586),(4,1851506),(5,1753174),(6,103371644043178589811114039),(7,1072086299564922611997035716622),(8,46),(9,69521130518904649514606624),(10,13577348635934797389872),(11,1761313),(12,100066162270240),(13,1040432131317530791),(14,12215115830),(15,6287829258592844106737360927113231),(16,569517102317950765770117341216),(17,986376289861714073),(18,7261949482789720653145746348302358),(19,1794205),(20,1819512526527094794),(21,100615985512590),(22,126456119410718),(23,36574212292842992492085273),(24,1785971),(25,86869136375839),(27,1072142516423491256261112234015),(28,15772000427),(30,747785302792677597004547088426),(31,20267261987),(33,31435871780642546117820438),(34,1042382087327481035551121268761),(36,127004197150752),(37,120409208275058),(38,1302640),(39,6752017273472871039007),(40,15436800183),(41,36574249303442874983702560),(44,106397794988027802357596174),(45,129208120205426),(46,10671579251),(47,1917106),(48,202317723639905),(49,14698127515),(50,7969822190145161584776),(51,127008022642802),(52,279804675603069025059223126047),(53,14698143899),(57,10671595675),(59,3357699273068780970006),(60,4746383458970722347661785047441430),(62,127008022716530),(65,127008022347799),(69,15704932439),(71,1058472913676345383),(78,103366039781530),(79,12617924762),(80,1548445),(85,15200662105624071036960),(88,106696226521751309313826838),(89,1499315),(90,1548461),(91,8671010146222164820015),(92,65288709626221914680901768),(93,1761392),(95,1884256),(98,1058472920589451378),(99,100616455241842),(100,1916979),(101,1917111),(102,66196436765371991681392654),(103,101716906573991),(107,12282282134),(108,10671562894),(111,14698234013),(114,12148162714),(118,15168086130),(119,15436537953),(121,129207314604146),(125,10671562897),(126,8117414156033902870561),(128,12617965722),(129,824258247879999602),(130,128653196148783),(133,127247965455200005283831830),(135,100616723710066),(141,986406528108871734),(143,103669853607938883508887577),(145,66196436765371992688033823),(147,10604380193),(149,10470228001),(151,120960977551519),(152,1237088),(153,3691680832047063111296943720226842),(157,1396198901304148006),(159,106392187285919084715622432),(164,120410617757855),(167,14905419600110310195234),(168,704545),(169,1017933926738837618),(170,15772434605),(171,8486322012607902048303),(172,100615649935474),(173,34458075442046894512341026),(179,126458267099183),(182,11946680477),(187,1040455772025569327),(193,31133418915257762749554702),(196,2292159902540193879332566172172316),(197,15168364658),(199,1035928529676419119),(200,1058472916629209118),(201,15168102514),(202,279794095952431733781381193750),(207,120408470012063),(209,100616723734642),(210,819738702582046743),(211,412439344547089440561368749610893110755334),(212,103366442541170),(218,4021867640762111950892),(221,38385819395970179001560679186172403744),(234,8633846428353745231919),(240,12214255649),(244,1769969634775760968),(246,10604183585),(250,14698127474),(252,100066161795102),(255,26296202859673312393682958),(268,1040394189776609303),(273,12282388594),(278,127008291610783),(290,794794079433583558814008270886),(296,12214730809),(298,126458266853490),(300,930967483754975380807849967688),(315,10551785333982039891993),(317,1022573837773095336522956595222),(348,10200817688),(350,1823983689890258959),(370,465523393786755840861655188370248951742470),(379,1072086299564922611997169942559),(380,126454441230369),(382,57127316186261854995341326),(387,986406526230118514),(398,3800466176179932749849),(399,100062068351030),(404,1035911481474351136),(416,10604118049),(424,12618117938603604238358),(427,1062978720179241074),(431,8670933594922560315456),(433,86868935172111),(434,711652310518538270),(441,120410953375858),(454,963870386419859479),(456,11806735945873540644896),(457,299615645461891783583664103471),(469,1945617168411000880),(489,98416962257038),(527,194621209395299),(528,129208120270962),(529,15705358563),(543,4665484102188652763256395961466894),(547,34155733405747540530479118),(576,12987052816778589110304),(580,1917146),(589,123617129618052973334986786),(594,10604445729),(595,986406529451376754),(597,15436537920),(598,36574175471417937675730958),(601,1058473471284658290),(631,1099002568590942322),(634,36573843362457421347078166),(639,12987016787981905887309),(655,3383583),(658,12214599737),(659,3547423),(677,34155991687194967395319822),(686,3547447),(690,86867861430287),(697,107295856132375647535620130),(710,1035927977369919527),(712,3481935),(718,3449175),(728,14508844018487257410486286),(737,1042382087290659613793833115686),(745,1058472920387731570),(747,711652308370792478),(750,12987052816778924843040),(755,120960977617053),(766,36574175471421786637598734),(769,299615645461891771489036132384),(779,91277921235013572783104045),(780,31435871731103500308176927),(794,34155733468806181718056982),(801,61146921975065661993044060364001869858),(859,12618009843414642122777),(921,299616552525263421529146122272),(924,113643491678320666228826199),(948,279794095989347741577211330592),(964,126451421356128),(965,126454038577241),(966,69518842983037269615321177),(971,2941215),(972,19647110820264355939172366),(974,3449209),(981,3383599),(984,36574286124865180886564896),(996,57128054056024804384047118),(1002,11142297321521979711530),(1004,1771099121151472033814),(1007,11806425149669892284448),(1015,120960977617055),(1017,1288055334098952214),(1026,34154552733070276901994527),(1027,19647258394216945615552526),(1030,3514721),(1034,3449143),(1035,3579078221848289452046),(1039,34154552733070276633559054),(1040,3383607),(1044,128657491673142),(1045,2810143),(1047,3383639),(1051,1292563332980850710),(1052,3247018815225808371782),(1056,117659958714422),(1060,819741997224288271),(1070,3383631),(1076,10551929453568162258958),(1082,19647110820264355939139598),(1084,14508844000472858901004302),(1087,3481969),(1102,128649974456375),(1107,13208332681418425950255),(1125,3449191),(1148,19647110851799450076315670),(1156,16926990841650492131688462),(1163,126451354099783),(1164,29319698112917294823981070),(1169,1657386792527863856),(1189,10551929453568162258970),(1199,12987052816778589241376),(1203,13577312604388730609711),(1211,34155991687204313848217632),(1214,100957333674372041076719688),(1227,13577312604388260847663),(1228,100616052662426),(1231,6510223424),(1242,9664847919),(1259,571996609764109550677863374870),(1262,126458535796886),(1274,1035927976296177703),(1281,12617969311018801094687),(1283,26296202859679909463449614),(1286,86865713946639),(1292,12215058489),(1293,98967590600768),(1298,126458199072832),(1302,34155733486830477442932768),(1309,1585329197751664672),(1311,981868288160776281),(1318,34155733486842573278617614),(1324,10201276503),(1325,1945606172422307854),(1331,14362542169),(1370,69518842685763405895426071),(1372,98967590600800),(1373,1035927977906790439),(1375,34155733486820580227538966),(1382,15705260144),(1389,128653464518689),(1401,34155733468816078933450784),(1413,1585350638228439072),(1422,34155733468821026131673119),(1424,819738700904136727),(1446,14362214489),(1479,119857371365409),(1482,10604478497),(1496,15436537968),(1500,14698496157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565088 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1a12027c04f0021 0x640b3867300a6 0x1a04024867d0022 0x6601986770066) (w 0xd42019c00f0b69 0x1d4a024c7f31056 0x14e216842f12ce 0x2e5425280630045)) (q (w 0x6601880190232 0x44a011c4750139 0x26d41e94055936a 0x1f2404f40578022) (w 0x3640a04071833e 0x15402b89b502da 0x4c202bc0110032 0x1fbc18b83f5149a))) (q (q (w 0x3ec03782b90292 0x5440088055009a 0x4640888113006a 0x277202ac0310032) (w 0x1be00c80a5045a 0x2c8450c827b0f61 0xeec2d4805701f6 0x1b044cf870512be)) (q (w 0x2bca02bc0190dee 0x36203aca591432 0x18e203dc0fb136a 0x15ac3a486c9008a) (w 0x7cc52c839100ea 0x6403d804d00ae 0x1bc01840458022 0x6402e80450016)))) (q (q (q (w 0x39405a801a808b 0x2cc08080a301ae 0x6e02284ab0032 0x2cc03880350055) (w 0x132015c0190022 0x64008802b03e6 0x174018801b008a 0x17402a401b8032)) (q (w 0x266200cc0190036 0xb9c012401b8232 0x1b2418e862c804b 0x8a015c909087e) (w 0xc1c036818b0096 0x62a011c019094e 0x11c02c40318842 0xd4c5798365147e))) (q (q (w 0x15bc42e880d017e 0xc419487df0ace 0x129450c80110046 0x1e62011c0190176) (w 0x2fc5798365008e 0x44018832903e6 0x6405d84a51432 0x422011c0230182)) (q (w 0x168c29380371092 0x5dc0af82df0746 0x4421081910ba6 0x7fa01ac00b0032) (w 0x1a041b186d30b1a 0x2864194815715e6 0xe345338035094a 0x129400880230016))))) (q (q (q (q (w 0xd602388748047 0x1084004403783e6 0xd9457940098032 0x30408740458cee) (w 0x11c4028799033a 0x440f98019008a 0x6a402382fc8097 0x12c12f85d7031e)) (q (w 0x12e00c801103e6 0x190439381830ec1 0x2ec34083630e8a 0x4425284ab0096) (w 0x21c06081588097 0x6400887f3020e 0x8c004804a809b 0x44023804c8047))) (q (q (w 0x21fc00383568097 0x50c0ce81b7045e 0x1f642d888070a46 0x10ec00c80470fe6) (w 0x1482003c01103e6 0x1b0438280030216 0x1b4a001c0190322 0x14840f9876f0216)) (q (w 0x4402387f310ea 0x644001804d8032 0x9431e40038032 0x167440a801104ce) (w 0xc7436740259196 0x148401286c90c5a 0x32012c0110fe6 0x3631886fd023e)))) (q (q (q (w 0x17c1058a190491 0x148440a80890046 0x18c4360866f04ee 0x13202ac4a50022) (w 0x15e50c80190106 0x13202ec0c90329 0x129402b838d1432 0x2ad440f405780aa)) (q (w 0x11c02b80bb006e 0x129402a8a190022 0xdc08d8488806f 0xaa01bc0230032) (w 0x11c012808b0416 0xdc1c6800b0022 0x154252802300ae 0x4402280ba804b))) (q (q (w 0x1543358267094a 0x1a02015c0250c52 0x19ac015838d00ba 0x129402a80250c52) (w 0x8c06580110046 0xc1c105813a8047 0xca2012c06b02a6 0xf2c00b80bb0376)) (q (w 0x286431886f70e0a 0x412015c6c10032 0x64008812b00e6 0x92c04784ce806f) (w 0x168c417855d0be2 0x10844eb82df0d6e 0x2c42404045877a 0x11401b87050dee)))))) (q (q (q (q (q (w 0x2c8450c8705001a 0x6437b802b0016 0x1b0431880110046 0x97c0958328801b) (w 0x28c0ac825700e6 0x88c01181930842 0x340658019001a 0xae09a82b8801b)) (q (w 0x1b5a022c01900f9 0xc043c681b50c2e 0x248c4bb878b0702 0x7cc585835315e6) (w 0x15b443f85670f56 0x1563ef856f101a 0x1d043a487890b85 0x6400886c913ea))) (q (q (w 0x119c022805500af 0x2ec00b87df0ad6 0x286400680230022 0x245c017876e808b) (w 0x6402a86d30c82 0x55c015801102ae 0x119c00680110012 0xae022800b1432)) (q (w 0x18e4364808d00b9 0xc5c0978488805f 0xc040f4858312fa 0x25dc1fa83330702) (w 0xd4c51689971476 0x159c42e81f30732 0x21fc029856f101a 0x11600b87df0ada)))) (q (q (q (w 0x18e4364808300b9 0x11400880170032 0x4400680230876 0x14e05d8a190056) (w 0x7401281650089 0x14c21180570912 0x1f7c2b3856b1042 0x8c00c80170176)) (q (w 0x28640158011001a 0x96579802e803b 0x1d4c01380790cc1 0x19040d28acd0ede) (w 0x299c01286d30e8a 0x286400e800b006e 0x3401180110056 0x960048050803b))) (q (q (w 0x2401280ef0025 0x32c00e800d0022 0x1cc00d400d803a 0x74011800d0256) (w 0x2c741f18918801b 0x1d140f988788027 0x19dc37b89f50aca 0x21a43cb88a68037)) (q (w 0x1a041b189170ec2 0x107c1308572803b 0x332011c1ff10f2 0x44506802106c2) (w 0x7404980228043 0xd8c34e858d0ea6 0x4400c86810e02 0x9a455d87d8803b))))) (q (q (q (q (w 0x6c01081f3006a 0x6e00580110126 0x1a0434283bb0c05 0x19bc0fc86770cfa) (w 0x1c1402486fc8043 0x208400f894a8047 0x24c00c80110a3e 0x9600c805a803f)) (q (w 0x9e006801904a9 0x6e005801b0039 0x21240f9831f0bf9 0x1b2436b86d30d9e) (w 0x6c010401d8d82 0x94013800b003a 0x6407984670022 0x2afc1ec84468037))) (q (q (w 0x4403380870043 0xeec31a40258032 0x94013c00b0126 0x640c88011141a) (w 0x1c0438286f50d82 0xc2012c01b0dee 0x9a4003402b8032 0x640c880930006)) (q (w 0x622003c02b0016 0x2124420831f102e 0x1a2436586c90d8e 0x64400d8011000e) (w 0x1e01580250032 0x1b4c12880930005 0x644015800b000e 0xecc00940038032)))) (q (q (q (w 0xb7c0108087075e 0x594506899f095a 0x1772003c0110dfa 0x168c2da8a0307ae) (w 0x2c04983bb000a 0x1c1437e86f5000e 0x6c00c86c10dee 0x1a2002c0030022)) (q (w 0x11c1a982f714b6 0x1d6c35087490e76 0x11c000400783e6 0xf7403440018022) (w 0x21fc03081f30f32 0xa2009c7df0ada 0x4009803b057a 0xfc01e89230372))) (q (q (w 0x15b43d5805710fe 0x9a43ef85670ad6 0x119c00881f3000e 0x600280030036) (w 0x7cc18f82f70755 0x1b5c22a86cb0d12 0x1400086c90d9e 0x912000c0030022)) (q (w 0x1a143ef816508aa 0x19bc33581f90cfa 0x4400180190002 0xf7400f80aa8003) (w 0x1634005813303fe 0x1cdc3a282510ec2 0x2ec369876f169a 0x400880190d02))))))) (q (q (q (q (q (w 0x162000c01b0006 0x13c37b86f5133e 0x148c2c88011008e 0xb4025851f0b52) (w 0x400d80091762 0xe1348aba8003 0x6400081f51729 0xd7c23184b2800b)) (q (w 0x145c7807705be 0x10840aa80ed1436 0x24c00c80170022 0x20e2002c00102a2) (w 0xd8418b899f144a 0x5c20385e71772 0x7b40a886f70776 0x10a003c001172a))) (q (q (w 0x126c2df841f02b6 0x280a004c26304d6 0x167439c825906fe 0xd6c1ac85450f3a) (w 0x240f5854b03b2 0x59422a84f50032 0x2604983bb0022 0x98c13582bd029d)) (q (w 0x24c008816509ea 0xb941eb84fe8027 0x1784417880d1406 0x1f5200dc0930bb2) (w 0x125c0dc8331034e 0x4c0f5801b002a 0x115400480410076 0x2e3c00883bb0126)))) (q (q (q (w 0x1bdc00282f9000e 0x544233868d0df2 0x16000834103da 0x2e2003c0190ba5) (w 0x2ae4003818d00ca 0x31405b815501da 0x46400680110842 0x1e00c8001002e)) (q (w 0x1c17c87890c31 0x784002812904d2 0x41a081ed02a2 0xeec1c940058022) (w 0x64433b867d03f2 0x440f68341000a 0x40a881e10032 0x1e04c800c800b))) (q (q (w 0x31c12b8103019d 0x88c0d18039000e 0x2e54002800d0032 0x48c00840018002) (w 0x641b980bb000b 0x11b42f18642800f 0x16c40078261036e 0x7cc0498a07100e)) (q (w 0x641b980048013 0x1c043828011004e 0x11c004400f8dee 0x2274134875b0d42) (w 0x17c10581f311f2 0x94402640098126 0x24c008843b0012 0x23e2003c0070016))))) (q (q (q (q (w 0x1d1429281f30432 0x4402f820b000e 0x4244800f0032 0x2124019813e800f) (w 0x2c36981f30d96 0x1b0400880190236 0x20a400386d70d92 0x23e2003c001000e)) (q (w 0x20dc3f9400983e6 0xdcc0028700801f 0x2422009c6f70032 0xe023800f0006) (w 0x1e243a485250e65 0x12e41b980bb000a 0x108c00c801309de 0x1600380010022))) (q (q (w 0x24c00880230ded 0x17c1058002801f 0x2c00780930022 0xe0038001000a) (w 0x2c00880070039 0xe00c80030236 0xe00180010911 0x19c34080870011)) (q (w 0x1633580190022 0xeec0088af30d01 0x1610580050016 0x19f40b287690d01) (w 0x4402f820b000a 0x7e433780010cd6 0xe00186770d0a 0xe00180010195)))) (q (w 0x101c07e81d501bd 0x135c0508b8f00c6 0x456d8b950022 0x32000c003024e) (w 0x801100f6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h39 h55 h59 h61 h73 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565088 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1214,(R Z2354 u62 62),Z3869⟩,⟨(R u73 Z486 73),(R u61 Z1456 61),Z2756,(R Z3977 u120 120)⟩,⟨Z724,(R u34 Z1813 34),Z3333,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3642,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2525,(R Z3914 u120 120)⟩,⟨Z548,Z1502,Z2922,(R Z4013 u124 124)⟩,⟨Z783,Z1877,Z3463,Z4117⟩,⟨Z1038,(R (R Z2193 u47 47) u59 59),Z3722,Z1038⟩⟩,⟨⟨Z317,(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R u126 Z2997 126),(R Z4035 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3525,(R Z4135 u112 112)⟩,⟨(R u18 Z1095 18),Z2233,Z3784,(R u18 Z1095 18)⟩⟩,⟨⟨Z404,Z1395,Z2671,(R Z3957 u120 120)⟩,⟨(R u73 Z657 73),(R u39 Z1751 39),(R u128 (R u126 Z3215 126) 128),(R Z4056 u112 112)⟩,⟨Z922,Z2064,Z3594,(R Z4154 u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u61 Z2295 61),Z3831,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1234 u96 96) u120 120),(R u126 Z2374 126),Z3896⟩,⟨Z518,(R u61 Z1467 61),(R u126 Z2799 126),Z3983⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z3341,Z4083⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3670,(R u18 Z985 18)⟩⟩,⟨⟨Z255,(R u18 Z1290 18),Z2541,Z3919⟩,⟨Z557,(R Z1525 u62 62),(R Z2936 u59 59),Z4020⟩,⟨Z787,Z1905,Z3488,Z4121⟩,⟨Z1058,(R (R Z2217 u111 111) u123 123),Z3758,Z1058⟩⟩,⟨⟨Z334,(R (R Z1364 u31 31) u59 59),Z2636,Z3943⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R (R Z3092 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3542,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z1113 82),Z2241,Z3792,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1401,(R u61 Z2705 61),Z3963⟩,⟨Z677,(R u39 Z1764 39),(R u128 (R u126 Z3219 126) 128),Z4060⟩,⟨Z938,Z2091,Z3615,Z4159⟩,⟨Z1184,Z2311,Z3847,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,(R (R Z2456 u47 47) u64 64),Z3902⟩,⟨Z530,Z1490,(R (R Z2880 u55 55) u64 64),Z3995⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),Z3418,Z4091⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3684,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),(R Z3925 u96 96)⟩,⟨Z590,(R u126 Z1535 126),(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z792,(R u34 Z1917 34),Z3495,Z4126⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2222 u111 111) u123 123),Z3762,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z353,Z1375,(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨(R Z643 u9 9),(R u98 Z1735 98),(R u63 (R u61 Z3135 61) 63),Z4045⟩,⟨(R u82 Z906 82),(R u39 Z2017 39),Z3560,Z4144⟩,⟨Z1129,(R (R Z2270 u112 112) u124 124),Z3813,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1412,Z2732,Z3967⟩,⟨Z711,(R (R (R Z1794 u67 67) u97 97) u103 103),(R u126 (R Z3228 u125 125) 126),(R Z4065 u96 96)⟩,⟨Z950,(R u73 Z2097 73),Z3619,(R Z4165 u124 124)⟩,⟨Z1190,(R (R Z2326 u111 111) u125 125),Z3858,Z1190⟩⟩⟩,⟨⟨⟨Z185,(R u73 Z1267 73),Z2488,Z3908⟩,⟨(R u73 Z541 73),(R Z1498 u125 125),Z2912,Z4005⟩,⟨Z777,(R u39 Z1854 39),Z3439,(R Z4099 u124 124)⟩,⟨(R u82 Z1011 82),Z2170,Z3706,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),(R Z3931 u112 112)⟩,⟨Z613,(R Z1547 u96 96),Z2965,(R Z4030 u120 120)⟩,⟨Z804,(R u98 Z1937 98),Z3505,Z4130⟩,⟨(R u18 Z1083 18),Z2228,Z3769,(R u18 Z1083 18)⟩⟩,⟨⟨Z400,(R Z1391 u123 123),Z2655,Z3953⟩,⟨(R u73 Z650 73),(R u98 Z1740 98),(R u63 (R u61 Z3139 61) 63),(R Z4050 u96 96)⟩,⟨(R u82 Z912 82),Z2025,Z3577,Z4148⟩,⟨(R (R Z1154 u31 31) u55 55),(R u61 Z2284 61),Z3826,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z471,(R (R Z1442 u96 96) u124 124),(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨Z719,(R u34 Z1801 34),Z3324,(R Z4071 u96 96)⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2109 73),Z3635,(R (R Z966 u67 67) u81 81)⟩,⟨Z1199,Z2331,Z3863,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1230 u96 96) u120 120),(R u126 Z2361 126),Z3872⟩,⟨(R u73 Z489 73),(R u61 Z1457 61),(R Z2778 u62 62),Z3978⟩,⟨Z735,(R u34 Z1814 34),Z3335,(R Z4076 u96 96)⟩,⟨(R u18 Z973 18),(R u34 Z2131 34),Z3644,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u73 Z1277 73),(R (R Z2537 u81 81) u97 97),Z3915⟩,⟨(R u73 Z550 73),Z1503,(R u61 Z2929 61),Z4017⟩,⟨Z784,Z1886,Z3464,Z4118⟩,⟨Z1048,(R (R Z2195 u47 47) u59 59),Z3724,Z1048⟩⟩,⟨⟨(R u39 Z318 39),Z1341,(R (R Z2619 u55 55) u59 59),Z3937⟩,⟨Z620,(R (R Z1631 u31 31) u64 64),(R u126 Z2998 126),Z4036⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3536,(R Z4136 u112 112)⟩,⟨(R u82 Z1103 82),Z2235,Z3787,(R u82 Z1103 82)⟩⟩,⟨⟨Z405,Z1398,Z2683,Z3958⟩,⟨Z660,(R u39 Z1752 39),(R u128 (R u126 Z3216 126) 128),Z4057⟩,⟨Z934,Z2065,Z3602,Z4155⟩,⟨(R (R Z1180 u95 95) u119 119),(R u61 Z2296 61),Z3832,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,(R u126 Z2375 126),Z3897⟩,⟨Z519,(R Z1468 u31 31),(R Z2802 u120 120),Z3985⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z3359,(R Z4085 u112 112)⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3672,(R u82 Z997 82)⟩⟩,⟨⟨Z256,(R u18 Z1293 18),(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨Z565,Z1532,Z2946,Z4023⟩,⟨Z789,(R u34 Z1910 34),Z3489,(R Z4122 u124 124)⟩,⟨Z1064,(R Z2218 u111 111),Z3759,Z1064⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R (R Z1366 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),(R (R Z3093 u59 59) u64 64),Z4042⟩,⟨(R u18 Z891 18),(R u39 Z2013 39),Z3543,Z4141⟩,⟨(R u82 Z1115 82),Z2242,Z3794,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1403,(R u61 Z2708 61),Z3964⟩,⟨Z681,(R u39 Z1765 39),(R u126 Z3220 126),(R Z4061 u120 120)⟩,⟨Z940,Z2093,Z3616,(R Z4160 u124 124)⟩,⟨Z1186,Z2320,Z3848,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1260 u9 9),(R (R Z2458 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3997⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),Z3420,Z4093⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3686,(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z603,(R u126 Z1536 126),(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨Z793,(R u34 Z1922 34),Z3496,Z4127⟩,⟨(R (R Z1075 u69 69) u81 81),Z2223,Z3763,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z362,(R Z1388 u95 95),Z2647,Z3950⟩,⟨(R u73 Z645 73),(R u98 Z1736 98),(R u63 (R u61 Z3136 61) 63),(R Z4046 u120 120)⟩,⟨(R u82 Z907 82),(R u39 Z2019 39),Z3561,(R Z4145 u120 120)⟩,⟨Z1135,(R (R Z2275 u112 112) u124 124),Z3816,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1413,Z2736,Z3970⟩,⟨Z714,(R (R (R Z1795 u67 67) u97 97) u103 103),Z3317,(R Z4068 u96 96)⟩,⟨Z952,Z2102,Z3620,Z952⟩,⟨Z1191,(R (R Z2328 u111 111) u125 125),Z3860,Z1191⟩⟩⟩,⟨⟨⟨Z186,Z1268,Z2499,(R Z3909 u112 112)⟩,⟨(R u73 Z542 73),(R (R Z1499 u95 95) u125 125),(R u61 Z2917 61),Z4007⟩,⟨Z778,(R u39 Z1856 39),Z3445,Z4114⟩,⟨(R u82 Z1012 82),Z2172,Z3716,(R u82 Z1012 82)⟩⟩,⟨⟨Z314,(R u82 Z1325 82),Z2594,Z3933⟩,⟨Z615,Z1617,Z2968,Z4031⟩,⟨Z805,(R u98 Z1938 98),Z3506,(R Z4131 u124 124)⟩,⟨(R u18 Z1087 18),Z2229,Z3771,(R u18 Z1087 18)⟩⟩,⟨⟨Z401,(R (R Z1392 u95 95) u123 123),Z2664,Z3954⟩,⟨(R u73 Z651 73),(R u98 Z1742 98),(R u63 (R u61 Z3140 61) 63),Z4051⟩,⟨(R u82 Z914 82),Z2028,Z3578,(R Z4149 u124 124)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2285,Z3828,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z472,(R (R Z1446 u96 96) u124 124),(R (R Z2750 u119 119) u125 125),Z3974⟩,⟨Z720,(R u34 Z1803 34),Z3325,(R Z4072 u96 96)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2119 34),Z3637,(R (R Z967 u67 67) u81 81)⟩,⟨Z1200,Z2333,Z3864,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1232 u96 96) u120 120),(R u126 Z2363 126),Z3875⟩,⟨Z497,(R u61 Z1465 61),(R u126 Z2787 126),(R Z3979 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1815 34),Z3337,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3661,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u73 Z1280 73),(R (R Z2538 u81 81) u97 97),(R Z3916 u124 124)⟩,⟨(R u73 Z551 73),Z1512,(R u61 Z2931 61),Z4018⟩,⟨Z785,(R (R (R Z1900 u69 69) u97 97) u103 103),Z3465,Z4119⟩,⟨Z1051,(R (R Z2196 u47 47) u59 59),Z3745,Z1051⟩⟩,⟨⟨(R u39 Z319 39),Z1355,(R (R Z2620 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R Z3015 u124 124),Z4039⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3539,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1107 82),Z2236,Z3789,(R u82 Z1107 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1399,(R (R Z2699 u120 120) u124 124),(R Z3959 u124 124)⟩,⟨(R u73 Z663 73),Z1754,(R u128 (R u126 Z3217 126) 128),Z4058⟩,⟨Z935,Z2076,Z3613,(R Z4156 u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,Z3833,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,(R Z2377 u112 112),Z3900⟩,⟨Z522,Z1478,Z2872,(R Z3987 u96 96)⟩,⟨Z761,(R u98 Z1829 98),Z3395,Z4087⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3680,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z572,(R u126 Z1533 126),Z2948,Z4024⟩,⟨Z790,(R u34 Z1911 34),Z3491,(R Z4124 u112 112)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2219 u111 111) u123 123),Z3760,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R (R Z1367 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z633,(R u34 Z1723 34),(R (R Z3094 u59 59) u64 64),Z4043⟩,⟨(R u18 Z894 18),(R u39 Z2014 39),Z3553,Z4142⟩,⟨(R u82 Z1121 82),Z2253,Z3800,(R u82 Z1121 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1404,(R u61 Z2709 61),Z3965⟩,⟨Z692,Z1770,(R u126 Z3222 126),Z4062⟩,⟨Z941,(R u73 Z2094 73),Z3617,(R Z4162 u120 120)⟩,⟨Z1187,(R (R Z2323 u111 111) u125 125),Z3849,Z1187⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1262,(R (R Z2459 u47 47) u64 64),Z3904⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R Z3999 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),Z1850,Z3432,(R Z4095 u120 120)⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3688,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨Z610,(R u126 Z1545 126),(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨Z796,Z1929,Z3498,Z4128⟩,⟨Z1076,Z2224,Z3764,Z1076⟩⟩,⟨⟨Z377,(R (R Z1389 u95 95) u123 123),Z2652,Z3951⟩,⟨Z647,(R u98 Z1737 98),(R u63 (R u61 Z3137 61) 63),Z4047⟩,⟨(R u82 Z909 82),(R u39 Z2020 39),Z3572,(R Z4146 u120 120)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2276,Z3817,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1423,Z2745,Z3971⟩,⟨Z715,Z1799,Z3318,(R Z4069 u96 96)⟩,⟨Z961,(R u73 Z2103 73),Z3632,Z961⟩,⟨Z1192,Z2329,Z3861,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u73 Z1271 73),Z2511,Z3911⟩,⟨Z544,Z1500,(R u61 Z2918 61),(R Z4009 u120 120)⟩,⟨Z780,(R u39 Z1866 39),Z3452,(R Z4115 u112 112)⟩,⟨Z1023,Z2179,Z3719,Z1023⟩⟩,⟨⟨(R u39 Z315 39),(R u82 Z1328 82),Z2604,Z3934⟩,⟨Z616,(R (R Z1628 u31 31) u64 64),Z2969,(R Z4032 u124 124)⟩,⟨Z808,(R u98 Z1942 98),Z3517,(R Z4133 u112 112)⟩,⟨(R u18 Z1089 18),Z2230,Z3773,(R u18 Z1089 18)⟩⟩,⟨⟨Z402,(R (R Z1393 u95 95) u123 123),Z2665,Z3955⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u61 Z3149 61) u62 62),Z4054⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2031,Z3579,(R Z4150 u124 124)⟩,⟨Z1167,(R u61 Z2286 61),Z3829,Z1167⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1447,(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z721,(R u34 Z1811 34),Z3327,(R Z4073 u96 96)⟩,⟨Z970,(R u34 Z2122 34),Z3639,Z970⟩,⟨Z1202,Z2342,Z3866,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1233 u96 96) u120 120),(R u126 Z2365 126),Z3881⟩,⟨Z512,(R u61 Z1466 61),(R u126 Z2788 126),Z3981⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),Z3339,Z4081⟩,⟨(R u18 Z983 18),(R u34 Z2135 34),Z3665,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R (R Z2539 u81 81) u97 97),Z3918⟩,⟨(R u73 Z554 73),Z1514,Z2932,(R Z4019 u96 96)⟩,⟨Z786,(R (R (R Z1901 u69 69) u97 97) u103 103),Z3467,(R Z4120 u120 120)⟩,⟨Z1053,Z2211,Z3756,Z1053⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1363 u31 31) u59 59),Z2624,Z3940⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z3091,Z4040⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3540,(R Z4138 u112 112)⟩,⟨(R u82 Z1109 82),Z2240,Z3791,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1400,Z2700,Z3961⟩,⟨Z671,(R u39 Z1763 39),(R u128 (R u126 Z3218 126) 128),Z4059⟩,⟨Z936,(R Z2089 u9 9),Z3614,(R Z4158 u120 120)⟩,⟨Z1182,Z2309,Z3842,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1239,Z2453,Z3901⟩,⟨Z529,Z1481,Z2878,Z3989⟩,⟨(R Z772 u111 111),(R u98 Z1836 98),Z3399,Z4088⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3683,(R u82 Z999 82)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z588,Z1534,Z2958,(R Z4025 u112 112)⟩,⟨Z791,(R u34 Z1916 34),Z3493,Z4125⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2221 u111 111) u123 123),Z3761,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z1370,(R (R Z2645 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R (R Z3096 u59 59) u64 64),Z4044⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2016 39),Z3559,Z4143⟩,⟨Z1126,Z2258,Z3810,Z1126⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1407,(R u61 Z2720 61),(R Z3966 u96 96)⟩,⟨Z703,Z1780,(R u126 Z3223 126),(R Z4063 u124 124)⟩,⟨Z948,Z2096,Z3618,(R (R Z4163 u120 120) u124 124)⟩,⟨Z1189,(R (R Z2325 u111 111) u125 125),Z3854,Z1189⟩⟩⟩,⟨⟨⟨Z184,Z1265,(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨(R u73 Z539 73),(R (R Z1497 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z4002⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,Z3437,Z4097⟩,⟨(R u82 Z1009 82),Z2166,Z3704,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨Z612,(R u126 Z1546 126),(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨Z797,(R u98 Z1936 98),Z3500,(R Z4129 u120 120)⟩,⟨(R u18 Z1081 18),Z2226,Z3765,(R u18 Z1081 18)⟩⟩,⟨⟨Z378,(R (R Z1390 u95 95) u123 123),Z2653,(R Z3952 u112 112)⟩,⟨Z648,(R u98 Z1739 98),(R u63 (R u61 Z3138 61) 63),(R Z4048 u124 124)⟩,⟨(R u82 Z910 82),(R u39 Z2021 39),Z3575,Z4147⟩,⟨(R (R Z1153 u31 31) u55 55),(R u61 Z2282 61),Z3823,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 Z455 73),Z1428,(R (R Z2747 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨Z718,(R u34 Z1800 34),Z3321,(R (R Z4070 u96 96) u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2106 73),Z3633,(R (R Z964 u67 67) u81 81)⟩,⟨Z1197,Z2330,Z3862,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1273 73),Z2513,Z3913⟩,⟨Z545,Z1501,(R u61 Z2919 61),Z4011⟩,⟨Z781,(R u39 Z1867 39),Z3460,Z4116⟩,⟨Z1025,(R (R Z2191 u47 47) u59 59),Z3721,Z1025⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1329 82),(R (R Z2615 u55 55) u59 59),Z3935⟩,⟨Z617,(R (R Z1629 u31 31) u64 64),(R Z2990 u62 62),Z4034⟩,⟨Z814,(R u98 Z1948 98),Z3524,(R Z4134 u112 112)⟩,⟨(R u18 Z1094 18),Z2231,Z3774,(R u18 Z1094 18)⟩⟩,⟨⟨Z403,Z1394,Z2670,Z3956⟩,⟨(R u73 Z656 73),Z1746,(R u128 (R u126 Z3214 126) 128),Z4055⟩,⟨Z917,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3593,Z4153⟩,⟨(R (R Z1177 u95 95) u119 119),(R u61 Z2293 61),Z3830,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u61 Z1454 61),Z2753,Z3976⟩,⟨Z722,(R u34 Z1812 34),Z3328,(R Z4074 u96 96)⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3641,(R u18 Z971 18)⟩,⟨Z1211,Z2344,Z3868,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
