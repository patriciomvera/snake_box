import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2576202 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117658213859356) (lf 155659) (lf 155659)) (lf 35736342732817) (lf 68723839311917) (lf 130307900334283)) (node (node (lf 17043571204103) (lf 126455514972206) (lf 17043571204103) (lf 17043571204103)) (lf 127005338427527) (lf 729161) (lf 66528305946681)) (node (node (lf 10182981059645284720658) (lf 16643981379) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 96768768655502) (lf 6241820755) (lf 3522863)) (node (lf 102814874558611) (lf 16443220149) (lf 53332555702301) (lf 3539313))) (node (node (node (lf 2617368583) (lf 113260301500446) (lf 2617368583) (lf 2617368583)) (lf 123708011454623) (lf 1441187618913452064) (lf 1974385)) (node (node (lf 96217938927759) (lf 128655075131446) (lf 96217938927759) (lf 96217938927759)) (lf 11879653513) (lf 15772262603) (lf 8389566525)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 97318524526737) (lf 1540279456911474758) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 35737953558569) (lf 15101296800) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 12483584058) (lf 92919001325703) (lf 92919001325703)) (lf 352291) (lf 680003) (lf 7718199347)) (node (node (lf 79724190736521) (lf 133053390143546) (lf 79724190736521) (lf 79724190736521)) (lf 129205167022219) (lf 1695823) (lf 3547567)) (node (node (lf 100615985488007) (lf 15704342629) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320616) (lf 66526426882073) (lf 3539279)) (node (lf 8117414157133615939732) (lf 136902151184565) (lf 2007269) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 16241279011) (lf 11476787339) (lf 11476787339)) (lf 1482925) (lf 1630279) (lf 134706483601589)) (node (node (lf 5570224147) (lf 13825065027) (lf 5570224147) (lf 5570224147)) (lf 11879686285) (lf 7583948817) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 133056611369066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639475) (lf 136904298930329) (lf 3162467)) (node (lf 87971601760398) (lf 103916399648923) (lf 66528037642343) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 53328528744465) (lf 106115557187757) (lf 129758144512202)) (node (node (lf 25840603750411) (lf 136351119769646) (lf 25840603750411) (lf 25840603750411)) (lf 1384489) (lf 7047028745) (lf 1693419988130136120)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 26941189365777) (lf 7852499029) (lf 3326259)) (node (lf 12550643867) (lf 1396146674501828630) (lf 15101304989) (lf 3252619))) (node (node (node (lf 10134560903) (lf 15369224222) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 106115557171377) (lf 16175169768)) (node (node (lf 113810124955787) (lf 12214829110) (lf 113810124955787) (lf 113810124955787)) (lf 15637749897) (lf 129206509461643) (lf 14020088509751603462204)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849705) (lf 14430134471) (lf 3195205)) (node (lf 86322065875085) (lf 66524279136297) (lf 106994141370980030466244642) (lf 10939924496))) (node (node (node (lf 110512261177481) (lf 1597603) (lf 110512261177481) (lf 110512261177481)) (lf 1400995) (lf 1728707) (lf 16309313747)) (node (node (lf 97316510998665) (lf 13087801408) (lf 97316510998665) (lf 97316510998665)) (lf 8633913991695749628042) (lf 113813011087502) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 16241279077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 63225610018867) (lf 66526963769369) (lf 3342675)) (node (lf 18144022454287) (lf 136902151184537) (lf 1612345848116297766) (lf 9664692240))) (node (node (node (lf 13624500363) (lf 1015843) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 118211393167559) (lf 2040051)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 1728595) (lf 3227941)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639445) (lf 14832787659) (lf 3359079)) (node (lf 18144022470673) (lf 103366643826858) (lf 108807751488355205353373736) (lf 131951596797976)))) (node (node (node (node (lf 1597579) (lf 10603487262) (lf 1597579) (lf 1597579)) (lf 88521357631633) (lf 106115557138589) (lf 129207784521898)) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (lf 3288670217) (lf 15638143177) (lf 1024107)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622097) (lf 14832804051) (lf 3506487)) (node (lf 10671579275) (lf 12416639155) (lf 123709890863261) (lf 3473785))) (node (node (node (lf 13355835527) (lf 133051511095326) (lf 13355835527) (lf 13355835527)) (lf 123705863905425) (lf 869298094524989600) (lf 16175136944)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 90068884532266470469812234) (lf 761933) (lf 3227907)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766673) (lf 972895731106496662) (lf 3162439)) (node (lf 103914654638221) (lf 66524816023593) (lf 8929278099347788546210) (lf 105562780467216))) (node (node (node (lf 1812062219) (lf 15033172003) (lf 1812062219) (lf 1812062219)) (lf 434221) (lf 1745091) (lf 1099011914909499570)) (node (node (lf 792721505079378060) (lf 12885729344) (lf 792721505079378060) (lf 792721505079378060)) (lf 3020251149) (lf 6510207053) (lf 3162395)) (node (node (lf 84122774184073) (lf 1015909) (lf 84122774184073) (lf 84122774184073)) (lf 133603213615283) (lf 136904298930391) (lf 3490135)) (node (lf 1288046537603203086) (lf 1531963) (lf 15638257863) (lf 95667712540696))) (node (node (node (lf 86321394720907) (lf 105564793733166) (lf 86321394720907) (lf 86321394720907)) (lf 56628540137479) (lf 127008023109831) (lf 1990887)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 1360113478899417102) (lf 16309199059) (lf 3211559)) (node (node (lf 17044376608779) (lf 16644014200) (lf 17044376608779) (lf 17044376608779)) (lf 12416622771) (lf 14765670602) (lf 3539303)) (node (lf 35736342749209) (lf 102816283967642) (lf 136905372803273) (lf 86871887822876)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 106113677910169) (lf 851282596235411612) (lf 132507057873069)) (node (node (lf 113809185431691) (lf 123157516910646) (lf 113809185431691) (lf 113809185431691)) (lf 12416524455) (lf 1663051) (lf 876603)) (node (node (lf 47830836387863) (lf 13825441870) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 16443482325) (lf 3375425)) (node (lf 6862900449933387776138) (lf 1515577) (lf 1585320401323098144) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 11678277678) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8264866511433774596240) (lf 106115221553312) (lf 7852679251)) (node (node (lf 7600842263877932630150) (lf 15369453626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167038635) (lf 13758980237) (lf 3350935)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607913) (lf 48934106603545) (lf 3359055)) (node (lf 121508719730837) (lf 106115288719529) (lf 958565) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 15704342563) (lf 5033517067) (lf 5033517067)) (lf 1482915) (lf 1745101) (lf 68727597867093)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 7583948873) (lf 3359007)) (node (node (lf 119309428007063) (lf 133056342933606) (lf 119309428007063) (lf 119309428007063)) (lf 6863008549520194945170) (lf 123709622493337) (lf 3440993)) (node (lf 720663361889681550) (lf 3959840811) (lf 127008828350631) (lf 10201096216))) (node (node (node (lf 918828891648401546) (lf 117659421818926) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338443943) (lf 8486430125394151096454) (lf 1892535)) (node (node (lf 14161436819) (lf 16107044931) (lf 14161436819) (lf 14161436819)) (lf 97318524477583) (lf 16309182611) (lf 3359023)) (node (lf 87421711769747) (lf 12685090997) (lf 1810525) (lf 3285391)) (node (lf 53330676293663) (lf 68723570860061) (lf 9150634525732254580904) (lf 102265050841116))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777233) (lf 68723839311901) (lf 130307900334251)) (node (node (lf 25840603766799) (lf 128654538260526) (lf 25840603766799) (lf 25840603766799)) (lf 8486285992611741450374) (lf 860233) (lf 66527500640313)) (node (node (lf 86321931657363) (lf 16644595832) (lf 86321931657363) (lf 86321931657363)) (lf 96218677297294) (lf 7852433491) (lf 3162419)) (node (lf 10537361555) (lf 9002857885867424759956) (lf 68725987057693) (lf 3277173))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (lf 88521223381137) (lf 1441187618913386528) (lf 7584161841)) (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 15637815465) (lf 13758980235) (lf 8389501021)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849709) (lf 1540279456911474710) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 35737953558553) (lf 15101264032) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 12885426211) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 811075) (lf 63228563054643)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 6862972516324592599178) (lf 1504245711217672206) (lf 3383707)) (node (node (lf 118208171532423) (lf 15705350250) (lf 118208171532423) (lf 118208171532423)) (lf 8855234388183685070992) (lf 66526963769429) (lf 3162451)) (node (lf 8117414157133615939724) (lf 136901614280857) (lf 1892455) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 16241680498) (lf 13624270987) (lf 13624270987)) (lf 1876141) (lf 56630687948871) (lf 1117027414004498644)) (node (node (lf 3422773267) (lf 13826023502) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 7584096333) (lf 3522847)) (node (node (lf 7969714099905612644488) (lf 136355146301546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074931) (lf 136903761928345) (lf 3260771)) (node (lf 87421510402190) (lf 103916399583387) (lf 66527500755017) (lf 15369175064)))) (node (node (node (node (lf 1597575) (lf 133051376877596) (lf 1597575) (lf 1597575)) (lf 53330676293657) (lf 106115557187741) (lf 129758144512170)) (node (node (lf 43433863536651) (lf 11677958190) (lf 43433863536651) (lf 43433863536651)) (lf 3288670247) (lf 14564270279) (lf 1693419987324829752)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688749) (lf 6241820693) (lf 3359031)) (node (lf 102815008776339) (lf 1396146674501730326) (lf 14832803997) (lf 3375481))) (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 106115557171361) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 105565599039546) (lf 113811198697611) (lf 113811198697611)) (lf 8560118009301034123400) (lf 15772246155) (lf 3162371)) (node (node (lf 47832446984199) (lf 14362312790) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783057) (lf 118211661586583) (lf 3260741)) (node (lf 103914386186389) (lf 66524279136281) (lf 133606435250403) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 13825761358) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 1859779) (lf 16309313715)) (node (node (lf 6493974569610265067656) (lf 113262583201856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 13893189774) (lf 3293461)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3359063)) (node (lf 1288047087694594070) (lf 136901614182553) (lf 1612345848116068390) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 1335420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724216359) (lf 127007486189767) (lf 2040039)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486540) (lf 63227757764691) (lf 3260709)) (node (node (lf 7969822190145161560200) (lf 16107143280) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852204085) (lf 14832787611) (lf 3424615)) (node (lf 35736342749213) (lf 103366643826842) (lf 136905372803303) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 106115557073053) (lf 1941613)) (node (node (lf 81605370651179753903570950) (lf 13087719478) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7046832169) (lf 14564270217) (lf 1024059)) (node (node (lf 30238247673875) (lf 131955220676686) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 14832836821) (lf 3522871)) (node (lf 12550660251) (lf 100617327796375) (lf 1008927826794610844) (lf 3506553))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 123708011454617) (lf 106115490054320) (lf 132506990739632)) (node (node (lf 113811198828687) (lf 117660227125306) (lf 113811198828687) (lf 113811198828687)) (lf 102816082665643) (lf 630797) (lf 3285391)) (node (node (lf 87421443301511) (lf 128657893703776) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607917) (lf 1777753) (lf 3211591)) (node (lf 121508719763613) (lf 66524816023577) (lf 1876069) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (lf 10773348927599370633250) (lf 1679561) (lf 2007157)) (node (node (lf 792721505079378056) (lf 15369502784) (lf 792721505079378056) (lf 792721505079378056)) (lf 4094042157) (lf 7583948877) (lf 3244315)) (node (node (lf 101715094462613) (lf 1876092) (lf 101715094462613) (lf 101715094462613)) (lf 102816619585683) (lf 123709622509721) (lf 3539287)) (node (lf 88521357615247) (lf 4094124083) (lf 128108608413863) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 11677491246) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 118211393151111) (lf 1990871)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 1360113478899384334) (lf 14295916691) (lf 3162411)) (node (lf 32437673631771) (lf 12685058227) (lf 14765670554) (lf 3211625)) (node (lf 53328528793625) (lf 1548349) (lf 136905372803241) (lf 10940022812)))) (node (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 864795044384964764) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 12214640694) (lf 87420906365063) (lf 87420906365063)) (lf 11342766217) (lf 12175328511995280900106) (lf 1702428836518248506)) (node (node (lf 30238247673863) (lf 123159664394326) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446953) (lf 14832803989) (lf 3408193)) (node (lf 1286173) (lf 35737953558581) (lf 123709890961569) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 12214255651) (lf 84122371432583) (lf 84122371432583)) (lf 8265006124671624773776) (lf 1597507) (lf 7852679219)) (node (node (lf 7600842271574514024582) (lf 126456320278586) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102816082649227) (lf 15906611405) (lf 3449251)) (node (node (lf 118207768879239) (lf 15033401440) (lf 118207768879239) (lf 118207768879239)) (lf 132503030800529) (lf 66526963769431) (lf 3440975)) (node (lf 121508719730829) (lf 106115288719513) (lf 1876195) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 15704809578) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 1876173) (lf 68727597867061)) (node (node (lf 3422724115) (lf 133053792796736) (lf 3422724115) (lf 3422724115)) (lf 11611234445) (lf 5302198289) (lf 3408159)) (node (node (lf 101715094446217) (lf 136354877866086) (lf 101715094446217) (lf 101715094446217)) (lf 8929043885775664726162) (lf 136903762026649) (lf 3490145)) (node (lf 720663361889681550) (lf 3959840795) (lf 15503777959) (lf 13087473688))) (node (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 100616656707719) (lf 8486466154191170060422) (lf 1761463)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218744414351) (lf 8929188018558074372242) (lf 3440943)) (node (lf 87421711769739) (lf 12416622741) (lf 68725987057749) (lf 3375473)) (node (lf 18143888220177) (lf 35738221977629) (lf 1925227) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 53330676293661) (lf 95509714816837451367415836) (lf 130307900137643)) (node (node (lf 43432789811215) (lf 131953073193006) (lf 43432789811215) (lf 43432789811215)) (lf 8486322021408760414342) (lf 598025) (lf 1693419988130267224)) (node (node (lf 99516339626131) (lf 1015875) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 7852466261) (lf 3277107)) (node (lf 102814874558603) (lf 1499191) (lf 15101305045) (lf 3309941))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 106113677893785) (lf 1441187618644951072) (lf 1657386792527921200)) (node (node (lf 113811198713999) (lf 133053121708086) (lf 113811198713999) (lf 113811198713999)) (lf 12416524425) (lf 15772278987) (lf 8389369917)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783081) (lf 1540279456911376406) (lf 3547567)) (node (lf 103914654638235) (lf 66524816023607) (lf 123709823844512) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 1630403) (lf 16443662547)) (node (node (lf 97316511015049) (lf 12483264570) (lf 97316511015049) (lf 97316511015049)) (lf 8633859947400709554314) (lf 13893189830) (lf 3211529)) (node (node (lf 118209782210711) (lf 16107044965) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3277139)) (node (lf 8117414157133615890572) (lf 106115288604825) (lf 57731273252903) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (lf 1876149) (lf 98530627489893313900199942) (lf 1103514964915290292)) (node (node (lf 5570256915) (lf 14362001475) (lf 5570256915) (lf 5570256915)) (lf 12684992653) (lf 7584096329) (lf 3178789)) (node (node (lf 7969822190145161576596) (lf 15704490090) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7852171315) (lf 9150593986187843240136) (lf 3309923)) (node (lf 1318945) (lf 102816351084699) (lf 66527500754985) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 103916399665309) (lf 129758144315562)) (node (node (lf 25840603750407) (lf 102266795671606) (lf 25840603750407) (lf 25840603750407)) (lf 3825541159) (lf 15638012103) (lf 1121530463204868280)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622121) (lf 7852433429) (lf 3424567)) (node (lf 10671579283) (lf 1396146124410372118) (lf 14832738461) (lf 3424633))) (node (node (node (lf 10134610055) (lf 128653464518686) (lf 10134610055) (lf 10134610055)) (lf 123708011454621) (lf 106115557105825) (lf 132506990739632)) (node (node (lf 96217938911367) (lf 12482797626) (lf 96217938911367) (lf 96217938911367)) (lf 1400875) (lf 8634004080183119200394) (lf 3187075)) (node (node (lf 87421443301523) (lf 15033213024) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 14430134423) (lf 3293509)) (node (lf 121506572230805) (lf 35737953542169) (lf 8634112179769926238370) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 14362001443) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 11953940565911115726914) (lf 16309182643)) (node (node (lf 720655664502898824) (lf 117660629778496) (lf 720655664502898824) (lf 720655664502898824)) (lf 3288703019) (lf 13893157006) (lf 3490073)) (node (node (lf 84628054252200188107210772) (lf 16643981413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102816619602099) (lf 119311441764505) (lf 3424599)) (node (lf 1288047087694594062) (lf 9150449853405433594024) (lf 1612345298024710182) (lf 86871619387416))) (node (node (node (lf 24740957921293) (lf 100067235512366) (lf 24740957921293) (lf 24740957921293)) (lf 56628540153895) (lf 113812943986823) (lf 2040023)) (node (node (lf 14161191059) (lf 1876035) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 12470512450370236071954) (lf 3309861)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 4094074901) (lf 14832722075) (lf 3457383)) (node (lf 53328528793629) (lf 103366643761306) (lf 132506789404873) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 95668115193886) (lf 1597587) (lf 1597587)) (lf 123705863954589) (lf 7084401006900703232156) (lf 68727060930605)) (node (node (lf 87420906365067) (lf 113261912113206) (lf 87420906365067) (lf 87420906365067)) (lf 7046897705) (lf 15638012041) (lf 942187)) (node (node (lf 47830433718291) (lf 133054732320846) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688721) (lf 16443449557) (lf 3277117)) (node (lf 12550627475) (lf 12282388631) (lf 1843297) (lf 3539321))) (node (node (node (lf 13355901063) (lf 10604216350) (lf 13355901063) (lf 13355901063)) (lf 123708011454609) (lf 106115490054304) (lf 1990771)) (node (node (lf 6420178585566483398790) (lf 123157785346106) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361732267) (lf 14832738507) (lf 3293443)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833297) (lf 53332287348821) (lf 3244363)) (node (lf 103914386137229) (lf 106115288719541) (lf 827491) (lf 13087408144))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 1384611) (lf 1745097) (lf 68727597867123)) (node (node (lf 792721505079361672) (lf 126456722931776) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288702989) (lf 5302231057) (lf 3326235)) (node (node (lf 119307280507029) (lf 128658296356966) (lf 119307280507029) (lf 119307280507029)) (lf 133603213631667) (lf 119311441666201) (lf 3318163)) (node (lf 88521357582479) (lf 4094124075) (lf 15504007367) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 13087653934) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 127007486173319) (lf 1990839)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 1360112928808026126) (lf 16309215443) (lf 3244331)) (node (lf 32437673615371) (lf 12148170901) (lf 14765605018) (lf 3309929)) (node (lf 35736342749201) (lf 35738222026781) (lf 132506789159081) (lf 95667980976156)))) (node (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 106113677910161) (lf 1581121) (lf 1067481769849749676)) (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 15637749927) (lf 13893214411) (lf 8389566573)) (node (node (lf 47832447000599) (lf 14362124374) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446929) (lf 1761367) (lf 3440961)) (node (lf 33537051025429) (lf 31339772813337) (lf 15101296856) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 12215148598) (lf 92918464454791) (lf 92918464454791)) (lf 8265006124671490523280) (lf 581699) (lf 64329148424243)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 14832738445) (lf 3482023)) (node (node (lf 100615985488019) (lf 15435874405) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607889) (lf 53332287348761) (lf 3457359)) (node (lf 6936696433977169445004) (lf 101717107875993) (lf 1908965) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 16107044899) (lf 11476770955) (lf 11476770955)) (lf 1482921) (lf 1876181) (lf 112434676543674628493180980)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 7584096335) (lf 3440927)) (node (node (lf 119307280490633) (lf 15436054630) (lf 119307280490633) (lf 119307280490633)) (lf 8929061901273685835922) (lf 136904298930377) (lf 3514795)) (node (lf 87971601793174) (lf 3959775259) (lf 1044962122311188646) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 100617059360903) (lf 1646665) (lf 1117025763931635894)) (node (node (lf 29139004497941) (lf 16241279043) (lf 29139004497941) (lf 29139004497941)) (lf 96768768688294) (lf 1744981) (lf 3457327)) (node (lf 102815008792731) (lf 16443187381) (lf 53332555767837) (lf 3457393)) (node (lf 35736342732825) (lf 68723839311925) (lf 7315742819) (lf 13087506460))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 106115557187765) (lf 129207851638955)) (node (node (lf 43433863553039) (lf 133052584837166) (lf 43433863553039) (lf 43433863553039)) (lf 8486322024707295297670) (lf 7047159881) (lf 1693419988130267192)) (node (node (lf 99516339658901) (lf 1597564) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 5973385237) (lf 3309875)) (node (lf 10537361547) (lf 1396146674501828646) (lf 15101305037) (lf 3342709))) (node (node (node (lf 9597689991) (lf 10604027934) (lf 9597689991) (lf 9597689991)) (lf 123705863938201) (lf 11806208974138999439392) (lf 132507057856689)) (node (node (lf 96217938911371) (lf 136351656640566) (lf 96217938911371) (lf 96217938911371)) (lf 15637881001) (lf 13893197963) (lf 68727329366077)) (node (node (lf 47830836371463) (lf 133055269191766) (lf 47830836371463) (lf 47830836371463)) (lf 97318524493969) (lf 1540278906820018198) (lf 3178821)) (node (lf 121506840682651) (lf 31339772715033) (lf 1859683) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 1335363) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 1663171) (lf 16443662515)) (node (node (lf 97317584773263) (lf 12885450816) (lf 97317584773263) (lf 97317584773263)) (lf 8633913990596238000266) (lf 113813011087502) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 16108003440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1466419) (lf 53332287234073) (lf 3293523)) (node (lf 1302559) (lf 136902151184553) (lf 1612345848116297798) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 16644333688) (lf 13624369291) (lf 13624369291)) (lf 1026919682631073954) (lf 98531217785703672605851654) (lf 1117027413064843444)) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (lf 15906349229) (lf 7584096273) (lf 3195173)) (node (node (lf 7969822186296669536392) (lf 133057014022256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094107701) (lf 9150562459341049888920) (lf 3342691)) (node (lf 18144022470681) (lf 846779546229620890) (lf 108807456308923179341512744) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 10469998620) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 103916399599773) (lf 1062978719843958954)) (node (node (lf 43432789794823) (lf 105565330604086) (lf 43432789794823) (lf 43432789794823)) (lf 3825606697) (lf 13490512009) (lf 1024115)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 14564368595) (lf 3473719)) (node (lf 102815008776331) (lf 101717107957911) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 11208351879) (lf 131951999451166) (lf 11208351879) (lf 11208351879)) (lf 106113677861009) (lf 106115288670369) (lf 16175169712)) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (lf 25841543503883) (lf 630859) (lf 3195139)) (node (node (lf 100615582834835) (lf 15369764960) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849681) (lf 14430036119) (lf 3342661)) (node (lf 103914386186381) (lf 66524816023605) (lf 8929260084949279064226) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (lf 368681) (lf 1679555) (lf 133605898215603)) (node (node (lf 792713258540826760) (lf 123158187999296) (lf 792713258540826760) (lf 792713258540826760)) (lf 4094009387) (lf 113813011087502) (lf 3522841)) (node (node (lf 84628054252200188107210760) (lf 16644874360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816485367955) (lf 123709622509769) (lf 3473751)) (node (lf 1288047087694561294) (lf 9150418326558640242840) (lf 128108608643271) (lf 10939990040))) (node (node (node (lf 42333143965709) (lf 102266258800686) (lf 42333143965709) (lf 42333143965709)) (lf 56628540203047) (lf 118210990497927) (lf 2039991)) (node (node (lf 10403111059) (lf 1876163) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417126) (lf 14430150867) (lf 3326245)) (node (node (lf 17044376608787) (lf 16241361010) (lf 17044376608787) (lf 17044376608787)) (lf 7852236853) (lf 14161633435) (lf 3506535)) (node (lf 18144022437905) (lf 846779546229620890) (lf 132506789404841) (lf 10201563160)))) (node (node (node (node (lf 873787397950750854) (lf 100066161770526) (lf 873787397950750854) (lf 873787397950750854)) (lf 88521357598865) (lf 864795044787683500) (lf 132507057873101)) (node (node (lf 96216999387275) (lf 117659958689846) (lf 96216999387275) (lf 96216999387275)) (lf 11879653543) (lf 1044953874296258696) (lf 942139)) (node (node (lf 30238650343447) (lf 136353267253326) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 14564368533) (lf 3350935)) (node (lf 12550627467) (lf 828762948696850582) (lf 6510288929) (lf 3162491))) (node (node (node (lf 13356032135) (lf 11677319203) (lf 13356032135) (lf 13356032135)) (lf 7084274890716363292816) (lf 106115489988768) (lf 7852679267)) (node (node (lf 7600770206283894702214) (lf 12483076154) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102815948431499) (lf 15906480331) (lf 3326211)) (node (node (lf 118208171548823) (lf 133055940280416) (lf 118208171548823) (lf 118208171548823)) (lf 106114751733905) (lf 66526426882133) (lf 3342667)) (node (lf 121506572181645) (lf 101717107974297) (lf 860261) (lf 113259361976336))) (node (node (node (lf 5033385995) (lf 15436374118) (lf 5033385995) (lf 5033385995)) (lf 1417379) (lf 1876169) (lf 66528306159669)) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 6510207049) (lf 3391773)) (node (node (lf 101715094462601) (lf 131956831289446) (lf 101715094462601) (lf 101715094462601)) (lf 133603213598867) (lf 136904298930389) (lf 3375457)) (node (lf 87421577519247) (lf 4094124059) (lf 15504007335) (lf 105563317338136))) (node (node (node (lf 112711552966797) (lf 113261375242286) (lf 112711552966797) (lf 112711552966797)) (lf 96218610196615) (lf 7896134315035445444742) (lf 1892567)) (node (node (lf 14161240211) (lf 15705071722) (lf 14161240211) (lf 14161240211)) (lf 97318524510351) (lf 14430134419) (lf 3309867)) (node (lf 10404224881745549475850) (lf 16443154611) (lf 14094516378) (lf 3342697)) (node (lf 53328528793617) (lf 68723839311931) (lf 9150666052579048063176) (lf 100066027552796)))) (node (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (lf 123705863954577) (lf 1441187618913452080) (lf 1080994217999302828)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 12416589993) (lf 129206509478091) (lf 8389566557)) (node (node (lf 30238650327059) (lf 15369683030) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783085) (lf 48934106587159) (lf 3473729)) (node (lf 51129237069845) (lf 66524279136309) (lf 123709823844512) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 12482723875) (lf 110510650499207) (lf 110510650499207)) (lf 319523) (lf 614467) (lf 7718330419)) (node (node (lf 82208726765350394861289480) (lf 131953878499386) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 129204361715851) (lf 15906480269) (lf 3514795)) (node (node (lf 118208171532435) (lf 15436914790) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 66526426882121) (lf 3490127)) (node (lf 8117288054694580748428) (lf 106115288703129) (lf 1941733) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 1876137) (lf 1026937276964864194) (lf 136905641320661)) (node (node (lf 3422740499) (lf 12885917760) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 6510206993) (lf 3473695)) (node (node (lf 119309428007061) (lf 131957099724906) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 123709622395033) (lf 3539297)) (node (lf 87971601793166) (lf 103916399648939) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 17043571204107) (lf 15369355310) (lf 17043571204107) (lf 17043571204107)) (lf 127005875364007) (lf 7047028807) (lf 2039929)) (node (node (lf 46731190542357) (lf 16241942642) (lf 46731190542357) (lf 46731190542357)) (lf 96768768688270) (lf 5973385299) (lf 3506479)) (node (lf 10671595675) (lf 12685058197) (lf 68725987057741) (lf 3482023)) (node (lf 53328528777241) (lf 35738221912093) (lf 7181459499) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ce18a831d10e1 0x25cc3d583130f61 0x25d604182f092e7 0x1b623b4c7a10ed1) (w 0x25de38c86d98f42 0x1e3c37d49798396 0x25f603084ca92f7 0x25fe49885e11271)) (q (w 0x2d24c0c7a10e31 0x1af43c8498380c2 0x1c8a3c8c76d0d0e 0x261621287238d82) (w 0x261e3b5878f0db9 0x1b8421286bf0e41 0x262e0b683ea9313 0x1c744c6c78f0f19))) (q (q (w 0x117a4c8c687131f 0x1e8437c45558aaa 0x73c36c878a9327 0x265e3c78758932b) (w 0x178434249998f1a 0x267636c87569337 0x1a224cfc7a10f15 0x1e2a3c6c6bb0f1a)) (q (w 0x139c3d349a18ed2 0x1d5437649a3905e 0x11344d2c2530e5a 0x26a63c7871c934f) (w 0x1be24d5c6bd0ed9 0x267c38549ad9302 0x26be2528570933f 0x132a4d8c4710989)))) (q (q (q (w 0x1b0437149b380be 0x26d615e83028dc7 0xfb24dbc26f05dd 0xc4c21249b9855a) (w 0x1bf43bf86de9377 0x26fe23084cc937b 0x27060f080ef03bd 0x7824e1c07d137d)) (q (w 0x7d43dd49c58266 0xd5c00b49c783f2 0x87c0f049c98496 0x1c0e3cc87029397) (w 0xe1a4e6c14503c5 0xdf433349cf874a 0x27464de81cc86fb 0x10840e683f31315))) (q (q (w 0x1b0c35e87190dbe 0x73a361c6f90dfa 0xd6237cc1f3022e 0x8cc2cf498b86e2) (w 0x275611985a093a7 0x275e2118977039d 0x276646f840b1189 0x168a4edc3bf04cd)) (q (w 0x2cc0ef49dd8abe 0x239c427801693bf 0x21b4059889493c3 0x1d6e3ae875a93c7) (w 0x1dfc39e49e58e42 0x279e19c84388e7b 0x1c3239fc75d0e7d 0x61c00b49e98d76))))) (q (q (q (q (w 0x22bc42089eb8306 0x241c00b49ed8312 0x211400b49ef90d6 0x23ac00b48459192) (w 0x210400b485390a6 0xf144ed4841915e 0x15362a6855493b7 0xbcc2aac6bd0df9)) (q (w 0x540cc46fd8e3e 0x64400b41998022 0x11242b849f1831a 0x1e8438549f3888e) (w 0x27d64cf838a8e17 0x1c624fbc98f0d11 0x27ee1c589f98e16 0xe2c4fec6bf0e21))) (q (q (w 0x1e3c3a649ff8dc2 0x1494501c6dd1403 0x281e3d0874a940b 0x27a436e4a098f16) (w 0x1b844fe838c9417 0x224c41e8016941b 0x1b063608700907b 0x10da380ca010e75)) (q (w 0xe944944a0f863e 0x229a508c8cd112e 0x284e44c88970a76 0x1e7250aca070ead) (w 0x1afc370479d8f3e 0x1b864c0874a8d7f 0x226446783a51271 0x101c19282669303)))) (q (q (q (w 0x22cc48f884f10f2 0x2a40ef4a1785be 0x276a50dc18f1433 0x102450ec95310d6) (w 0x222c18f8266943f 0x5a510c95310d6 0x1acc3824a23831e 0x222a359c6eb0696)) (q (w 0x99a510ca21064a 0x1132512c91f109e 0x21ac1334a278e4e 0x1ae4377486b92a6) (w 0xda44d246b984a6 0x29c0ef4369889a 0x269609681dc8ddf 0x239c5114a298316))) (q (q (w 0x65c1f6484f909e 0x10cc16b83e89447 0x27942114a2b8812 0x28be0c981e2945b) (w 0xbf2518c0a91089 0x29c0f14a33857a 0x28c44654a35831e 0x28de05981e29463)) (q (w 0x108a51cc32d0865 0x6340ee4a3b8dfa 0x1ce63d08738947b 0x1b7a51fc4710999) (w 0x17ac4904a418e7a 0x25ec3864a43924a 0x146c0dc810c92f7 0x18c05a4a4586fe)))))) (q (q (q (q (q (w 0x11ea523c4cd098a 0x28140e74a49888a 0x293640a88791497 0x1cea074c0e91489) (w 0xfd44074a458f1e 0x100c4454a4f87ee 0x100c4b24a518fea 0x17842e54a539012)) (q (w 0x295e4c481ce94ab 0x296641c8875002d 0x212e471884b002d 0x73a52dc2bb05fd) (w 0xa0a52ec2f3137a 0xa743184283848e 0x101c1a683e894bf 0x298e248863094c3))) (q (q (w 0x22223bec6bd0ef9 0x1832532c8790a76 0x1332533c2d905ce 0x177c318447588ea) (w 0x96c13083ce94d3 0x29b6188842494d7 0x1264537c4e90aed 0x29ce153863094e3)) (q (w 0xf3253ac20f03b9 0x131253bc25b04c2 0x14c253cc445088e 0x13bc22f4a7b8a9a) (w 0xab41a383e894fb 0x1314294857694ff 0x2a0623984ce8a53 0x1a2a541c3790831)))) (q (q (q (w 0x16fc30e4a858f16 0x19dc3398958950f 0x248433889269513 0x1332544ca891517) (w 0xde41f54a8d806a 0x25ec17a4a8f86e2 0x2a4e3cc86aa9523 0x2a5612980030dca)) (q (w 0x43254bc5490d11 0x5a420385178a2e 0x235a54cc43502c2 0x18c254dc963074a) (w 0x19b44934a9d8be6 0x19cc4944a9f8cd2 0x249a550ca9f12da 0x2292551c8970cea))) (q (q (w 0x2a8e551867b0ce6 0x2a9617889ad0845 0x1aae35686ab0005 0x1332356c4a70995) (w 0x6344294aa7806e 0xe2c4cf868a9553 0xc0416b82c69557 0x14442c94aad8606)) (q (w 0x2ac61f98420955f 0x2ace12382490605 0xe943f64aad955a 0xe944384ab58746) (w 0x64c2b94ab790da 0x2aee23085309573 0x2a5a55ec3ab0d11 0x9bc2e64a978756))))) (q (q (q (q (w 0x9342dd85ae957f 0x2b0e05781e09583 0x184235ec6bd0e1d 0x182a562c06500ce) (w 0x12942674ac78c26 0x2b2e25284ca9593 0x1842294c4a50a51 0x1092566c06100c6)) (q (w 0x26643454acf874a 0x2b4e273891295a3 0x206a56ac0370601 0x19b444b4ad7874a) (w 0x139c3dc4ad98cde 0x19ac33485ae95b7 0x19d433c85ae95bb 0x65427b857695bf))) (q (q (w 0x2b8e07981dc95c3 0x1084572c9f90711 0x2ba60ca857295cf 0x2bae16c82df05fd) (w 0xa12576c29705fd 0xbfc18182970066 0x1af635e876c95df 0x14b60f1852d0aed)) (q (w 0x28441d582190fbd 0xee4219476d870a 0x2bce19b80ca95e3 0x177257ac5ed0c51) (w 0x1c341c34af78536 0x108235dc3470d76 0x259a386c70d1352 0xc1431849a989ce)))) (q (q (q (w 0x111c224857695f3 0x1d0e3cc874295f7 0x296257ec22103b9 0x212a57fc0af0166) (w 0x63457f8877015a 0x2c060f081dd00be 0x2712581c4a50aed 0x2ac41f549c5815e)) (q (w 0x2c1624980d49563 0x2c1e247848d0555 0xc4c44283110f85 0xab41f84b0985da) (w 0x2c361d588dc9617 0x2c3e28785110b39 0x15da588c56f03c5 0x1e3c3b54b1389ea))) (q (q (w 0x2c5e2c3845e962b 0x1a1a1fcc3f90ff5 0x144c22f49f593ea 0x232c0578a309633) (w 0x2c6e27087b09463 0x6340f14b1d91b2 0xd161308344963f 0x18a431782a30bf1)) (q (w 0x152c2a7845e9643 0x2c962ae845e9647 0x1a22593c585162d 0x1af41c54b298a82) (w 0x2cc26746bd8b96 0x1f6c3e780169657 0x2cb64f483888f9f 0x2cbe21c8379086d))))))) (q (q (q (q (q (q (w 0x11340018a930e4d 0xd641b984349527 0xe04333498b9316 0x95612a80169663) (w 0x10dc21a829f079d 0x2cd604a81de9667 0x168a59bc2210b41 0x2ce622984590ace)) (q (w 0xfb259dc35507e1 0xb7c21a4b3d8812 0x13844924b3f8872 0x2d0e13787e49683) (w 0x2d1604a821f03bd 0x117a2d6c5bb0b59 0x1662024c25f0092 0x86c5144a2d945a))) (q (q (w 0x2d2625284c4968f 0x94a5a5c53d0b31 0xd9431d86b38d66 0x72c5018522969b) (w 0x15dc25a8572969f 0x2d4e08c81ca96a3 0x16822ecc5d91581 0x19dc2d74b55846a)) (q (w 0x19c25645af8ce6 0x73a5abc5730ae2 0x10825acc3891416 0x27dc2104b5b8806) (w 0x187625d861c96bb 0xfc25afc19307d5 0x64c2bb8b618c0e 0x2d9619c862a96c7)))) (q (q (q (w 0x10d25b3c5eb0c61 0x156422f4b69844a 0xc145344b6b8abe 0x29a61d984250d16) (w 0x1872592c5571649 0x2db6318862905c6 0xdde1bb838107d1 0x28125b7c1730395)) (q (w 0x2dc65a981190a7a 0x1f2a53ec44714f9 0x1325b9c7a303d2 0x13606a80d1004e) (w 0x26ca576caed0605 0x85c0f0406780ce 0x2dd60bf81de9367 0x7625bbc4ab0c21))) (q (q (w 0x1d425bcc095042e 0x14941c489fd93fa 0x2df626f87aa96f7 0xe225bfc3470711) (w 0x2e0e0e58b819416 0x265e3a689970b31 0x2e162918a03039d 0x72a5c3c4dd1109)) (q (w 0x2e260948a05940a 0x16625c5c2c11675 0xcdc21c4b8d8a92 0x2e4614b8282971f) (w 0x21ba5c9c1ed0fe9 0x2e5e0ca8b958d26 0x2da25ccc9c91729 0x1cbc2264b9b8816))))) (q (q (q (q (w 0x6245c981ca8e5f 0x2e4c2cc4b9d82da 0x21ea5c9c5790b16 0x2a40f14b9f8b3a) (w 0x2e8e04c84ca9743 0x168a5d2c75d0ea1 0x276c21c4ba78462 0x2e4c4ce81ca93b7)) (q (w 0x19a44368a650252 0x7b433988790cea 0x20542c287f510f6 0x27c42b8816d13d6) (w 0x27ae43a88390aee 0x27c63af872316b5 0x16644388ab70fea 0x7740f28219041e))) (q (q (w 0x2eae26e88769753 0x21c2389c7250e25 0x2e643284bad94d2 0x2e7a5ccc8750a32) (w 0x15ca5d7c53314ca 0x21d400b8b99172e 0x1804255888b1072 0xc426249eb93d6)) (q (w 0x22145d58b978996 0x8bc0654b9990f6 0x1f443d5807d0082 0x2dc419c84df149a) (w 0x1ec20d812903da 0x64c0c488150fea 0x5b443c800507d2 0x2e5443f883904ce)))) (q (q (q (w 0x222c5328b870c32 0x2e7c440887908c6 0x15cc30284a510ee 0x145428c86470ae2) (w 0x19d443684590cc2 0x2ea2330c6690ce6 0xa9c21c4b718266 0x10d25cfc3390c62)) (q (w 0xf941614ba98466 0x2e725d8c64b0c22 0x20540948b93133a 0x1944349886f16c6) (w 0x29945cc86191762 0x15c42c2888b10f6 0x21b400288390aee 0x19a433988790cea))) (q (q (w 0x16825ccc9eb0cc2 0x1b740e58bb183ca 0x16725d9c74d0f1e 0x2ecc2924bb58a66) (w 0x98430f4bb38252 0x2ecc40a819306b2 0x16142b9816d176a 0x20e444284dd10f6)) (q (w 0x19d4436845910fe 0x21e443b84630ca2 0x2e742b943598ce6 0x1e3c3ab86dd1726) (w 0x14943a5874d0f42 0x265c292474d8252 0x1fd43e8811d03fe 0x15cc2bc858b16e2)))))) (q (q (q (q (q (w 0x21b43a688150326 0x222443c8a65172a 0x2adc19c84328e9b 0x1d7438883890732) (w 0x205409485250ea2 0xd440c983e104ce 0xd1c436887f1072 0x16142b98bb5172a)) (q (w 0x1864445874d10f6 0x194443b846306b2 0x19845cc8601094a 0x19cc33488791112) (w 0x22044f580070cea 0x28c40a43598ce2 0x2e5c23d46618f56 0x12dc2b8447b898a))) (q (q (w 0x21d41ac845f0976 0x4a40e5435990fe 0x1e3e27087aa8e9b 0x1c9a4f5c2310fa1) (w 0x16a422687610f32 0x266c2e384d90cb2 0x1e843ae878b0ede 0x1784290874b0ea2)) (q (w 0x13c422f44d988c6 0x1d2e2f085c68e4f 0x276a26cc4d309b1 0x21c43d587d1067a) (w 0x7940fc81f703e6 0x148a3a8c87f1072 0x1c9a3d0c7591402 0x2ebc26c48398c2e)))) (q (q (q (w 0x12ec23d888b10ee 0x21f441b8873096e 0x21e444085fb10ea 0x1f4226cc8851112) (w 0x21b455b83ab0466 0x21fc26c872693b7 0xd64274863510ea 0x20e433486730ce2)) (q (w 0xd6643a887f06b2 0x21d426cc49f08f5 0xec06648399756 0x2e4e528887096e3) (w 0x2e6625085870ae1 0x113241cc8391109 0x8842d1472d8e5a 0xecc0fe8420973b))) (q (q (w 0x2ebe0f685989757 0x19860fc820d0cc1 0x2ede43f83591641 0x7dc438833d0f55) (w 0x65c2bb4bb983f2 0x2ef609483889777 0x22124f8c9f10b31 0x10825dfc8810e96)) (q (w 0x11ea5e0c68b131e 0x1daa5e1c877094a 0x2ee4317476b948a 0x2ece2318bb2948b) (w 0x2ecc40a81931729 0x16142b98bb502da 0x21dc445867510da 0x2e56440867310f2))))) (q (q (q (q (w 0x2ece2d085130b45 0x2e565ca8585135d 0x5f45e2c40b07d5 0x21d45c38bc2978f) (w 0x2e1e3398b9510f6 0x2e1a5cac0f103b9 0x19a41ac887f1642 0x2e1c5cc845e970f)) (q (w 0x20e25e1c87f10ea 0x117c5e1887b1642 0xd6443a887f170e 0x20e633886690ce6) (w 0x7822f5c5eb0c51 0x2d725c3c1dd00be 0x2140e64bc38766 0x2f2e1d184249793))) (q (q (w 0x1762560c44b1581 0x9342d645d9888a 0xa1e12382868b5b 0x1992331c5c10cc5) (w 0x9342d846658b82 0x11de22284768b63 0xb0a1adc24b06b5 0x92416342c38492)) (q (w 0xb1612482c4858f 0xa1227dc44909f5 0x92c1ae4285848e 0x11e6222847886bb) (w 0x199a1bec5c106f9 0x92416446678b82 0x12b622384ac8593 0x187a2fbc5bd0bed)))) (q (q (q (w 0x16f42fc461f8b7e 0x2bfe0548afe8bf3 0x2b7a56ec24d15b9 0x14645984adf849a) (w 0x16be12685ae9663 0x19722f3c5b70bcd 0x10fc24d465d8b72 0xac612082b08937)) (q (w 0xd2a2f4c5b70bd1 0x1104276434b8486 0x9ce11f827289db 0x1192233c43d08cd) (w 0x9142d44465887a 0x1db63b689288b53 0x262a559cab315dd 0x16e45a6498b8496))) (q (q (w 0x1ad635a80028b73 0xa35bc6b70005 0x1ac400146af8d5e 0x1ac637282528007) (w 0x94a372c6e704a5 0x1bac12946e78dd2 0x94e37682528dd3 0x1132375c7290899)) (q (w 0x1e5c34d444d8e56 0x1b5e3cf86d68d37 0x1b32364c77f0d91 0x1c9436746cd8eba) (w 0x1bb63cc87608d9f 0x1b42392c7990e61 0x1e6437946d18f32 0x1a6e3cc869a8de7)))))))) (q (q (q (q (q (q (q (w 0x1b92357c79b0d5d 0x1e6c37546e58f36 0xe3c480028dd7 0x1d8a373c7890dcd) (w 0x1de437447298ef2 0x11363bc844c8dd3 0x1d1a365c7550d95 0x1d5435a472b8eaa)) (q (w 0x1cb63aa872c8d6b 0x1c2236ac7170da9 0x1c5c35b47098e2e 0x91e12380168d6f) (w 0x5a12cc259002d 0x92400b424d849a 0x92e12580168493 0x5a12bc257002d))) (q (q (w 0x204c00b4717908e 0x1d1e42b80168e63 0x5a3aac863002d 0x1fcc00b475d90be) (w 0x1d8e43380168ec3 0x5a3bcc85b002d 0x2413340178f52 0x3e00782668013)) (q (w 0x99a009c01304cd 0x110c2d442679092 0x112c2d645a98b6a 0x16c62dd85b08b6b) (w 0x2b7a3bfc44b15b9 0x170459847898896 0x16be22585ae8f2f 0x1c5a126c44b0499)))) (q (q (q (w 0x23bc13347178876 0x1cc640f873084cf 0x1d523a3c8f30e8d 0x23ec3ae475591fe) (w 0x1d863fe87608ebb 0x1de23b1c9030ec5 0x1ed400b477991ee 0x16e612185b8802f)) (q (w 0x21fc43a87271071 0x14fc29b872c8f33 0x1e7e3b285a88f37 0x19243d4c4a10c11) (w 0x1fce41c83590f32 0xb8c12d85f90c61 0x211e5908813950e 0x212600780090495))) (q (q (w 0x109242bc3f50841 0x17944d3485b8766 0xb40a345e38bc6 0x218e03282c490bf) (w 0xfac433c2d90589 0x3407b88fb87e2 0x29360428a4c9207 0x148a56ec6b50e0d)) (q (w 0x11ea56fc6891412 0x2eb44424aef893a 0x1a2c40a85e10442 0x1afc38e878b16a6) (w 0xe2438889e90e16 0x1f44328811d068e 0x276c29985590a2a 0x22045d9859d03ca))))) (q (q (q (q (w 0x222433988790b5a 0x15cc0b687f30cd2 0x21fc22f858509e2 0x156633a886d10ea) (w 0x1f429287010985 0x4a452647f3821e 0x86c11888150f56 0x794299856708c6)) (q (w 0x2bbc2d0859d10ee 0x21e42ac84590b0e 0x19d4339866910da 0x7322acc88110ea) (w 0x2a1a598c4c31482 0x2d36314863105c6 0x1ae22acc6710ab1 0x29442114b538802))) (q (q (w 0x16c0df4bad92e6 0x10da5e6c17b03be 0x8d43c74bcf8826 0x164411585a08f1f) (w 0x2f4e03082c497a3 0x10944c7c98f0d15 0x4c0048a5897ab 0xefc1998bd7801e)) (q (w 0x21fc21a8437078a 0x2f6e348888297b3 0x18ba56fc11d15bd 0xb7430f4bdd8c32) (w 0x2f86304861117bf 0x91a5f1c11d0a45 0xeac56f4be5805e 0x1c8c1f9842695bf)))) (q (q (q (w 0x2f9e3968774884f 0x150408c81ef1709 0x1dce3b985e697d3 0x12942ba4beb8dca) (w 0x2fbe04d81e097db 0x15bc0338b9714b1 0xe2431e868897e3 0x2fd6025816697e7)) (q (w 0xd0a5fbc10f03c1 0x2fe621c843505be 0x2fee1998409086d 0x2ff627484990ae1) (w 0x1f425f0c4a517c1 0x89c438897310b6 0x216e11581e5045a 0x2ffe20583bb16d1))) (q (q (w 0x179a5ebc87f17ad 0x82c2104c01852a 0x301633b8b209807 0x2e4e10782191725) (w 0x1dca603c33d086d 0x123431446eb8dd6 0x302639587648ee7 0x1972605c33d0c61)) (q (w 0xdae342868b06d6 0x148429280e109d9 0x303625b84ac81c3 0x1d1441c847d0899) (w 0x21f429080e109d2 0x1a22607c88710e6 0x1ea2600c6851802 0xcf421c47a98c2e)))))) (q (q (q (q (q (w 0x27964f285989823 0x64c0ee4c138842 0x65c2558574982b 0x3066347888a982f) (w 0x4a45734c1b910e 0x1e863d08598983b 0x222a60fc6711835 0x21b2610c86f0d26)) (q (w 0x20540f686751712 0x5b40c481930fea 0x308444084630ae6 0x21e45328c1b183e) (w 0x308e0c483ea9843 0x1fce0ef87f303b9 0x1fce3f9821116f9 0x166452286190ea1))) (q (q (w 0x4a42928a010eb2 0x21b423187f3102a 0x15e426e88850cea 0x21e45328c1f1102) (w 0x164c0c485770932 0x220c41c845308aa 0x16546108c1b0d22 0x1fce445869310de)) (q (w 0x2eba41cc3810ccd 0x64c3fa88150b06 0xc140694b7d8312 0x1a84210841f03ca) (w 0x1c8c4388ab70d12 0x2ade503878b0ea6 0x33c30c822900f5 0x2adc19e862f01a6)))) (q (q (q (w 0x1f426f87ab007e 0x13742618799110a 0x15d433a84990942 0x13e44448c1714b2) (w 0x220c3a7873d1836 0x1a4c4378b7d0d22 0x148450087591116 0x220423187f309d2)) (q (w 0x1e665328879183e 0x2054205809b156d 0x1d4452c8593007e 0x299c16084bb06b2) (w 0x19241f583f10c12 0x21bc33a85950c9a 0x222c34888830d26 0x28043ac85790b32))) (q (q (w 0x137444284df0f56 0x14843cc85690ad6 0x1fcc27484f109f2 0x306c60f888108c6) (w 0xfe53288791112 0xfb41acc37306b5 0x306a3f9c3f10f33 0xfe01f8ab78ce6)) (q (w 0xe225d7c63b0711 0xd1c1aa886d0756 0x307e08180fa86ab 0x30862ba80f709f5) (w 0x11642c384a11732 0x309611685a09733 0x240a613c4630a41 0x2eb4438490381f2))))) (q (q (q (q (w 0x1fd45288baa975b 0x2204231852494a3 0x19d44368671023a 0x21c41008bac9757) (w 0x27aa5d6c7ab0fea 0x27ae4388bad14a2 0x27aa5d6c2b90c3d 0x180c328485b90b6)) (q (w 0x101c1f583e90ad6 0x21c4329833917ae 0x1e2c52883550d12 0x1d4c50387230e26) (w 0xeac08e86190a4a 0x124453187d10c52 0x168c2c485330abe 0x19d443685590b42))) (q (q (w 0x1094370852486ab 0x298c3e88305023a 0x180e2ce8bb50abe 0x1adc29b874909d9) (w 0x5bc2928527011e 0x1d3409481cf02e2 0x1f442a08baa93d7 0x281c4f588150436)) (q (w 0x1fd45ad87190db2 0x20dc43986030b12 0x276c0f2886d0ab2 0x21ec44386751112) (w 0x15045264603807e 0x20543e887ab0252 0x21c41108233046a 0x118c1aa81e50c06)))) (q (q (q (w 0x19d443686711102 0x1a4444188791112 0x1a3c443869310de 0xd5601f887b1116) (w 0x180e3088bad0c11 0x10d40b480e902d5 0x102415c83ec81d3 0xfc2d1887a906f)) (q (w 0x281c1d58a8493b7 0x1f4433a8bab10da 0x17844ed85330abe 0x21e444486711102) (w 0x222c34788870ab2 0xd54442803f10f6 0x303c32c899a93b7 0x16a43b284d30f36))) (q (q (w 0x19c44408463177e 0x1c745038769131a 0x21cc43e885b0e32 0x1a4444188791112) (w 0x21ec445868f110e 0x276c1aa8885007e 0xd5444289db0f1e 0x168a01fc03f10f6)) (q (w 0x2adc01f43558a9e 0x134e2568574807f 0x162e2c6858b08bd 0x182430884bb17bd) (w 0x1d9630b86288b1b 0x117a3c7c6170c11 0x156c22f479b8be2 0xf2421c455b8ac6))))))) (q (q (q (q (q (q (w 0x216e61085708ac7 0xd6a43ec3f70841 0x276e1f483ed01ea 0x18645eb829f0c61) (w 0xe0433249eb8c52 0x293608b81ca8ccb 0x306a528c19307d9 0x10ca01fc03f0cd2)) (q (w 0x1bb43584a858812 0x77a5d5c5a9156f 0x216a5d6c0a30422 0x2ed65f0858d08b2) (w 0x2efe262848b08f5 0x2efa287c50f135d 0xb741614bdf894a 0x27c04c8a588587))) (q (q (w 0x2f8e29e8be29843 0x15d25dac4a51769 0x25f43084c298b16 0x143a616c4a91857) (w 0x11ac262450f8a26 0x1e3e24f878e985f 0x26bc2ba80f717e1 0x26642cc49af894a)) (q (w 0x179413685c89333 0x2fc631e83888bcb 0x2c62618c129039d 0x11846074c33896a) (w 0x266c32c84e3098a 0x1d5c3ac8a07131a 0x13e46104c0f894a 0x139c2bb84cb0f56)))) (q (q (q (w 0x1a4c4378c0f16fa 0x18d401f8877094a 0x22065ed8881110a 0x15da442c4a90995) (w 0x18a25bec4f9032a 0x4b43e84c0f896e 0x1362610c20915fe 0x28b443844d988a6)) (q (w 0x114c22c8564986b 0x204e25b8812986f 0x199c1be83810869 0x30e60bc87f486fb) (w 0x2c82607cc0f1699 0x30ee23d88139026 0x2d9261ec213086d 0xd5c1f84b658bde))) (q (q (w 0x19a43388bb6987f 0x21dc43f88751876 0x22244458881007e 0x19cc43c866914ca) (w 0x2d2443b48758ce2 0xdec4f5487f807e 0x30d24f5c16902c6 0x1f444f582191726)) (q (w 0x4a408e8305102a 0x122c2928631021e 0x21fc230848d091e 0x21b42cc8757140e) (w 0x2224445888110ea 0x19cc43c866914ca 0x21ec60d86750ce2 0x1eac61081dc90ff))))) (q (q (q (q (w 0x18bc522833d102a 0x27ae330887103ca 0x1eac57f82031871 0x29144f5833d102a) (w 0x27ae33088710c5e 0x1f443fa841117b1 0x28c3d582090406 0x18643a88bd7102a)) (q (w 0x19844388b9f13d6 0x270440a466183ca 0x12a43188a591772 0x1334265848d08da) (w 0x21d443f81e50cc2 0x222c440803f10ee 0x21e43348a651112 0x21ec60d86710ce6))) (q (q (w 0x26ba254c88b17b6 0xfc43b84a90af2 0x1092254c88b17b6 0x263438c868b0c46) (w 0x11b623684cc8cc3 0x2f6a3a8c17903b5 0x4f40ee47ab894a 0x1fd620881bc8fa3)) (q (w 0x1312438c46b1581 0xfc43b848b0f56 0x306444385591116 0x280429347ab8952) (w 0x30c42bb86dd09d2 0x205403388790252 0x2964230846900fa 0x1314265886d15fe)))) (q (q (q (w 0x129433a8b7d172e 0x1a44349888310de 0x21dc3d585a303ca 0x221c2ac888b007e) (w 0x2d6201fc4a91832 0x1c4c1c54469822e 0x156619986308953 0x171a3d5c3050865)) (q (w 0x137c44a48158b52 0x12cc283836890df 0x68c0d0828f05aa 0xda60bc883c85ab) (w 0x2232259c4e11145 0x21d634985078326 0x21de45184dd1131 0x1eb243dc58313e1))) (q (q (w 0x21b44f180a109be 0x21fe1d988a690db 0x922440c2bd07e1 0xcac180488380ca) (w 0x26be26688949113 0xfc21b4c17b06d1 0x1a4c44649c18582 0x15241d98c1293c7)) (q (w 0xebc1fe842093d7 0xc1c18686b093e3 0x16442c7845e948b 0xc1c18682528b1f) (w 0x29960c9857694b3 0xfb457fc37307e1 0x4c007883c9727 0x6241f64bb7913a)))))) (q (q (q (q (q (w 0x2ede0048bb69773 0xfb25ebc09d0601 0x2b043084bd9857a 0x306632a868497b7) (w 0x306e0c6812d03c5 0x308657682850605 0xc0a61ac5a11131 0x144c58b4c39806e)) (q (w 0x15d407b8570962f 0x292e08c8a4a81ef 0x30ee0be821503bd 0x19f2620c0b30999) (w 0xfa22d6c5ad0ca2 0xdc6204c4386a2 0x63c0c5883c988b 0x2ede44e8bb6988f))) (q (q (w 0xcdc624c3c50871 0x31361df84349897 0xcc45e74c4f8822 0x31462c485a0979f) (w 0x229a629c4110869 0x2b662a4853d15b2 0x31562098411176d 0x2f5618985e117a9)) (q (w 0x172a62bc5db0509 0x1324d0c68b1342 0xaa606a82a9092a 0x125601a852f028d) (w 0x20f2297c29d0509 0x10e262cc09f0132 0x9e417e4c5b843a 0xfb407a83e898bb)))) (q (q (q (w 0xefc1e28bb698bf 0xd2c349865c98c3 0x318e1b287070f0a 0x92a632c2030fe1) (w 0x18ba633c0f1005a 0x1b041784c698646 0x4fc58f4c6b855a 0x31b61b9841a963f)) (q (w 0x27ec2124c6f85be 0x31c6078824a93f7 0x1eea51ec13f1479 0xb3c54a4c7389c2) (w 0x31de15d87f298eb 0x31e612482470605 0x31ee22284471655 0x108a4fdc3a313f5))) (q (q (w 0x2aa21fac3f50402 0x101c1ad4aa98322 0x187a63ec3ed07e2 0xb0c3044c7f8976) (w 0x4fc0ee42c38c22 0x1f7c09f87ce9903 0x32160c881de9907 0x1eba643c4a50c21)) (q (w 0x1bcc3584c89862a 0x2f2e1898bca9917 0x2a12646c9ad05dd 0x18a44a34c8f8666) (w 0x1c6438583869923 0xfac03088669927 0x3256173861e90cf 0x214c00b84e70eb9))))) (q (q (q (q (w 0x63407981e2992f 0x50409e89e09933 0x13ec28885749937 0x340a34c9d9776) (w 0x144427d4c9f800a 0x328e13789309943 0x2d365a6848d0999 0x292223ac0af08e9)) (q (w 0x122c5244ca5891a 0x32a60bd81de994f 0x1842655c5f10c51 0x232a25bc60b096e) (w 0x32be4678cad89ba 0x32c604380910f4d 0x32c441080830f6d 0x328e65188989963))) (q (q (w 0x292a659c12914b9 0x4a42914cb588c6 0x32e603a80d4996f 0x1ec2657ccaf11b1) (w 0x32ee467881b03ee 0x32f641084dd1049 0x32fe25085870ae9 0x255a43bc8771129)) (q (w 0x3306487893109ba 0x330e45a86931275 0x295a662c5830b31 0x18643054cc7822e) (w 0x32f665e882e9993 0x79406a89c71975 0x33360948b589997 0x12dc3058c9507d9)))) (q (q (q (w 0x232c048881a992b 0x3c0048754999f 0xc7c0044cd19296 0x244204cd3864a) (w 0xfc266ac8b9001e 0x2b40f04cd78326 0x269266dc13319b3 0x138445f4cdd831a)) (q (w 0x92412382fc99bf 0x3386133800f0012 0xbfc17e805f17c9 0x338e26f87ae97cb) (w 0x4c66a4ce59162 0x339e0c783ec99ab 0x3382674cc5f17c9 0x33a41f64ce18026))) (q (q (w 0x1cc2675c2b319d3 0x4c4148009001e 0x4c4224ced9052 0x33be4698009001e) (w 0x233a678c0ad1089 0x78a679c7b109be 0x96267ac12d0316 0x33c267bc0a7015a)) (q (w 0x137c4654cf1814e 0x1a2267cc7b1119e 0x63c42249999332 0x3e42bb4cfb8316) (w 0x235423188cc99fb 0x34061bc83e899ff 0x340e14f829905f9 0x12b2682c21717dd))))))))) (q (q (q (q (q (q (q (q (w 0x341e2bb8b510166 0xfb2684c4df1229 0x78a575c2b315d6 0xdc46804d0b90da) (w 0x2b4e26f8ad29a03 0x343600b84df1095 0x1d72687c21b03c1 0xa641424d1189c2)) (q (w 0x344e17f82fd015a 0x168a68ac1791901 0x62c6404d179646 0x28405380169903) (w 0x32b446c4d19815a 0x347626e87c29a37 0x12b62bb8b510959 0x50c68fc0ad03c5))) (q (q (w 0x13dc6838b1e9a43 0x64c57d8d210492 0xfaa683c2bd0576 0x2e40f14d2386b6) (w 0x348a693cc711a4b 0x137c3e34d23951e 0x139c3e24d29922e 0x1f2432a87c49a57)) (q (w 0x34be03083ec9a5b 0xfaa698c18f03be 0x2252633c1df18ce 0x34c46334d3388c6) (w 0x34d62d1889898cf 0x1040b4851702c1 0x13843ee40418266 0x34de02280d28a2f)))) (q (q (q (w 0x6f40e084bd00f1 0x34e615e861080f3 0x24d269dc6710b59 0x1eda639c90b18e6) (w 0x31cc68ecad31a3a 0x101c6818ce098e7 0x2b8c2564d3d8812 0x137c4884ae3801a)) (q (w 0x35061e384389a7f 0x2f5a6a1c56b0ca1 0xcc1804bd784ee 0xad46644d45805a) (w 0x12ac0c385749a8f 0x26404f87309a93 0x20a440f8b269a97 0x353e2f086249a9b))) (q (q (w 0x168a6a8c04702c5 0x137c3d34d53846a 0xca43184d559042 0x356634b88309aaf) (w 0x15ca4c2c3051309 0x1a4c41a4d5b8312 0x2b7e2a08ade9abb 0x357e30b85ed08bd)) (q (w 0x13226aecd5d1031 0x13260d8807b0972 0x308406780d300ba 0x358614d8277014a) (w 0xbc06784c901a5 0xa6c6b08287000a 0x1ec25c84ca8993 0x33c069805d0362))))) (q (q (q (q (w 0xdc14380a505fe 0x168a264c29b0992 0x15043ea4d618466 0x15043e94d639186) (w 0x15043b14d65914e 0xb9c3174d678f9e 0x14ec2a087e09ad3 0x1fb429e89389ad7)) (q (w 0x15243ef4d6d9ad6 0xee421c4d6f9236 0x35b46b789289ae3 0x24cc29e87e69ae7) (w 0x1fac29e89369aeb 0x35e626f88209aef 0x33b26bdcb6b0b45 0x20c26bec3390666))) (q (q (w 0x4fc63c4d7f8ce2 0x2d362298b4c9b03 0xfaa526c1e71499 0xaec6384d83869e) (w 0x15ca6c2c3eb07da 0x102c21a4d878af2 0x8344124d898792 0xdda4e3c9c70f4e)) (q (w 0xccc5db4d8b857a 0xcdc5db4d8d8672 0x16446bd4d8f8662 0x364e083816a9b23) (w 0x364a6cac0911129 0x20f21e1c55b0786 0x16826cbc12d0266 0x112c2d84d99843e)))) (q (q (q (w 0x1dfe2dd877e8b63 0x16ba3c4c5bb0f11 0x146433245af8b76 0x18762df861c8ccb) (w 0x318264dc1451935 0x271c65d4c618776 0x313e1128c4e938f 0x315a625c22f1895)) (q (w 0x35ac6b74c57806e 0x30ce2238c329977 0x36226a5c0a31a95 0x4d46cb4d6b844a) (w 0x212600988489adf 0x3412631c63b18c5 0x16fc6af4d058266 0x36264f98b569abf))) (q (q (w 0x332a602c66d1809 0x9740204ccb838e 0x2b8e0c68ae28083 0x2bba1e1c2650785) (w 0x16dc2f14aef88a6 0x212613388488bc7 0x10263bc00d18ed 0x82c4f54041800e)) (q (w 0x365e203866693d7 0x366e49d81ed101d 0x18c245cc8b919a9 0xcc0f04cd5865e) (w 0x4140bc80789b3b 0x14ba03cc00d0822 0x1f22082c0370ba6 0x367e48c85d389be)))))) (q (q (q (q (q (w 0x36863d284df0ffd 0x2a1a6d1c3b50865 0x118c2e54da588a6 0x369e13483008b97) (w 0x18aa6d4c4df0f7d 0x2572315c5bd0b7e 0xa0a6d5c91908c6 0x17e2141c25d0cf2)) (q (w 0x5e43e84da59b4a 0x36be03484ca9b5b 0x2f926d8c1ff0ff5 0x137c48b4db380ca) (w 0x243c26e89309b6b 0x25742f089709b6f 0x36ee09a81dc9b73 0x272a629c21318a5))) (q (q (w 0x2c454649cb8142 0x182c25b861e9b7b 0x25542f089629b7f 0x370e0098c789b83) (w 0xc941338cd3001e 0x4c3b14dc5863e 0x371e4a78009001e 0x372649386551255)) (q (w 0xbf26e5c4a5172d 0x12fc03d4dcd856a 0x10242038ce0897f 0x374607783ea9b9f) (w 0x2bc2431c86307d5 0x17d43184af18672 0x252c32a89529ba7 0x19546684dd5929e)))) (q (q (q (w 0x3c009876313de 0x245232acdd50012 0x259c6eac7c509c2 0x376627089189baf) (w 0x2400780130499 0xab41f44ddb8b76 0x377e1a688489bbb 0x1f226f0c013048d)) (q (w 0x1ba438a4dd99bb2 0x378e592859c8e2b 0x2b560588ad5099d 0x13126b2cd65112d) (w 0xfaa5dfcbbf088a 0x33a267ec19519fa 0x113c3014de5857a 0x1ada6f3c44b088e))) (q (q (w 0x15d26f4c17102de 0x8bc21a4deb8312 0x101c19b8cec9bdb 0x37be21a84390812) (w 0x1e9a6f8cba50a4d 0x206c0f282031bde 0x12ac5dd4def840a 0x37ce19782fe9777)) (q (w 0xfc41f6840f1bbd 0x37de04e83029beb 0x37e66df82e30c15 0x361a6d2cda50c61) (w 0x1a444164dfb89d2 0x37fe34788309bfb 0x37fa700c5e10b91 0x18c26ffc8350cea))))) (q (q (q (q (w 0x381619c8e038bde 0x1f32703c32518b9 0x1fc40ff8def078a 0x10242038ced0816) (w 0x38260ca8be49bdf 0x11ea705c4631041 0x11162528b49088a 0x1f3411787a71af2)) (q (w 0x2634416868b0756 0x14ec2cc87590d22 0x1a3c41886731046 0x17cc2f784391066) (w 0x18c42ef82a70bea 0x20d42c18dff102e 0x33b419c840b0fe2 0x20946f78409080e))) (q (q (w 0x1a3c33488309af3 0x13241cc8b069c1b 0x1a2c2228b49066e 0x139c4c6882d0f4e) (w 0x14ec2cc87590d22 0x178441886731046 0x208470688330d1e 0x101c6768def09ba)) (q (w 0x20d441285830812 0x35e4417840b0fe2 0x35fa264c82b1bfe 0x20d42648b078d1e) (w 0x167c15080e88993 0x381a074c2330872 0x8cc21c4d79857a 0x1a32706c3c51bdf)))) (q (q (q (w 0x2aaa332c6650b36 0x2aae1d58541023a 0x340e6808d031bb5 0x19603280691625) (w 0x320e28e81431905 0x1f3a707c6fd083d 0x243f1800f0026 0x243bc4e118fc6)) (q (w 0x384e4a18013001e 0x385600980090491 0x4c00780091095 0x9bc44a4e17921a) (w 0x16fc3144e19921e 0x2f9c2f44e1b8b7a 0x38763158ce097cf 0x245270fc0f90959))) (q (q (w 0x1a5445e4e21810e 0x45c3ef4e238d2e 0x9bc35e4e258252 0x4c00488528d7b) (w 0x46444b4e27801e 0x1eea714ce250fa6 0x5a715c1ef03e6 0x24bc7134e2d801e)) (q (w 0x4c0048746925f 0x334249fc93f001e 0x9bc52e4cd18026 0x229c137895a9c4f) (w 0x38c604884c29c5f 0x4a41c54e3388c6 0x38de10e84369c6b 0x1a1c31bc6370b91))))))) (q (q (q (q (q (q (w 0x38ee01681dc9c73 0x92271ec3130845 0x242a71fc1310276 0x24452e4e418122) (w 0x24ec34789369c87 0xc440418a569c8b 0x1c2638487869c8f 0x1e1e584897311b1)) (q (w 0x20042c888e716d5 0x20aa4b9c553123e 0x10da584c7e503e2 0x2b945e54e498656) (w 0x2846f94ae58746 0x393619884369c97 0xc02727c21b13b9 0x20c0e64e5184ee))) (q (q (w 0x395611081de9ca7 0x2eaa72bc0831045 0x15ec3964bab8cb6 0x2d4e1fe8b529cb3) (w 0x396e0ef817b13c1 0x5f4633cc6703b9 0x14c1584e5d9046 0x15fc2bd872e9cbf)) (q (w 0xbbc72f82f28af7 0x15fe2bf8e589cbf 0x278272cc0a11875 0x6245f64e618302) (w 0x1a1c353862497db 0x1a9e03e8aca8c4b 0x2b2a731c1791349 0xb045114e65814a)))) (q (q (q (w 0x2e8e2538ba29447 0x77a733c4f915d1 0x25c52d4e698142 0x39ae25280f694b7) (w 0x319a736c17b1669 0x39be205817d0426 0x13e432886070aed 0xca41918a249ce3)) (q (w 0x185c24f860c9ce7 0xbc29786309ceb 0x1a1a73bc2fd05fe 0x12843064e798cb6) (w 0x2f446bd4e7b8c2e 0x246c3dc88011cfb 0x7940fc81f503d6 0x7c43ef88e7123e))) (q (q (w 0x3a060598aca9cff 0x1d42563c5a7158d 0x9a41c64751825a 0x3a161e28a249d07) (w 0x35ea612c5891849 0x139c48d4e878466 0x2422745c7b91d13 0x137c4844e8d89c2)) (q (w 0x3a463348a109d1f 0x167a749c1250d55 0x40c0a44e9596d6 0x3a665b5859c9d2f) (w 0x72a297c02f0a5d 0x2cb274dc6d907b6 0x2cb60e586dd07a6 0x16826e9cdd308bd))))) (q (q (q (q (w 0x17cc3464e9d844e 0xefc5d44e9f8796 0x312610c8c489753 0xb0a750c669124d) (w 0x17a2615c4a51856 0x17a62e485cd08fe 0x18bc53184bb08bd 0x22cc349892a94c7)) (q (w 0x3a4e08f8e929d47 0x2daa2f4c5a90bd1 0x168a752c5a10b0e 0x16842c88ea7964a) (w 0x3aae3c1865c9d53 0x1ad2756ce370f71 0x208a757c08d0112 0x144c5314eb19c52))) (q (q (w 0x3ace4de82f094c7 0x183275acca51691 0x1e6a171c2d705c6 0x186e31786310c36) (w 0x1e6e19d83351449 0x2a8a75bc6911245 0x141432e4eb98d2e 0x1682282c6870d16)) (q (w 0x1a3c4934ebb8462 0xb8e03182e29d7b 0xbc275fc2011001 0x25c2760c311010e) (w 0x1082761c9630d22 0x14ec6da4ec5874a 0x2b7656e834a9b6b 0x223a763c69f16b9)))) (q (q (q (w 0xc445674ec99862 0x3b3603e89d69d97 0x38d2767c68f0f89 0x6246fa4a0b9416) (w 0x36d66da85989beb 0x106a768c68f1149 0x3b4e1f583f105b2 0x1b4e00186d302ed)) (q (w 0x73c4dec9bd05e9 0x3b5e347896c9dab 0x24ca76cc69512c9 0x20c52e4edb8d22) (w 0x3b7e4bb81cc9dbb 0x1d22770c68f0695 0x39427681770daa 0x10f4220852681cb))) (q (q (w 0x3b8e15e803e8dab 0x3b9612180e315b9 0x1092773cbe5007d 0x1d3218cc3a10632) (w 0x1012774c1291702 0x20c4eb44058e2a 0x3bae26e89668e2b 0x2afa776c4030ffd)) (q (w 0xcec54e4eef88c6 0x3bce575803e9de3 0xaf41f68c6d07e1 0x37de15e8df69deb) (w 0x3a0a77bc0b10605 0xc4438a4e8393d2 0x3a0e74186dc8e2b 0x1f1a77cc53b0b31)))))) (q (q (q (q (q (w 0x36d66da85990a76 0x36866d085831b3d 0x137c3e24db59b6a 0x1d5277ec9151df7) (w 0x3c064f78eff8d1e 0x20d2781c6910f81 0x1a444544f058d1e 0x1a4446b4f079142)) (q (w 0x3b5e76b89709e13 0x3c2e1d1811d15cd 0x3c36159832105fd 0x2462787c07508bd) (w 0x365440b4f1189ba 0x37f66fe88349b2b 0x21fe55a887f0fa5 0x2ad655a8b0d0fad))) (q (q (w 0x1474714811d0f99 0x3c4e34787ee961b 0x73a78ac68f0fd5 0x3c6608c8f178122) (w 0x21aa78dcf150fdd 0x3c70a4f1d8d1e 0xcec4244e1584ce 0xd947724335866a)) (q (w 0x218e43183e89e3f 0x2a92668c94b19a1 0x1eb2790c311010e 0x25a2791c7c7074a) (w 0x18146064f2589ba 0x34344294c0d80d2 0xbd44bd89ce9a1b 0x13442a18a269e4f)))) (q (q (q (w 0x3cae34a89229e53 0x22a2796c68f1275 0x1a4c48c4f2f8d26 0x3cce4bb8b5a9e63) (w 0x3cd629d83a51825 0x1f2279bc0e70b71 0x27e471a4f398d26 0x3cf615c89da9e77)) (q (w 0x3cfe2ad80750199 0x3d060fc8f3b0849 0x332763c6a51d8d 0x6147304f4380e6) (w 0x1c404c80cc9cc3 0x3d1e02280ca9e8b 0x212a7a4c6911221 0x1de27a5c197032a))) (q (q (w 0x1f227a6c9ef0d22 0x56c06a4ecf9d9e 0x240098e2c9e9f 0x3d4675e892a9c5b) (w 0x3d4e4b58693117d 0x6fa7aacf311161 0x1a4c4584f5780ea 0x3d6e34987ae9eb3)) (q (w 0x54420869313dd 0x1de27aec00b0022 0x23027afc8410d32 0x12bc24d4f618d1e) (w 0x15ee26b857a9ec7 0x582548ca910719 0x8343d24f65808a 0x3bac48a4f67840a))))) (q (q (q (q (w 0x3dae26e88be9ed3 0x273a7b6c12f0e61 0x9bc2e54a7f94fe 0x25ac348895e8b97) (w 0xe9429d868a9edf 0x3dce1a883ea9ee3 0x76243dc20510f5 0x30620ecc1330136)) (q (w 0x306648a89170a76 0x245a7bac40d1449 0x304a7bbc895074a 0x4c3b04c138a76) (w 0x22c27bcc00f0012 0x5ec5bc4f7b9ed6 0x24009875c96f3 0x137448a4f7d801e))) (q (q (w 0x3e0626e884a9eff 0xe326f8cdf10e21 0x2dda7c1c3e9068e 0x7b43fd4f858582) (w 0x3e2634988aa9f0f 0x38527c5c1851089 0x7b43fc4f8d85ae 0x230434c89609f1f)) (q (w 0x30c46aa4e239c46 0x3cae79589269aab 0x25ba76cc68f1db1 0x258676c89610d22) (w 0xfac1f884091c29 0x20b434c88189f23 0x7b40fb87a49f27 0x230c34989709f2b)))) (q (q (q (w 0x1a4434988bc9f2f 0x1a6434888c49f33 0x3e766cd88349f37 0x3e7e44686991141) (w 0x22d27d0c6911c25 0xd0a7d1c9330d32 0x30427d2c25d04c2 0x31943d34c11845e)) (q (w 0x24440c4c659f2a 0x322445f4f959162 0x22e4349886a9913 0x338c26f8f389f4f) (w 0x2dbe0f68b6e99c7 0x339667286931b3d 0x1a5c79cc69312dd 0x3ea47b088c49f53))) (q (q (w 0x3eb627087c89f57 0x200a583cb071069 0x12ac12a4faf83d2 0x10247264fb1888e) (w 0x7e40f987d69c9b 0x7e410587cc9f67 0x7cc0f687ca9f6b 0x1f340ff87f09f6f)) (q (w 0xcf411c4fb79f6e 0x3df27dcc4350866 0x118c4ab4f7d928e 0x1f742a489169f77) (w 0x3efe1988e369f7b 0x1ee27e0c21d171d 0x38b27e1c7df0412 0x7fc7bc47bd8f7a)))))))) (q (q (q (q (q (q (q (w 0x15244b84e2d9c22 0x3c6441a4fc58fde 0x160c4064fc78fde 0x3f2634987f8901b) (w 0x3f2e3ff85831231 0x3f363f7853d1255 0x208a406c80d12e1 0x1f9a7e7c7b91ca6)) (q (w 0x1a3c6684fd18d22 0xcdc1148d409fa7 0x24ac7e389189fab 0x7dc10487cc9f8f) (w 0x1e9c0f987a29faf 0xee44f34fd79fae 0x3f6e0be83ec9fb3 0x38b470881ff1009))) (q (q (w 0x3f767c488de9c5b 0x6f40e1851b0215 0x146e19884308217 0x27b27efc41119a1) (w 0x3e642528575172e 0x3d827e4cfc90d26 0x2cfa7b0c6751f52 0x19e46d54b3f8452)) (q (w 0x24640488a4b1fc3 0x17c4f74fe383e6 0x2b2c07b8575172e 0x3f967cd8965094a) (w 0x1b8c4b286a7039d 0x15e42cc875f1f36 0x7cc08c8fe31fca 0x301a7b0cf61106a)))) (q (q (q (w 0x14f47b04fe78452 0x3fa60488cb49ec3 0x19e4347891512b2 0x3f8e29e81f31fc6) (w 0xed42038c231f71 0x16fc30c8ddf1c2a 0x258425286090c22 0x3f8c0a585950f12)) (q (w 0x2ed2611c6751ec2 0x308c7b0c9610f12 0x308e33a851d1fc6 0x15d42bb864f0b19) (w 0x3fae2308b489f73 0x3e6e7cd8f9912c9 0x6cc0cd8fc91fc9 0xce421c84330832))) (q (q (w 0x3f8c1dc825b04ba 0x388a7e4cc230cea 0x14747f18fc9176a 0x11ea7e4c6750f12) (w 0x11144098847089e 0x102c11c8c0b0bea 0x19e421c84330cde 0x3d841dc825f0672)) (q (w 0x3f8c28e814b0b2a 0x8e67e48c230cea 0x1332423c5f30555 0x8a45e74c238132) (w 0x3d8603880d0979f 0x259a7e4cfd310d5 0x3e527e9c96b0d1e 0x2462798c0911e62))))) (q (q (q (q (w 0x137448a8fe38d1e 0x15143974fe59fa6 0x24aa271c4e309ca 0x3fbe5518fed8d1e) (w 0x8e611c83850cf6 0x37827f8c2c10c21 0x378600782670012 0x37fa7f9c2290381)) (q (w 0x1a4c3f742398472 0x19d47d54ff58faa 0x3fe619b8f789fef 0x3b5a6accd591031) (w 0x3c527fdc6750cde 0x8e611c87ef0cea 0x258460b8ca11775 0x2e3e1178b8e9e2b))) (q (q (w 0xbc27fec2490c21 0x20c76749d193a2 0xab4182816d13a2 0x101c5308da307d6) (w 0x323c33a8fc9069a 0x8e41dd8c111fee 0x3b3e4028f789b47 0xd0c7e484070865)) (q (w 0x2a1415c8df89ef3 0x3de42038dec950b 0x368c4b08a851f92 0x8e41dd8ff705da) (w 0x2a1633c86751582 0x2abe2ba8aaf0aed 0x5b448a8da3894a 0x1d7c37181cd09be)))) (q (q (q (w 0x1f142c180830b32 0x25842ca868f1016 0x18441f18aae9bdb 0x37b46cf4f79894a) (w 0x3de46f6cfef0a76 0xce421989610f52 0x2e6c7fd8595070a 0x19d45608ff70776)) (q (w 0x2a14625867b0cf2 0x163442d4fff8472 0x37b4800c4590942 0x312c7ff8961176a) (w 0x19d4560867b150a 0x3fec7fb83851736 0x2a1633c82390776 0x37b620582250861))) (q (q (w 0x319228dc4090a35 0x8e454283bb1736 0x10247fc4ffb9fee 0x201421a8439080e) (w 0x3fec0f68bff1ff3 0x8e41dd8a8503ca 0x2e6c7fc42399fee 0x8e611c8dfe950b)) (q (w 0x32125ffcd751245 0x5045f74c85812a 0x37fe34789ee9aeb 0x3f227fcc18d0fa1) (w 0x38843e24ffb8662 0xba617484be9c43 0x320a25fc2ed0f0d 0xe145864787826e)))))) (q (q (q (q (q (w 0x1d461078750961b 0x2bba641c2111cd9 0x113c26c4aef889e 0x13660788dd0889f) (w 0x3a203cc26100f1 0x3478a40e9878a 0x39b61118e7c9ba3 0x391a38ac1f50e29)) (q (w 0x8bc5424e4783ea 0x30a657d8c28950b 0x2dd230dc2630c35 0x84c03c4e7d8426) (w 0x37466e88faa80f3 0x4002531c62b14c5 0x37447804f158f52 0x8e409e81410cea))) (q (q (w 0x15d42528da09fff 0xd347e44da18af2 0x323c21983eb0672 0x372460c8918a003) (w 0x34a43428d2d09be 0xbc00482ab0bbe 0x3de431580b9004e 0x2b34800842d080e)) (q (w 0x19e45608f15191e 0x36842cc8759131a 0x8740c98fff03c6 0x19bc6b981e50426) (w 0x16541768ff70cea 0x327260cc2390432 0x2a1c3174d2980c6 0x2bc25684fb08b2)))) (q (q (q (w 0x10b41a98d290496 0x30645e983ed07e2 0x19d40c981e315f6 0x323c7ff823905da) (w 0x16fc4244a879fee 0x2986530860b07d2 0x10ac7fb839107d5 0x8e47fb8193150e)) (q (w 0xce47e443918cf6 0x2fec21a8439080e 0x3b3c7168cc4950f 0x16c12483e69833) (w 0x774085802d071e 0x5f42058dad03be 0x1a243c9875b1832 0x21ac6e386551ae6))) (q (q (w 0xee41da8c6104ce 0x19bc1c28a870732 0x2fec2ca82390cea 0x3052085cff70722) (w 0x8e41c8810b028a 0x4f4124410b9fee 0x2bc68e41458282 0xb040a281e3043a)) (q (w 0x19d433c8ac1192a 0x8e47fb810b1bce 0xe3c5da80b8871f 0x3254160814503c6) (w 0x3fdc33a8ac11bce 0x874085867905da 0x42e33a89610472 0x13ec288845909a5))))) (q (q (q (q (w 0x64c085438f895a 0xfc2085c2391fee 0xb469481450496 0x2bec0ef81dd0fa2) (w 0x3fdc08583918326 0x3efa085c6750472 0x19ec08544d38812 0xb7616e8e148217)) (q (w 0x35c227dc2d70589 0x346944a87866e 0x42c1108e449833 0x42c7224d1d8cea) (w 0x36ac6588a4a8217 0x1a3c5da88350fde 0x2ed448a4d2992c2 0x20c525846312c2))) (q (q (w 0x20c43e287eb12b2 0x19e43c48fef1a52 0x150478d4d29870a 0x3b5c6948f511a5b) (w 0x11845a48daa9a53 0x1fbc0418a4b1ae3 0x1a3c33c88350f92 0x2d2448a4da192c2)) (q (w 0x258433c895908c6 0x1fac0418a4b08c2 0x34b46d088310f8a 0x8cc76b8d2d9ea2) (w 0x34740f2810b046a 0x36860c48bc49a3b 0x20aa68ec6751a39 0x118c4584dc99c16)))) (q (q (q (w 0x3c0c3e44e0b9176 0x3c0e23189169c5b 0xe4468ec66f1a39 0x3de66b188b28723) (w 0xe5a1c8c3911f55 0x1e92141c3730506 0x2dcc3e64fbf83de 0x20d40f3880e96e7)) (q (w 0x34a45b9868f1fdf 0xb5c59e81891fff 0x10d421b83b90686 0xd0e1c88d1d05da) (w 0xe441a1840b1ffd 0x10dc1da8ffa8687 0x3f227fdca87086a 0x3fec2048fff880e))) (q (q (w 0x101c6e35001950e 0x40041a150038812 0x7bc69443439a3a 0x34a641887eb0f8a) (w 0x4006204840719a1 0xd0c6948a871ff6 0x241a1a1c3911a3a 0x157c2d08b170d1e)) (q (w 0x102478e825f01d2 0x2a1e1dd8435080e 0x3344694cea501d1 0x101c543894b11fe) (w 0xd0c1dd84350812 0x2ee2085cd1d0216 0x42c7d543438816 0x3aec2c38d7a8217))))))) (q (q (q (q (q (q (w 0x2ee62088430950f 0x34b26bdc3b51f91 0x371c70881e7067a 0x102c2038ecf1afa) (w 0x2fec6bd84350872 0x34741c8810b1fb2 0x2dcc0f38fbe8723 0xe461c88faa9a5b)) (q (w 0x10e416f8fff1f55 0x3f641c883bb086a 0x42e337810b1a3a 0x42a1c8c5170f45) (w 0x1b54472410b8cea 0x168c582804c8777 0x145e1738dbe809b 0x2c1649185410fcd))) (q (q (w 0x42c68ec325007d 0xbf415e8faa9afb 0x28ca752c03f04ea 0x42c7524fbf84ea) (w 0x92a6becd7d12c2 0xaf45304ea586a6 0x22cc29d88b494c3 0xc7c5308faa9167)) (q (w 0x33a2530cac10866 0x3eac6f3c2bd1bce 0xfc6be8a61085e 0x10be33c89610216) (w 0x298620482bd1b7d 0x19e456089611f56 0x10be217810b007e 0x18ac670861912c1)))) (q (q (q (w 0x28e419683b50c5e 0x42c2178af1007e 0x373c7df8960876b 0x10bc085803f0c56) (w 0x18ba1dac3b5085a 0xed47d5442f9b4a 0x2bc607b8754876b 0xc7c1928d7b0869)) (q (w 0x35ec53089609af7 0xee47e44a619582 0x2cbc21b84390812 0xed433c803f14c2) (w 0x3ebc41243b98216 0x3eaa530cc650f76 0x79c41543b98772 0x2cbc70e4c65900e))) (q (q (w 0x35ee7ec803f065a 0x35a61998d69086d 0x42c1da83b91af6 0x24ec29d892a8217) (w 0x42e33a810a876b 0x25aa1dcc413141d 0x1a3c4b84a0f8d1e 0x35f60f388029af7)) (q (w 0x15c2085c67b0215 0x79c4054da589ea 0x34444254e1d8fd6 0xcf45314d11802e) (w 0x214a7d7c5a30b42 0x1e9a7ecc75d1f02 0x34b45b987f103f6 0x3b3c0f38cec96e7))))) (q (q (q (q (w 0x34b65b983311c22 0x10e2708c8b31185 0xcdc2184ffb864a 0x40161248dbe9fff) (w 0x1f3c803c3b317a9 0x40263a388450eba 0x402e7d98fb51035 0x1ec26e8cdd11dfd)) (q (w 0x6c40674eff8412 0x2ed47f241b181a6 0x34625dacac112c2 0x1f4268cccf1041a) (w 0x19d45da4fe58422 0x85c5144bb58cf6 0x1a8434f8a2ca01b 0x403e05089b2945b))) (q (q (w 0x4046252858d01ed 0x30a2809c0991109 0x25c7b05015830e 0x405e63d8c789ec3) (w 0x7b43fd81811f15 0x2a9267dccfb1036 0xfac7c5c2ad07e6 0xd4c124501987e2)) (q (w 0x3db280dc3ed07d6 0x5f43b04f6d826a 0x3234211501d8316 0x13a42bc87a0991b) (w 0x1f5a3d0c5770aea 0x36ec59a8eff9dfe 0x3db40ee501f83ca 0x1f5a7b6c7cf0e62)))) (q (q (q (w 0x7843fd813503fe 0x408602f81e502f6 0x1f2a7c3cf871035 0x2dda811c17b026a) (w 0x88c0de4b77857e 0x409e1a983f0a04b 0x9241f85029857a 0x1fc2815cafb0496)) (q (w 0x3e1e7c3820503f2 0x40b646581f91041 0x40be46a81f91055 0x1cc27b6c20b1ed9) (w 0x33ec0c0903183f2 0x40c442250339f0e 0x40d60c381832063 0x273281bc0470199))) (q (q (w 0x118c48a49cd814e 0x25f6034897ca073 0x92a141ca8f0505 0xaf41f88611088e) (w 0x40e44ac503ba052 0xca413a82fca073 0x31a630c8c6884eb 0xfb4034800d1939)) (q (w 0x204a81ecafb2036 0x232a22ec45d08aa 0xa7c1cb503f99fe 0x18147e4862f1722) (w 0x3cc1f8828305b2 0x305c80d902b06a6 0x3eac57d85730aea 0x27ac3f54b9192c2)))))) (q (q (q (q (q (w 0x14947e3903f0d1e 0x41060878145025e 0x3ec14181b90835 0x3ee1a983f105b2) (w 0x281c8208ebd1f8d 0x16643af87570dc6 0x4bc6b9812f028a 0xfcc1a983f101f6)) (q (w 0x406c33d902b094a 0x258457d8bbb0aee 0x2e442bc803f1f56 0x3ee0858595176a) (w 0x13146d5868f2071 0x14ec4cb852108c2 0x13a42b4867b1ea2 0x2ed45c8857901f6))) (q (q (w 0x3ec5bb903a81f7 0x3ee5608fab12c2 0x4be2fa8049092d 0x6e66d586931c15) (w 0x3c0207dc67501f5 0x2b0407d8ac5032a 0x3ff207dcfab12c2 0x26143af499793e6)) (q (w 0x3ee33a80fa930b 0x1e8a5c8cf311ab9 0x2cd4705c20d0416 0x4d60f2901f026a) (w 0x77409a8f6d1089 0x4d60f281c70fa2 0x33ec0c782052039 0x8141059022966b)))) (q (q (q (w 0x79402f902103c2 0x3e1c0c2903299f7 0x5fc1028760830b 0x3fe409a8cfb108a) (w 0x1a3c4ec413583ca 0x236c33d83d1207a 0x7e478288308ec3 0x1d8609a8f870ec2)) (q (w 0x1d84455869711b5 0x35624ecc10b01f6 0x4d43b089d903f2 0x40d433a810b01f6) (w 0x3ec08581351f0e 0x1fec10187b081f7 0xcbc7b041359ece 0x276624e8b248ec3))) (q (q (w 0x1f7267dc379072d 0x2cc80b4d5983e2 0x1e2c312841e9d7b 0x1dc43b487230ef6) (w 0x340cb8c9c8c4b 0x327605486ac8ef7 0x204e40985bd181d 0xfc2607c2bd067d)) (q (w 0x65c2ba4395872a 0x123423c44a38946 0x26ec18986fc9e03 0x276622389d88dfb) (w 0x2ba2442c0a91109 0x129c3bd4f3189ee 0x2c365868eb08ef7 0x2fba758c19318cd))))) (q (q (q (q (w 0x13c46c44bef8286 0x1e5c21a4d8988b2 0x3db62b684ca9ec3 0x78a7e3c2572009) (w 0x9347e34ffd993e 0x4016170807a9f8f 0x10e280bc0cd01a6 0xb5c60742998532)) (q (w 0x18bc30586290546 0xb1c12d8c56981f 0x1a4449542c7955a 0x62c0c7875ca03b) (w 0x408615d8c20a03f 0x10e421b8a6b1505 0x40ae0c78b44a047 0x432819cacd03bd))) (q (q (w 0x4360b1816906f6 0x68c036806f134d 0x1be55a888e80db 0x333c46a8e27111d) (w 0x7ac3d241a39036 0x367c49d47a583ea 0x1f847158824934f 0x40b44854e2b9fae)) (q (w 0x24cc0fc88d69faf 0x232c10687b6a05b 0x8343e050359216 0x40f6816882ca073) (w 0x206a820c4dd12d5 0x410e3fd87d703ce 0x1f9a822c1f10f95 0x352823c8d70416)))) (q (q (q (w 0x412e0229049866e 0x1eea81cd0391265 0x382e70587e1040e 0xe2a826c20b10a5) (w 0x3aa2827c3a904da 0x8ac2d1422d845a 0x312c627886aa0a3 0x41160f59044a0a7)) (q (w 0x3fea82ac087002d 0x411c4994ffb878a 0x200c0f58824a08f 0xc027c3cf87119e) (w 0x27fc0e55057865e 0x107e189841ea0b3 0x3bfe7058eff119d 0x109282dc74b1055))) (q (q (w 0xcdc6a0505d90fe 0x1f340fe87f0a0bf 0x2462821d043208a 0x7ac46f4eed9dda) (w 0x9bc51d5045901e 0x1efc13787aca0c3 0xd441598848a0c7 0x23ea832c3ed07d6)) (q (w 0xab41f750679392 0x21fc70743ef87e6 0x41ae64187cea0d3 0x1f7410589e51795) (w 0x242c4658913112a 0x41b608b8f1693cb 0x3aa26f6c3c51bd9 0xaec124506f844e)))))))))) (q (q (q (q (q (q (w 0xc141f98ce8a0e3 0x9bc45150738842 0x54c0de507592ae 0x27fe4ff8f16a0ef) (w 0x353a83cc21f0b45 0x45c4ff45fd8bfa 0x1fc410087a6a0f7 0x26ce09b89b2a0fb)) (q (w 0x20ca839d0730849 0x205a83fc93903f2 0x41ea840c89903f2 0xeac4ff508384de) (w 0x25dc71e5085822e 0x1e963d2907ca10f 0xfa83ec29f19a1 0x2c3440b508985fe))) (q (q (w 0x386c4ec4b0d9c52 0x2a422a8c551177e 0x24452549d984de 0x42365018526a117) (w 0x423e0188027092d 0x172a254c4a90ea5 0x2c9c2ce50918ed6 0x42560178284a127)) (q (w 0xbfa84bc26f1c85 0x2482297c2fd0a5e 0x389e41188971c4e 0x73a72bce570f71) (w 0x137449b5099810a 0x1f1426f8936a137 0x15142a3872ea13b 0x5cc76f83f48a8b)))) (q (q (q (w 0x151e53185a287eb 0x73a83ec2d720f9 0x427e0418eb39d66 0x142e28580d91525) (w 0x154012828d18e9 0x73417982f101ba 0xd9c37186c1039e 0x9402a86b6851b)) (q (w 0x73417982f101ba 0x24436c89931e2e 0x5f410881dc80ab 0x1094146842286cf) (w 0x3640e5428d8e46 0x1d5206cc111029a 0x3414088c1dd02f2 0x2543aa4a9396f2))) (q (q (w 0x2a4c3e24b798136 0x1fac102880b041a 0x7940fc88310416 0x4cc641875498eb) (w 0x202c3e28c75025a 0x81410688310fd6 0x256263ac1f90416 0x2a477e50a18cd6)) (q (w 0x32a60f28c831952 0x428e099812d0ea9 0x10440d78af319a1 0x2de45ba41af8826) (w 0x1fac10487c503ca 0x3baa579cca92146 0x3bae5d68915180e 0x3bc775840b1f55))))) (q (q (q (q (w 0x1fac10487c515e6 0x236c0f28ca92146 0x3ce44604af398ea 0x2540ef818f1953) (w 0x80c3f587c52146 0x794579880b03fe 0x2cfc19b8cd095e7 0x5440a981070196)) (q (w 0x3bae1df8cd082a3 0xd741c185150cc5 0xefc1e1816b0312 0x6bc47f833719a2) (w 0x202c0d4807500e6 0x3bae1e28eea9e73 0x3340398f390862 0xb409c8029035e))) (q (q (w 0x236c07781870eaa 0x61e40587c50fd6 0x10c42088d3719a1 0xd720d7c0731dd6) (w 0x198c1c180f1150a 0x364c11c8ff30a26 0x334408384110786 0xcac19b80c9110e)) (q (w 0x1cc03a8eeb035e 0x3d1a0d7c80b11fe 0x104c2088cd1066e 0x202c0d78151037a) (w 0x6be775843882a3 0xcdc66881070fe9 0x2cfa0d7c1af0186 0x6bc039841320ee)))) (q (q (q (w 0x1f14405818702a2 0x7cc0fb81ed0fd6 0x236c0f28af31062 0x3d3c0de415198ea) (w 0xcc40398413167e 0x41c8258cd0830f 0x1147ef41af830e 0x3bac0d78161037a)) (q (w 0x3ffc66841af830e 0x3bac08381b50473 0x3245dc8cd086bb 0x6bc1ae8161008a) (w 0x1f1440581871dd6 0x77441881f703da 0x54463a88db03ca 0x1146278cd0830f))) (q (q (w 0x8e20d7ceeb02c2 0x3bac0d781ab020e 0x3d9466841af979e 0x1f140d7880a8473) (w 0x236c0f281f703da 0x6be0c3815118ea 0x2a4c3aa80af1df9 0xd760f0805f02f2)) (q (w 0x80c3e2818d16f1 0x20c40f0835d1016 0x5440f28187035e 0x5e45bc81e0830f) (w 0x20c43e2880b03ba 0x1fac0f9820903fe 0x5460f28151030e 0x7940a885a1126d)))))) (q (q (q (q (q (w 0x61e0a889370b12 0x298a0d7cd5b1f55 0x4124800435d8672 0x161c2498c6700f6) (w 0x134c58b8193190a 0x1f1447f894b1f56 0x20c43f5880b03f6 0x16842d181871c3a)) (q (w 0x61e0f28151126e 0x252c1c1cb270b41 0x24dc0f289dd11fe 0x61e0c3866382a2) (w 0x16823fac18f1381 0x2e644b049c19b22 0x2a4e0068db2950b 0x1d40df815d01a9))) (q (q (w 0x7f42c4880a82bb 0x61c46d86630fd6 0x24dc2d08151126e 0x2a8a0a8c1e502a2) (w 0x1c241a54187822e 0x120c1b5465d8cba 0x1a6c513436b8e5e 0x198e10c81dc8907)) (q (w 0x25d234dc48b1691 0xc147664709862a 0x64c2ba497591b6 0x2c5e503852295e7) (w 0x92a172c2e501a9 0xfc259fcef70156 0x12b21a9c35301de 0x31d60ca8bb981e6)))) (q (q (q (w 0x377c17e82e30605 0x2372171c2bb0726 0x2824594439381f6 0x2bac576800e9a6f) (w 0x26c58d4db38576 0x3b3633888d49c3b 0x3ce630586191929 0x7422a5c54b0b39)) (q (w 0xb7c1724f47a11a 0x3d3e6a281e285cb 0x370e00780091b85 0x3d961628bd31b5d) (w 0x32ac22f85eb089d 0x17ae68089da889f 0x34ea655c303007d 0x223a69dc6510f12))) (q (q (w 0x1ba7efc7d7023a 0x7c478c406f90fe 0x3ffe4da803e9fe7 0x1cf42938bfd0985) (w 0x4a436e86df1402 0x12642614bfd9862 0x5a40198e96a093 0x11433682ab02d6)) (q (w 0x17cc337833b0796 0x33ae1918cea9d2f 0x412e08b81f113f5 0x232a83bc0311369) (w 0x4642914f779eee 0x7ac3ff50a58a82 0x429e04881d08fff 0xcb46748d3d0871))))) (q (q (q (q (w 0x19d47484d3d857a 0x103475f88cc9d23 0x2ea43ef4ebf880e 0x80c0fd88cd1236) (w 0x39fc72e50a98402 0x360a72ec1e511ce 0x168a855c9e11cc2 0x246c4118d9906ba)) (q (w 0xf143ef81ff03ce 0x10e42058a251002 0xcf47268c07165e 0xd7675181e511ce) (w 0x246c41185471b31 0x239c10581f10a8f 0x42b61ae88cd03ca 0x3414641900d13c1))) (q (q (w 0x39fe73f8822a15f 0xd744668ea3215e 0x151a856d0ad0fbe 0x42b4400820503d6) (w 0xd7446681e511ce 0x341481589e08a8f 0x40ae48d8823168e 0x2334751820503d6)) (q (w 0x397446650ad86ba 0x151c3cd840d06ba 0x42bc41145479d46 0x246c10581f90fbe) (w 0x7f485687de9cbb 0xd7446685471002 0x3a8c2038eb086bb 0x2a3a2a3c8e703ca)))) (q (q (q (w 0x208c0f388010312 0x10d41df87df0a8e 0x151e0f28ea3080e 0x2d14856c07b01a9) (w 0x79c4118b39054a 0x20040ff891b1a82 0xf143ef84370816 0x151c51283370872)) (q (w 0x42c60f28ea31c9a 0x1ec4f0809b0195 0x2ce4858818f0316 0x7fc0f3891b1046) (w 0xf1415288010fbe 0x350421b84390816 0x39342a38a25066e 0x1f7a2a3c1e51d46))) (q (q (w 0x7f410281eb2056 0x40ae2a388cd1d46 0x9bc545c68f1515 0x41a4859c92b2163) (w 0x136444b887907e6 0x326c592831313c2 0x41e443c807d0136 0x30ec5a2836717a2)) (w 0x247c4738e591cda 0x2334751835d124a 0xd7681588010a8e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(31,1425454),(32,55616823422433217888854151),(36,7822338328240803946633),(38,68008571363929545369591948),(42,8377647825138995449960361045000223),(50,133605092581515),(51,13892804747),(54,212523165492193875645485026686786584676457498682802193),(55,1116998272919207993),(60,7121258451406152687760),(108,708186330525489717430808944659),(112,103375628089503363965288518),(114,34457485285851971472023562),(116,1013428676367556761),(123,14765605011),(125,9150620989088540336225),(130,128106460790951),(133,1581239),(134,534854175943384603354314457224),(136,599211341913680401271933157490),(151,4888595568657619472939853511205009),(154,864776900026572833),(162,7158160953350030549130),(168,16241279009),(174,4462667440744359578133654846775441),(194,58035339135439730027274273),(195,513457638600810519),(204,878304192523108507),(209,38219483530618670629929661365341126678),(215,133055672631453),(216,6973661979718022447240),(220,1035941176475836487),(236,5903674260600472608903),(278,9187505493130476003485),(284,40212879281571180919325734689263722610),(291,873790146729820294),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(307,107214464712872),(313,10847144907794660253702),(314,1085468127255675049),(321,467997858884264306003884032134),(322,1035927981128999046),(323,1035927981531652230),(326,71946493676246668789299004826024402958),(332,869291496448516256),(340,8596975459854200217740),(344,10994736881380184383498),(353,8670987639222433071242),(354,1053937981860438154),(355,579416089308092343225110610058),(356,1053944579064422538),(362,25942769225122153478127861994331950864809295323162),(366,1067478468093370536),(369,4766930814040091064588401508540555),(370,851275448067432584),(372,130302598029450),(396,11806208971389213605905),(410,8892357563211104788625),(417,106115422830749),(418,8855301946026721869968),(421,11289920815357093109778),(425,842273747041968275),(426,123709488177312),(428,1089975025887764626),(429,1089971177462849682),(430,68009973275943451644051489),(435,842260552030011537),(436,6715331001493094449206),(437,555403304076136881680630361676716557566018),(443,134702725243050),(446,1117027411990945952),(449,1026944423521960096),(455,73148646126795141430788234),(456,927825095786635288),(457,74961887183172657987985472),(458,842273747041992855),(474,1008923972597653593),(476,869290946961080477),(477,188030850195478),(481,616555801939071663091001532552),(503,842270997188419627),(506,160950038533970314825782403086),(508,7084252354570109820987),(514,2515266397298923014271456770277404),(527,11806425149670160793647),(531,15975731583899931115552),(535,74962293200719305290121384),(546,1058472370632253640),(550,14794739153262386675778),(551,5050916749743495842771508758438082),(558,9150670556728431124683),(562,12027664488512367419398),(563,12027736546106405347334),(564,16926990841650492131713038),(566,113812943519879),(570,127007485845639),(571,963883583378350214),(572,1035941177416278150),(573,8486466158039662133442),(577,2515301073221988146218706173182010),(586,896316391606640786),(589,1486246156249423882),(593,120960037904523),(596,1544765462204956694),(598,1053957775351300234),(601,1080963971429089297),(603,129207784546474),(607,1080969473349263407),(612,8265010643666361106462),(617,869297544030838929),(620,103366643605651),(625,123314603015266129202921497),(630,1522279351851835410),(637,1053939631262097546),(642,931043344219167655751412285492),(643,819742553758187574),(645,16617236399593237087901235419493253126),(647,129207180632271),(651,8855504637700055998634),(653,7121285486748886106257),(660,129207046365338),(662,968384981230633102),(663,8597218666330316988586),(674,123314123386405014953541657),(675,963876432860856353),(677,123709823836373),(678,8412692696941886718105),(680,9187564042676491460815),(682,3481903),(684,132506721984685),(685,9187505488733100589209),(689,1121502421899804825),(701,123315045737123898500702274),(703,122408351372412926619615298),(709,1026942224498704541),(710,1080993118353596618),(711,8412728729037172129949),(724,194621209395299),(726,5030641767175432444328564204421298),(727,1859799),(728,16242262243),(730,15705358563),(732,4316799350066922192914),(741,108202698242195238399959087),(745,79173159493711),(748,133056142303399),(753,2454431560583041301546289728946210),(754,13208413748962376736809),(755,13282160193960348811304),(756,59822521789457141373682874577469112358),(757,8929070911222122463402),(763,1117024664621465800),(764,1117020816129196200),(766,111225640025577310462435376),(769,8855495625551522644155),(781,9187564032778806100141),(782,130307833176236),(783,131957301805228),(786,888878731603387024313852297264),(789,16175112368),(795,13208395741161340067878),(810,9150675030637351862389),(814,307044495029234019142147137554),(816,1042470036902331519248535846944),(817,869282149592932502),(818,616567288136508743590943850657),(819,136355885252788),(845,129207180583113),(851,15772278799),(853,14351864145614343323654),(854,13892698251),(855,14499438098204019736582),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,1896113853172211750),(862,31435871654542306642878486),(863,3514655),(864,3547439),(865,750248187656341085507639566350),(868,3481873),(869,3318037),(870,3514649),(871,3547417),(872,3186971),(873,163425615864559321056148537350),(874,188022327369750),(875,3416349),(876,3383583),(880,2810177),(881,3547423),(882,14499591230488700059682),(883,14647165183078376472610),(884,14794739135668052885538),(885,2271889873848535144671761798807592),(886,3187043),(887,788217906391629963),(889,3186987),(892,10551974489564368805902),(894,34154552733070276633559054),(896,2810191),(897,3186995),(900,11142342353119804121105),(901,3383607),(902,1400655222267117600),(905,3547447),(906,2398346971400487747601),(907,80273610948675),(913,3547457),(914,3187015),(915,8966144556550051135682),(916,3285347),(917,3318099),(918,14942313105852063088706),(919,15052993570294320398402),(920,711649014735487006),(924,3383631),(926,3481935),(927,3514703),(929,3187027),(931,1035908187906162790),(933,13208413754460270772294),(934,10551929453568162258970),(936,716158662683549838),(938,1089951383434608754),(941,3514721),(942,1080944184179867760),(944,8892118861434261217419),(945,1116972981198831736),(946,132506923630797),(948,3383655),(949,2941263),(950,74961296747737513472761911),(953,132506990485703),(956,1053922586415644778),(957,1089988771460898955),(958,3481969),(959,2040035),(963,968361341193633816),(964,1859767),(966,1896081971361808440),(967,1085496717980852429),(968,1616858794464968760),(971,136355885326525),(972,73146911988722182323912850),(973,8892294512816187121750),(974,3416445),(975,222109000089699),(976,61056435924611024069853206),(978,711654512695713825),(980,132506923581645),(981,106115490054193),(990,810742502202146832),(999,684627416971264024),(1000,824246703410593939),(1017,8929066404872709161106),(1018,1058448728715944075),(1023,7600761162795520892959),(1030,1116978477548707933),(1033,9150670556728431042760),(1034,108211921663782136115421254),(1051,1058452027854921882),(1052,136355885252797),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1059,75264524430413293931511944),(1060,1026919683100868776),(1061,927821796849270862),(1063,64684431147823790921138262),(1065,1008886590141939808),(1067,11806208973589243494429),(1069,1089992070465749194),(1071,7896026202252887867535),(1073,8633923006042299809964),(1075,70729060331475776753057935),(1077,98967590600828),(1078,6715330993792620085294),(1079,927841585306451985),(1080,1089995918286594247),(1082,819742553758736438),(1083,1080987069697146934),(1085,4612122915974116999197),(1086,11806479192865622130720),(1087,1116992773347090489),(1088,1058448728716075162),(1089,873792346357121158),(1090,129206509101195),(1092,869290946491195534),(1113,8265105217604838694970),(1116,837768498281513018),(1149,8633918497494601515146),(1153,1053958323832209555),(1175,1008905284121591904),(1183,1035926881885814886),(1200,1982698),(1209,8302030247994227081244),(1210,4908818546559033628816563004235798),(1211,2629919),(1212,1445673074652561430),(1213,2548015),(1214,13892935819),(1215,9150621011627119288416),(1216,9150593972441799458873),(1217,6420237140058287759494),(1218,1589867979603378208),(1219,2941215),(1220,1292568830941724704),(1221,7121280982050149761170),(1222,3449209),(1223,1445722007819452472),(1224,1445722008624889912),(1225,3383599),(1226,1697874653785276430),(1227,71032730821583759226257542),(1228,36574286124867380446691360),(1229,13872496542763753201752),(1230,2892063),(1231,3088695),(1232,36573843430029008950460454),(1233,1080950781651984414),(1234,720663361889706131),(1235,123159127916668),(1236,1090003058870198289),(1237,3481959),(1238,2629935),(1239,891812791307583542),(1240,127008023109834),(1241,968361341327909006),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,103366643630123),(1245,11806425149669892284448),(1246,1292558934397468686),(1247,13892698183),(1248,8412728714191080497305),(1249,13892116495),(1250,932333094467477639),(1251,1008911880251637793),(1252,8965991420966902775942),(1253,1013406134097330321),(1254,7932924206644854997131),(1255,11437526296992653131814),(1256,14508844018487257410519054),(1257,1013430876934512793),(1258,123709823656089),(1259,19647258394216945615552526),(1260,31131869222130632009891854),(1261,8929070911221921120426),(1262,123708548317337),(1263,932341340871843994),(1264,963850593868234838),(1265,102266796220470),(1266,39881383643388025501506792008601681967),(1267,1085473625417785504),(1268,3449143),(1269,4464548965583463874585),(1270,86322065752122),(1271,80273610948732),(1272,11806479223652350337056),(1273,1802435),(1274,36574286156372784414244886),(1275,1445722008624758840),(1276,2629943),(1277,19647073926779507122053142),(1278,2810167),(1279,195611453197918226425913270294),(1280,3449175),(1281,2810143),(1282,26599578080260235488083990),(1283,3383639),(1284,3088727),(1285,10588822942266880737311),(1286,1292563332980850710),(1287,16107069552),(1288,9150548936445525671993),(1289,9150593984536427307062),(1290,2892119),(1291,64684652643872754857623598),(1292,932333094467485835),(1293,932347937941610635),(1294,869296444452053116),(1295,7121294495598213537916),(1296,869293696008290350),(1297,129205234262155),(1298,963869287847886934),(1299,14315123807345938333762),(1300,842261101920067731),(1301,869297544769192109),(1302,37783248837967956473675808),(1303,102815008735374),(1304,7084265876919165763648),(1305,1058448728581857446),(1306,842269348257251467),(1307,932341340804694166),(1308,1085473625686343855),(1309,19647258394225192422604814),(1310,118208238706835),(1311,127008023109774),(1312,2744607),(1313,9187528005075795230806),(1314,117269494144196338226946082),(1315,7637843854910089724038),(1316,1035945575462789254),(1317,26599578080260235488075790),(1318,10551785325185745502233),(1319,85766269542459),(1320,103366643761311),(1321,1053928081825734717),(1322,13208413754460270542886),(1323,19647110820264355939139598),(1324,122105197422654854925770786),(1325,842269899086766219),(1326,14508844000472858901004302),(1327,132502963691687),(1328,1008893188419747873),(1329,1085489020795371696),(1330,115462278439071),(1331,129206173802669),(1332,931027632500050764523907579929),(1333,1116994424628682904),(1334,11806208971939372072977),(1335,13557252179),(1336,10335445067),(1337,132503567728809),(1338,716158662750707862),(1339,1116998273120780461),(1340,1695939),(1341,564565645425489045818807885974),(1342,8412683687543608795336),(1343,767579650770084912868771586086),(1344,968387732895285383),(1345,851282596570955932),(1346,133056008208589),(1347,8412728714191080464529),(1348,7651246166),(1349,117656133615702),(1350,113809588076679),(1351,102816753819802),(1352,16624574905800796888285198),(1353,873795096478441611),(1354,2028404384168011861222355525255174),(1355,13872496542762679066649),(1356,3914968098695956487066825440510088),(1357,9150639008432972570679),(1358,136905372336297),(1359,16711041110),(1360,8053997654),(1361,7651115062),(1362,19647258394225192691040270),(1363,113810661818503),(1364,1008893738108371040),(1365,4464580488031405129753),(1366,8633913992245169733770),(1367,1008918480274292890),(1368,96720965453179301778620448),(1369,8486322025257252348046),(1370,1116998270905163831),(1371,13097638680886774136866),(1372,120960373448863),(1373,972895731106103367),(1374,13872496542762075086873),(1375,13208332681418425950255),(1376,16242229475),(1377,932333094467453063),(1378,129207784136843),(1379,129204025663587),(1380,129206509420686),(1381,15772278926),(1382,129207784038539),(1383,11806461178466844147744),(1384,1589837195895308344),(1385,131955220553745),(1386,932356185352691847),(1387,7084261359569871495198),(1388,819708464468508697),(1389,963849492678582358),(1390,2312358120432819174024336059219974),(1391,4464634531228745654297),(1392,118211057508499),(1393,1053955573241077907),(1394,279794095952431733781381193750),(1395,19647258430258388293386262),(1396,120960373448851),(1397,842269349196808334),(1398,96218677321870),(1399,126458200187085),(1400,8929215034653381017714),(1401,120959836577951),(1402,132506990731465),(1403,8560329705973257412745),(1404,16175136817),(1405,1597594),(1406,1013416029702013078),(1407,851283146058317978),(1408,720663361620656174),(1409,129206710821018),(1410,8634040080387332194393),(1411,15503441950),(1412,8486213926217247629345),(1413,102816283836459),(1414,963870386419859479),(1415,15101239507),(1416,950371132476932238),(1417,133605092835482),(1418,3449191),(1419,1860035030454779926),(1420,8412710712439907877058),(1421,864770300876283968),(1422,1080969473349509184),(1423,118208171499662),(1424,9150670557827942875336),(1425,8412728726839155589314),(1426,9187505493132019597506),(1427,1026944424931295426),(1428,13872496542762007986201),(1429,932356186829086879),(1430,151046518514938761147261861910),(1431,106115020226720),(1432,23879015370781403396653070),(1433,74960522106096258303393944),(1434,58035339139943329654644769),(1435,123709823656095),(1436,9150598488137598763160),(1437,1094477526070542490),(1438,869297544030929050),(1439,512565815771121345115649622159),(1440,1080981564085100561),(1441,8486186851289478258712),(1442,1013397337668722827),(1443,1013412731167121555),(1444,15772278982),(1445,12986944727638752886809),(1446,1085496166949920910),(1447,26599578134303431016529942),(1448,14094540954),(1449,123617277192009961460531234),(1450,123709823656081),(1451,8634067133876638679234),(1452,16926990841650492131688462),(1453,11806479192865420607517),(1454,36574286084320138514333728),(1455,103366643826847),(1456,8670992143371883397274),(1457,8670992147220174094495),(1458,1085497268072095913),(1459,136905372786864),(1460,869298094524833945),(1461,8412728726838417309849),(1462,1085496168627863773),(1463,10551974491763392094230),(1464,5903647234054167822471),(1465,711654513233231905),(1466,87971601817742),(1467,129207784300683),(1468,8928940284290255675506),(1469,26599578080273431238426646),(1470,133604220297363),(1471,1396214294534086678),(1472,1292563883072307222),(1473,16926990841650492131721238),(1474,26599578134303431016497166),(1475,87971601760395),(1476,26599578080272879938953242),(1477,8966176068551893532811),(1478,12987052816778924392473),(1479,869295894494912657),(1480,927843788423290895),(1481,102816485294234),(1482,806232304901111955),(1483,13893189767),(1484,1090000317541171405),(1485,869297544769020057),(1486,123709555220639),(1487,132504104542368),(1488,932332544376094859),(1489,13892722827),(1490,3514711),(1491,123709554892945),(1492,1013416031648391321),(1493,20771641895413779856041442210100871202),(1494,932332544577454225),(1495,11437508310082001494038),(1496,15101296673),(1497,15101239456),(1498,131956831871073),(1499,819754099772031030),(1500,8634004052691838460042),(1501,129206710657163),(1502,11437373169657520209951),(1503,1035947225669820618),(1504,36573843362462369485094944),(1505,36574286084320138514137113),(1506,869297544366366874),(1507,869297544366383261),(1508,10551893412126692425745),(1509,96718234826095207838384153),(1510,8117288055794293702795),(1511,106114483200145),(1513,1053937981860438159),(1514,299615645461891771489036132384),(1515,792729753027223687),(1516,1058449279075868826),(1517,1090000317876617386),(1518,132506923172013),(1519,8671005661869159080130),(1520,1080993118353481932),(1521,12618009843415447429145),(1522,7158129430352400441490),(1523,2434166482744992868098160277864488),(1524,36573216146123571549315086),(1525,2271889873848535090615370251567138),(1526,1058466872604188829),(1527,968361891486376071),(1528,93696068076206599713513494),(1529,7626953570371634206016490371997718),(1530,4381495706021261461097490666356870),(1531,87971601694743),(1532,72542670448848202592682128),(1533,1085473625619144864),(1534,544719914337044784998907109390),(1535,8634085150470546735193),(1536,931039717331005828323848421448),(1537,11806353092076122865689),(1538,1085497267870949576),(1539,1085473625686147217),(1540,2908499),(1541,132506721984657),(1542,130305953980587),(1543,72846488553454368816849040),(1544,1085473625417654417),(1545,299610809352780439751368310816),(1546,102815075917974),(1547,129207381745803),(1548,8929188004810353401995),(1549,87421443268750),(1550,215421214094086426220741001247),(1551,63475173277808086433841299),(1552,8486322025257252274310),(1553,113812742217867),(1554,15101075613),(1555,12618036865563303231567),(1556,1026931779137937562),(1557,1058470171139063982),(1558,129207784562827),(1559,127007486197961),(1560,10551929453568162258958),(1561,1026942225639629000),(1562,990891984317841462),(1563,1117015867454570701),(1564,896312544523829383),(1565,1013412731167154318),(1566,869298093987979421),(1567,1094477525197996179),(1568,113812742463647),(1569,1094478076094881962),(1570,932341341341606023),(1571,6899902026121131114550),(1572,869291496448450713),(1573,106114214731921),(1574,869298094323531929),(1575,106115020071065),(1576,15100805277),(1577,869295895300268189),(1578,7121294492848293650486),(1579,109413622153383),(1580,7637771781922016583734),(1581,869295894964723857),(1582,1040428282691272873),(1583,103366643761299),(1584,869296444452053046),(1585,1819518576525467666),(1586,8486213928416270622745),(1587,7158183480144327598234),(1588,132506923163821),(1589,1950152650117210126),(1590,864795044317855900),(1591,864795044317896860),(1592,873796744135131270),(1593,131956429406352),(1594,8634004070833780318346),(1595,8929066404873044705419),(1596,7158124910807975280774),(1597,113812541137055),(1598,73147133372170714242826386),(1599,131957301944492),(1600,968376734960574611),(1601,87421711687819),(1602,87971601719435),(1603,129207784562858),(1604,8855274904080005603375),(1605,11031603344631304355874),(1606,19647258394225192691089440),(1607,1085473625619234989),(1608,129757943210096),(1609,1445686270402904102),(1610,8855495625550381531290),(1611,8855446041971129401478),(1612,116009148244110),(1614,13892837515),(1615,963870386017198219),(1616,1089992620221554834),(1617,8486511180284925698087),(1618,1049465171377447046),(1619,1035947225669755014),(1620,16241868914),(1621,93469629595694),(1622,927847083938684992),(1623,1080987069697228864),(1624,927828394320977935),(1625,215418191336774990135071858702),(1626,255042247670909129261354000398),(1627,12617969311018801094687),(1628,7563957791726800871560),(1629,1008923974476701785),(1630,1080987069696950302),(1631,129207717437594),(1632,1080990369440186470),(1633,15033909344),(1634,12987070831177165439005),(1635,160949132097932079029763121166),(1636,1085496717980573866),(1637,67706930240854047609593887),(1638,26296202859679909463449614),(1639,7600923336362504347663),(1640,1089970077414260850),(1641,8412584591307564245127),(1642,132506721837201),(1643,102816283967647),(1644,788217906391597191),(1645,788217906391621767),(1646,87971601784979),(1647,1080966170452377617),(1648,8412526042313250930856),(1649,102264245854287),(1650,113262181089377),(1651,846779545692659851),(1652,7158183480145401471146),(1653,8892204445222357557421),(1654,810742502202261534),(1655,864790096045736000),(1656,7084337941660231131200),(1657,1008911879311581248),(1658,842260551761551502),(1659,7158151948349799022735),(1660,1008919579114733632),(1661,6973693518111768363158),(1662,111063292403859),(1663,8486466149785069477952),(1664,102816753819818),(1665,8375664084311025746090),(1666,87421443252359),(1667,968376735967305887),(1668,1089984367172526097),(1669,55011991550717879583686702),(1670,8265069166819131080838),(1671,1013397337601654926),(1672,8855364977177836732550),(1673,69520060742900351029821599),(1674,968361891486474387),(1675,8412728725738905682080),(1676,58034896418080613427060769),(1677,1080977173152276544),(1678,106114751733806),(1679,788217356300238983),(1680,968370137823658119),(1681,73146948904731627220058258),(1682,510083890325488161882828259462),(1683,4178656753193337445729113929236614),(1684,68917073626671474181144729),(1685,1089950282312196193),(1686,477899263356943538126392066081),(1687,846779544618786955),(1688,846779545021571211),(1689,7600878270131204579382),(1690,972877585808359478),(1691,12655011433897177579545),(1692,1058470170803527855),(1693,614092012926716688527108096178),(1694,596758131740044754020080148640),(1695,1053955569616691217),(1696,1121502421899878560),(1697,9003105606939358675099),(1698,96768768532615),(1699,1085496717980590253),(1700,129207381500043),(1701,932325396946477086),(1702,1013431425616298014),(1703,13577348635934797389872),(1704,65289410570967669760229521),(1705,123709555220625),(1706,5801279225698446291890249360736270),(1707,132506721837225),(1708,7600743148397011410975),(1709,120960373448861),(1710,12483543070),(1711,72846525446946367144100034),(1712,123709555220633),(1713,9150422813659485626426),(1714,9150548930945954291766),(1715,74959009283906837427200087),(1716,132504104575136),(1717,1121502422637977753),(1718,1117015863091470423),(1719,716156463526002742),(1720,1058472364591472711),(1721,1117015867252736089),(1722,824246703410520199),(1723,8929233021562488823895),(1724,8671010152272834715817),(1725,16643981427),(1726,8264843959342521901081),(1727,127004197142558),(1728,532372856252041408883350126726),(1729,846779546430816403),(1730,58639839069350577686372486),(1731,14094123101),(1732,1094503367077175502),(1733,1103511113872875695),(1734,8892199938323725557814),(1735,7121262966551994310710),(1736,68917073748269213271957657),(1737,65288783476248604570755208),(1738,7600878300365559554063),(1739,9150688559029829476539),(1740,123709823377553),(1741,1008892086759727135),(1742,752189109372567687),(1743,113259362353249),(1744,106115422896285),(1745,8670978634773165211802),(1746,133605428486346),(1747,96768768458791),(1748,1035907085978312783),(1749,1035941172315086919),(1750,824246703410618515),(1751,113810930253963),(1752,7084252339176946802713),(1753,68915671611061580860604555),(1754,871584748658485019619367772192),(1755,1035951073422876774),(1756,1117019159747502185),(1757,824246703410593945),(1758,113811198763143),(1759,1080993118353195178),(1760,9150639029324163661929),(1761,68915929865478614002499726),(1762,8412584591307564245134),(1763,1116991675178483832),(1764,8486430102296889712670),(1765,15772278919),(1766,1058442681200779430),(1767,68915893012529460567990440),(1768,1089988767366824061),(1769,72846193301954303540723881),(1770,1089984369185931377),(1771,1090003065044598898),(1772,113259362353265),(1773,124806650757288),(1774,103366643826731),(1775,8412557571359201657000),(1776,1026919682631073959),(1777,9187505493132220924098),(1778,8670843516337842946223),(1779,8855495604659660652719),(1780,123615100178952994481725446),(1781,120959836577949),(1782,7121285482350571135129),(1783,1013416031379914905),(1784,1400667318371532822),(1785,1085463728873414798),(1786,8412557571358597644445),(1787,8670811983992216232071),(1788,1080993118353236138),(1789,10335526995),(1790,15704768542),(1791,80273610948723),(1792,13208413754460270772262),(1793,132506654736553),(1794,132506654875817),(1795,1040437628540108969),(1796,7158178970498392998043),(1797,1008889889078911009),(1798,1013416030842986649),(1799,19647258430254539801411598),(1800,9150593984536695742522),(1801,1053941280395296874),(1802,1026919682631098536),(1803,927840490828922958),(1804,8486430115490425069607),(1805,1974501),(1806,58034306050206611356115008),(1807,8634004066435935133834),(1808,8929151952371149299727),(1809,16242262202),(1810,963853886832238615),(1811,38219645765129442846264554911344803854),(1812,963870386016215063),(1813,1008893188151312417),(1814,15704653840),(1815,9150620988537844391975),(1816,12322780866295170981919),(1817,100949106358957323512569887),(1818,11437373169657520111647),(1819,869298093987979409),(1820,931039112868091513011654033446),(1821,720663361889624199),(1822,11806425149670160719904),(1823,7932973744041330139274),(1824,8265069139324829949967),(1825,23878056036510077672480790),(1826,16242180192),(1827,2398328957001978265617),(1828,869298093920878737),(1829,1085463728873529489),(1830,869297544030847121),(1831,123708548309145),(1832,792729753027199111),(1833,10551749296938616569873),(1834,1013416029702013070),(1835,7895918111459421577231),(1837,529886699713699103678827380822),(1838,554661822030989174244888813601),(1839,747805852612901954708832616486),(1840,7896048723000072126550),(1841,720663362091032723),(1842,129206509232273),(1843,133605428256915),(1844,788217906391629969),(1845,129207381909651),(1846,8412728714190879137937),(1847,873804443132616861),(1848,73753441172555982942978195),(1849,8892294512816187367510),(1850,1085496716705767594),(1851,8892366571509669814442),(1852,13872514559910437388341),(1853,132506923409578),(1854,106113543676046),(1855,963857187447775265),(1856,129206509232287),(1857,1292624905967648790),(1858,64684652625860011387723862),(1859,8412728719690920632473),(1860,1008923971859169297),(1861,1008923973939765334),(1862,963883577538953233),(1863,963883576465211409),(1864,1094492370080809017),(1865,117570471175457090184601610),(1866,68917073743771113484451993),(1867,5050916743696431468205068545892497),(1868,8412728728487684751513),(1869,15237276345301798739990),(1870,123709823361177),(1871,9187577559522083152025),(1872,136903559888982),(1873,14362820694),(1874,7158178974346951868550),(1875,9187505493131147100320),(1876,9187505493130475733149),(1877,14757953769650516557876),(1878,64684652639368610373615632),(1879,122406174417886809864421391),(1880,873801694353555615),(1881,14508844018487257410486286),(1882,8671019179814866772102),(1883,128657222770774),(1884,5771845686),(1885,123709823328401),(1886,7637740263871517638790),(1887,64684505060915164949520401),(1888,11142189240628413808657),(1889,16644915320),(1890,11806461178467179749408),(1891,37783396393906147640672288),(1892,708159737625585710627062800398),(1893,96718529974000387191210001),(1894,133603548512320),(1895,810742502202245148),(1896,133053121798198),(1897,7084391996402779259034),(1898,14206428078128464511811598),(1899,16644980856),(1900,1917043),(1901,128657893859424),(1902,14508844000472858901004305),(1903,1445673074652561422),(1904,11289970354952994185234),(1905,129205167022126),(1906,282270278373146871828672757766),(1907,7158129427602614665262),(1908,26296202859679909463449626),(1909,8929093428119875035250),(1910,927827290380312637),(1911,108202661326189092844003375),(1912,136905372278929),(1913,842268248410013742),(1914,71031476294353117611524250),(1915,932341341542989959),(1916,12987052816778924843040),(1917,1089950282312065103),(1918,1089984369185931361),(1919,1008911879848984609),(1920,1049465170840576134),(1921,9150512868060786516039),(1922,10604142622),(1923,15704965174),(1924,128655746375744),(1925,26296534923593984359268377),(1926,842269349196734606),(1927,68916594038347704447410317),(1928,113258020085857),(1929,10201489432),(1930,1090000317608280269),(1931,10551893420373096783894),(1932,86441406191725022686732313),(1933,16241590296),(1934,98967590600819),(1935,289712426013869455805281026054),(1936,23878683284360327426474001),(1937,9150404794861318774800),(1938,1117024657037074511),(1939,299601136580997818180438376462),(1940,960678044181284148693590147138),(1941,133056612188246),(1942,15033327712),(1943,12214296630),(1944,120960708993171),(1945,10588994084000590200861),(1946,299610809352780439751368302624),(1947,4316911943906366947368),(1948,8670987630975223414938),(1949,11843201539279130247199),(1950,73148682903179255057121453),(1951,41376846295519754980759256396637257864),(1952,240186664156269352916145717279),(1953,6383294111765278867592),(1954,7637672708777528352904),(1955,26297162157915291007500302),(1956,128656685899854),(1957,927844337978490958),(1958,128652659474566),(1959,6494042131302062342279),(1960,16242098262),(1961,16107651184),(1962,13825949774),(1963,66498483964537087903039633),(1964,113262180933710),(1965,102264246083600),(1966,1597626),(1967,1053944577185104006),(1968,9150688563977631760544),(1969,181426532737034),(1970,1053956123936522411),(1971,702640713217089569),(1972,1090003065044353121),(1973,1080966171660509242),(1974,121509927673998),(1975,16108044400),(1976,113643491624268673533354039),(1977,1094478076094881946),(1978,64684505060910222651138134),(1979,9150512907648506642489),(1980,9150548933144977547322),(1981,1080977172749623354),(1982,1080962878159519856),(1983,1089984367172657249),(1984,7600716159789227188321),(1985,93698687838172068329078806),(1986,129207784398987),(1987,1008911880251736097),(1988,105565599539264),(1989,57128054056024804384047118),(1990,1026919682966642856),(1991,6862891410292029530143),(1992,68915893003518413156712602),(1993,128655343992862),(1994,7600896314764337471503),(1995,16644522104),(1996,15704998013),(1997,1917114),(1998,1008893188419584033),(1999,128655344189494),(2000,1053941280395296893),(2001,128657894359136),(2002,1080963428250927248),(2003,102266662387880),(2004,1982523),(2005,1982650),(2006,79173159624783),(2007,8892344060109743456401),(2008,1058457524204880006),(2009,864774697848676383),(2010,711652310518341665),(2011,711654513232846881),(2012,8966198612939584725146),(2013,8855473044873370263623),(2014,9150512885652569923662),(2015,8670811988390934077609),(2016,869295894494961809),(2017,7895891089862395871265),(2018,1116976278793887833),(2019,8855495607955443761286),(2020,133052987965608),(2021,927827291655610446),(2022,963853891463290969),(2023,708166385832406592823859871770),(2024,128653062021144),(2025,16242311280),(2026,1121502421430018193),(2027,8265069192108837552161),(2028,8855446074956612452486),(2029,846779545692659869),(2030,12886425664),(2031,7084369463005371957271),(2032,927842136874475591),(2033,13825368142),(2034,6752224489640446550161),(2035,1085473625686122641),(2036,255042247670909137507758366745),(2037,15772278855),(2038,14362239062),(2039,711654511353274393),(2040,1058470170803527819),(2041,86441406191734919298015257),(2042,12483493912),(2043,1523895),(2044,100616052662419),(2045,869290946692645017),(2046,64684246680382504472526987),(2047,1058448727910498350),(2048,8929093430319905046642),(2049,9150454359204419666040),(2050,918831641232777354),(2051,299615645461891771488432029721),(2052,326709291443578763060133405436107263696928),(2053,864778000075071521),(2054,842260551761551505),(2055,788217356233130129),(2056,1080993118353481875),(2057,129206508986507),(2058,1026931779137937547),(2059,61661120461090940959932552),(2060,463043377573595008880301309966),(2061,58639839069354975732777094),(2062,14362173526),(2063,8855279415932480438384),(2064,69520134529876093897367686),(2065,614076597019353569527541760152),(2066,56825306493165181198278796),(2067,842273747041992851),(2068,8670811988390866796691),(2069,963850040621932573),(2070,8634085138372831223839),(2071,8486367051903113371681),(2072,58034269170230913495998497),(2073,8670987616130876784779),(2074,8265069192107898028065),(2075,7416311777693990502540),(2076,8634085111984552419361),(2077,581900129672843494267743715462),(2078,8634085138376321482785),(2079,8486466157489234174016),(2080,131949717626959),(2081,864778000343957537),(2082,864776898683871263),(2083,8634085138375918829601),(2084,1504313881274138638),(2085,2398324453952576544793),(2086,67705232969259177191153689),(2087,11437526317883373985814),(2088,123709554925713),(2089,7121217917909726273660),(2090,44131105699797614385815567),(2091,1085463728604979342),(2092,16926990787607296603275286),(2093,886434587192676242981432901662),(2094,96723215973969593341706272),(2095,1121502421430042769),(2096,255035295351214087569393582094),(2097,8486322008206566809616),(2098,73450656103665879947215002),(2099,601709588411321238805166506118),(2101,48060594291948071934803992),(2102,86441110935733452277014553),(2103,9187505493130475708569),(2104,7158178969948368552070),(2105,792340264944765192415425789984),(2106,8855473083357954695207),(2107,8670866033785418596487),(2108,123709554942097),(2109,195611453197918226425913270297),(2110,8929057396574412693618),(2111,9150593953745940783137),(2112,8264961087019841667105),(2113,255039526444008785631066185753),(2114,299605367821352953635194265625),(2115,10588940040805330313248),(2116,96768432914478),(2117,217903743965704388027491803161),(2118,1292580927314640918),(2119,1044953874295808135),(2120,101251374779411120645398575),(2121,1026944424595751106),(2122,1035927981128999055),(2123,255039526407083772286255489046),(2124,10551893412126692392977),(2125,1089994262777307215),(2126,1089994264790581327),(2127,14508844018487257410486289),(2128,136905438937190),(2129,8928940288138948984946),(2130,12618117929806504124441),(2131,10551893420373029634070),(2132,64684468140353189407072273),(2133,529895163227562166648887623766),(2134,505132735110898818910633672840),(2135,64684431147824890902618198),(2136,7895769460783800770599),(2137,963817602948653095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576202,get4 s2576202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39fa5e8c5911ead 0xd762a388cd06ba 0xd7264dc29f01a5 0x40ac4008ea30312) (w 0x233481588011cba 0x396a1aec5471d46 0x7dc41181e50ea2 0x3f0c3dc82031002)) (q (w 0xfb22a3c35d1236 0x18475187518816 0x398c2a389e100be 0x80c40081f71046) (w 0x3f0c3dc820d119a 0x151e0f2835d1236 0x198c72cc17d1d45 0x200441185470266))) (q (q (w 0x80c7e181f7119a 0xd743dc891b041a 0x25ce4b985a08a8f 0x168c0cd854703ca) (w 0x2d0272dc54703ca 0x2ea41e28a250666 0xd743dc8437086a 0x2d060f289090a8e)) (q (w 0x102451283c50081 0x27147518b411d7e 0x8040f488cd1046 0x1ee40f28e5b1002) (w 0x38ec61d4b4186ba 0x7bc4118ea302fa 0x7ec40081e50a8e 0xd743dc8b410fbe)))) (q (q (q (w 0x20047ed88229683 0x1f7c7c681fb03de 0x1ee448f83c90782 0x10d414f8ea306ba) (w 0x27821e0c1e5086e 0x2d040f28a2919ce 0x39841f64e5b9d46 0x396c41181e91002)) (q (w 0x1ee448f8b331f1a 0x42c7518b4106ba 0x79421b8435053e 0x1e40a343c18782) (w 0x7bc730882303ba 0xefc85487df1002 0x1ee40f284350782 0x42c7518b4106ba))) (q (q (w 0x77c0548e8c80f3 0x278419c818f124a 0x208c3ef8a291c1a 0x200451281e903f6) (w 0x1e42058ebf0812 0xd743dc81e51d46 0x200203ccb410a8e 0x81c10087df1382)) (q (w 0x1ee42a38079119a 0x247c47381e506ba 0x25cc10785a280f3 0x3a3a1aec20f0336) (w 0x1ee409989e10152 0x28a485781dd03be 0xd7448d820f1d46 0x624751435d9cb2))))) (q (q (q (q (w 0x151e1e28b9a8783 0x1374492879b01a9 0x26240e649739212 0x2d062078f749313) (w 0x396648f88e71cd9 0x101435887031dc1 0x1c64210836305a6 0x295c0a486d901ae)) (q (w 0x43c01681cf16b2 0x24740b581630732 0xf4444b8079109a 0x151c46682890336) (w 0x396e03e88231d46 0x1c472ec29f01a9 0x239c0a4825502d2 0x88c0228e5b0206))) (q (q (w 0x3afe24b8f0e9cff 0x5a414f82a701aa 0x42473f802d0062 0x88c48f88e71cb6) (w 0x1543974e5b808a 0x109434487190a12 0x5742ad89291422 0x13442bc89250f36)) (q (w 0x1e542cc84d709ba 0x2474473828d0ebe 0x1e448f88e5109a 0x97472c891b0446) (w 0xf047518547119a 0x4242b240558a66 0x576153849102c2 0x159602282230c62)))) (q (q (q (w 0x24942b283cb108d 0x242402a83050626 0x27c016802f10f2 0x23340228e59013a) (w 0xf2e03e8ea30a8e 0x574345810f1329 0x24a450886310bbe 0x247c4738cb90ab6)) (q (w 0x11472c822300f2 0x14cc03e8ea30a8e 0x19820aec8231cb6 0x3caa2b2c6dd0db2) (w 0x19863388c5d057a 0x21e41898a2d1255 0x1a2c2f089210cc2 0x702330c0790d12))) (q (q (w 0x10842cc83f30af2 0x1e543c987230eb6 0x40c4948a110cc2 0x16c03a82550ab6) (w 0x88c03c891f11ce 0x151c4668e591236 0xf2c29983c11d46 0x57449288231cb6)) (q (w 0x576022822301aa 0x15e412a8103037d 0x1d7c48485991e8a 0x30c43c828d00aa) (w 0xf2c0ae8305064e 0x239c03e8e5b0a66 0x1e4472884d123a 0x11472c891b0446)))))) (q (q (q (q (q (w 0xf047518547119a 0x1a7c49540559046 0x109438e898d0d12 0x1d42ad89291422) (w 0x247c4738599019a 0x396448d822300f2 0x3a8c2a388cd008a 0x28420aec30500aa)) (q (w 0x1d7c39189bb1e7e 0x1e448f88e702ba 0x151c46680450446 0xc9c43c80551d46) (w 0xd475f80cc82bb 0x5a408481030292 0xa7c151815d02d6 0x114111891f11ce))) (q (q (w 0x11411180d300aa 0x1e6c069415d80aa 0x974111815d124a 0x5aa0aec055008a) (w 0x15402282231936 0x125a1e5c15d0a66 0x5a412a845f006a 0xa7c151807100ea)) (q (w 0x42408180d3019a 0x1540ae85330796 0x114111891f11ce 0x40dc22f405586ba) (w 0x278415b806b096a 0x6f40e181090206 0x2d0448f88e700e6 0x88c1e08ea300aa)))) (q (q (q (w 0x16644c280d280d7 0x42aa0aec5790a66 0x289408381bd00e2 0x1545a082230782) (w 0x2892035c06b1d46 0xf040de8073151e 0x3a8c02a8b410446 0x2334508815c8797)) (q (w 0xf0c1e58d931736 0x6f425e8073144a 0x246c03c88e70382 0xf0475180551682) (w 0x1ac01d82231cb2 0x41c7a18a2482bb 0xec111805502ba 0x3fb41a5406b80d6))) (q (q (w 0xb4c14586b10e06 0x109421083890716 0xd7c1e188cd1422 0x30c0608a25086e) (w 0x7040de84bd00e6 0x35c08189e90e32 0x39840a486dd0db2 0x239c087802d039e)) (q (w 0x225c03c884d123a 0x42bc411822307a2 0x1f475180551682 0x1a84202415d80d6) (w 0x108434582d30526 0x1d64391898d084a 0x23342cc89990ebe 0xefc29983991252))))) (q (q (q (q (w 0x58c0b0835f0786 0x12f403980c1144a 0x239c0e081bd0af2 0xf4403c884d123a) (w 0x396448d82230336 0x1ac75180551682 0x27c4b9415d82ba 0x34bc4f041c18076)) (q (w 0x41c51280730382 0x1ac1e0815d0206 0x396448d80551682 0x1f7c02acea30446) (w 0x974130834080d7 0xb145e98ffc82bb 0x102418f8ce88383 0x102451243418566))) (q (q (w 0x2e0452643c1880e 0x1f7c44b8823161a 0x2b9c1a390188797 0x77c08783f300fa) (w 0xbf2202c1dd18ce 0xa1a25ac2ff212a 0xc4c8254287805e 0x151e1e08434897b)) (q (w 0xc36384dd0125 0x5f411e8053017a 0x264c0f181e105de 0x1c64087811b0226) (w 0x21343ef8bcb13f6 0x165403e807911ca 0x24e189841d038e 0x3414089c84f03bd)))) (q (q (q (w 0x2b6c08dccf5042e 0x21e444b826f0126 0x151a049cea300fa 0x316c10e8547866e) (w 0x24c46684e70f72 0x9441a540939d46 0x264c3858e5f070e 0x94618989bb0e32)) (q (w 0x17fc2e684e508c9 0x129431a8bda88cb 0x1ccc232892304a2 0x3abc35786f70e0e) (w 0xbbc1c582ad023e 0x1c644c9870b0ed2 0x1e4472884d1376 0x234044826f0b86))) (q (q (w 0x47e18980911212 0x119631a8acb1e55 0x233408f8a111d42 0x242403e889707a2) (w 0x21e404988230122 0x151c21c411f9d46 0xeac2328aa089cb 0x1f7c048890900fa)) (q (w 0x3312232c4e5045e 0x1c443ad892b09c6 0x119482c838b1bd2 0x8bc40087df161a) (w 0x23408f84e50452 0x3a8c04988231cae 0x1e4472884d123a 0x24e43c889704de))))))) (q (q (q (q (q (q (w 0x395208fc23509c9 0x21e408f8e570326 0x27ec3ef446580fa 0x78c0ef810f0436) (w 0x1c1c12844e380f2 0x138a128c6b50dee 0xc4c03e8e570326 0x43c4fd44e3919a)) (q (w 0x46c0f085478fbe 0x2f5208dc079043e 0x14cc2b089291422 0x12f43ef82310b46) (w 0xc4c271811b1046 0x24c48d8465119a 0x9bc03c8ea300fa 0x3a4a049c879112e))) (q (q (w 0x208c71381cd02e2 0x225c03c88e5109a 0x341469889e08237 0x1ac408d82171452) (w 0x1afc02a880107fe 0xe6c37f83f30fbe 0xbcc51d83a30742 0x3a8c46683130dfa)) (q (w 0x170c03c884d123a 0x46e43c889704de 0xeac3478a9f1251 0x1b744f4838b1256) (w 0x208c3ef8b0d0df2 0x139448d821d045e 0x9bc751811b023e 0x46e0498879112e)))) (q (q (q (w 0x246c1198d2917f1 0x1bf2232c91f11ce 0xc641ff82530736 0x213448e88cd1476) (w 0xbcc4c9871900f2 0x1ad42738465062a 0x1884472884d02e2 0x1bfc35f8fcf01ba)) (q (w 0x494586826f05e6 0x1ee418a80931c4e 0x1e42e188790236 0x246a18cc823112e) (w 0x1bf450884e720de 0xc644008b9b119a 0x239c7518e27161a 0xc542e1891f00f2))) (q (q (w 0x225c137811b0f72 0x3a3218cc09310f2 0x77402f89e1138a 0x1ee410d8b471a1e) (w 0x11960c98afc87ff 0xffc3ef8bcb119a 0x3a24087887900f2 0xc5417989930e32)) (q (w 0xffe43c826f0f72 0x1db42528bbf0b45 0x1a3c3488a9f1246 0x246c27089091256) (w 0xc641ff838b09ce 0xc5417986fb13d2 0x9bc049811b0f72 0x21e444b8ea30b86))))) (q (q (q (q (w 0x28c56540939516 0x20041d1806a8237 0xc6607c835a80d7 0x2e9a049c0931255) (w 0xc5475643ff8abe 0xf2c4004315860a 0x5b41a381930312 0x24c1cc8b3d07d2)) (q (w 0xefc74243cb9d46 0x208c58689fe897b 0x3a2a271c89700f2 0xfa2272c233045e) (w 0x158617986fb0d76 0x242462f89c50225 0x158403e80871cae 0x10dc72683050f72))) (q (q (w 0xe6444b887909ca 0x44e04984bd1d46 0x3a8c08982b91d6d 0x42cc04984bd1256) (w 0x225a089c879112e 0x2c32272c8792166 0xe1c1c5834716be 0x225c17786fb13d2)) (q (w 0x3a8c049839910f2 0x1a1a2b0c4e50226 0x17fe2f08d4f0d3a 0x1c2c494877d0f16) (w 0x24841c383c70e1e 0x19c41e58347144a 0x225c2f583e91a02 0x3a8c49580930732)))) (q (q (q (w 0x158415684e50226 0x1f456589228797 0x1c4435f81cf0d22 0x2c34271838b1212) (w 0x13941e583151046 0x21e444b80790226 0x44e49580930732 0x1e2c2e48bab0d0d)) (q (w 0xc56387870b1356 0xe2c0878c151619 0x19c449085e1062a 0x24747a8868f0d22) (w 0x24ac1cc8897109a 0x24a41448409097a 0x3a8c1e0842b1a82 0xf2e04981130852))) (q (q (w 0x1f408781e11619 0x1b0438982f30716 0x18544908d4f0f02 0x3d441e586710616) (w 0x24ac1cc8879112e 0x35044948409097a 0x10a475183c10856 0x225c85880930226)) (q (w 0x942089c92b10f2 0xe2c02980df003e 0x139437e82ef070e 0x1a3c34889930e16) (w 0x233418989bb0e32 0x24c1cc892b0226 0x1e4472884d10f2 0x24e75183d1112e)))))) (q (q (q (q (q (w 0x1c8c21083630d65 0xc5c2dc86870f2a 0x17f42e441138636 0x1c6438f87690efa) (w 0x24a42f08113084a 0x213448e80df0cd2 0x2484491892700f2 0x17245638d4e84a3)) (q (w 0x17843b4877d0226 0x41cc55087190e3e 0xe2c06f8251057a 0xf4449088e7070e) (w 0x44e48e884d00f2 0x248a128c2bd20e5 0x1c641288317a03a 0x1e447381130e16))) (q (q (w 0x225c49386711d22 0x44e4668ea30126 0x3bda1e5c77f0c15 0x3fb4089442b8502) (w 0xfa450b8e088227 0xf446df864b1102 0xd0415e82ed0c42 0x239c0898093062e)) (q (w 0x3a32089cf511d46 0x1ee402f89e11dee 0x285c1958bd918be 0xf4415e89b505fa) (w 0x9a4751809305da 0x37e2271c3170226 0xaf417e86210efe 0x248c08982691d46)))) (q (q (q (w 0x2a22272c093203a 0x24ac7a886350bfe 0x9a415e82fd060a 0x1c744c689290226) (w 0x2844128871f0efa 0x233480e892309ca 0x239c03c809309c6 0xa4c5f540939d46)) (q (w 0x28444c88b5a8227 0xa4e33f8079119a 0x12d2271c2271381 0x974130842f057a) (w 0x1094201806a89cb 0x1ae44b80790846 0x1e40b681931f9d 0x17f62c58bec8ac3))) (q (q (w 0x7340e781251bd1 0x1ea439386508bff 0x172449183470b4e 0x1c2c3b48691070e) (w 0x2484210826f0e32 0x17cc2f785f51422 0x247c44b807911ce 0x24c492892b1ea2)) (q (w 0x1c1230ac8cd0bbe 0x37c1a585a90e52 0x9bc1c3838b0b92 0x18d43488a890cc3) (w 0x332234ec7690e16 0xd7c2d38a2505b2 0x248413786610b92 0x1c2c2ef86350ce2))))) (q (q (q (q (w 0x1c6434889230ed2 0x24ac1e8807916b6 0x3a445a08801119a 0x24947a888970c2a) (w 0x18561f98ea30126 0x1ee448d84451d1d 0x1f7c7068c110d77 0x17cc49485f50756)) (q (w 0x24942f78339054e 0x1b1e49188970126 0x73c5868e0d0d75 0x17bc19c85f500f2) (w 0x208c4918093124a 0x196c33046bb9cae 0x26344f48b150d0e 0x246c6b98cc48def))) (q (q (w 0x1e462482210e4f 0x47c11787268e53 0x1d6439486bb00f2 0x225c36386f70dba) (w 0x24ac7a8863507a2 0x10e42f989290bbe 0x248419c8ea3054e 0x47e04989250bde)) (q (w 0xf0420588010d22 0x1856751892b0c2a 0x14bc35dc2bd1d6d 0xf4450b83c10bde) (w 0xfc04989251256 0x3d42363cea30c2a 0x1a7c03647279d22 0xa4c23e85e50cb2)))) (q (q (q (w 0x1b5c3348aa10bf2 0x1c6c2d3816d0ed2 0xd7c30588810e32 0x189c63784230f72) (w 0x12d4182832f1ce6 0x2394426891d1242 0x3d4431a889700f2 0x177c04989251256)) (q (w 0xaf436388cd07e6 0x185401f901d1246 0x19c47518b411002 0xa7417e406d9ea2) (w 0x248c15e806d0652 0x3a8c30a803f203a 0x2002036c093124a 0x24a41e08b410526))) (q (q (w 0x3a8c4908a430bde 0x177c4958093124a 0x1c7214ec06d0ca6 0x233450884210dee) (w 0x18d41e8889700f2 0x24a4751892b1ea2 0x102c08f88008bcb 0x199c22a85f90bca)) (q (w 0xe041f985df1d46 0x47e14e85c300da 0x197c51282df0c35 0x2494473811f0be6) (w 0x1b41c08f510126 0xc5a08fc92b0d22 0xfc739852f057a 0x3a8c0498925023e)))))))) (q (q (q (q (q (q (q (w 0xa742e1806d0702 0x20045688cc480db 0x864109891b1ae6 0x47e49480790442) (w 0xa761e886910ded 0x1b7417a85611371 0x2484137829d0df6 0x1ee443c80830ce2)) (q (w 0x239c25e822f19d6 0x24ac7a88635112e 0x1b42ef8093124a 0x2a2214ec3991d46) (w 0xe0631a887904de 0x41641c0867109c9 0x2c341e78a8f02da 0xe6408f8823053a))) (q (q (w 0x225c03c84370866 0x24c492892b1ea2 0x24a403685df1d46 0x196c34e8718823f) (w 0x225c03c829316b6 0x3a8c4958f5107a2 0x39e2149c8cd0bbe 0x1c6438e869d131a)) (q (w 0x200402a87b91d96 0xf4444b80790526 0x177c751892b1ea2 0x38c0bb4055919a) (w 0x72c0e7838900a2 0x1a1c3ca86e30e26 0x2d6c52286d10d42 0x5de21089f120ba)))) (q (q (q (w 0x144010865b1dc9 0x73c1c4838b0d0e 0x1b64385898d0396 0x38a40bb87190e3a) (w 0x1e4472884d123a 0x3d4431a83d1112e 0x24a42ef8ea31256 0x20020bbca11119a)) (q (w 0x3a8c1f5817d0526 0xae4528429380da 0xd4451286911246 0x3d440bb88230526) (w 0x24a40368ea31256 0x284449480551422 0xfc35d8ce880ab 0x24ac473811f00aa))) (q (q (w 0x198208fc06d1d46 0xff435083150f22 0x21e413785e50802 0x284434889231bca) (w 0xa9c4908433119a 0x24a408f82890bde 0x225c473884d123a 0x24ac7a8863507a2)) (q (w 0x177c7518093124a 0x19a47a8411f80da 0x3d44334811e82ef 0x1bfc35f8560823f) (w 0xab4544826f05de 0x28941a883e907d6 0x154199833d0527 0x24947a88635112e))))) (q (q (q (q (w 0xc140368ea30126 0x1560bb811f0546 0xd440bbc6bb07d1 0x47c02a803f1ce6) (w 0x24944958f5100da 0x2b2202acea30126 0x1f448489b5006e 0x208c4f081cd1792)) (q (w 0x1e40c98195032e 0x1b64491888102da 0xfcc2118719203a 0x39cc1a8830500f2) (w 0xcbc3dc8f511d46 0x24c492832d119a 0x2494739835102ee 0x24ac7518f510126))) (q (q (w 0xcf41e0829280db 0x18d444b83390666 0x3a8c04989251ea2 0x47e0368879060a) (w 0x5de7a886351511 0x264c0bb8ddd136d 0x98419f806b0e32 0x3a8c495889704ba)) (q (w 0x23340368879060a 0x3b2c2f44293823e 0x2c5438c87670eee 0xa2437d899316a6) (w 0xab47c689b7191a 0x213448e826f07d2 0x1ee4182891f00f2 0xfc214ec9250f36)))) (q (q (q (w 0x28ec1568e5702fa 0xfcc16f841b191a 0x24ac03c879b053a 0x9bc4668305124a) (w 0x7c06f8adc853b 0x1c2c393838b070e 0x323451d871900a6 0xa4c19f83f300d6)) (q (w 0xa7412e826106be 0xf4403c88e5109a 0x24c4958f510c6a 0xc5c2fd83051d46) (w 0x5dc137811f119a 0x7e0368879112e 0x1c643858e91070d 0x233403c83f30846))) (q (q (w 0x294472b4053868e 0x1e46468a3b055a 0xd742a381e280d7 0x1e403e8e5702fa) (w 0x27a44e78aa08527 0x200414982f30df6 0xcd4029806b0806 0x9bc00f834706a2)) (q (w 0x21e408f88cd02ee 0x247c44b830500da 0x24944958f510c6a 0x249200fcea30126) (w 0x7c02a80930c62 0x2f940c580b6803f 0x3382029c2ff1526 0x11ea02ac40f081a)))))) (q (q (q (q (q (w 0x112c2da8b210c02 0x1ae2d7877f0b76 0x143368669071d 0x1a54452406d800e) (w 0x29a208fc8a10127 0x22820bbc7190f16 0x19c408f42938d2a 0x22040198c70823f)) (q (w 0x1a5c452429d936a 0xa7c7c642a38ce2 0x22a218ac437086a 0x11844d743179da2) (w 0x2a8c44f852508c6 0x281c18b86350ce2 0x43c4548cc50eae 0x84c3fb81d503ca))) (q (q (w 0x1f4c110889915b2 0x31dc41e41d58432 0xd763398143027e 0xaec63b86711565) (w 0x34ec3cb8ab88703 0x3cc04986690783 0xd746c28c71107a 0x2cc1c0829d1142)) (q (w 0x24e4498c47146e 0x2ab21fecdbd146d 0x3a040598005188a 0xc0a23dc3fd0326) (w 0x12f60598c210bb6 0x132c25e8069058d 0x11ec04980b3099a 0xb1e25e8c408127)))) (q (q (q (w 0x24a23dc5d11949 0x215a049c0b31596 0x12f60f2821b00de 0x16b429286531a6d) (w 0x224c4538d6500de 0x278a272c01f0fa6 0x78c25688a9053a 0x224c006818d1932)) (q (w 0x1a429645478126 0x78c10d8ab3193e 0x151c41e819103be 0x28d22b0c88d0546) (w 0x20f42b08c470702 0x109c3a945478a8e 0x1bc326852507d6 0xe3c03684ad1aca))) (q (q (w 0x7c4478007000a 0xa7408f889f08c6 0x79400288951126 0x3514182801f021e) (w 0x47e797888c80db 0x395410d814300da 0x151c04981df03c6 0x118c338889e80db)) (q (w 0x64c08f4427914a 0x63441e406d80da 0x151e03680ad014e 0x15862d18a630b41) (w 0x3cbc446888115c5 0x7744498c710126 0x2b4053883d0a8e 0x220414945ad80da))))) (q (q (q (q (w 0x174634b888c8527 0x281c2618a710a41 0x12f46b287190e72 0x118c34b88a50cd2) (w 0x884447821b113e 0x1f444a82a3003e 0xa8c28e8eb88547 0xaf461f83168547)) (q (w 0xa4c4524317895a 0x223418b84f901f2 0x20f42a385ad0546 0x1fdc03680a7015a) (w 0x854628406d8126 0x21ba036c06d042b 0xa4e03688990126 0x31dc14e8c75071d))) (q (q (w 0x2842e88193145e 0x24c44982930f5a 0x141a149c51d0c6a 0x7c0a181e30d2e) (w 0x342a14ec0ad0526 0x1a5c4468c4706ba 0xbb4149801f053a 0x1392149c06d1132)) (q (w 0x78c08781d501e6 0xaf443681df19ea 0xbb40c58c3f06ae 0x1b433986691132) (w 0x2294338889f08c6 0xa4c5518093112a 0xd9c229807a83ab 0xac01985f9019e)))) (q (q (q (w 0xc04318883d04ee 0x3c34725832f0576 0x137c26e87ad1146 0x24c44a82ed10da) (w 0x19a4338806d1132 0x47c0ea8293114a 0xb4c1b68a9480db 0x3640a682910036)) (q (w 0x24e0e7814f084a 0x132c266848b1865 0xa467d2843283ab 0x1082149c6751fa5) (w 0x25e421040938126 0xa8e0ea85a2853b 0xc5e40481eb11ad 0xd7646183a51155))) (q (q (w 0xa8e05182a31b31 0x229441881511861 0xe3e7d988ce86db 0x1e62245c881007d) (w 0x15ca25ec7f50582 0x1914272c3eb0f2e 0x1872283c6690c8e 0x3b6c49d454785ce)) (q (w 0x174618982ee8b5b 0x388a2edc32918b9 0x13fc27645e59596 0x113a2f4c5250a4e) (w 0x28fc493444f8c2e 0xf0e1e18cd08bf3 0x2a922fcc1290bf1 0x108a30ac9d107ae))))))) (q (q (q (q (q (q (w 0x16c03d461d9dbe 0x2452322c0d301aa 0xf5484346479596 0x18561898615039a) (w 0x340ca89030959 0xccc19c8cd08cbf 0x61e28e81868cc3 0x331a333c2231aa1)) (q (w 0x2cc1b646958746 0xbfc14b89b48d3b 0x64c7344297857a 0x1b1e50e8b688d77) (w 0x1b4621a83710629 0x1c6e1d181f108d1 0x5840b284931631 0x1ca61608ce68e4f))) (q (q (w 0x1cbe31d864115bd 0xe2a399c5e10d79 0x1e5471c47598746 0x8bc06a476d8ee2) (w 0x4a48468c308eef 0x1e4619188488f03 0x1e4e1a6827505fa 0x1e66223844914c9)) (q (w 0x1e6e23181f32115 0x1f8441281f1071d 0x100c38a438fa016 0x23544ae88070f7e) (w 0x25ac18988de8f73 0x3c5c5208e309003 0x211e34788de9047 0x2572426c2bd0c15)))) (q (q (q (w 0x10e2427c8bb0d26 0x29e447143318662 0x21e608e852490db 0x3bc0f048978a7a) (w 0x18c2473c0b313be 0x17540354105820a 0x114c3c7849f098a 0x127e7a4891880d7)) (q (w 0x355a481cd591041 0xf8c70449098be6 0x24760cb87549237 0x2472490c67b0ef5) (w 0x324c4dd491d832a 0x25ce048828c9253 0x2ffa4bcc0af03c5 0x20c83049858cda))) (q (q (w 0x118c5fe49918622 0x4dc10b81dc932b 0x5040f149af8326 0x2ca24dcc193015a) (w 0xef41cb49c1931a 0x18da13dc13904f6 0xfa1dec99b0bc2 0x129c262463784fa)) (q (w 0x248c58285229337 0x284633a896093c7 0x1c6216ec5bf05b9 0x22b43694a17962e) (w 0x14400d819d107e 0x3640a7814d07ae 0x1b8c3678421039e 0x2d3c29187530e46))))) (q (q (q (q (w 0x291a0cec11903e2 0x32147af4a1d9846 0x206c0f487b0944b 0x2dca3d2c7a50ff6) (w 0x64c1df88631c92 0xfa418a82d70312 0x79421a843707d6 0x28841928fa0945b)) (q (w 0x1aec3e04a2185da 0x1f9c0f381fb1bfa 0x7944048e13078a 0x28fe2058409080e) (w 0x7ec7f786bb0f91 0x1a444078a1f0fde 0x7945108439147e 0x28fe2058409080e))) (q (q (w 0x64c520cc8511f5 0x7ec7f787c91487 0x7944078a1f0fde 0x290c3e04a1f8816) (w 0x1f9c0f381fb1bfa 0x1a444048e13078a 0x102420381e5143e 0x395250fcf9b0816)) (q (w 0x219e0c983f110ce 0x80c0f489331bfa 0x202470983370f82 0x219c41a4a439f36) (w 0x1f2410181e91276 0x1a44407886b066e 0x28fc50f84391486 0x79420384090816)))) (q (q (q (w 0x288443148679f36 0xfa451682d704ca 0x3e6c0f28867086e 0x64c35d8a4085af) (w 0x7ac10088350f92 0x2b8c12a46bb83ca 0x2f4c0598061005a 0x1f22433cb7503ba)) (q (w 0x7d449d87ef1cda 0x219c6fe81f903e2 0x103420783f110d6 0x237c35d880f0312) (w 0x3e6c0f2890712a6 0x314481646bb85ae 0xfc470988671bfa 0x7940c4840d081e))) (q (q (w 0x1aec34888f71f36 0x32143bc440f85ae 0x287e66e8d0510cf 0x8046fe87e70f82) (w 0x103c40481eb03fa 0x79435d869111ae 0x7e449d440f85ae 0x1aee816869111be)) (q (w 0x3f92516c2b91991 0x83c7314a3f82f2 0x290e1158bd09483 0x1b1a523cd2d2085) (w 0x7c434a46c78816 0x29a670d8b6c8d2b 0x370a538ce1b1641 0x7ac1fa426784ce)))))) (q (q (q (q (q (w 0x44e2db811287eb 0x28724c8c1f51321 0x11540974a1d800a 0x29e61118e96825f) (w 0x12f2545c18f1b65 0x88c3b044bd801a 0x2a4e05184ca8ec3 0x3ea17fc2bd05fd)) (q (w 0x65c60c40fb8cfe 0x2a2e0538a8a9567 0xfaa563c2bd1e71 0xc5a568cf9b081e) (w 0x2b440c490450d22 0xb5c2078b5f1bfa 0xc4430e42d79f36 0x19cc00f43178106))) (q (q (w 0x28444b0874d081f 0x19a44b1461d85ae 0x1c642108ad1874a 0x100c30e8ad98db2) (w 0x235c4b288091142 0x5b416b8a1112c2 0x258256dcf9b0312 0xc4c1394add8cd2)) (q (w 0x149c29f85c50226 0xd2c28280e7196e 0x1b9438287830de2 0x38d4774828b0dd2) (w 0xfec339801f0252 0xe94212842105a6 0x280438c8add12e2 0x1b7436c898d13d2)))) (q (q (q (w 0x22a443489510c3a 0x2b6c34888df101e 0xb5c4b086351422 0x640c4816d07a2) (w 0x3e6c0cb81951e9a 0x15046b087ee84e7 0x25c428e8533076a 0x8cc7b0859e8517)) (q (w 0x179c26e846685a7 0x13b4073838d0b8a 0x289c3ba87450e4a 0x1604280872d089a) (w 0x365a233c47f0b32 0x8cc16984350a2a 0x1fbc233893b08ff 0x1a2414a83990756))) (q (q (w 0x13a469d86530d0a 0x25c41458523140a 0x2c16b89610c6a 0x27a44c682730032) (w 0x28041dd86d90eae 0x6547a6861d0dba 0x1474094816d032e 0x25447cd8189101e)) (q (w 0x1a22145c9610cd2 0xc52233c5231e6e 0x119c29d89330466 0xfa4159803f04d6) (w 0x984165840914d6 0x258c4a183d11422 0xefc00442cb8732 0x194c69d4501878a))))) (q (q (q (q (w 0x278c3f384e91652 0x3ba416585010a0b 0xb5c4b083991c6a 0x250c094851d0016) (w 0x14144b042cb92c6 0x24ca282c9630a3a 0xb4e299853b05a6 0x14564b186530d12)) (q (w 0x14cc29d89d31265 0x1606274856b196e 0x258428285151a76 0x14164b181290a3a) (w 0x24ca169c2d312c5 0x34ec1698cc508fe 0x14141d587e70b02 0x202456e89630596))) (q (q (w 0x28043ab828b0d22 0x1b7436c898d13d2 0x5b416b89610c3a 0x6547a6800b0312) (w 0x14747cd8273032e 0x25842728d3a84e7 0x3b4a145c9071f36 0x1b4c772819b06be)) (q (w 0x30c407180510046 0x2b9c38c86d90e9a 0xe941f583f30842 0x241409483d111be) (w 0x1fba011cd6110d2 0x14cc1da8023214a 0x4a428e8cb70a4e 0x237c1d28ab08047)))) (q (q (q (w 0x15043f782cb9ac2 0xb4e28e8533076a 0x42643e4823116e1 0x3d3425c849d1232) (w 0x2dac59384a30aea 0x254c09482cb0abe 0x1f439184f9120e 0x8c3a986e31862)) (q (w 0x25c428e828b09d2 0x258431a8f9b04e6 0xb2e16b8a111e0e 0x2ef41b2801b1dc9) (w 0x4a41d58adf029e 0x8478f447f80a2 0x14471a8bbd0d12 0x3d3415d888a893b))) (q (q (w 0x128e7cd8019011a 0x1ad435b878506d5 0x203c0b7857d0946 0xe9446f8bc507e2) (w 0x24ec2cc84b1093a 0xb4c23f87ef0596 0x1e2c3a68c3100a2 0x1b8c36787130eae)) (q (w 0x8c3a98a070e46 0x25c414584e909f2 0xf4416b89610c6a 0x3c1c139851d1f36) (w 0x254443489051422 0x1b4c0288c308047 0x2b9c38c80e30db2 0x8a145c1290842))))))))) (q (q (q (q (q (q (q (q (w 0x427a011c9610cd2 0xfbc75942cb8622 0x36bc47d42d393ae 0x1f4048891107e2) (w 0x9cc7cd82d705a6 0x1a445088f070252 0x258a169c2ed0046 0x10844aa83a516ce)) (q (w 0x1b6476a871904de 0x2e8c4888f170122 0xfc447d83f3055a 0x9cc7cd82d707d6) (w 0x1a445088f070252 0x3dbc18282ed0046 0x1a4446b82d30626 0x29bc29142d38046))) (q (q (w 0x2c121b5c6dd1402 0x258c29d89331c1a 0x9bc4aa836b0cd6 0x4a428e81cf1daa) (w 0x244265891086d7 0x1a4007833706d6 0x102420382ad00c2 0xb4c1f583f111f6)) (q (w 0x3c1c1398f9b05ae 0x8c34889431422 0x101c7c842d385da 0x3dbc4aa83eb1c0a) (w 0x3b5438488d704de 0x250c1398f9b0596 0x20c0e786df0aaa 0x8c34882d30f82)))) (q (q (q (w 0xb5c5088f070252 0x3c1c1398f9b1616 0x2b640e742cb9422 0x1b643a642d392c2) (w 0x2d6c57387191dca 0x10344b18809074a 0x258431a835f0cd2 0x1a4447a812907a2)) (q (w 0x2b44145436b87e6 0x23d442c83d112c2 0x4a41f982d30102 0x3c1c13983eb05ae) (w 0x8c3488f9b1422 0x258c54e8f6e8517 0x108c1d28305063a 0x1d3436c87190842))) (q (q (w 0x3b4c70a819b0516 0x20403f894306d6 0xfc416c88d705a6 0x3e6c13983eb07e6) (w 0xb5c5088f070252 0x258203fc0230d22 0x141c32840818ce2 0x3b4c01e81b08517)) (q (w 0x2741f5825d064e 0x258414584f91e9a 0xf67cd83f10576 0x258c3a683a51e65) (w 0xdac334880902e2 0x6401e8e13081a 0x16d414584f91e9a 0x235c03f87c10102))))) (q (q (q (q (w 0x8c34882d712c2 0xfc415d83eb05b2 0x3e6c5088f0704e6 0x2f5a01ec2cb007e) (w 0x2143c0407f9442 0x2c472841b188c6 0x6c403f87c085a7 0x13e47a682d31222)) (q (w 0x16d44aa828b09d2 0x385415d82d712c2 0x288401186911286 0xfc41f582d9080e) (w 0x3e6c5088f0704e6 0x19c401e82cb007e 0x28444b0840f12c2 0x341c03288fa8047))) (q (q (w 0x37f40c983f112c2 0x108201ecf9b0046 0x47446f83a3142e 0x4cc68f40658fde) (w 0x64c15d8f4d00ff 0x15044b842739f36 0x278a032c7ef00ca 0x258c08e84210dc2)) (q (w 0x19434887e711ae 0x2b8c7a64065956a 0x88457e80b3005a 0xb2e7cd81931caa) (w 0x2bec5af83c112c1 0x8c6fe8f9b0326 0x19218ecadd007a 0xb5c47d82cb04e6)))) (q (q (q (w 0xfcc0c983f11e0e 0x3e6c0118dfd16be 0x2b74508803d003e 0x258418e84f909d2) (w 0x70410d81de8597 0x284416582bb00c2 0x64c1f88b5f05b2 0xf47cd80231bfa)) (q (w 0xb2e08787a08383 0x23ec5e9806903c6 0xfc45af82d905ae 0x3e6c0118dfd0326) (w 0x7c56e8ec30a76 0x7042d68a11007a 0x101c5108f4e80d3 0x9cc7a68065015a))) (q (q (w 0x13a427c80690576 0xf400f8add063a 0x2d7c1f883f305b2 0x3c1c0118dfd0326) (w 0xb5c50889611f36 0x143406d865c8047 0x2af40a6838906ca 0x1b3c2a0811d0756)) (q (w 0x281c3c587530e26 0x1960bf8a74807b 0x1a669d844b0ca1 0x26620e0c5e11555) (w 0x15040ce42738a76 0xb5e56b8816833b 0x209218ec3070225 0x20f21b2c81b1826)))))) (q (q (q (q (q (w 0x84772436b972e 0x38d45de83fb00a2 0x1c4c2108c310e9a 0xc52010c7230dc6) (w 0x28aa1e0cc4f044a 0x17d431943ef94d6 0x20d410e87c887f7 0x208a207c091010e)) (q (w 0x35f43f0447f88c6 0x2e34419449d9f6e 0x8941dc44a3904a 0x13965068f168973) (w 0x2da15ac2b50969 0x3b92282c007001a 0x41fc46e450d86c2 0x160616b88328a2b))) (q (q (w 0x25a21aec35d1119 0x179e45188d9074a 0x187678884dd1eb1 0x401a32ece411049) (w 0x244c3ee89171f7a 0x24448946e1921e 0x100c46246e5905e 0x1e42374ca4f0ff2)) (q (w 0x39c41f846f18652 0xc0a382c19506ae 0x32842bb4725967e 0xb7430847838aea) (w 0x129c80a42dd8c12 0x6440c688448f0b 0x208e5538aac8f23 0x2cc2658dbd1621)))) (q (q (q (w 0x64c059882292a7 0xff60598acb07fa 0x28dc58180f10045 0xff61fe8791108a) (w 0x2cc64c89531089 0xe321fecc9d07fa 0x3eec48948239be2 0x227c094882a92a7)) (q (w 0x227c08e87e493a7 0x1eea4f1cc270a46 0x4d440188cf0402 0x285e7ad87c8826b) (w 0x165c2924a2b89c2 0x254434988b68b2f 0x29be8208cc2949f 0x330c53786931ed5))) (q (q (w 0x1a4c4074a6f9eaa 0x9647d34a758ff2 0x19a47d54aad84ae 0x32dc69989d29563) (w 0x14846e485230a42 0x243c6a7891693a7 0x83c5ba4ab589ba 0x15ee2bd859895a3)) (q (w 0x2a5216ac48105a9 0x2a561d4812b0246 0x2b5e75d83ff1a99 0x424a181c2810605) (w 0xab43084ad98aa2 0x118c09486bc95b7 0x228456789628d7b 0xdec0b14acf91ae))))) (q (q (q (q (w 0x1243224adf82d2 0x7ac4644049866e 0x15040bb46458ffa 0x223c0fa87ac82ef) (w 0x20cc6e4905a8ffb 0x1d945914b05905e 0x240e48188ca8ecb 0x2c2e22584470c21)) (q (w 0x2c5e1288b11857a 0xfac1f683510629 0x1c2c5f885229633 0xd440114b21940e) (w 0x11642274b3d92c2 0x1f8410287d6889f 0x7f44014b3f8f96 0x143c34d845e9683))) (q (q (w 0x1216242850a8a1f 0x220a285c5af0c21 0x39a47258cdb025a 0x634581469ba01e) (w 0x220e4658a3109f2 0x3be45a7c66911b9 0x27245b1828a96cf 0x2db627c8fdd16d3)) (q (w 0x26c04a88450f22 0x220c5b8c8c919e6 0x177c84884c2971b 0x19c484788d519fe) (w 0x223c0ee803f0b36 0x2da433a802d015a 0x2c9c46f86931156 0x1f446488d3171a)))) (q (q (q (w 0x15a424c8883119a 0x3f7c037838a8b37 0x2dc437d821b13d2 0x774447826f05ea) (w 0x184433a82ad0cd2 0xfc016867111aa 0x15dc27c8cf1108a 0x220c466807d0b36)) (q (w 0x233c29d8b4e8b37 0x280461385330b3a 0x235467f84c30e76 0x15cc24c84e90ce2) (w 0x233403e859b0aea 0x2f74636459b9106 0x29441f88af30b12 0xab41828499119e))) (q (q (w 0xbd417984c309be 0x1dc43b786c10e7e 0x19d4447826f1dde 0x26c46a8b1d0f62) (w 0x1c51880ad007e 0x16ac67f8fdd00fa 0x28c4002859b0b4e 0x183a2cdc8cd000e)) (q (w 0x1ca43278c6d05ce 0x237c34988ab0fea 0x15dc2ba8b710b12 0x183e441806100c6) (w 0x166c3078b6d1089 0x3f722cdc6731192 0xac22cdc59b0326 0x1ac435986f30002))))))) (q (q (q (q (q (q (w 0x1ca61828cca8c1f 0x2d9a441c0311691 0x223a58ec5710af2 0x2d9e3c08b4f8cea) (w 0x38cc24c8b1d09d2 0x137c3d8809d007e 0x1b7c36c873d0eae 0x166c40d807d039a)) (q (w 0x40fc46588d5119a 0x2c7644186710ce6 0x1d5c0e7851f0b31 0x130c3a087390dc6) (w 0x15dc2b984990af2 0x5b45b38b6d89d2 0x166c40d807d163a 0x19cc81f88cb119a))) (q (q (w 0x3b2258ec8830ce2 0x130c3a086e30cea 0x233403e85770932 0x2e245a74b718ce6) (w 0x2d9c2748b7102da 0x19cc466881b00fa 0x177c3768814969f 0x12045938497144e)) (q (w 0x2c5424c8571095e 0x73c0b686dd1662 0x13a428f84ff16e2 0x234c2fd863500fa) (w 0x9c46388d11192 0x233c46a88cd1036 0x40fc58e8b4f0a66 0x166c44188cb0ce6)))) (q (q (q (w 0x40fc5b380310ce2 0x166c40d807d1106 0x12063388673119a 0x2c9c821855f0219) (w 0x232446985850b12 0x7942d084ff83ca 0x208c02b850c8a3f 0x9bc27481d11c6a)) (q (w 0x62444785770252 0x1a4c24c88ab0cea 0x1b8c389873d0986 0x18d403e87530e9e) (w 0x19cc4668019118e 0x165e09485968abf 0x237c2af8675111e 0x274465903f007e))) (q (q (w 0x233c4e38f87013e 0x19cc46684810a3e 0x19c446a859b1036 0x1206003802d004e) (w 0x60e02f81831089 0x3e2428fc9c91101 0x120446484c10176 0x2ee46f8b031196)) (q (w 0x60c2cd857700c6 0x1ca4179455f8902 0x11c360803f04de 0x271c1c78753012e) (w 0x1f409487810a4e 0x2e2c558405b80b6 0x40fc02d888f0726 0x170c28e881b0902))))) (q (q (q (q (w 0x11845b3405b919e 0x2644e380979692 0x3524614858900b6 0x13a427c884500c6) (w 0x234c03e81830abe 0x16e2cd881b0902 0x1f404c87a5012d 0x13a402d859b1036)) (q (w 0x2cc204bc0630aee 0x2c9a0c1c1731ec6 0x1e947c384ff008e 0x1f5c35b87370306) (w 0x43c08c8121024e 0x232446981731e8e 0x1fec40d8843118e 0x13fe1ff8b268307))) (q (q (w 0x1e043d28f872086 0x60c4558b3b111e 0x13a404b88cb207e 0x18403185770aea) (w 0x17ec03e800d009e 0x166c40d88c911a6 0x13e02d85c30a3a 0x13c42284f90175)) (q (w 0x3f72027c59b0902 0x13c02f8845032a 0x2332027cecd0902 0x236a027c04f0ce6) (w 0x258202dc673108e 0x101c7b940979596 0x60e2038c428177 0x27222afc7fd102d)))) (q (q (q (w 0x258459e8de117ae 0xbfc78683010046 0x38ec5ba459b94b6 0x8ac628472982fe) (w 0xc44041828c8e6f 0x1fee6e58a10851b 0x201a3fec8130995 0x2a32403c95d0806)) (q (w 0x7c44194813805a 0xedc1cb48158fda 0xb961728416876f 0x70a049c0890125) (w 0xbae03b82eb0976 0x26ea20bcaed007d 0x12ee1d98541131e 0x932441ccbb1785))) (q (q (w 0x9221a9c61106a6 0x233657d857701e6 0x1fec490835307c6 0x248633a8961094a) (w 0xd4c4c7c86d0491 0x258425287fb0982 0x288c49084d90cea 0xd4e33a89611242)) (q (w 0x1dec7f889b11581 0x654813477b894a 0x3912490c611049a 0x3b5c33c858901f6) (w 0x406c141866f0836 0xae40858afb0aea 0xd4c3bd8921057a 0x19d44b087fb094a)))))) (q (q (q (q (q (w 0xd4c0ca898e86a7 0x2584252877b1242 0x3eac3fd84c10cea 0x321c3bc43538cea) (w 0x1dee12688410d32 0x248607980ef1605 0x263e00280ab2041 0x9f4159832305f9)) (q (w 0x20a40f588049447 0x9741a2480591a6 0x118403e8780868b 0xa6c07d82849053) (w 0x1a8421048d38056 0x2c9a52dc75f0e46 0x145c3054a8d88d6 0x5ec04a81da8a2f))) (q (q (w 0x2a2c15d8afe95db 0x8445764aff9b0a 0x1044209801295db 0x2d3e10f8e68963b) (w 0xa125b3c21b1b75 0x28410e83010532 0xa66003810b0656 0x33825b8c32d19bd)) (q (w 0x10e45978bfb054e 0x2aac49c42a78c56 0x13b25c6c8990fc2 0x39c5d1cc630e56) (w 0xefc2048f3c974f 0x42725d5c10b1dd6 0x1fac7758c110466 0x54408588a5210a)))) (q (q (q (w 0x874110909c977f 0x22941378bbf1062 0xcb473b4bbf8216 0x42c5df803f057a) (w 0x28b433b851d1512 0x2efe4b08fab0b5e 0x3bec6038b9f2001 0x23fc4a58d17126e)) (q (w 0xd1c2344bc39f56 0x2efc5504bc98756 0x2e5c48e4bbf8a3a 0x2f2e48a84a50a52) (w 0x2efe4b08fab177e 0x1ea47d58bc31795 0x2efe5df89610b5e 0x77c0a1818f0ea9))) (q (q (w 0x12f44b04bc383c2 0x11940eb802d0eaa 0x42c1108c811786 0x177630085dc88cb) (w 0xaf428b8df91bcd 0x24742158dd48c03 0x379c19582bd07da 0x2b044b38d792002)) (q (w 0x62c3aa4bc38c02 0x2b405387549797 0x2a74701845c97a3 0x164c10e80b9094a) (w 0x2d443a881dd2002 0x2bf45288ab914ca 0x62c00680070cc2 0xd6c0c580f103c6))))) (q (q (q (q (w 0x294222ec10b0632 0x319a22ec45d080e 0x2c0c4b04bdb8442 0x3c40f180b917d7) (w 0x348c18c8007001a 0x8741f2810b06e2 0x252c22e83df0da2 0x1e0c2528d0897db)) (q (w 0x19841a78961177e 0x8743e28bed0866 0xf7c5ed89370da2 0x23fc4a5845d07ca) (w 0xa4410e843488bb 0x42c1ac835b06e2 0x28c7bf429188ba 0x62c0f18afd126e))) (q (q (w 0x3c457e89371a56 0x11744b382910316 0x3d45f58dd48523 0x19942b9445d81f2) (w 0x323c2198cd10be6 0x11a41d5839912da 0x3bf449b82330fd6 0x3d41a3810b114a)) (q (w 0x20c43e2808301f2 0x2fac1a7866103ca 0x3e407a845d12ce 0x1d4222ec8870522) (w 0x202c3f5840b0782 0x2f6e4a581e903de 0xe345f6c26f2141 0x25b45f8c6dd13d2)))) (q (q (q (w 0x45c23483ab1e2e 0x10e25fcc10b114a 0x594249804b0542 0x2fec6eb404b82c2) (w 0x2fe43f5804b1dd6 0x11745f5891517b6 0xd1c44387c50106 0x3d400382911062)) (q (w 0x12e07580f901e2 0x11761178e4d1dd5 0x8bc22e851b0471 0x24540a88f168473) (w 0x1afc22ec11717d6 0x146e08b83890e22 0xeac4b68bf108b9 0x8e43f581170a36))) (q (q (w 0xd3c07c80eb0096 0x229444380f501e2 0xa4441883470216 0x1f404886468097) (w 0x25843f982ad1d66 0x10cc18280eb8216 0x221c08b843503ca 0xd641488831114a)) (q (w 0x42c025835b06e2 0x8e629d8cc481eb 0x249c182812901d5 0x139c4b38bbf0866) (w 0x42c452822f0f8a 0x24dc21a81511062 0x221c07a87eb1752 0xd6c1b883590522)))))))) (q (q (q (q (q (w 0x25b2075c10b0096 0xe341d5826f2142 0x293436e89e90712 0x3d608588a5022e) (w 0x8bc49b8dcb1df9 0x10d407a87eb1752 0xa444188347110e 0x12c1ad837106b2)) (q (w 0x24744b0816d0216 0x12e07581891016 0x45c52683ab1701 0x3d66e5891481d7) (w 0x2a145b5429189ba 0x4004074834f8aa6 0xa4449b8233086a 0x25845d588ff1296))) (q (q (w 0x2efc49340e9923a 0x252c1e083e88523 0x24da1acc40b0096 0x19841488def0472) (w 0x544384845d92ce 0x101c4058887055a 0x146e4b784091dd6 0x154e49b82390521)) (q (w 0x7a41f880e908b9 0x3bac5c787c50a36 0x1024800840712de 0x1b7c2aa896d0096) (w 0xd6440586d90eae 0x794119855288bb 0x146c62683148a37 0xfa4074896712de)))) (q (q (q (w 0x12c4a5845d07d6 0x202c36c875712da 0x2e3c80040e986b2 0x8bc7268eeb086a) (w 0xd660f48e52862b 0x221c1ac83150f89 0xf044ed445d81d2 0x1174405840b189e)) (q (w 0xf9a22ec10b1296 0x38021e0c40b0782 0x1bec4b385a9162a 0x9bc17a8bbf0d22) (w 0x22941b689271512 0x20c4b681c70216 0x17fc15687670f8a 0xf0440580e907e2))) (q (q (w 0xc543e2808317b6 0x221c4a588fd10c2 0x5b44b7810b114a 0x198a074c04b08ba) (w 0x25843fa81932146 0x428c09b8ab28783 0xf9e10c866303be 0x9c0be8bab1531)) (q (w 0x63c3aa90a303c2 0x20c410c8a2907ce 0x13ec21b445d81d2 0x10227dc04b07d2) (w 0x86420490011dd6 0x63c3aa845d09f6 0x86451483e702fa 0xf02020c0e91062))))) (q (q (q (w 0x32cc49340e98096 0x19ac4ac866d04de 0x42c4528563060a 0x20c6b5880b03d2) (w 0xc543e280e91062 0x259a1e0c8870082 0x400421684e7153a 0x2efc094892687cf)) (q (w 0x42c452826f14ba 0x20c404181e92142 0x24dc1f38433060a 0x1f1407483c10466) (w 0x221c6b5880b062a 0x24dc4d480410792 0xc543e283c10466 0xc3c1b0860e8083))) (q (q (w 0x3b541c6838b0616 0x27a44a4886114ba 0x2e8a074c1cf0dba 0x429459480e70a06) (w 0xeac2348677124e 0x9bc4ac866b12da 0x17ec4c68a0101d2 0x45c0e789610dba)) (w 0x1fac1e8810b114a 0x1d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,14362787926),(16,589388002770738417019819339684221330645021),(17,1917106),(30,6957173539756478022558477596229657),(31,1425454),(32,8929093429219520880754),(36,4300375974150206034262998354460817),(37,8929093429219856597106),(38,68008571363929545369591948),(39,1094503914953367616),(41,4178656755611262944001057986052230),(42,68915745429563624255717533),(45,14429978688),(50,87421711753366),(51,13892804747),(52,74962403921718345767469234),(53,132506923425997),(54,100067303481398),(55,1116998272919207993),(60,14362001441),(63,788217356300263559),(64,1917159),(73,1961808328493489187815890802082233847186467168690257444879),(75,16242040974),(93,1094480824873951386),(108,708186330525489717430808944659),(112,103375628089503363965288518),(114,34457485285851971472023562),(116,40213061840582728007976145518231543822),(117,36572035410387666330664985),(122,1090000311500554318),(123,14765605011),(125,1035928528602734689),(130,1085476923818508455),(133,1581239),(134,534854175943384603354314457224),(136,599211341913680401271933157490),(137,277330306866150144393750085666),(141,129206509101201),(143,12483739702),(151,596752388456989396940082192529),(154,1008911880117420065),(162,7158160953350030549130),(168,16241279009),(174,1080969475833340078),(187,124528251295933721028591641),(193,1094480824873951402),(194,58035339135439730027274273),(195,968336594128019479),(204,878304192523108507),(206,460550267830307604527801688089),(209,38219483530618670629929661365341126678),(215,133055672631453),(216,255041945254986797511415685137),(220,1035941176475836487),(224,36574175471421784959795225),(234,1026942225639661710),(236,5903674260600472608903),(266,15100797085),(278,9187505493130476003485),(284,106390084357094681826557981),(291,873790146729820294),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(296,792352656692724705340707766304),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(307,8412526041763293757582),(313,36574286124867380379582496),(314,1085468127255675049),(317,824256599686324359),(321,467997858884264306003884032134),(322,1035927981128999046),(323,1035927981531652239),(325,8966135548799899549850),(326,8782530966338704681682979587874833),(328,1090003613927751766),(329,16107626608),(331,1058448728514699406),(332,8486371564852415193233),(334,19647258430245742634549270),(337,8412728721337906094225),(339,72846377683817300659396768),(340,8596975459854200217740),(344,10994736881380184383498),(346,71032878224385271357874344),(353,8670987639222433071242),(354,1053937981860438154),(355,7637771797866613039238),(356,1053944579064422538),(357,61056436167810351817744416),(361,932341891634372743),(362,3166841946426044110890936057734487742502641690),(363,7084369466306188484638),(366,1058470170803470504),(369,4766930814040091064588401508540555),(370,58035413048530560072425608),(372,130302598029450),(373,507612242114560930430376452250),(383,1058448728581857422),(385,1040427732599685255),(395,19647258389713345988214801),(396,1089987120515678387),(398,2271889873847502041422045460684834),(408,869295894763405457),(410,8892357563211104788625),(416,873804443132747949),(417,106115422830749),(418,1080969475833340048),(421,11289920815357093109778),(423,8929251076100085792921),(425,1695927),(426,123709488177312),(428,10551749296388726538257),(429,1089971177462849682),(430,9150449853955188408377),(434,37222278495847171376844260680000602142),(435,842260552030011537),(436,6715331001493094449206),(437,7637861873705840361526),(438,86447125146319662665621518),(443,134702725243050),(446,1117027411990945952),(448,56523997470041351514079371),(449,1026944423521960096),(455,1008911880251703329),(456,927825095786635288),(457,74961887183172657987985472),(458,842273747041992855),(474,1008923972597653593),(475,6752323580377926148246),(476,869290946961080477),(477,188030850195478),(478,931039112868091517959456620582),(481,338961450738219135184869013297597974118514),(485,136905037275306),(503,74960522101592658541912216),(506,19647221500728248306376718),(508,7084252354570109820987),(509,1085497266058690729),(510,932350687727312960),(511,123708548259985),(514,264090190680628968118910224740688704430112),(519,7121168360166916481039),(523,93469830922286),(527,11806425149670160793647),(531,6715128301021855014966),(533,1040445325121503367),(535,74962293200719305290121384),(546,1058472370632253640),(550,14794739153262386675778),(551,616566986015747811327707029698),(562,73148314089898269675348082),(563,511841506800300719987525046715560516452374),(564,16926990841650492131713038),(566,113812943519879),(570,127007485845639),(571,963883583378350214),(572,1035941177416278150),(573,128107467563142),(575,255041945144283810672975011862),(576,8966176071297988091968),(577,2515301073221988146218706173182010),(578,16617236399591422518548664261655207942),(581,1058448728715903022),(586,896316391606640786),(589,1486246156249423882),(590,8264852999535111446559),(591,15705161806),(593,871584749322576784880501506073),(596,1544765462204956694),(598,1053957775351300234),(601,1080963971429089297),(602,8486322025807343861928),(603,129207784546474),(604,869290946961055897),(605,299615645498780756036223762457),(606,73148682898672905106964619),(607,1080969473349263407),(612,8265010643666361106462),(617,869297544030838929),(620,103366643605651),(625,1026944423119003801),(626,195611150781995882031524077590),(630,1522279351851835410),(639,8412728729036769140881),(640,8412584594056007590023),(642,927828394523099279),(643,134706483388570),(645,129207046324394),(646,282270278373169389826809610246),(647,8670996654669434552514),(650,9150593972440189042721),(651,1080993118353334442),(655,601709890642776143012215996550),(660,129207046365338),(662,968384981230633102),(663,8597218666330316988586),(674,123314123386405014953541657),(675,130307833176253),(677,123709823836373),(678,8412692696941886718105),(680,9187564042676491460815),(682,3481903),(684,132506721984685),(685,9187505488733100589209),(687,7084369466307731963937),(688,1085491218274975904),(689,1121502421899804825),(690,86744892178370621763682336),(701,8276094665860160089353458796740640),(703,122408351372412926619615298),(704,9150449851754554531870),(709,1026942224498704541),(710,1080993118353596618),(711,8412728729037172129949),(715,103366736637252748269854751),(717,68915929897004361351045262),(724,194621209395299),(726,15705309280),(727,1859799),(728,16242262243),(730,15705358563),(732,4316799350066922192914),(741,108202698242195238399959087),(744,11142342363015744405542),(745,79173159493711),(748,133056142303399),(749,1085494515534741673),(750,71637525826843542858285222),(753,2454431560583041301546289728946210),(754,133054800019598),(755,9150666030035837517881),(756,103375628089502813068115986),(757,8929070911222122463402),(763,1117024664621465800),(764,599232802117798418224710410263),(766,71032804550012162618646685),(768,1080993118353318063),(769,8855495625551522644155),(778,279794096099992167325771186190),(781,9187564032778806100141),(782,113262180835425),(783,131957301805228),(786,888878731603387024313852297264),(789,16175112368),(795,100616522227758),(802,878307490922766367),(810,9150675030637351862389),(814,8265069173412978876431),(815,1053955575053140115),(818,616567288136508743590943850657),(819,65289410557456870878118033),(842,2398324453952106733582),(845,72844938756699913473695889),(846,5801368372192018433410412634103822),(851,15772278799),(853,14351864145614343323654),(854,13892698251),(855,14499438098204019736582),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,1053965470992179231),(862,257522661221303457866307723295),(863,3514655),(864,3547439),(865,750248187656341085507639566350),(867,7121285480150742540412),(868,3481873),(869,3318037),(870,3514649),(871,3547417),(872,8412584595705744941216),(873,163425615864559321056148537350),(874,188022327369750),(875,3416349),(876,3383583),(880,41210936217151951820151936521968410656),(881,3547423),(882,8855364983772758269967),(883,14647165183078376472610),(884,102265050898493),(885,2271889873848535144671761798807592),(886,3187043),(887,788217906391629963),(888,8892357563211104788655),(889,3186987),(891,573056277536748356194017755358364885770287),(892,10551974489564368805902),(894,34154552733070276633559054),(896,2810191),(897,3186995),(898,1099011915513290899),(901,3383607),(902,1400655222267117600),(905,3547447),(906,2398346971400487747601),(907,80273610948675),(909,2398324455051618361358),(913,3547457),(914,62569069307998211073687698),(915,4624936620792319960538468557439124),(916,87971601817735),(917,3318099),(918,14942313105852063088706),(919,4464630027627306311705),(920,711649014735487006),(921,299615645461810701747874029590),(923,15100780689),(924,3383631),(926,3481935),(927,3514703),(929,3187027),(931,1035908187906162790),(933,13208413754460270772294),(934,10551929453568162258970),(936,869297543829495962),(938,1089951383434608754),(940,11437274089914821189654),(941,3514721),(942,1080944184179867760),(944,8892118859784725340299),(945,1116972981198831736),(946,596758131887771846591286796482),(948,3383655),(949,2941263),(950,130568453148416927244681254),(953,132506990485703),(955,7121235930108675588232),(956,1053922586415644778),(957,7637789809514732667014),(958,3481969),(959,2040035),(960,26297162157928485549760526),(961,1089988771125084306),(962,1026934527917006987),(963,968361341193633816),(964,1859767),(966,1896081971361808440),(967,1085496717980852429),(968,864778550032515136),(969,596756014607177867081553363110),(971,136355885326525),(972,13087760543),(973,255044967790932804961032200217),(974,3416445),(975,222109000089699),(976,61056435924611024069853206),(978,864778000343892001),(980,132506923581645),(981,106115490054193),(988,569510452266649154075951882262),(990,810742502202146832),(999,684627416971264024),(1000,824246703410593939),(1017,8929066404872709161106),(1018,1058448728715944075),(1021,13893034119),(1022,74962293200719307370725518),(1023,7600761162795520892959),(1024,1080969472007086127),(1026,1031429878388588577),(1027,1035913683047817277),(1030,1116978477548707933),(1033,13892771975),(1034,9150296712871999447073),(1041,26297162157928486757777430),(1044,60149335686491133622616095),(1051,1058452027854921882),(1052,136355885252797),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1059,12885844032),(1060,1026919683100868776),(1061,927821796849270862),(1062,1062978719843836079),(1063,15436562534),(1065,1008886590141939808),(1067,11806208973589243494429),(1069,1089992070465749194),(1071,7896026202252887867535),(1073,8633923006042299809964),(1075,70728064121712008609448042),(1077,98967590600828),(1078,1597518),(1079,927841585306451985),(1080,1089995918286594247),(1082,819742553758736438),(1083,1080987069697146934),(1084,12617969311017995788313),(1085,4612122915974116999197),(1086,11806479192865622130720),(1087,1116992773347090489),(1088,1058448728716075162),(1089,4543789635498434097596882393235481),(1090,129206509101195),(1092,869290946491195534),(1099,12618009843414642122777),(1113,8265105217604838694970),(1116,837768498281513018),(1126,7453254805987469115526),(1129,1035919732711039073),(1139,932341340871843987),(1149,8633918497494601515146),(1153,7600923336368410181665),(1156,136905372328105),(1165,7158187983745028841627),(1166,1089973924563828850),(1168,129206509035667),(1172,279794095989347741577211330592),(1175,1008905284121591904),(1183,1035926881885814886),(1193,8855473096552094556231),(1200,1982698),(1209,71946493708433412669367604883407241247),(1210,4908818546559033628816563004235798),(1211,2629919),(1212,932332544376094855),(1213,2548015),(1214,13892935819),(1215,9150621011627119288416),(1216,9150593972441799458873),(1217,6420237140058287759494),(1218,9187532514175665127513),(1219,2941215),(1220,19647110820264355939172366),(1221,7121280982050149761170),(1222,3449209),(1223,8486434621845811880075),(1224,31132238202052500856758289),(1225,3383599),(1226,544724750335511681091605094414),(1227,71032730821583759226257542),(1228,36574286124867380446691360),(1229,13893157003),(1230,2892063),(1231,3088695),(1232,36573843430029008950460454),(1233,1080950781651984414),(1234,720663361889706131),(1235,123159127916668),(1237,3481959),(1238,2629935),(1239,968376734893416593),(1240,127008023109834),(1241,968361341327909006),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,842273747377578119),(1245,11806425149669892284448),(1246,1292558934397468686),(1247,13892698183),(1248,15532703509395867631641),(1249,13892116495),(1250,932333094467477639),(1251,1008911880251637793),(1252,8965991420966902775942),(1253,1013406134097330321),(1254,7932924206644854997131),(1255,11437526296992653131814),(1256,14508844018487257410519054),(1257,846820507706706249576388157522),(1258,123709823656089),(1259,19647258394216945615552526),(1260,31131869222130632009891854),(1261,8929070911221921120426),(1262,123708548317337),(1263,932341340871843994),(1264,963850593868234838),(1265,846820506821127387566534443087),(1266,39881383643388025501506792008601681967),(1267,1085473625417785504),(1268,3449143),(1269,4464548965583463874585),(1270,86322065752122),(1271,80273610948732),(1272,11806479223652350337056),(1273,1802435),(1274,36574286156372784414244886),(1275,1445722008624758840),(1276,2629943),(1277,19647073926779507122053142),(1278,2810167),(1279,195611453197918226425913270294),(1280,3449175),(1281,2810143),(1282,26599578080260235488083990),(1283,3383639),(1284,3088727),(1285,10588822942266880737311),(1286,1292563332980850710),(1287,16107069552),(1288,1917111),(1289,9150593984536427307062),(1290,2892119),(1291,12483428368),(1292,932333094467485835),(1293,932347937941610635),(1294,932353986195079307),(1295,8633796889857892687978),(1296,8633945520192078864556),(1297,8892172917275381571719),(1298,70729023356914588026282118),(1299,14315123807345938333762),(1300,842261101920067731),(1301,102264245985359),(1302,1085496717980688557),(1303,102815008735374),(1304,7084265876919165763648),(1305,1058448728581857446),(1306,842269348257251467),(1307,932341340804694166),(1308,1085473625686343855),(1309,19647258394225192422604814),(1310,118208238706835),(1311,824246153520504977),(1312,87421711753363),(1313,8301958157414907936913),(1314,117269494144196338226946082),(1315,54408192786752015330115617),(1316,1035945575462789254),(1317,26599578080260235488075790),(1318,10551785325185745502233),(1319,1523813),(1320,103366643761311),(1321,1053928081825734717),(1322,13208413754460270542886),(1323,19647110820264355939139598),(1324,122105197422654854925770786),(1325,13023964330318157512736),(1326,14508844000472858901004302),(1327,132502963691687),(1328,1008893188419747873),(1329,1085489020795371696),(1330,115462278439071),(1331,129206173802669),(1332,132506856521949),(1333,1116994424628682904),(1334,11806208971939372072977),(1335,131956429406394),(1336,1117025214578606280),(1337,132503567728809),(1338,12483526684),(1339,1116998273120780461),(1340,616566985314505793359047762065),(1341,564565645425489045818807885974),(1342,8412683687543608795336),(1343,767579650770084912868771586086),(1344,968387732895285383),(1345,851282596570955932),(1346,133056008208589),(1347,8412728714191080464529),(1348,7651246166),(1349,8412557569709665673355),(1350,69823878811473872481214658),(1351,102816753819802),(1352,16624574905800796888285198),(1353,113813010768017),(1354,164713282704414588596787910232872816140298),(1355,13872496542762679066649),(1357,9150639008432972570679),(1359,16711041110),(1360,8053997654),(1361,7651115062),(1362,19647258394225192691040270),(1363,113810661818503),(1364,1008893738108371040),(1365,4464580488031405129753),(1366,7158174462498772697222),(1367,1008918480274292890),(1368,2039994),(1369,1089988770118361227),(1370,911198830801286066893874798640),(1371,13097638680886774136866),(1372,120960373448863),(1373,972895731106103367),(1374,13872496542762075086873),(1375,13208332681418425950255),(1376,16242229475),(1377,932333094467453063),(1378,129207784136843),(1379,8670987630975357657242),(1380,129206509420686),(1381,15772278926),(1382,129207784038539),(1383,792356587177400500631468638240),(1384,87421711753358),(1385,131955220553745),(1386,932356185352691847),(1387,1013396787845799966),(1388,616566985831280376637925425346),(1389,129207784521771),(1390,2040042),(1391,7969808679346279465096),(1392,118211057508499),(1393,1053955573241077907),(1394,279794095952431733781381193750),(1395,19647258430258388293386262),(1396,120960373448851),(1397,842269349196808334),(1398,716158662482206859),(1399,126458200187085),(1400,8929215034653381017714),(1401,120959836577951),(1402,132506990731465),(1403,8560329705973257412745),(1404,16175136817),(1405,1597594),(1406,1013416029702013078),(1407,4624869766891562727773359695814790),(1408,720663361620656174),(1409,129206710821018),(1410,7261716728910819167369514036420638),(1411,15503441950),(1412,8486213926217247629345),(1413,15772180650),(1414,963870386419859479),(1415,15101239507),(1416,129205704024239),(1417,133605092835482),(1418,3449191),(1419,96722736381154319414001696),(1420,73450656126184428645122202),(1421,864770300876283968),(1422,8412584596254762442899),(1423,118208171499662),(1424,1022573837773095336522956595222),(1425,8412728726839155589314),(1426,9187505493132019597506),(1427,1026944424931295426),(1428,13872496542762007986201),(1429,932356186829086879),(1430,151046518514938761147261861910),(1431,106115020226720),(1432,23879015370781403396653070),(1433,74960522106096258303393944),(1434,58035339139943329654644769),(1435,123709823656095),(1436,9150598488137598763160),(1437,1094477526070542490),(1438,15705006261),(1439,8265006121922442043416),(1440,8264843959344669401113),(1441,8486186851289478258712),(1442,1013397337668722827),(1443,1013412731167121555),(1444,15772278982),(1445,12986944727638752886809),(1446,1085496166949920910),(1447,1013406134097363089),(1448,14094540954),(1449,123617277192009961460531234),(1450,123709823656081),(1451,8634067133876638679234),(1452,16926990841650492131688462),(1453,11806479192865420607517),(1454,36574286084320138514333728),(1455,103366643826847),(1456,8670992143371883397274),(1457,8670992147220174094495),(1458,1085497268072095913),(1459,1013410532143874201),(1460,4929207428981583750477567457575046),(1461,8412728726838417309849),(1462,3123731265627177701018483080552462),(1463,10551974491763392094230),(1464,58337533782434624246857745),(1465,711654513233231905),(1466,87971601817742),(1467,129207784300683),(1468,8928940284290255675506),(1469,26599578080273431238426646),(1470,133604220297363),(1471,1396214294534086678),(1473,16926990841650492131721238),(1474,26599578134303431016497166),(1475,87971601760395),(1476,26599578080272879938953242),(1477,8966176068551893532811),(1478,614085966046746482738434072614),(1480,927843788423290895),(1481,102816485294234),(1482,806232304901111955),(1483,13893189767),(1484,1090000317541171405),(1485,869297544769020057),(1486,123709555220639),(1487,132504104542368),(1488,932332544376094859),(1490,3514711),(1491,526983834202955827),(1494,932332544577454225),(1495,11437508310082001494038),(1496,15101296673),(1497,15101239456),(1498,131956831871073),(1499,819754099772031030),(1500,8634004052691838460042),(1501,129206710657163),(1502,11437373169657520209951),(1503,1090003615404793970),(1504,36573843362462369485094944),(1505,73148867582292473509437554),(1506,869297544366366874),(1507,869297544366383261),(1508,54103894787536067051593742),(1509,73146911885126194607210610),(1510,8117288055794293702795),(1511,106114483200145),(1512,8929012349031186292850),(1513,1053937981860438159),(1514,299615645461891771489036132384),(1515,792729753027223687),(1516,1058449279075868826),(1518,132506923172013),(1519,8671005661869159080130),(1520,1080993118353481932),(1521,12618009843415447429145),(1522,7158129430352400441490),(1523,2434166482744992868098160277864488),(1524,36573216146123571549315086),(1525,133055001518234),(1526,9187568482493034520615),(1527,968361891486376071),(1529,7626953570371634206016490371997718),(1530,4381495706021261461097490666356870),(1531,87971601694743),(1533,1085473625619144864),(1536,931039717331005828323848421448),(1537,11806353092076122865689),(1538,1085497267870949576),(1539,1085473625686147217),(1540,2908499),(1541,132506721984657),(1542,130305953980587),(1543,72846488553454368816849040),(1544,1085473625417654417),(1546,102815075917974),(1547,129207381745803),(1549,87421443268750),(1550,215421214094086426220741001247),(1551,63475173277808086433841299),(1552,8486322025257252274310),(1554,15101075613),(1555,12618036865563303231567),(1556,1026931779137937562),(1557,1058470171139063982),(1558,129207784562827),(1559,127007486197961),(1560,10551929453568162258958),(1562,990891984317841462),(1563,1117015867454570701),(1564,896312544523829383),(1565,1013412731167154318),(1566,869298093987979421),(1567,1094477525197996179),(1572,869291496448450713),(1573,106114214731921),(1574,869298094323531929),(1575,106115020071065),(1576,15100805277),(1577,869295895300268189),(1578,7121294492848293650486),(1579,109413622153383),(1580,7637771781922016583734),(1581,869295894964723857),(1582,1040428282691272873),(1583,103366643761299),(1584,869296444452053046),(1586,8486213928416270622745),(1587,7158183480144327598234),(1588,132506923163821),(1589,1950152650117210126),(1590,864795044317855900),(1592,873796744135131270),(1593,131956429406352),(1595,8929066404873044705419),(1596,7158124910807975280774),(1597,113812541137055),(1598,73147133372170714242826386),(1599,131957301944492),(1600,968376734960574611),(1601,87421711687819),(1602,87971601719435),(1603,129207784562858),(1604,8855274904080005603375),(1605,11031603344631304355874),(1608,129757943210096),(1610,8855495625550381531290),(1611,8855446041971129401478),(1612,116009148244110),(1615,963870386017198219),(1617,8486511180284925698087),(1618,1049465171377447046),(1619,1035947225669755014),(1620,16241868914),(1621,93469629595694),(1622,927847083938684992),(1623,1080987069697228864),(1624,927828394320977935),(1626,255042247670909129261354000398),(1628,7563957791726800871560),(1630,1080987069696950302),(1631,129207717437594),(1632,1080990369440186470),(1633,15033909344),(1634,12987070831177165439005),(1638,26296202859679909463449614),(1639,7600923336362504347663),(1640,1089970077414260850),(1641,8412584591307564245127),(1642,132506721837201),(1643,102816283967647),(1644,788217906391597191),(1645,788217906391621767),(1646,87971601784979),(1648,8412526042313250930856),(1649,102264245854287),(1650,113262181089377),(1652,7158183480145401471146),(1654,810742502202261534),(1655,864790096045736000),(1659,7158151948349799022735),(1660,1008919579114733632),(1661,6973693518111768363158),(1662,111063292403859),(1664,102816753819818),(1665,8375664084311025746090),(1666,87421443252359),(1667,968376735967305887),(1668,1089984367172526097),(1670,8265069166819131080838),(1671,1013397337601654926),(1672,8855364977177836732550),(1673,69520060742900351029821599),(1674,968361891486474387),(1675,8412728725738905682080),(1676,58034896418080613427060769),(1677,1080977173152276544),(1678,106114751733806),(1680,968370137823658119),(1681,73146948904731627220058258),(1682,510083890325488161882828259462),(1683,4178656753193337445729113929236614),(1685,1089950282312196193),(1690,972877585808359478),(1692,1058470170803527855),(1694,596758131740044754020080148640),(1695,1053955569616691217),(1697,9003105606939358675099),(1698,96768768532615),(1699,1085496717980590253),(1701,932325396946477086),(1705,123709555220625),(1706,5801279225698446291890249360736270),(1709,120960373448861),(1710,12483543070),(1711,72846525446946367144100034),(1712,123709555220633),(1713,9150422813659485626426),(1714,9150548930945954291766),(1715,74959009283906837427200087),(1716,132504104575136),(1718,1117015863091470423),(1719,716156463526002742),(1720,1058472364591472711),(1721,1117015867252736089),(1722,824246703410520199),(1723,8929233021562488823895),(1724,8671010152272834715817),(1725,16643981427),(1727,127004197142558),(1728,532372856252041408883350126726),(1729,846779546430816403),(1731,14094123101),(1732,1094503367077175502),(1733,1103511113872875695),(1734,8892199938323725557814),(1735,7121262966551994310710),(1736,68917073748269213271957657),(1738,7600878300365559554063),(1740,123709823377553),(1741,1008892086759727135),(1742,752189109372567687),(1743,113259362353249),(1744,106115422896285),(1745,8670978634773165211802),(1746,133605428486346),(1747,96768768458791),(1748,1035907085978312783),(1749,1035941172315086919),(1750,824246703410618515),(1752,7084252339176946802713),(1754,871584748658485019619367772192),(1755,1035951073422876774),(1756,1117019159747502185),(1757,824246703410593945),(1759,1080993118353195178),(1760,9150639029324163661929),(1762,8412584591307564245134),(1763,1116991675178483832),(1764,8486430102296889712670),(1765,15772278919),(1766,1058442681200779430),(1767,68915893012529460567990440),(1768,1089988767366824061),(1769,72846193301954303540723881),(1770,1089984369185931377),(1772,113259362353265),(1773,124806650757288),(1775,8412557571359201657000),(1777,9187505493132220924098),(1778,8670843516337842946223),(1780,123615100178952994481725446),(1781,120959836577949),(1782,7121285482350571135129),(1785,1085463728873414798),(1786,8412557571358597644445),(1787,8670811983992216232071),(1789,10335526995),(1790,15704768542),(1791,80273610948723),(1793,132506654736553),(1794,132506654875817),(1795,1040437628540108969),(1796,7158178970498392998043),(1797,1008889889078911009),(1799,19647258430254539801411598),(1800,9150593984536695742522),(1801,1053941280395296874),(1802,1026919682631098536),(1803,927840490828922958),(1804,8486430115490425069607),(1806,58034306050206611356115008),(1807,8634004066435935133834),(1808,8929151952371149299727),(1810,963853886832238615),(1812,963870386016215063),(1813,1008893188151312417),(1814,15704653840),(1815,9150620988537844391975),(1816,12322780866295170981919),(1817,100949106358957323512569887),(1818,11437373169657520111647),(1819,869298093987979409),(1822,11806425149670160719904),(1823,7932973744041330139274),(1825,23878056036510077672480790),(1827,2398328957001978265617),(1828,869298093920878737),(1829,1085463728873529489),(1830,869297544030847121),(1831,123708548309145),(1834,1013416029702013070),(1838,6826056503580221866120),(1839,747805852612901954708832616486),(1841,720663362091032723),(1842,129206509232273),(1843,133605428256915),(1844,788217906391629969),(1845,129207381909651),(1846,8412728714190879137937),(1847,873804443132616861),(1850,1085496716705767594),(1851,8892366571509669814442),(1853,132506923409578),(1854,106113543676046),(1856,129206509232287),(1857,1292624905967648790),(1859,8412728719690920632473),(1866,68917073743771113484451993),(1868,8412728728487684751513),(1869,15237276345301798739990),(1870,123709823361177),(1871,9187577559522083152025),(1873,14362820694),(1874,7158178974346951868550),(1875,9187505493131147100320),(1876,9187505493130475733149),(1877,14757953769650516557876),(1880,873801694353555615),(1882,8671019179814866772102),(1885,123709823328401),(1886,7637740263871517638790),(1888,11142189240628413808657),(1889,16644915320),(1890,11806461178467179749408),(1891,37783396393906147640672288),(1893,96718529974000387191210001),(1895,810742502202245148),(1897,7084391996402779259034),(1898,14206428078128464511811598),(1900,1917043),(1902,14508844000472858901004305),(1905,129205167022126),(1906,282270278373146871828672757766),(1907,7158129427602614665262),(1908,26296202859679909463449626),(1910,927827290380312637),(1911,108202661326189092844003375),(1912,136905372278929),(1913,842268248410013742),(1914,71031476294353117611524250),(1916,12987052816778924843040),(1917,1089950282312065103),(1918,1089984369185931361),(1919,1008911879848984609),(1920,1049465170840576134),(1921,9150512868060786516039),(1922,10604142622),(1923,15704965174),(1924,128655746375744),(1925,26296534923593984359268377),(1928,113258020085857),(1929,10201489432),(1930,1090000317608280269),(1931,10551893420373096783894),(1932,86441406191725022686732313),(1933,16241590296),(1934,98967590600819),(1936,23878683284360327426474001),(1937,9150404794861318774800),(1938,1117024657037074511),(1939,299601136580997818180438376462),(1940,960678044181284148693590147138),(1942,15033327712),(1944,120960708993171),(1946,299610809352780439751368302624),(1949,11843201539279130247199),(1952,240186664156269352916145717279),(1957,927844337978490958),(1958,128652659474566),(1961,16107651184),(1962,13825949774),(1966,1597626),(1970,1053956123936522411),(1971,702640713217089569),(1972,1090003065044353121),(1974,121509927673998),(1975,16108044400),(1976,113643491624268673533354039),(1979,9150512907648506642489),(1980,9150548933144977547322),(1981,1080977172749623354),(1982,1080962878159519856),(1983,1089984367172657249),(1984,7600716159789227188321),(1985,93698687838172068329078806),(1986,129207784398987),(1987,1008911880251736097),(1989,57128054056024804384047118),(1991,6862891410292029530143),(1993,128655343992862),(1994,7600896314764337471503),(1995,16644522104),(1996,15704998013),(1997,1917114),(1998,1008893188419584033),(1999,128655344189494),(2001,128657894359136),(2003,102266662387880),(2004,1982523),(2005,1982650),(2006,79173159624783),(2007,8892344060109743456401),(2008,1058457524204880006),(2010,711652310518341665),(2011,711654513232846881),(2012,8966198612939584725146),(2015,8670811988390934077609),(2016,869295894494961809),(2018,1116976278793887833),(2019,8855495607955443761286),(2020,133052987965608),(2021,927827291655610446),(2022,963853891463290969),(2024,128653062021144),(2026,1121502421430018193),(2027,8265069192108837552161),(2028,8855446074956612452486),(2030,12886425664),(2032,927842136874475591),(2033,13825368142),(2035,1085473625686122641),(2036,255042247670909137507758366745),(2037,15772278855),(2038,14362239062),(2039,711654511353274393),(2040,1058470170803527819),(2041,86441406191734919298015257),(2042,12483493912),(2043,1523895),(2044,100616052662419),(2045,869290946692645017),(2047,1058448727910498350),(2048,8929093430319905046642),(2049,9150454359204419666040),(2050,918831641232777354),(2052,326709291443578763060133405436107263696928),(2054,842260551761551505),(2056,1080993118353481875),(2057,129206508986507),(2059,61661120461090940959932552),(2061,58639839069354975732777094),(2063,8855279415932480438384),(2065,614076597019353569527541760152),(2066,56825306493165181198278796),(2068,8670811988390866796691),(2071,8486367051903113371681),(2072,58034269170230913495998497),(2073,8670987616130876784779),(2074,8265069192107898028065),(2076,8634085111984552419361),(2077,581900129672843494267743715462),(2078,8634085138376321482785),(2079,8486466157489234174016),(2081,864778000343957537),(2082,864776898683871263),(2083,8634085138375918829601),(2084,1504313881274138638),(2086,67705232969259177191153689),(2087,11437526317883373985814),(2088,123709554925713),(2089,7121217917909726273660),(2090,44131105699797614385815567),(2091,1085463728604979342),(2092,16926990787607296603275286),(2094,96723215973969593341706272),(2095,1121502421430042769),(2097,8486322008206566809616),(2098,73450656103665879947215002),(2099,601709588411321238805166506118),(2101,48060594291948071934803992),(2102,86441110935733452277014553),(2104,7158178969948368552070),(2106,8855473083357954695207),(2107,8670866033785418596487),(2108,123709554942097),(2109,195611453197918226425913270297),(2110,8929057396574412693618),(2112,8264961087019841667105),(2113,255039526444008785631066185753),(2114,299605367821352953635194265625),(2116,96768432914478),(2123,255039526407083772286255489046),(2124,10551893412126692392977),(2125,1089994262777307215),(2127,14508844018487257410486289),(2128,136905438937190),(2129,8928940288138948984946),(2130,12618117929806504124441),(2131,10551893420373029634070),(2134,505132735110898818910633672840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5449080490171 0x77c8008585005a 0x64c5af8b3703ba 0x25845e383ef0fea) (w 0x2ce4025810b11fe 0x20c402084650442 0xc3e020888701d2 0xe2418580db0b71)) (q (w 0x1b3c38982f1029a 0x160c3af89990d82 0x25bc1568289198a 0x2d7c40583f12002) (w 0x24dc2a48bc70326 0x22944b683ab061e 0x1fac02583d10216 0x221c02080e91062))) (q (q (w 0x139c7e087c48513 0x20c45af9001078e 0x2a14592430f81d2 0xc3c49b8465173a) (w 0x12c47f894b0512 0x1044b380e91062 0x8746954289910e 0x249c2328937182a)) (q (w 0x20c4144810f023a 0x1fac08588a501d2 0x54444389670082 0x2b2c10e8e2081d3) (w 0x1f44b0819303be 0x25a144c0e9110e 0x20c4048891500fa 0x25e44380e90512)))) (q (q (q (w 0xa42074c40b1fcd 0x18145b242899aee 0x256453283f12002 0x118c274819316be) (w 0x3c6444b8be31062 0x1d5c49386e3140e 0x16644b08bbf0ebe 0x25ba187c10b114a)) (q (w 0x24dc144830f0b06 0x1040a880970fd6 0x122144c8870096 0x16845d990010b0e) (w 0xa2411a8bfb180e 0x25c47f80e91016 0xc5619c8dd2861f 0x18bc3188d5f12b1))) (q (q (w 0x427c76a830504de 0x218c41882ad022e 0xc548008b5f07d2 0x12c08588a5110e) (w 0x161c04b80410fd6 0xf062c2894b11fe 0xf04199861b07dd 0x12c08588ff0b0a)) (q (w 0x2e9a199c0970082 0x42945de83c18cb2 0x19ac4b683ab1652 0xa444ca896f12b2) (w 0x1b744c689e91402 0x2cdc41881172132 0x1fac08588a50666 0x1f140208151012e))))) (q (q (q (q (w 0x221c48a830f1c42 0x25840358da28083 0x36844058289122a 0x1112148c0970096) (w 0x23ec29485ef0bea 0xa44020897d0c62 0xfc41f590010672 0x10204bc0970096)) (q (w 0x25c4b0891d1b96 0x10414480f48083 0x202c04b891d12c2 0x3342020c04b1b42) (w 0x33743aa404b86be 0x1060208faa812f 0x286207ac9dd0705 0x33743aa82898322))) (q (q (w 0x19dc4934291938a 0xcce4b6853b061f 0xd7e2528dcb15e1 0x25ba1c1cec712dd) (w 0x26644f583e78d42 0x82c1d985490706 0xe0e02088db0fd6 0xfbe0c4821118cd)) (q (w 0x20c408b80930df1 0x202c33788a507de 0x23f4430896f10f6 0x82c44388ff1292) (w 0x236c60183f31562 0x19bc45240938082 0x236c04983ef8746 0x1c8c37186cf0082)))) (q (q (q (w 0x236c10585990ebe 0x35dc54f40938082 0x25b43f585950126 0xd7c48a40938706) (w 0x2f8c08e84a8885b 0x20c455c84e91542 0x82c4438bed20f6 0x10446d83a30af2)) (q (w 0x15e460b842d12da 0x19bc4528ab112c2 0x1fac1c1896d0126 0x9bc23889588127) (w 0x1f444b82f3124e 0x281c5a48acb08c2 0xe8c53687191326 0x24544b08353114a))) (q (q (w 0x1f1418887eb0416 0x221c02088db0126 0x1312049c0931df6 0x25b21c1c46b0bba) (w 0x1fac1f7c3b307de 0xd7a216c04111b6 0x9bc4428959151a 0x1f434a82f31062)) (q (w 0xd4c5658b49114a 0x24c49b88ff1296 0x29b438c89930622 0x236c3f58207085a) (w 0x11163e288870082 0x148c34585030dd5 0x249c2a08abd023a 0x2564335867712da)))))) (q (q (q (q (q (w 0x252447e826b04de 0x1c744c68719140e 0x10446d820714da 0x184222ec7c5110e) (w 0x1e244ac84632092 0x117445286791546 0x136c17882f3055a 0x24546ea8e2109aa)) (q (w 0x1c644c98739088a 0xc44103842d14da 0x10446d88870f8a 0x35d46e8442d8fd6) (w 0x20c410f896f1ff2 0xe1433d8aa31fe6 0x1fac02088db110e 0x11160498937085a))) (q (q (w 0x87c7d581930809 0x1114452906d1062 0x23fc21287190db2 0x24dc3f5804111b6) (w 0x1176443842d0126 0x249a151c21f0545 0x295c45281190cf6 0x16840ea807d0d2a)) (q (w 0x20c446d81510b46 0x18c20eac94b0546 0x2d2459380c7091a 0x24dc4a588ff1596) (w 0xa8e1af842d0126 0x117448a901303aa 0x10b402087eb02a2 0xa8a0eac093126e)))) (q (q (q (w 0x23fc2b0842d2026 0x7541828093126e 0x24dc47f85608547 0x41b4452445d8126) (w 0x2d6c38c86d9088a 0x87c11588311016 0x25bc151891508ba 0x54444381d5060a)) (q (w 0x236c3f58093126e 0x249a0eac42d0082 0x1b647f98f17030e 0x7544b389bb0e32) (w 0x236c3f58151110e 0x2fbc3aa41878082 0x3eaa151cc85147a 0x6347fc88a5080a))) (q (q (w 0x544443831311fe 0x405a202c04111b6 0x1d545ba81e10052 0xa8c5cc840516f2) (w 0x61c418821f190a 0x24dc0ea8967085a 0x1a5441840298126 0x2b2c4528a9300fa)) (q (w 0xa448a8353094a 0x221c0ea89670626 0x10b402088db0fd6 0x10446d87eb07de) (w 0xd3c2ce402992c2 0x24e014894b11fe 0x93c1688039017d 0x1abc37a86c50562))))) (q (q (q (q (w 0x3740b886c90006 0xc5c51d871f004a 0x100c21189d7154a 0x24c593847d12de) (w 0x1f14041831107ea 0x86c118880b1062 0x23f443080f509c6 0x236c44388ff1296)) (q (w 0x17ec014814b0082 0x426c012c15112c2 0x24e3c089268073 0x11845f584f709d2) (w 0x404c03e891d0eaa 0x5445658dcb1692 0x24541a988a512c2 0x17e45b740bf8072))) (q (q (w 0xe94199807d0aca 0x5cc4b68ac10c2a 0x221c4608ab11856 0x236c0128151126e) (w 0xd4c45289610082 0xe605f8039122a 0x114c5a488710c05 0x23fc4a584a50bfa)) (q (w 0x202c7bf8fab12c2 0x188401289370072 0x2fe0db816a8073 0x199c060858b037d) (w 0x61e111810302c6 0xc4039812f19a1 0x32e406980d508be 0x88c47f894b0076)))) (q (q (q (w 0x3be42bc835e8063 0x4be012893702a2 0xe940dbc6791149 0x4bc3af8723084a) (w 0x249c02088db02a2 0x7564b690130cee 0x33341398fa90b71 0x7544938307061a)) (q (w 0x54449b88871362 0x2b2c03e84a50cfe 0x22941d2835f0af2 0x35c02088db06a6) (w 0x948098dcb0eaa 0x61c55740d792c2 0xb0c3c7891d0a1e 0x1d5449080d71582))) (q (q (w 0x404c56584a51b96 0xa401288ff1296 0x35e01c896712c2 0x9bc49381291da9) (w 0x3ec2bb88a509ee 0x24dc4438007032a 0xab44ac802502a2 0x61e4b08ac10c22)) (q (w 0x5a456f907d0061 0x1e0c28882230a9a 0x252c2bb8aaf0aea 0xa401d802511fe) (w 0x108434085988063 0x1e7438c87570d52 0x1b6c36c85830806 0x5b40c481cd1016))))))) (q (q (q (q (q (q (w 0x184c0c387550062 0x24dc7f886110c12 0x10446d802502a2 0x221c06b89150122) (w 0x259c4b08ac10f52 0xc67d5896f0072 0x11842318a7b124d 0x252c0b6856f1662)) (q (w 0x244014815111fe 0x2b043d48959110e 0x126401c896712c2 0xbd437b86fa830f) (w 0x1fcc24b82ad0bbe 0x19ec53e83a504de 0x236c44385311546 0x252c2a6851d0082))) (q (q (w 0x1fca0eac8ff0052 0x11bc33d8c05181a 0x1d544ac894b03aa 0x38cc3808c2683ab) (w 0x244231853b16da 0x13442f185c6849f 0x1bb42bd85a90a86 0xc1c1868a450d72)) (q (w 0x1c8c4b9875713e2 0x218426187410e72 0x54449b894911fa 0x17ec02088db004a) (w 0xa8e443809112c2 0x29f427b804703a9 0xa8a0eac0291296 0x14c423084c30ed6)))) (q (q (q (w 0x93c493854d03aa 0xc424c84ab030e 0x252c4b78fab1f52 0x940a8893711fe) (w 0x245404885fb0052 0x1ea44ac888701ae 0xe44b389611582 0x118c29d85248063)) (q (w 0x4c47c28754830f 0x3eac0c389270276 0x43c78b86dd1402 0xa44ac8ac10062) (w 0x25840128151126e 0xc644380d7122a 0xd8c18381130d0d 0x2d64210842507ce))) (q (q (w 0x24401c8861074a 0x1b744c680310b86 0x3c5c36c84d70e32 0x35c48a8937110e) (w 0x10446d802502a2 0x2a2206bc031036e 0x35c33c88a50252 0x120a018c0310b86)) (q (w 0x252447e85830afa 0x108a06bc9610bf6 0x16642018b5b05aa 0x1b5c38c875701ae) (w 0x73440586db0db2 0x23f4430816d0312 0x940a889371292 0x25bc1e8804111b6))))) (q (q (q (q (w 0x35e018896d1562 0x1cb474f804b14b1 0x100c27e85191476 0x23f4430880b0b26) (w 0x940a888871292 0x156c4b7804111b6 0x12e47f894b0052 0x162c53c80470785)) (q (w 0x9bc516804b0446 0x156c33589591582 0x135c06b857316a2 0x23fc4a5809109a2) (w 0x22940e38937110e 0x944b08ab10cde 0x259c018896d0052 0x24745f540398072))) (q (q (w 0x258401c89151b96 0xe6018896d1562 0x1d5423084f70125 0x2b2c6e58b4900fa) (w 0x19bc45281512026 0x13a4018896d12c2 0x118c850404b8072 0x22940a88aa10f02)) (q (w 0x13a4018896d0cde 0x12c48a80910072 0x30a45574031910e 0x2b042e785d90706) (w 0x39ec308860d00ce 0x372c5a48983016a 0x259c77e8acb094a 0x9449b894b09ce)))) (q (q (q (w 0x258401887c5038e 0x320c85181108063 0x20c40148d05042e 0x321404b40398062) (w 0x20c401482171a0a 0x2a4684404b8062 0x7740ef87c52146 0x202c0be820f0072)) (q (w 0x24dc1fb84031182 0xa4012804111b6 0x1e0a01cc0311062 0x337409b90a300c6) (w 0x83c0328ad102fe 0x24e01888310052 0x113c493812f12d9 0x1d545818aaf09ee))) (q (q (w 0x12945658dcb03a6 0x3bf44b388850522 0x1c843ad896109ce 0x12c3e283110846) (w 0x54444388ff1296 0x20c4014804111b6 0x24dc04980390062 0x2f9a012c96f004a)) (q (w 0xa614a84870d06 0x1bba018c5d71581 0x25d47df403982f6 0xfcc171810b052e) (w 0x252c5ec88810fe6 0x9415d800d021e 0x137419789668083 0xb44da404b9dfa)))))) (q (q (q (q (q (w 0x3bc44040938066 0x24c47f875518e2 0x1044184097804a 0x24c47f894b15fe) (w 0x26d2020c097004a 0x10402f8ac50062 0x25840a88025012e 0x1061d5838a8063)) (q (w 0x133204bc5d71a8d 0x21e206bc301020a 0xc1470441058a82 0x73436c87190846) (w 0xa5c03e81d31062 0x97412d8415057a 0x5b40f2802511fe 0x44646d81a507e6))) (q (q (w 0xcbc11d8e99046d 0x34e425b8e090ada 0x23fc4a58ac10c02 0x4be01282bd034a) (w 0xde41bf834f02cd 0x3344013823b046e 0xa0416f89b51bee 0x252c48e8e090126)) (q (w 0xaf408881a511fe 0x4460c9812f004a 0x402097c0a50bc9 0x3a0c0e740db81b6) (w 0x220403e82fd068e 0x4a44b0859b057a 0x25845ec8faa8203 0xc841938cd0826f)))) (q (q (q (w 0x21f446041a5804a 0x54401288ff04a2 0x8947fd41b7874a 0x9f413f80fa83ab) (w 0x2d2423d86308447 0x12940128bbf15aa 0x2f0c012423b92c2 0x9403e869c849f)) (q (w 0x93c0978d2a84a3 0x2584012823b12ce 0x297c519412f9ed2 0x252c7d58de51b9e) (w 0x4bc012896111fe 0xd4c18c8b02825f 0xe94386423b92c2 0x88c1a388a5139e))) (q (q (w 0xfcc17e888104d2 0x23fc6f282bd1c12 0x3eac012896102a2 0x236c28e8a9f12da) (w 0x404418412f825e 0x40a44528efd0142 0xbc1b9823b0eaa 0x2acc70482fd07e2)) (q (w 0x3eac6f282ff057a 0x23fc4a5812f124e 0x406012896102a2 0x404260804b0049) (w 0x22041b9823a8097 0x34e4560842b123a 0xaf40258915094a 0x2b4a097c02512c2))))) (q (q (q (q (w 0x1bc44ed87c50ff6 0xfa4080894b034a 0xaf40978bd9123a 0x3bf2080c02512c2) (w 0xe341348df70e4a 0x4a43a686dd13d2 0x23fc080834d114a 0x24740b68c5f02a2)) (q (w 0x294441883e9068e 0x25840978bd9057a 0x2c42674101804a 0x24520d2c4a508e6) (w 0x40449381a50096 0x940978bd9123a 0xbf2025cca912c2 0xa046fb4101812e))) (q (q (w 0xdb44e58dd4825f 0x1c6403e86d904a2 0x25b42eb81b7136a 0xc3c02589370cd6) (w 0x18044b7803112ce 0x3eac0128bc311b6 0x1faa0d2c679114a 0x2f446878389023a)) (q (w 0x3ba438c88310e16 0xd1c46d83a5084a 0x317c182832d02da 0x23fc6f28bd907d2) (w 0xc4025893702a2 0x2f2a111c025057a 0x20c451a81e1015a 0x940b681110e9a)))) (q (q (q (w 0x402018c03102a2 0x22045c98cd10de2 0x6dc38c86d90062 0x88c800896f11b6) (w 0x19e42ed896d114a 0x944a582bd0cd6 0x258465481a5061e 0x943008faa8063)) (q (w 0x2584080c0311582 0xcb418a84b482a3 0x3bd20d2c45508a6 0x69c5ec41b78ada) (w 0x19f20d3c1b70366 0x16742a781b78aba 0x34e451681a5034e 0x252c0a88fab057a))) (q (q (w 0x2b04025893711fe 0x944b083850062 0x168c68b81b682a3 0x12c49b88ff1296) (w 0x54422983850062 0x117c2a5867c82a3 0x19fc59381010f52 0x12c49b88ff1296)) (q (w 0x25841c280311582 0x12dc6f1410182a2 0x252c5588b27057a 0x25840188ac111fe) (w 0x4044b68151004a 0x14ba080c04b126e 0x4442d041518c4e 0x377c1f488810ada)))))))) (q (q (q (q (q (q (q (w 0xaf4300861904ea 0x25847d5884d1a72 0x12c49b80251296 0x229408580311582) (w 0x19cc78d40258202 0x12e7e887ee8063 0x92080c67312c1 0x34543e741118ce2)) (q (w 0x2bb20d2cc8317de 0x36b483541a7993e 0x19a401241b79aea 0x2cfc0bf8bac8447) (w 0x382c3f08fb5083a 0x9465dc87ce849f 0x9440128b691fe9 0x1fbc12787db0d1e))) (q (q (w 0x69c39487cf01e6 0x7940ee8e0b036e 0x2cfc3f08fb502fe 0x3ed459f81a5083a) (w 0x1f840f2841d1c16 0x69e3398024834b 0x6de3d680851129 0x1b7415689e91f05)) (q (w 0x93e13781cf1daa 0x24c449a85e11719 0x228a128c9391946 0x1e0a13fc7e9023a) (w 0xbca140c19319fa 0x27a41358e35051e 0x9ae36f85550dba 0x395464f802d0171)))) (q (q (q (w 0xc2147c10b15fa 0xa565868291822e 0x316a151c6430445 0xa4471242d1867a) (w 0xa9e15386308523 0x288216ac1910ddd 0xc942038ddb0c02 0x3db44ef42e3863e)) (q (w 0x138470b85a10166 0x2d7a180cf7d0f7a 0x10d4180830f86e2 0xc9418f832b05c6) (w 0x101c187843485c7 0x10a43cc8eb08603 0x3cc1458fc8861f 0x26c6ed814718e2))) (q (q (w 0x7740ef8b45066e 0x42c0c9828f15f6 0xb8c18084350812 0x4262171c30f0296) (w 0x27244b04301941a 0xc3e00680070046 0x237a18acc3f0049 0x79454343339e12)) (q (w 0xd3682187a5100a 0x2a1a1afc7ff1195 0x1e9440281e5103e 0x2a1a1b1d0431f0e) (w 0x20140f283630c8a 0xd8e7c390430f4a 0x16b47b784dd093d 0xdc6348895486db))))) (q (q (q (q (w 0x1f5a1b9c909007d 0x7c43d14383834a 0x7d43e643c38f4e 0xa9a1e1c3c3040e) (w 0x8fc54842a7865a 0x257a121c2410486 0xc8c6e643e79b82 0xfd61108c7287df)) (q (w 0x238a1fbd0551095 0x1db2202c81f0122 0x13d401244098e26 0x10a633a8024882b) (w 0x921a8c3510049 0x16ac012442d8ca2 0x11764e48024888b 0x92232c6350b61))) (q (q (w 0x192401244718c9e 0x120e325802488f7 0x921adc63506b5 0x13e4012448789e2) (w 0x136e3268024892f 0x92278c6350cf9 0x2c4c012435786ae 0x13e631a8ac089eb)) (q (w 0x216a27dcb8b0049 0x2df401245118c6a 0x147631a8b988a37 0x31da2a1c63518f9) (w 0x350c012454b8c6a 0x159631a8d228aa7 0x19922bec6350ca9 0x399c01245ab8c6a)))) (q (q (q (w 0x16e631a89da8b63 0x922e7c6351f55 0x18d478a45d99f72 0x179631a8ab28bbb) (w 0x922f7c6351ba1 0x369401245f59b12 0x17f683280248bf3 0x6ba2ffd0670049)) (q (w 0x2cec01241af8c6a 0x17ae31a85ea8c1b 0x92034c0690049 0x18d425e45078a0e) (w 0x183e31a87f2897b 0x1e0a145c28b0049 0x2c6401246138c6a 0x186638280248c2b))) (q (q (w 0x9205dc0bb0049 0x13c01241838306 0xd3e31a834e809f 0xc6228fc51f0049) (w 0x18d45f543198c6a 0x9624080248c37 0x8ea09bc635026d 0x18d4140423b8c6a)) (q (w 0x120679187b08503 0x348227fc4ff1d75 0xcb430046278326 0x62c0c78be5049a) (w 0x147a31acb11057a 0x376c5458d7909f2 0x2e4c58883410b76 0x14ba321c2bd0c6a)))))) (q (q (q (q (q (w 0x373c3188e051a0e 0x1916196862b0216 0x17f2323cfc51275 0x191451c8a73026e) (w 0x3602322c32d0c56 0x31ec0598a37131e 0x19140858c730c4e 0x3432324c677043a)) (q (w 0x277c3778c811cd2 0x3442324c6270c92 0x2d3c05380b31902 0x189c3248e550442) (w 0x12b2322c1930c8a 0x183c28f4649882a 0x18c2325c2bd1622 0x24ea326c5311e02))) (q (q (w 0x19ec41e464f89be 0xc3c814806c8ca3 0x64c3138651002a 0x21341738ef480db) (w 0x3cc433b81b309f2 0x3204187851f17b2 0x64c3228627002a 0x192c76c864885cf)) (q (w 0x1b41c282e71d7a 0xe02036c1930c4e 0x1b44e68a35014e 0xafc610406d8326) (w 0x74215fc005014e 0x8cc14842e7941a 0x20240f6882c8703 0x191634788a88c4f)))) (q (q (q (w 0x341466e8c851079 0x3f5462a8e368c93 0x7cc1058817111e 0x156c03a87768c97) (w 0x31540228893113a 0x1dda328c3c90862 0x114328816b036a 0x205c0f687f718aa)) (q (w 0x7941e4843118b6 0x3340388d6e8793 0x83461a41db83b6 0x192440b4651911e) (w 0x1f4c10187ad03da 0x2ec432ac89903fe 0x1922330c1e50fee 0x79432a464983ca))) (q (q (w 0x227427f46558fee 0x199632a86639126 0x1982171c2e3023d 0x3a9a333c6550b0e) (w 0x199c32a8893113a 0x1614024466983ca 0x19a453583cf0ce3 0x7944498439165e)) (q (w 0x199c33286550cc2 0x28c0f282e2879f 0x4014249854f019a 0x22745938c8520f2) (w 0x195433081e51126 0xcf433386650fa6 0x161c74342e3879e 0x7ec3e98893113a))))) (q (q (q (q (w 0x198432a82e30f5a 0x227454342e38fee 0x79c3e981e90f5a 0x1fdc0f286551126) (w 0x352171c2e3102e 0x224c27f43cf9b1e 0x8043d681fd0fa6 0xb8c44782051132)) (q (w 0x1692100c89d0fee 0x363a05fcb6b017e 0x420444782e3989e 0x8040f281611ade) (w 0x76c840888e8cab 0x195408381a91b1e 0x34c03a8071017e 0x794449889d019a))) (q (q (w 0x76484041db8402 0x40c218883d111e 0x1c40f281b50352 0x10446c741b58402) (w 0x25404d883c8cab 0x3bc016883c8cc3 0x290c5b5466580be 0x35432a90248ccf)) (q (w 0x2c7232ac20103ca 0x195406184311896 0x3bc3339081111e 0x224c44e8d6f107a) (w 0x584016816b0402 0x13d20b5c1db03ca 0x18c02f81490c8a 0xb40b5800d012a)))) (q (q (q (w 0x5ae0ed81e502c2 0x223c32ace6d2101 0x804449889d1b1e 0x1d405f81b48ccf) (w 0x794449889d01aa 0x199a05fc16b0402 0x198405f8201020e 0x8040ed816b0206)) (q (w 0x7941df83ce817f 0x40941bc82e482d7 0x57c0ac836702f2 0x224c44e8655036b) (w 0x223c05f820103ca 0xa7c1bc8bb683b7 0x29dc06a81c5053f 0x224c44e8ea90b22))) (q (q (w 0x332172c20103ca 0xb9484086678cc2 0x2fc0af81e503b6 0x6d433341db911e) (w 0x22740ed8b6b2102 0x2fc10081e51126 0xd9c08f41b5911e 0x6d403a8b6b2102)) (q (w 0x804449889d111e 0x5aa0acc0bf02b2 0x8040ac8c6100e6 0x76441e4159817e) (w 0x35bc0b181030352 0x804038815903ca 0x1cc630888f0caa 0x2fc1008893113a))))))) (q (q (q (q (q (q (w 0x32c33281bc80e3 0xefc1e28d8f18aa 0x32e0a9820103ca 0x409453b829f01a9) (w 0x20f484080ef1d52 0x794449889d1ade 0x32c44781530402 0x13d2065c0bf00e2)) (q (w 0x18c02f81490d1e 0xb4065800d012a 0x1c40f280cd1152 0x79403880cc80bf) (w 0x3aa472e83cc8197 0x107406586612102 0x1c405f8893113a 0x17c0b1810315be))) (q (q (w 0x2fe100815903ca 0x2b7c05f83cf111d 0x7940ac807100be 0x1c634781a680bf) (w 0x18417540bf9152 0x424081845f107a 0x794449889d037a 0x2fc61b40cb8402)) (q (w 0x5940df80bf8e4e 0x4204330812d0206 0x32c62a888f079a 0x794449889d04c2) (w 0x2fc0b240cb8402 0x223c8408661025a 0x40940df83790822 0x22740658bb7020e)))) (q (q (q (w 0x2fe10081e51126 0x31542188bcf18c1 0x2fc1b49081111e 0xec023820103ca) (w 0x17c06080c5008a 0x19841b489a4808f 0x11c1e4888f2102 0xec10081e51132)) (q (w 0x2274736805f018a 0x77a023c2011126 0x3154447908106d2 0x11401d820103ca) (w 0x116331804700be 0x420444781570869 0x1140f286630c92 0xb8c06840bf80be))) (q (q (w 0x420444781e5008e 0x11e10086630c92 0x1d40398c610e4d 0x794449889d008e) (w 0x1924840888f0402 0x10c2023c0bf0cc6 0x794083815b1b1e 0x318421840758402)) (q (w 0x11c0e280730192 0x1924840888f00ea 0x79402f8663008a 0x35bc0b040458402) (w 0x11e6248bcd0542 0x11c40b81f71869 0x8040f2843518aa 0x2262023c0450f5a))))) (q (q (q (q (w 0x30f440b81f71d2a 0x104c0e282e100ee 0x224c44e804718c2 0x1143d6820103ca) (w 0x1143d681e50ca2 0x2264727858e808f 0x2274447855f041a 0x1143d682011126)) (q (w 0x1644743405f808e 0xda450c883c80e7 0x29040f28075938a 0x1cc44c81f7102e) (w 0x1eb444e8893008e 0x21bc02f8201008a 0x11c02f80731132 0x1eb444e88930402))) (q (q (w 0x16946394047808a 0x10d461e815f1b1a 0x6b40d58107008a 0x35bc0f281dd008e) (w 0x7740d686510402 0x1143d681e51ade 0x226202fc201008e 0x83469a407389c6)) (q (w 0x7740aa80450f5a 0x8040bd81e5008e 0x315419c84b280ef 0x1dc44784350872) (w 0x17c0bd81dd02a6 0x1143d6820103ca 0x1ca02fc895008e 0x80402f881703ee)))) (q (q (q (w 0x1143d6889d1126 0x22746c88bb080bf 0x1ce10081e51126 0x22640fb8075102d) (w 0x11c081805f00e6 0x8040f280450f5a 0x11e2c48bb0808b 0x102c08f405f8402)) (q (w 0x1eb46c7864b1666 0x82c44781e50412 0x1143e9805f1132 0x104461e40738402) (w 0x82c0f9888f102e 0x1cc02287d30402 0x39f406181bc80eb 0x1044629837b02fe))) (q (q (w 0x1d444787ad102e 0x2264105820903e6 0x1143e9820103ca 0x3c1a022c05f00e6) (w 0x162408f8deb094a 0x114525881680bf 0x14cc00f8427003e 0x12842fc40738c8a)) (q (w 0x224c44e80731646 0x356c7cf40738c8a 0x1d63228589082a 0x2fa422984e916ad) (w 0x17d403a801f0ace 0x229c3e9889300e6 0x205c3228589112a 0x17c39b87ad042a)))))) (q (q (q (q (q (w 0x21410a881680e7 0x225439b87ad00e6 0x16242ce405f80be 0x88c628822700be) (w 0x102c30a405f8c8a 0xacc25a40738452 0xf14007407584b6 0x7dc00b4077877e)) (q (w 0x82c5a040bf90a6 0x3046d888ce8183 0x3edc41240c18706 0x1ef41018ece8187) (w 0x202410187c0818b 0x32e70e8a308193 0x32c42280951635 0x346442940cb9462))) (q (q (w 0x2112053c0a7015a 0x5e00b8853041a 0xb1c066c0ad0605 0x3be76c8679057a) (w 0x63c64f82190ddd 0x13847be4103946a 0x18d2083ce170f7a 0x77c0f08ed90126)) (q (w 0x3bc195832d07ea 0x42417f8ed88213 0x380c5478ce08213 0x18ac51c843703a6) (w 0x38146e74153865a 0x54e196862b02a6 0x3bc0838d791db1 0x42420381530142)))) (q (q (q (w 0x17ac0e98434820f 0x11920aac10b07da 0x387c2b241578c86 0x10cc21b81d307d6) (w 0x55c300815505ee 0x4240568153020e 0x40e077810b0206 0xbf4083c2bd1db1)) (q (w 0x42417b8a508213 0x7740d981ae8213 0x183c20d831901e2 0x19e40c98b9307e2) (w 0x41e08381090206 0x14c31580551de9 0x294476c8b110c02 0x9e405080ad0bae))) (q (q (w 0x3bc08382f905f6 0x64c77a40538206 0x2c4476c40559db2 0x63c1f180cd18f2) (w 0x103402a40cd8316 0x99c44187e281df 0x41e677857d1b8e 0x83c08382971db1)) (q (w 0x794077841b1876 0x3361f980cd03be 0x154066817d026d 0x19ac029c10300a6) (w 0xfe446f4055807e 0x3c7411140cd8dd2 0x3be131825f04ca 0x994131825f1e39))))) (q (q (q (q (w 0x16fc22b8a708207 0xe7c54a410781de 0xe1c1c6830b0116 0x1b0438989b705ea) (w 0x41c4a38a550ee2 0x2434137834708c6 0x1294156803f085a 0xb74305884d0ad2)) (q (w 0x22747d386911286 0x40c0888429127e 0x16fc2d985c10b76 0x3bc4a788ed10aa) (w 0x994131825f10d6 0x41c038891e820f 0x994131825f10d6 0x1cfc7198cec820f))) (q (q (w 0x1ef43b787e31a0a 0x9bc27085cb1556 0x92424c803f121a 0x182c4268be10956) (w 0x1a444a185b105ba 0x24fc00f85e11f4e 0xe140818111034e 0x23bc2df845b0b76)) (q (w 0x97c43580ef129e 0x1884083826504c6 0x227478e842881df 0x994131825f01de) (w 0x40e036803e81df 0x16fc2de80ef1921 0x41e2c48d5a81df 0x272a084c5890b49)))) (q (q (q (w 0x16244f94137821e 0x3a1c5b941538332 0x1dea0aac0ef0f4a 0x2a4638824907e2) (w 0x55e0798449005a 0x2640acd03110a5 0x2824345415b938e 0x3cc409814882bf)) (q (w 0xed44b8416386a6 0x33437488aa82cb 0x139c34887c8819b 0x5ae7b784e70f82) (w 0x1f5205fc0bf0e61 0x2d220bdc81903e6 0x10520ccc1630a56 0x58e0cc81631db2))) (q (q (w 0x51a0cccc710045 0x69c1a980f31026 0x16b20d4c4a51db2 0x129c0cc416b82d6) (w 0x11240d48133094a 0x55c265819982c6 0x664263415782c6 0x6660ab816303ae)) (q (w 0x66401a82490ef5 0x11240ab81930322 0xe20abc16301e6 0xf144f34039841e) (w 0x3bc25c8ce082c7 0x6a63d48ed88333 0x6ae22c84a10a21 0x117a0d6cb3d1f35))))))))) (q (q (q (q (q (q (q (q (w 0x3bc2a641af81de 0x6f60778b24836b 0x4a0dfc0ef16d5 0x3bc007401381de) (w 0x260778008801f 0x162a0e2c0ef1809 0x3bc2ad41d781de 0x806077884883b7)) (q (w 0x3382101c0ef19a5 0x3bc6e2420981de 0x8a60778dde844f 0x3aa212fc0ef1d0d) (w 0x3bc736426381de 0x9e60778e1484cb 0xcd214fc0ef0bf9 0x3bc59342a181de))) (q (q (w 0x99e0778266858f 0x37d216ec0ef1515 0x3bc27142e181de 0x8b6077822c85c7) (w 0x34f2172c0ef1a2d 0x3bc6e942eb81de 0xbe6077879285ef 0x2b6217dc0ef0a01)) (q (w 0x3bc3b242ff81de 0xc2e07787848607 0x113a19ac0ef0de1 0x3bc1a7436981de) (w 0x3d607780f4869f 0x143a1bcc0ef0da1 0x3bc2cd437b81de 0xf2607784fe878b)))) (q (q (q (w 0x1da039c0ef00e5 0x474020407781de 0x3be4c08bbc8083 0x12c40a68485029d) (w 0xddc680868c879b 0x239409483ba86ef 0x7546278198879f 0x372c38b43e3865a)) (q (w 0xfe6347890487eb 0x204c38b44118222 0x794209c8e703c2 0x2cc20944158166) (w 0xcb421288c68167 0x1a2c2ef8631060a 0x1d4c50387230f16 0x110421e853b0a42))) (q (q (w 0x41450381768827 0x86c11087d9118e 0x1054059841311d2 0x10f415f82231202) (w 0x1e02059c411070a 0x104e220843d0d4e 0x23a420ac32d0ac1 0x1ecc0fa81f7118e)) (q (w 0x104c0f28acb014a 0x239421d80b3103a 0x177c66a87b28167 0x26ac26185c7010a) (w 0x4a41dd874f0e7a 0x2394221843f087a 0x2412209c41111e2 0x26d4213c8ad0d26))))) (q (q (q (q (w 0x130c219c26900fa 0x1d3c389873d0716 0x10fc21e83bb0ea6 0x130c21985cc889f) (w 0x10f43a7873d1356 0x2402219c443087e 0x23a429d84578446 0x362c30c445b9a1e)) (q (w 0xca43498013115a 0x177c1f78631120a 0x2c542e685c704d2 0x2b426187170e76) (w 0x110c21f845b00fa 0x10f422084330a42 0x113c087811d0fb2 0x2384209881d057e))) (q (q (w 0x23c41c288e50166 0x2ce1fc81a70822 0x2072209c6971159 0x2b2c4708e31145e) (w 0x10ce21f843d00fa 0x23940948cd71039 0x129430884f9034e 0x130c17a88e1055a)) (q (w 0x1dbc39f843f0866 0x109c1c5810f068e 0x1dc43608713070e 0x9bc21e84430b9a) (w 0x104447880b310e6 0x1b0435382f48167 0x10f413785cd0ee2 0xe1e20888f10886)))) (q (q (q (w 0xaf420883851ced 0x2400985ee8867 0x76c33683770446 0xaf473a843b03b7) (w 0x5441e54377920a 0x24043ec8377057a 0xca446383a50746 0x21cc2198323065a)) (q (w 0x2cc2088385070e 0x24040ed87d886ef 0x185c46383a50746 0x2414191832d0652) (w 0x2cc21d86310c52 0x1dfc48041db857a 0xcb442688c7074a 0x10441c2852f02a2))) (q (q (w 0x76e05981db057a 0x231c34783a508ad 0x20743d98c5b120a 0x26dc7188087060a) (w 0x1dbc360873f05ea 0x21cc13785cd0ee2 0x10f41bb88e103b6 0x10444788443087e)) (q (w 0x1f621bbc0b30732 0xe941d588c71822 0x2fdc1dd43878732 0x231a219c9b3042e) (w 0x10cc3ec83a305a2 0x1f4043881d0f66 0xe6421f84c31c62 0x17343b78ba50e7e)))))) (q (q (q (q (q (w 0x10f4221887304de 0x88a168c41111e2 0x271438b444f87f2 0x231c3ec82191452) (w 0x113c48083a50756 0x14a222bc8e1110a 0x1e040e688e502da 0x97c5cd808314c2)) (q (w 0xe1c46387d90f66 0x113c48083a50756 0x1b8c1cc84410876 0x39d422b881d0ee2) (w 0xb441bb82ad11c2 0x10f4221826f0b9a 0x2cc20888f110e6 0x12b2059c42703b6))) (q (q (w 0x1a4448241db89b6 0x2402059c0b311ea 0x88c47882d18e96 0xdde221843d0222) (w 0xe1e221843d157d 0x107c4db83f314fd 0x1dc439186c10e26 0x110c21e826f0e96)) (q (w 0xe9405988f90626 0x115c08888f088af 0x21cc463844f1202 0x1c4482444f87f2) (w 0x404461683f480e3 0xe1c47a88f1088a 0x14843a789ab0d22 0x2cc220843d0a76)))) (q (q (q (w 0x97c3ec4387920a 0x9bc389804115de 0x4441bb88f10ee2 0x88c480838711d2) (w 0x239405988f90876 0x21cc482868f00e2 0x10cc3ec4387889e 0x4143d9881d00fa)) (q (w 0x2e942708e310986 0xddc480876f0e7e 0x239421f843d0446 0x2cc47c838711c2) (w 0x1c4482868f10e6 0xe1e34b81a680e3 0xb42038c071084d 0x1b543a789ab0446))) (q (q (w 0x110c21e8a37021e 0x239405988f911e2 0x109a168c071034e 0xdda168c2d10326) (w 0x20741e7874f1356 0x2cc47c81a705a2 0x3b642528d3885a3 0x13e4209807106ef)) (q (w 0x4dc40e42d185a2 0x4de03883cf0776 0x69c27c86011db1 0xeee21380710166) (w 0x23a427081370f65 0x2cc47c8ba509ba 0x2ce1dd82d111c2 0x2b438b818b0a3d))))) (q (q (q (q (w 0x28041e7881d057e 0x26d403e84c30e76 0x1c41c2843b087e 0xeec21382d111c2) (w 0x2cc3b785cd04d2 0x23d4478843d0886 0x104448286910d1e 0x1c4214889080e3)) (q (w 0x2ce03e8b7480e3 0x1c209bc2c70b39 0x654123407187f2 0x9f45bb8b112076) (w 0x188430085ce8317 0x360a123c5c309f2 0x33ec1f442d1881a 0x1a2432b81128777))) (q (q (w 0x19ec45443cf8d16 0x2ebc34343f5874a 0x183a1fcc98d13d2 0xe2a206c1970582) (w 0x38fc78983ab0812 0x19b464a8d7b1b72 0xfc1378a0f120e 0x173c76c84f90c02)) (q (w 0x19dc087868f12ba 0x20d2204c68f1152 0xbd4718807d03c6 0x1dc43b786c10e7e) (w 0x12646bd82ad14aa 0x2464230866d192a 0x14cc30d85310aee 0xfc507868f12ba)))) (q (q (q (w 0x3b6433b84f90c02 0x26c7d644118b9e 0x104e3478a0f03c6 0x1fbc3e483c91275) (w 0x1db41d584e109ba 0x36e415682f50d82 0x241c3368c951af6 0x180401f826f141e)) (q (w 0x25742e78ed909f2 0x104c41a80910d1e 0x3b6427c8601007e 0x1a3c45486770b9e) (w 0x104c29489188827 0x102420884f713de 0x13e4300803f04de 0x19dc4ae85cf1db2))) (q (q (w 0x432204c68f1152 0x1fbc0f287c90076 0x203c52681cd06b2 0xbd415684b686b3) (w 0x11641ac86df0aaa 0x9bc27c85331db2 0x180c347867712ba 0x1a3c6e589190122)) (q (w 0x19dc27c8601007e 0x366a1acc5cf1db2 0x118459881e50b3e 0x12642b7856d0a62) (w 0x6240b6853306b2 0x372c48c8091032a 0x19dc27c8601007e 0x173c0c988351db2))))))) (q (q (q (q (q (q (w 0x19b46dc43598d1e 0x1b7431f8b150b92 0xd6408781d105ce 0x20d46e589190122) (w 0x5b40ca819313de 0x180401f826f0812 0x13e42e78ed9141e 0x1a3c454867712ba)) (q (w 0x42143368d7a86b3 0x3c4c13789191fde 0xb409d803f1592 0x257476c8093006a) (w 0x64c41a81890cee 0x2cc201ac68f0b9e 0x184424c856f1576 0x1b7c2aa82f5055a))) (q (q (w 0x5b41378091039a 0x14c462b90768813 0x34e45f2856f0652 0xb946cd4411857a) (w 0x2d22209c90703ca 0x104c204891908e6 0x20d401a8411007e 0x241c2e781890326)) (q (w 0x1a3c454895d0a66 0x19dc27c8ed90f52 0x237c76587c8806b 0x109e48382330792) (w 0x1aac2138f291275 0x21a4407810d02e2 0x5c6038853312a2 0xfd479383470d85)))) (q (q (q (w 0x10c0b886c711be 0x421476a80dd0fde 0x1afc23e8019039a 0xbd44c987190dfe) (w 0x1b1c46f40438122 0x24ec323817183f2 0x10c0f2841318a2 0x6bc3078d7b055a)) (q (w 0x241c29884ef0cda 0x13e43d485cf145a 0x14cc01a85291232 0x19dc4ae826f1db2) (w 0x712021c68f1152 0x13bc2bb860f181a 0x173c021846f035e 0x19dc27c87a9120e))) (q (q (w 0x1a3c76c80350a52 0x2bf410c86468087 0x264c38c8ecb11be 0x19b417a87c91af6) (w 0x794156807d0136 0x20d40ee860f03c6 0x25742e7826f0086 0xd434788a90cee)) (q (w 0x3b6415e860e8087 0x7c41d189fe838b 0x3b540f282e487eb 0x150c33682ad0c8e) (w 0x246404883f511be 0x50c5658f13106a 0x10c087802d0276 0xd40e2803f04de))))) (q (q (q (q (w 0x257448385cf13de 0xd643d4868f1152 0xd633b84f91db2 0x2f146bd84132109) (w 0x20d41fa88df0cda 0x4c409f80f11e26 0x13dc30d8919021e 0x10e34785cf032a)) (q (w 0x349c46f89911069 0x4c615083390f92 0xfb45c983f31e3a 0x1dcc3188c0d07e2) (w 0x10c29884791e02 0x14cc48382ed04de 0x1ea4516868f12ba 0x1c33b84f91db2))) (q (q (w 0x65427b85770c36 0xcd431840438b9e 0x21345c981c582a2 0x10c01f82bd1102) (w 0x3b641ac8035032a 0x22a433b84f90b9e 0x3420640358d1e 0x19ec2e78ed9006a)) (q (w 0x182c0e28600806b 0x22045c9867709f2 0x10e76c867b0b9e 0x21ac0988a630c99) (w 0x19dc27c895d145a 0x3c418c80071e62 0x173c1f88b930c1e 0x1a3c33d88a9120e)))) (q (q (q (w 0xfc76c84a50956 0x16bc28b40438086 0x10e76c83f30086 0x1fbc0da813b0811) (w 0x1284483826f210a 0x2622098c4a51232 0x237c0da808510fe 0xc1419684110f92)) (q (w 0xfc7048093065e 0x145c6bd84130262 0x19dc2d7866d12ba 0x6540c989ef106a) (w 0x173c021816d0312 0x128433d88a9120e 0x3b6425289190956 0x104401f40438d1e))) (q (q (w 0x1fbc09881b50276 0xd1c30f80eb0826 0x25743058d7b04c2 0x16bc33685b907d2) (w 0x19ec45489070cee 0x10c52888350942 0x27bc0c4880f02da 0x3b6425585cf032a)) (q (w 0x263455e40858d1e 0xfb2098c6dd0c76 0x10e2e78043010a 0x20d4526813101d5) (w 0x5b40c48193101e 0x142a042c5cf0d1e 0x1312021ced90086 0x4ec204891908e6)))))) (q (q (q (q (q (w 0x21420987ef036a 0x19ec45480350312 0x2b8412482bd007e 0x257402182c1120e) (w 0x173c2d7868f0cee 0x2163368d7b1db2 0xb9484284270fdd 0x3ae4838aaf0826)) (q (w 0x1be42cc81710fdd 0x1c6407585891276 0x1bfc4c986bf0eb6 0x15e448c809105ea) (w 0xd404285750a52 0x19b46bd82b9055a 0xfc33b895d04de 0x3b642e78043057a))) (q (q (w 0x216347867b1152 0x3b2c49d8afd11bd 0x264c3ad87190b32 0x79417a87c90dfe) (w 0x77403e809b0af2 0x64c2968af30286 0x35ec1378085106a 0xd433b866d12ba)) (q (w 0xfc156867b1152 0x241c5708249057a 0x3b642e782c10d1e 0xef450740858086) (w 0x26342e184f90352 0x19dc4ae40eb962a 0x1a3c01a80eb0263 0x1bec3368d7b010a)))) (q (q (q (w 0x4c6137813081d7 0xfc33d88a901d6 0x10c76c868f057a 0x4c445440eb8b9e) (w 0x1a3c15e803f0cf6 0x4ee2e780431db2 0x103c3e48bef1069 0x2a0448c80870122)) (q (w 0x3ac09d82f500fa 0x92415e803f055a 0xb04347890715c2 0x3ae0218ed90b9e) (w 0x1f44cc863b1e4d 0x78c2bc893b03ca 0x2bcc0a18cbf03ba 0xfc15680350326))) (q (q (w 0x241c5708249057a 0x10c76c85cf0582 0x3ac46f83a5010a 0x35ec347867b1152) (w 0x18ec3c640858cda 0xe9417a8f270df6 0x24404288348277 0x19ec45480350276)) (q (w 0x10c15e803f055a 0x19b46bd8ed90b9e 0x21634780eb11be 0x212075c09b03c5) (w 0x173c15e803f0262 0x19ec45480431db2 0x372c48c40858d1e 0x241c5708249010a))))) (q (q (q (q (w 0x173c02182c10d1e 0x303c50740859db2 0x10c606860709c2 0x21425289190b9e) (w 0x5c634787c91db2 0x9bc76a838105c9 0x203c33b81e912ba 0x19ec4548907184a)) (q (w 0xfc04884a1055a 0x1f242528919057a 0x3b6404281710d1e 0x1f2432785cf0086) (w 0x3b6404284a51232 0x4ec46f41718d1e 0x19b43178d7b067a 0xd426e8a0f0262))) (q (q (w 0x3034156867b1152 0x10c15e803f0122 0x21425289190b9e 0xd60b8868f1db2) (w 0x7c47f78c2511bd 0x4c476a413b838e 0xf2478982950276 0x241c0b880351276)) (q (w 0x71c156867b1152 0x10c15e803f0122 0x21425289190b9e 0x269a01ac68f1db2) (w 0x1e1c4d781dd0436 0x18ba098c1930fde 0x13745078d9f018e 0x129448c8043181a)))) (q (q (q (w 0x7740f18ed9010a 0xd441a85cf0326 0x26b482e413b8d1e 0x1f24188866d05e2) (w 0x24ec57e821f11be 0x19ec0ee81e50276 0x4c40a58193055a 0x2142528035106a)) (q (w 0x10c16082bd007e 0x21676c868f0b9e 0x4c60a1813f13dd 0x4c40f1807d0109) (w 0xb0401a88350326 0x1a3c76c85cf0086 0x26d414b8284806b 0x2e4c1334043807e))) (q (q (w 0x21615e829715d6 0x9e2098c4a509e9 0x96c15a413b85b2 0x38d4028850c8287) (w 0x1c4c3a68c31071a 0x206a0b8c0710dc6 0xf0c3eb87b103de 0x232410687b4836b)) (q (w 0x30c444941c591d6 0xc9c01f4285903e 0xa865e79052852f 0x340038a3f1a49) (w 0x24ea0bcc13d02f2 0x82c40782b598a2 0x412172c1e503fa 0x12646d584c30e02)))))))) (q (q (q (q (q (w 0x3cc48c85770222 0x7744b881471242 0x2ac42e78f9b0e52 0x39f4737817f00fa) (w 0x24ac0a58385120e 0x20d40f982b4864f 0xb9446f81e5064e 0x222c399896a856b)) (q (w 0xcf41d5895d1b56 0x408c4b881110656 0x52c1c28ab10b9e 0x19c44354327823a) (w 0x2cdc26984070b0e 0xc9a19cc9071d62 0x1f2419c8f9b0236 0x3fbc0ff81fb1276))) (q (q (w 0xb9446f82b5101e 0x69a08dc92b03ca 0x46e08d81fb806a 0x212103c20714d9) (w 0x30c43a6807d02da 0xc1c1b78112856b 0xb960ca8f528227 0x1c22e8b610515)) (q (w 0x125c2bb8f53002a 0x16d2193c00d05ca 0x1174193828b0222 0x125c7a98015000e) (w 0x1a22172c00d05ca 0x283c1724327933e 0x2b2c4148b4885cb 0x6ac27981ae8673)))) (q (q (q (w 0x6ae00a81d70ae6 0x1020ebc3a3040d 0x25dc618420784de 0x1c400143599d8a) (w 0xe0603886b48007 0x11321dec0710d6d 0x1c439643c380e2 0x10260388a2687eb)) (q (w 0x37a2206c0710bc5 0x1c42bf440f80e2 0x104e03886d28823 0x1512213c0711dc9) (w 0x1c4010443380e2 0x10ee03889728043 0xa221ec0710af5 0x1c4146402980e2))) (q (q (w 0x1c603883cc851b 0x30e06181c70939 0xa21e6c10b1315 0x2cd40c240298b6e) (w 0x10fe0858542830b 0x66214ac1c70529 0x14f43cd419983aa 0x12612d804883ab)) (q (w 0x14a04bc09707dd 0x42c811405380da 0x96e2358a1c80db 0x2ae25380ab0995) (w 0xd962c083651065 0x330c4d181f7142d 0x1d440b480770ab2 0x184557815b1c56))))) (q (q (q (q (w 0x32941a9814903ca 0x342478aef194e 0x2a425380051492 0x2dca03bc6ad0132) (w 0x1da086c1e5021a 0x1154247810d0212 0x79404c8a49194e 0xd4c002800d0292)) (q (w 0x1de4cd86ad0152 0x4364ea858704bd 0x2ac008825b058d 0x1ab405484a70aea) (w 0x2984617830a8157 0x26425380770156 0x173a03bc6ad0152 0x34002815b087e))) (q (q (w 0x13d435680a900c2 0x55203bc4a700ee 0x16842c480ab8b0e 0x26400881e500ee) (w 0x30b203bc6ad0152 0x30b476c409988f6 0x129c27a89b109f2 0x11843c08f068293)) (q (w 0x1dc356807d098a 0x15dc2748149003e 0x2a46fe8353094e 0x15dc30980990d5a) (w 0x19c253800d0292 0x1de1e6802280cf 0x9340338e6b132d 0x1c204cc0f700ce)))) (q (w 0xfd43ba40718756 0x3de1d28bf28153 0x2207ac21b01e9 0x288c13a82f90776) (w 0x14984fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1787947744971800582),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,67706930105748257946779681),(15,14362787926),(16,71946777681974601931646337049015083037),(17,1917106),(18,8670834484396086411328),(20,4132543599405718667321),(24,14429650968),(26,1761395),(28,788217356501590155),(30,6957173539756478022558477596229657),(31,1425454),(32,11437526309087280939033),(33,71032878246906565814698030),(34,12214255649),(35,15100780577),(36,524948239032007570891998462097),(37,15704719384),(38,68008571363929545369591948),(39,1058451475145834560),(41,74961924054138411774369907),(42,69823362131476081516896302),(45,14429978688),(47,123707273224246),(50,87421711753366),(51,1695883),(52,74962403881174953736159346),(53,132506923425997),(54,74960522097085759171559576),(55,1116998272919207993),(56,25577627984503713000079161318581366893230698872838),(57,7121285471904203939954),(58,8486344547104082747565),(59,1053948428160336018),(60,14362001441),(63,788217356300263559),(64,1917159),(66,1058448728514576526),(73,1058448728514551943),(75,1085496718316134573),(76,1058466872604311686),(83,67706930236360894014677025),(84,1625854446699905096),(85,68010231687988670297669665),(89,87971601817615),(93,869297544567668850),(95,67705675727151245697269793),(96,1008911880117485601),(97,1008893188419813409),(98,54408008319310177917214753),(100,8633778867209891487777),(101,7084265876919166050368),(102,105565599793213),(107,8892262988718240293006),(108,708186330525489717430808944659),(109,10182981059647096684565),(112,103375628089503363965288518),(114,34457485285851971472023562),(116,1085473625619013777),(117,716157013214765191),(119,51512615428902368443526764086327394335),(122,123708078547097),(123,7626953570371634206016490975977494),(125,1035928528602734689),(128,1917143),(129,118210050646062),(130,12618117929805699014681),(131,123709152518301),(132,123709554950301),(133,1581239),(134,123708078825625),(136,1892466),(137,19442231328228242143259605249863049250),(141,68173412179993),(143,12483739702),(151,8671010148973494280327),(152,1058464123824849010),(154,1008911880117420065),(155,123709555278018),(157,103915929821352),(161,8671005642625155195053),(162,7158160953350030549130),(164,72844680538319925634318471),(168,72846525437937515333279914),(169,1013417131025612955),(171,14161666199),(172,67706930159792552986853409),(173,554659706595276793534137548833),(174,1080969475833340078),(175,1544801199621603384),(177,1085473624411078809),(178,1117015867252506713),(181,131957100642448),(184,71946777681972486200700469567958466566),(187,124528251295933721028591641),(188,7600882812768327278739),(189,6862900447730471485473),(193,869297544567799922),(194,7084391982655930638369),(195,103367622153040725921095702),(197,8670987630975894544551),(204,7121253957153582194841),(206,460550267830307604527801688089),(209,38219483530618670629929661365341126678),(210,1008889883777048600),(211,1761394),(212,132506319429747),(213,71032288009629259174928499),(214,1917109),(215,116561924391106),(216,255041945254986797511415685137),(218,864778000075456545),(219,7600878292668978028559),(220,1035941176475836487),(222,1121520016837673154),(223,1013429226861772953),(224,36574175471421784959795225),(226,1008913531800780833),(234,31133418915283602346598425),(235,11806208971389616201745),(236,5903674260600472608903),(237,8634004066435935060082),(253,215),(256,98968060395688),(257,869293696008708231),(259,93696215596118192817561625),(260,810744701695393960),(266,15100797085),(273,2039922),(275,869293696008708238),(276,842273747646120104),(278,1121520015294079133),(284,106390084357094681826557981),(285,932344090925940851),(289,247723820377620494),(291,1058442127417942119),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(295,3813556026193075980536481566605326),(296,5030631862445970836595770831593519),(297,14905419600110310195234),(298,873791246241448070),(299,873793445264703622),(300,873797843311214726),(303,1013422079365095577),(305,1121520015293808797),(306,1013416579323601041),(307,810744151738220686),(309,86743637538542289527496718),(313,36574286124867380379582496),(314,1085468127255675049),(316,98967590625448),(317,824256599686324359),(319,8855256894083166822423),(320,7896116294039060602995),(321,467997858884264306003884032134),(322,86445391152376732155379726),(323,1035927981531652239),(324,113810192195723),(325,8338874180054748971122),(326,1072086299564918101250582765585),(327,4564072061425240925225399421698192),(328,83566574952471),(329,16107626608),(330,819738698756382743),(331,97318121644078),(332,8486371564852415193233),(334,19647258430245742634549270),(335,6936818041063652671602),(336,869281050014130300),(337,136895842115635),(339,1085473625619161248),(340,8596975459854200217740),(344,10994736881380184383498),(346,708172733763010338040922243103),(351,8671005642625087955083),(353,8670987639222433071242),(354,1053937981860438154),(355,123709890822338),(356,1053944579064422538),(357,61056436167810351817744416),(360,842272646657949843),(361,932341891634372743),(362,96218006151307),(363,7084369466306188484638),(366,842272098110136459),(368,842273747042107549),(369,123708078530713),(370,16107331696),(371,16624574865262352122691598),(372,130302598029450),(373,72846451475300494398054560),(379,8892285518812213018793),(380,72844680538322124993282214),(381,869296444452053127),(383,75264524637605817375850690),(384,195611150781955346336275677201),(385,72846451646454874437771458),(391,128655881101459),(394,842266599142613106),(395,19647258389713345988214801),(396,950359589014364275),(398,2271889873847502041422045460684834),(403,1400686012351053880),(408,869295894763405457),(409,15705047104),(410,1085466478256726191),(412,71032029246264231017578527),(416,873804443132747949),(417,106115422830749),(418,1080969475833340048),(421,11289920815357093109778),(422,8301908637060728848417),(423,1013429226190348403),(424,102816485367922),(425,1695927),(426,123709488177312),(427,102816350888050),(428,299607786041985620508739362830),(429,819754100241612915),(430,9150449853955188408377),(431,7600923335263932129311),(433,105563720744993),(434,41210611604507597074156980532410581022),(435,842260552030011537),(436,75264524660117768198791362),(437,7637861873705840361526),(438,131957100642510),(440,128658296512614),(441,136905372278830),(443,1017927327789998195),(444,869298094189404320),(445,1058465223336886466),(446,1117027411990945952),(448,1823976541990764550),(449,1008911879848075288),(451,1761339),(455,1008911880251703329),(456,927825095786635288),(457,74961887183172657987985472),(458,842273747041992855),(474,1008923972597653593),(475,6752323580377926148246),(476,869290946961080477),(478,1841990940500246534),(480,4612231018311381049395),(481,1805998431794724936),(482,7158178970498392793230),(484,123708078497937),(485,136905037275306),(486,869296994677686418),(487,511804786755282129721090455014657052999714),(497,1085473624813707417),(499,9150666053128802877545),(507,62265066808017147323080719),(508,127243907144476693860114454),(509,1085497266058690729),(510,932350687727312960),(511,123708548259985),(514,927848736225615887),(516,1747451636638908488),(518,299613227610234533879222730786),(519,15089589791726120427526),(520,14942425704640249831496),(521,17530678889124769464139782),(522,8892344060109743579296),(523,93469830922286),(527,11806425149670160793647),(531,34456525915544701768908806),(532,1499250),(533,1040445325121503367),(534,1099002567986659442),(535,74962293200719305290121384),(537,15052993577442018426905),(541,8782530970267713599941270992846879),(542,1010265462141132823407404638240),(558,7158178972145177116786),(563,511841506800300719987525046715560516452374),(564,16926990841650492131713038),(566,113812943519879),(568,124808731189362),(570,127007485845639),(571,963883583378350214),(573,15235440754),(575,255041945144283810672975011862),(576,9150449851753615007760),(577,15235178610),(579,14295916658),(581,1058448728715903022),(586,896316391606640786),(587,14161174642),(589,1486246156249423882),(591,15705161806),(593,871584749322576784880501506073),(596,1544765462204956694),(598,1053957775351300234),(603,129207784546474),(605,299615645498780756036223762457),(606,71031291804385585078034547),(607,1080969473349263407),(612,8265010643666361106462),(620,103366643605651),(621,14161436786),(626,195611150781995882031524077590),(630,1522279351851835410),(632,1117019165787865203),(636,15436898419),(637,8670811988389457387634),(642,927828394523099279),(643,134702725021810),(648,990909579994415219),(650,9150593972440189042721),(653,111063224967282),(654,1058469621853167731),(655,581890458266250536891381235826),(663,8597218666330316988586),(675,130307833176253),(677,6899902034917157068915),(680,9187564042676491460815),(681,9003029042994028437618),(682,3481903),(688,1085491218274975904),(689,1121502421899804825),(704,9150449851754554531870),(710,1080993118353596618),(715,103366736637252748269854751),(724,194621209395299),(725,616564265563687257995042103411),(726,15705309280),(730,15705358563),(732,6936818044912748806259),(741,108202698242195238399959087),(743,1523827),(744,11142342363015744405542),(745,79173159493711),(748,8855495612355704995954),(749,1085494515534741673),(750,1058470171608981619),(754,963873134192189555),(755,9150666030035837517881),(756,103375628089502813068115986),(763,1117024664621465800),(767,579414578187675272741955616882),(768,1080993118353318063),(774,842273747041992818),(775,6899902032168378056819),(777,963881381267652723),(780,1099007514245226610),(781,115462613713011),(782,113262180835425),(786,888878731603387024313852297264),(787,8633787881006215995425),(795,100616522227758),(802,12214755382),(814,8265069173412978876431),(815,1053955575053140115),(845,72844938756699913473695889),(851,15772278799),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(860,15089887040847405711394),(861,1053965470992179231),(862,257522661221303457866307723295),(863,3514655),(864,3547439),(869,3318037),(870,3514649),(871,3547417),(875,3416349),(876,3383583),(880,41210936217151951820151936521968410656),(881,3547423),(882,8855364983772758269967),(883,14647165183078376472610),(889,3186987),(892,10551974489564368805902),(894,34154552733070276633559054),(897,3186995),(901,3383607),(905,3547447),(906,2398346971400487747601),(909,2398324455051618361358),(913,3547457),(914,62569069307998211073687698),(916,87971601817735),(917,3318099),(919,4464630027627306311705),(920,711649014735487006),(923,15100780689),(924,3383631),(926,3481935),(929,3187027),(931,1035908187906162790),(934,10551929453568162258970),(940,11437274089914821189654),(941,3514721),(942,1080944184179867760),(944,8892118859784725340299),(945,1116972981198831736),(948,3383655),(956,1053922586415644778),(958,3481969),(959,2040035),(960,26297162157928485549760526),(968,864778550032515136),(971,136355885326525),(972,13087760543),(975,222109000089699),(976,61056435924611024069853206),(978,864778000343892001),(980,132506923581645),(981,106115490054193),(988,569510452266649154075951882262),(990,810742502202146832),(1000,824246703410593939),(1018,1058448728715944075),(1022,74962293200719307370725518),(1024,1080969472007086127),(1027,1035913683047817277),(1030,1116978477548707933),(1033,13892771975),(1034,9150296712871999447073),(1041,26297162157928486757777430),(1051,1058452027854921882),(1052,136355885252797),(1054,819735405792378934),(1056,837749804301860922),(1059,12885844032),(1062,1062978719843836079),(1063,15436562534),(1065,1008886590141939808),(1067,11806208973589243494429),(1071,7896026202252887867535),(1075,70728064121712008609448042),(1077,98967590600828),(1078,1597518),(1082,819742553758736438),(1083,1080987069697146934),(1087,1116992773347090489),(1090,129206509101195),(1092,869290946491195534),(1099,12618009843414642122777),(1113,8265105217604838694970),(1116,837768498281513018),(1126,7453254805987469115526),(1129,1035919732711039073),(1139,932341340871843987),(1149,8633918497494601515146),(1153,7600923336368410181665),(1165,7158187983745028841627),(1168,129206509035667),(1172,279794095989347741577211330592),(1175,1008905284121591904),(1183,1035926881885814886),(1193,8855473096552094556231),(1211,2629919),(1212,932332544376094855),(1213,2548015),(1215,9150621011627119288416),(1216,9150593972441799458873),(1218,9187532514175665127513),(1219,2941215),(1222,3449209),(1223,8486434621845811880075),(1225,3383599),(1228,36574286124867380446691360),(1230,2892063),(1232,36573843430029008950460454),(1235,123159127916668),(1237,3481959),(1238,2629935),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,842273747377578119),(1245,11806425149669892284448),(1246,1292558934397468686),(1247,13892698183),(1248,15532703509395867631641),(1249,13892116495),(1250,932333094467477639),(1251,1008911880251637793),(1255,11437526296992653131814),(1256,14508844018487257410519054),(1257,846820507706706249576388157522),(1260,31131869222130632009891854),(1263,932341340871843994),(1264,963850593868234838),(1265,846820506821127387566534443087),(1266,39881383643388025501506792008601681967),(1268,3449143),(1269,4464548965583463874585),(1270,86322065752122),(1271,80273610948732),(1273,1802435),(1274,36574286156372784414244886),(1275,1445722008624758840),(1276,2629943),(1277,19647073926779507122053142),(1278,2810167),(1279,195611453197918226425913270294),(1280,3449175),(1281,2810143),(1282,26599578080260235488083990),(1283,3383639),(1285,10588822942266880737311),(1287,16107069552),(1288,1917111),(1289,9150593984536427307062),(1290,2892119),(1291,12483428368),(1293,932347937941610635),(1295,8633796889857892687978),(1296,8633945520192078864556),(1298,70729023356914588026282118),(1300,842261101920067731),(1301,102264245985359),(1302,1085496717980688557),(1307,932341340804694166),(1309,19647258394225192422604814),(1310,118208238706835),(1312,87421711753363),(1315,54408192786752015330115617),(1317,26599578080260235488075790),(1319,1523813),(1320,103366643761311),(1321,1053928081825734717),(1323,19647110820264355939139598),(1324,122105197422654854925770786),(1325,13023964330318157512736),(1326,14508844000472858901004302),(1328,1008893188419747873),(1330,115462278439071),(1331,129206173802669),(1332,132506856521949),(1334,11806208971939372072977),(1335,131956429406394),(1336,1117025214578606280),(1338,12483526684),(1345,851282596570955932),(1351,102816753819802),(1355,13872496542762679066649),(1357,9150639008432972570679),(1362,19647258394225192691040270),(1363,113810661818503),(1364,1008893738108371040),(1365,4464580488031405129753),(1366,7158174462498772697222),(1367,1008918480274292890),(1368,2039994),(1370,911198830801286066893874798640),(1371,13097638680886774136866),(1372,120960373448863),(1374,13872496542762075086873),(1375,13208332681418425950255),(1377,932333094467453063),(1378,129207784136843),(1379,8670987630975357657242),(1380,129206509420686),(1381,15772278926),(1382,129207784038539),(1383,792356587177400500631468638240),(1387,1013396787845799966),(1389,129207784521771),(1390,2040042),(1392,118211057508499),(1393,1053955573241077907),(1394,279794095952431733781381193750),(1395,19647258430258388293386262),(1396,120960373448851),(1398,716158662482206859),(1399,126458200187085),(1402,132506990731465),(1403,8560329705973257412745),(1404,16175136817),(1405,1597594),(1406,1013416029702013078),(1408,720663361620656174),(1409,129206710821018),(1410,7261716728910819167369514036420638),(1411,15503441950),(1412,8486213926217247629345),(1413,15772180650),(1414,963870386419859479),(1415,15101239507),(1416,129205704024239),(1418,3449191),(1419,96722736381154319414001696),(1423,118208171499662),(1424,1022573837773095336522956595222),(1429,932356186829086879),(1430,151046518514938761147261861910),(1431,106115020226720),(1435,123709823656095),(1436,9150598488137598763160),(1441,8486186851289478258712),(1442,1013397337668722827),(1443,1013412731167121555),(1444,15772278982),(1445,12986944727638752886809),(1446,1085496166949920910),(1448,14094540954),(1449,123617277192009961460531234),(1450,123709823656081),(1452,16926990841650492131688462),(1453,11806479192865420607517),(1454,36574286084320138514333728),(1455,103366643826847),(1457,8670992147220174094495),(1459,1013410532143874201),(1464,58337533782434624246857745),(1465,711654513233231905),(1467,129207784300683),(1469,26599578080273431238426646),(1471,1396214294534086678),(1473,16926990841650492131721238),(1474,26599578134303431016497166),(1475,87971601760395),(1476,26599578080272879938953242),(1480,927843788423290895),(1481,102816485294234),(1482,806232304901111955),(1483,13893189767),(1487,132504104542368),(1488,932332544376094859),(1490,3514711),(1497,15101239456),(1498,131956831871073),(1501,129206710657163),(1504,36573843362462369485094944),(1507,869297544366383261),(1508,54103894787536067051593742),(1511,106114483200145),(1513,1053937981860438159),(1514,299615645461891771489036132384),(1515,792729753027223687),(1516,1058449279075868826),(1518,132506923172013),(1519,8671005661869159080130),(1530,4381495706021261461097490666356870),(1536,931039717331005828323848421448),(1537,11806353092076122865689),(1539,1085473625686147217),(1540,2908499),(1541,132506721984657),(1542,130305953980587),(1544,1085473625417654417),(1549,87421443268750),(1550,215421214094086426220741001247),(1551,63475173277808086433841299),(1552,8486322025257252274310),(1554,15101075613),(1555,12618036865563303231567),(1557,1058470171139063982),(1559,127007486197961),(1560,10551929453568162258958),(1563,1117015867454570701),(1564,896312544523829383),(1565,1013412731167154318),(1573,106114214731921),(1574,869298094323531929),(1575,106115020071065),(1576,15100805277),(1580,7637771781922016583734),(1581,869295894964723857),(1582,1040428282691272873),(1584,869296444452053046),(1586,8486213928416270622745),(1587,7158183480144327598234),(1588,132506923163821),(1589,1950152650117210126),(1590,864795044317855900),(1592,873796744135131270),(1593,131956429406352),(1596,7158124910807975280774),(1599,131957301944492),(1601,87421711687819),(1602,87971601719435),(1603,129207784562858),(1604,8855274904080005603375),(1605,11031603344631304355874),(1610,8855495625550381531290),(1611,8855446041971129401478),(1612,116009148244110),(1615,963870386017198219),(1617,8486511180284925698087),(1618,1049465171377447046),(1621,93469629595694),(1622,927847083938684992),(1623,1080987069697228864),(1624,927828394320977935),(1626,255042247670909129261354000398),(1630,1080987069696950302),(1631,129207717437594),(1632,1080990369440186470),(1633,15033909344),(1634,12987070831177165439005),(1638,26296202859679909463449614),(1639,7600923336362504347663),(1643,102816283967647),(1644,788217906391597191),(1645,788217906391621767),(1646,87971601784979),(1649,102264245854287),(1650,113262181089377),(1652,7158183480145401471146),(1654,810742502202261534),(1659,7158151948349799022735),(1660,1008919579114733632),(1662,111063292403859),(1664,102816753819818),(1665,8375664084311025746090),(1666,87421443252359),(1673,69520060742900351029821599),(1677,1080977173152276544),(1678,106114751733806),(1692,1058470170803527855),(1695,1053955569616691217),(1698,96768768532615),(1701,932325396946477086),(1705,123709555220625),(1706,5801279225698446291890249360736270),(1710,12483543070),(1712,123709555220633),(1713,9150422813659485626426),(1714,9150548930945954291766),(1715,74959009283906837427200087),(1716,132504104575136),(1718,1117015863091470423),(1720,1058472364591472711),(1721,1117015867252736089),(1722,824246703410520199),(1725,16643981427),(1727,127004197142558),(1731,14094123101),(1738,7600878300365559554063),(1740,123709823377553),(1742,752189109372567687),(1743,113259362353249),(1744,106115422896285),(1747,96768768458791),(1748,1035907085978312783),(1749,1035941172315086919),(1754,871584748658485019619367772192),(1755,1035951073422876774),(1756,1117019159747502185),(1757,824246703410593945),(1759,1080993118353195178),(1764,8486430102296889712670),(1765,15772278919),(1772,113259362353265),(1773,124806650757288),(1782,7121285482350571135129),(1785,1085463728873414798),(1787,8670811983992216232071),(1789,10335526995),(1790,15704768542),(1791,80273610948723),(1795,1040437628540108969),(1796,7158178970498392998043),(1799,19647258430254539801411598),(1800,9150593984536695742522),(1801,1053941280395296874),(1803,927840490828922958),(1804,8486430115490425069607),(1812,963870386016215063),(1813,1008893188151312417),(1814,15704653840),(1815,9150620988537844391975),(1816,12322780866295170981919),(1817,100949106358957323512569887),(1818,11437373169657520111647),(1822,11806425149670160719904),(1825,23878056036510077672480790),(1827,2398328957001978265617),(1828,869298093920878737),(1829,1085463728873529489),(1830,869297544030847121),(1834,1013416029702013070),(1839,747805852612901954708832616486),(1841,720663362091032723),(1842,129206509232273),(1844,788217906391629969),(1845,129207381909651),(1847,873804443132616861),(1853,132506923409578),(1856,129206509232287),(1869,15237276345301798739990),(1870,123709823361177),(1873,14362820694),(1874,7158178974346951868550),(1877,14757953769650516557876),(1880,873801694353555615),(1882,8671019179814866772102),(1886,7637740263871517638790),(1888,11142189240628413808657),(1889,16644915320),(1890,11806461178467179749408),(1891,37783396393906147640672288),(1895,810742502202245148),(1897,7084391996402779259034),(1898,14206428078128464511811598),(1900,1917043),(1902,14508844000472858901004305),(1905,129205167022126),(1907,7158129427602614665262),(1908,26296202859679909463449626),(1910,927827290380312637),(1911,108202661326189092844003375),(1912,136905372278929),(1913,842268248410013742),(1914,71031476294353117611524250),(1916,12987052816778924843040),(1919,1008911879848984609),(1921,9150512868060786516039),(1922,10604142622),(1923,15704965174),(1925,26296534923593984359268377),(1928,113258020085857),(1929,10201489432),(1931,10551893420373096783894),(1932,86441406191725022686732313),(1934,98967590600819),(1936,23878683284360327426474001),(1938,1117024657037074511),(1939,299601136580997818180438376462),(1942,15033327712),(1944,120960708993171),(1946,299610809352780439751368302624),(1949,11843201539279130247199),(1952,240186664156269352916145717279),(1957,927844337978490958),(1958,128652659474566),(1961,16107651184),(1962,13825949774),(1966,1597626),(1970,1053956123936522411),(1971,702640713217089569),(1975,16108044400),(1976,113643491624268673533354039),(1979,9150512907648506642489),(1980,9150548933144977547322),(1981,1080977172749623354),(1984,7600716159789227188321),(1987,1008911880251736097),(1989,57128054056024804384047118),(1991,6862891410292029530143),(1993,128655343992862),(1994,7600896314764337471503),(1995,16644522104),(1996,15704998013),(1997,1917114),(1998,1008893188419584033),(2001,128657894359136),(2007,8892344060109743456401),(2008,1058457524204880006),(2019,8855495607955443761286),(2021,927827291655610446),(2022,963853891463290969),(2027,8265069192108837552161),(2028,8855446074956612452486),(2030,12886425664),(2032,927842136874475591),(2033,13825368142),(2036,255042247670909137507758366745),(2037,15772278855),(2038,14362239062),(2040,1058470170803527819),(2042,12483493912),(2043,1523895),(2045,869290946692645017),(2047,1058448727910498350),(2049,9150454359204419666040),(2052,326709291443578763060133405436107263696928),(2054,842260551761551505),(2056,1080993118353481875),(2061,58639839069354975732777094),(2063,8855279415932480438384),(2071,8486367051903113371681),(2073,8670987616130876784779),(2074,8265069192107898028065),(2076,8634085111984552419361),(2078,8634085138376321482785),(2079,8486466157489234174016),(2082,864776898683871263),(2083,8634085138375918829601),(2086,67705232969259177191153689),(2087,11437526317883373985814),(2088,123709554925713),(2091,1085463728604979342),(2092,16926990787607296603275286),(2094,96723215973969593341706272),(2095,1121502421430042769),(2097,8486322008206566809616),(2102,86441110935733452277014553),(2104,7158178969948368552070),(2106,8855473083357954695207),(2108,123709554942097),(2113,255039526444008785631066185753),(2114,299605367821352953635194265625),(2116,96768432914478),(2123,255039526407083772286255489046),(2130,12618117929806504124441),(2131,10551893420373029634070),(2134,505132735110898818910633672840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52433c84f90c01 0xb47fb82bd0852 0x5563028a708293 0x9f40a489b50b9d) (w 0xde41f641498852 0x96e0be8bc70816 0x1d6c2918dfb0b31 0x9f638c8721140e)) (q (w 0x53c06c801b0825 0xeac3ee401b80a2 0x129404c42bd922e 0x1ef21ddcdcb0617) (w 0xfbe62783b91ff6 0xfd641a81f911bd 0x10fe4f7868f0221 0x1012164c2c30591))) (q (q (w 0x14f4525444194ca 0xf9457d444388c6 0x111c16484458046 0x1102226c24d0492) (w 0x1304220c4470892 0x74407185e8889f 0x1e64398812913b2 0x2e9435f872b089e)) (q (w 0xba4068444f88c6 0x10141fb8c3b043e 0x26dc17a830500fa 0x34613787710d82) (w 0x2784777844f0f3d 0x182406885fb034e 0x10a441e84c1089a 0x37fc12684470592)))) (q (q (q (w 0x92421f8747007e 0x110417a40d1855a 0x9bc15680d10dfe 0x10fc3a38429107a) (w 0x37fc16484c1007e 0x3461248447049a 0xa1623185970509 0x1afc14281a713c1)) (q (w 0xbd437d86ff1402 0x20f41378731080a 0x299442984c1007e 0x10a422482ad01a2) (w 0x93412484470592 0x21b421f87471bfe 0x54c57d40d18492 0xa167ae824882a7))) (q (q (w 0x9241428b110889 0x254c08240d181a2 0x5406842858fd2 0x1016634803e8593) (w 0x2e0a21fc9f70849 0x6ba220c3ab022e 0x3e3c40c44458c2e 0x1ce0c480728893)) (q (w 0x11364db897b0715 0x203a227c54f1aa5 0x7b449744578d1e 0x24ca22ccecf19da) (w 0x3c05f445b8c4e 0x83449840bf8012 0x24c222fc8d50f7e 0xfd449d4465a05e))))) (q (q (q (q (w 0x11ae725803e87eb 0x2372237d0451069 0xcbc01f4473902a 0x11e62e781a6865f) (w 0x322065c0cb11b1 0x3260f2825b190a 0x1de40ee81330fcd 0x2024064819303fe)) (q (w 0x8c0f2835704b6 0x6345ca40c99db2 0x79406481ff879a 0x312c70940c98046) (w 0x1f043f38bcf189e 0x20b422d81f703e6 0x2892064c5950192 0x219a22dccdd0e52))) (q (q (w 0x202422d83570e52 0x40f48239039040a 0x8c76c80c911ae 0x287a064c1e50b2a) (w 0x33741e6445b8432 0x12161e882190046 0x1f0410c89c51a7d 0x286c69f448f88b6)) (q (w 0x22f42478a290ef2 0x116c3e08219090a 0xc39a849a88b7 0xb141928dec8007) (w 0x70c16d805d1c26 0x102c0c4835107da 0x20247cd82251b42 0x25942bc8ed90b06)))) (q (q (q (w 0x14ec111896280bb 0x118c26689108387 0x4444aa42db88c2 0x1494618807d05b6) (w 0x281c3af86e31db2 0x17406485990eae 0x20b408588a10252 0x70c080892308b6)) (q (w 0x17608089231db2 0x15244b185951309 0x1a20e1c05d0fce 0x1d7c329871316fe) (w 0x18c216dc59904e6 0x177c1f38325865a 0xe24385878b0d16 0x70c0d38923023a))) (q (q (w 0x1f9c56e89630756 0x3b6408588a100ba 0x3b640888023068e 0xf9e1e88f9a8387) (w 0x1b3435f80d90825 0x11a43888051011a 0x36841a384410712 0x20b408b83e7117a)) (q (w 0x70c01f80c910b2 0x152408588a10756 0x1743f38add12c6 0x39bc7cd40d99012) (w 0x36640488f701b2 0x228408e81011245 0x40602e87e70216 0x122425883c31d55)))))) (q (q (q (q (q (w 0x2af434580ff01fa 0x5340a78599198a 0x1c2c366875b0f16 0x3b641a383890e22) (w 0x3f62a483ab0046 0x2b744b180d90202 0x42c450805d0fce 0xfa02ec0c91282)) (q (w 0xd0401f40d98646 0x406159803e81ff 0x9bc77782a30719 0xa8e78b803e8387) (w 0x27ac159c6a104e5 0xe221a0c3b31d8e 0x1e543c587131d36 0x166400e807087cf))) (q (q (w 0x1c4c3ab814f0716 0x1d4c50381750d9e 0xfa00ec8971712 0x84c12d4071856a) (w 0x216042803e829f 0x53400d819f0b31 0x281c37186cf0eae 0x2e24525801d0ea6)) (q (w 0xa8a00dc3ab112e 0x280c082401d856a 0x280407b8522829b 0x1e8a07bc98d13d2) (w 0x8e43e584df00e6 0x3fd400e86d90eae 0x1fbc08587d30fda 0x91c01f41758f9a)))) (q (q (q (w 0x3843a18408833f 0x42c18f814281c3 0x91e69c803e8427 0x96e15a8977162d) (w 0x1d2151c18105a1 0x8fc17a40758646 0x4c05f423f8482 0x50e1908142817f)) (q (w 0x245a120c129023d 0x30c215ac4dd1df2 0xef43b342d19416 0xb8c6b143218b52) (w 0x3f5c171835e8647 0xd7e0e3890311c6 0x10f21f6c1050fad 0xeb435c84098866))) (q (q (w 0x173c08843ad89a2 0x10ce2bc83ba8827 0x3da19cc4e90671 0x30bc09b445b8252) (w 0x11a661782c6826f 0x4940e744858776 0x12260d38ea2824b 0x59a023c04706c5)) (q (w 0x16241854167837e 0x123e79087c88617 0x2b9c24dc1290911 0x3fdc4b8811f074a) (w 0x173c46283db07ae 0xf9e1f3868a87af 0x1f2224ecb2d0539 0x4a40c344a18792))))) (q (q (q (q (w 0x10ce2198ef8894f 0x22a41d2849b0939 0xf5c7fb88c512e2 0x27401f43d78b9e) (w 0x126e5a687fc813b 0x130c25780570005 0x3cd202bc1270007 0x127676389990d42)) (q (w 0x3a8c46188b51c22 0x67474e8ff48963 0x6762c4857309d2 0x9c42f4840f0e91) (w 0x1c2c5658e350372 0x8438c807d0ea6 0x1fe4762835902de 0x12c47cc819d019a))) (q (q (w 0x5b423c8ea30252 0x230c41f85cf07ae 0xd7444684131176 0xc8c23340219fee) (w 0x1004136898d1402 0xa7482c86dd019a 0x12c4094874d1dd2 0xd7401084791d46)) (q (w 0x22bc46188bb111a 0x1a4c2098ff707ae 0x2c43b1402187ae 0x19c5818acb092e) (w 0x72c0b687a082df 0x9b63538c30833b 0x2b2a010c0211fb9 0x31441a64271809e)))) (q (q (q (w 0x840fc8cc28647 0x285c1328ff4869b 0x71c1a6815306c6 0x3f7401081f503e2) (w 0xe8418d84248043 0x496047812483eb 0x9963d1822507dd 0x1720cec99d0339)) (q (w 0x1fda18dcfa30d32 0x6721a6cb0d07c6 0x67625284330a76 0x2d6436e863d1381) (w 0xeac0948c31170a 0xf5e6e5824c8743 0x16821f7c09f13d9 0xcac1044401858e))) (q (q (w 0xee46278ffb017e 0x7a422b40bf83ca 0x2d542ae82c683d3 0x1cdc3fc42099aa6) (w 0x1f540f781e70f5e 0x10c20f3c8af021a 0x32449941ef85f6 0x7441ec89bc8193)) (q (w 0x17449941d185ce 0x133c61c8c2080bb 0xa8615087ee8773 0x3c42207c1290339) (w 0x3a8c5588f97033a 0x69c751812912d6 0x47c34986970636 0x3d52212c10b1986))))))) (q (q (q (q (q (q (w 0x213c7cb8187033a 0x104c258cea31562 0x91612283208967 0x3862190c19d1f2d) (w 0x99453044b589ba 0x3d4c732861c84cb 0xc6c0e3826584ca 0x12e621281f303ee)) (q (w 0x12e401f89d9109d 0x7ec03c81290826 0x10940e4810b008a 0x12e666183dd07b6) (w 0x71c0fb81f304c9 0x104c42742659986 0x1f45658b908987 0x71c261826f03a2))) (q (q (w 0x1140fd80790252 0x99401f84b90216 0x35a132c31b084a 0x6740b740d7814a) (w 0xce619c8b0282df 0x18c431785f10889 0x42c094834c884b 0x6c0ba434d838e)) (q (w 0x3d5443483b507c6 0x293c7cb81b914ea 0x1a4c5588413038e 0x3a8c0b9834d0636) (w 0x47c1328697034e 0x5b40b9834d02de 0x3a8c18d8ab10216 0x6e34b8265034e)))) (q (q (q (w 0x69c751810b0481 0x5d60d384b282df 0x5bc0e586dd1402 0x6e18d86970036) (w 0x213c08f8b9113b1 0xfc20981c70216 0x4c60b681308483 0x4c47518ab10641)) (q (w 0xf6c1ee816f0482 0x1a5c0b741318d2e 0x74613781d08483 0xc860e3884f1722) (w 0x280420983870961 0x4c412081cb0dba 0x1fba00dc31b0036 0x10dc59784190332))) (q (q (w 0xc6c349832d18d2 0x6c0f981e504ca 0x276426141319986 0x4a40e483db07ba) (w 0x6c02281fb00f2 0x4c401f810b1986 0x4a420983208333 0x6c02281fb00f2)) (q (w 0x4c401f810b1986 0x74442741c98332 0x6640e48acb00fa 0x1140948131007e) (w 0x330c00d81fb00f2 0x6e209810b0636 0xe341c58361084d 0x146028826f011a))))) (q (q (q (q (w 0x22d40bd80bf0891 0x4a423c8ea2811b 0x6c098c10b111a 0x173c0ce84888333) (w 0x2ac446188b50332 0x22d47bd81c98036 0x30aa0e8cf9b0036 0x1440e7424189f2)) (q (w 0x99637187130396 0x23600d81c70119 0x118458183ef1591 0x2e94291852509d2) (w 0x30ac2d385c90ede 0x23401f826f0643 0x104c45d88bf0bc2 0x4a45588e111186))) (q (q (w 0x42c44681fb00f2 0x74422481f70f5e 0x3dec00d81c7116a 0x2367cd801b116a) (w 0x1f40b8cda702e1 0x1b8c75181cf024a 0xcb40ba8753034e 0x22c445a810b111a)) (q (w 0x2340e485cf0332 0x41a541258036 0x1bcc381838d0562 0xea436e86b113d2) (w 0x3c5c76a82cd073e 0x9bc7ca8e4313fe 0x6642e78125007e 0x22dc0e381c91162)))) (q (q (q (w 0x223420988bb107e 0x6c55888c30216 0x177c19041258bf6 0x223401f826f1816) (w 0xd8435941758216 0xe341c582cd01c6 0xbd417990a7209e 0x1d4c36086e30e26)) (q (w 0x5d44588f95030e 0x1ebc2e7803f04de 0x5ec05f8e110252 0x7ec03c81f70892) (w 0x20fc45b81c7024a 0x42c44684131176 0x6c55888c3116a 0x292a00dcf9b011a))) (q (q (w 0x1f43ea8f791fd6 0x2ac45778acb04be 0x104c2e781a71d46 0x2cba046c01b115e) (w 0x3fec3d788b916e2 0x22bc00d82330792 0xeac0af8104817f 0x3a8c46187d51ef2)) (q (w 0x69c7518463017e 0x223420988bb0426 0x1f5205fcab10216 0x390c8428c890792) (w 0x173c05f803f04de 0x1784098808d1162 0x223445f8ab11186 0x104c08588af1176)))))) (q (q (q (q (q (w 0xeac1f3408d8036 0x35847fa8541023e 0x3d4c7cb8db906f6 0x42c0d38ea315de) (w 0x5bc3498ab10826 0x6c0a9808d0d2e 0xe1c04640bf838e 0x496612801a81c7)) (q (w 0x496092817314e9 0x71c00d81530219 0x6e40828ff48263 0x1b7450081311f2e) (w 0x38c75181250396 0x1a5c0b78ab10826 0x1eb2071c0bf011a 0x281427085331aa6))) (q (q (w 0x1fdc751817308c6 0x228c02f8895034e 0x42c05f80e3113e 0x1a5c0b7801b0826) (w 0xc9405a408d811a 0xb1c1bd8d53091a 0x2b2c5a483bb0b0e 0x71c05fc0671b96)) (q (w 0x5c2071c08d0036 0x1d4c03e808f065a 0x3fa42928a4b007e 0x22c43ea8f7908c6) (w 0x3a8c55884131176 0x4940a681ca811f 0x3fd408f8ea3011e 0x69c7518f970372)))) (q (q (q (w 0x104c085816f021a 0x173c558808d0036 0x168a046cf5d01c6 0x46c7fa408f97be) (w 0x6c08681e70d26 0x54c085808d008a 0x1b200dc01b038e 0x1b61e482090656)) (q (w 0xb0a00dc01b1f35 0x352c052849709f2 0x19c2528b031596 0x12540998ebc811b) (w 0xfc58088e71656 0x24840ee40a58982 0x125456440e3831a 0x9344e28ac3015e))) (q (q (w 0x2941768c2b01c6 0x296033810b094a 0x294071c1ff0045 0x40ca092c01b1aba) (w 0x2844444131958a 0x6442558612829b 0x344c21c4153801a 0x10da0afc10b065a)) (q (w 0xcb40af8b2f0276 0x5be00d8d5c8277 0xcc26f814d0f85 0x1374172875d19b2) (w 0xb2a019c10b057e 0x81a0b8cb870322 0x1fa40b9c7530e26 0x32143ae8d05050a))))) (q (q (q (q (w 0x1374172895718e6 0x69c7518033007e 0x4942e7816f1eaa 0x330c0928f551e4a) (w 0xce2e781111562 0x5d67aa8d0519c5 0x2ab20b8c4ab02e1 0x4120baccdd02ea)) (q (w 0x3fd40bdc20713fa 0x4ec01f817102ea 0x3e5c0dc853b173e 0x88c088816f109e) (w 0x173c01981a71d46 0x1da019ccc3024a 0x6c7c9407795c6 0x301c3de401b80ee))) (q (q (w 0xcc00d40778832 0x6e085811f024a 0x2c00880d11615 0x184418d4033802a) (w 0x5422388af01a2 0x6c225800b0022 0x4745908a968037 0x2b22092c7dd057a)) (q (w 0x225c3d0846103a6 0x10ca09dc4a5023a 0x3e5c7fa813b142a 0x69c7518d7319ca) (w 0x5bc10e82190b9e 0x3f200dcab10036 0x6c7cd413b823a 0x884052401b9986)))) (q (q (q (w 0x3d4c0368a2a82e3 0x1b611080a51eaa 0x2aac50b83c91fe9 0x1b401f826f09c2) (w 0x3d4c7aa85e100db 0x854751884f1f2e 0x5bc11080a5034e 0x154a0bac01b0b9e)) (q (w 0x2bec4f9837d079a 0x5d42258451002a 0x6c0b782210b9e 0x646195803e82eb) (w 0x10020bac1751f35 0x5d20ccc5a30aba 0xc142b041759562 0x7261108414838f))) (q (q (w 0x3a8c7fa81b902f5 0x173c7cb81a7021a 0x213c0e4803f02e2 0x5d400d816f02e3) (w 0x29a20bacf5d1f36 0x154417f859d0be2 0x5d655881748393 0xfa058c0b1007d)) (q (w 0x2b401f41d184ee 0x2e617680b8815b 0xfa05ac2ed0169 0xca401f41d385fa) (w 0x7fe196803e83cf 0xcfa109c2ed0589 0xaec01f423385da 0x286050803e84bf)))))))) (q (q (q (q (q (q (q (w 0xfa13bc31f007d 0x152c01f428598f2 0x80e101803e8577 0xfa161cc5d007d) (w 0x33a401f42c599b6 0x89e113803e8597 0xfa179ca37007d 0x351401f42fd9be6)) (q (w 0xc6e67b803e85ff 0xfa18fcd03007d 0x37dc01f43219c12 0xca61768bd2864b) (w 0xa0a13ac275007d 0x2ddc01f428385da 0xcb63b0803e8657 0xfa14fc29f007d))) (q (q (w 0xbb447d433f9c92 0xd8617685fe869b 0xfa1bec52f007d 0xbb47b243879cd2) (w 0x99e133803e879b 0xfa1edcbd9007d 0xb7401f43dd958e 0xbae175803e85bb)) (q (w 0xfa1f1c9df007d 0xbb414343e7909a 0xfbe176865e850f 0xfa0aec2ed02b9) (w 0x10ac01f44018bb6 0x10664dc803e882b 0xfa215c91b007d 0x1fc01f42f985f2)))) (q (q (q (w 0x1116510803e80ff 0xfa169c2d3007d 0x1c9401f43fd87fa 0xcd619a803e888f) (w 0xfa224cbd7007d 0xa6401f4097812e 0x112e34d803e8533 0xfa228d057007d)) (q (w 0x263c01f44618a3e 0x1236300803e8913 0xfa24acef5007d 0x24c01f43c5878a) (w 0x5460a8803e8127 0xa3a097c12f007d 0x41c401f428f85da 0xe601c803e8963))) (q (q (w 0xfa03ac075007d 0x14c01f42bf857e 0x29e053803e80a7 0xfa153c2a7007d) (w 0x62c01f437786ee 0x5e617681788317 0xfa259ce07007d 0x96c01f41498292)) (q (w 0x12e6740803e84b7 0xfa120c2ed0481 0x57c01f40d781ae 0x5360a6803e82bf) (w 0xfa176c3b9007d 0xb5401f41438286 0x2c00882c8807f 0x1e60fd80788593))))) (q (q (q (q (w 0x5bc00d81e50149 0xcc6ce8fc685ab 0x53614c814d0142 0x321466e8d051fb1) (w 0x7047fa429983ca 0x9bc14c8f971ea6 0x1e40f28c85029a 0x31cc16a816f0036)) (q (w 0x53616a8cc105aa 0x1ca430288cd03b9 0x10dc541862f02fe 0x101415f815f0872) (w 0x1da0afc10b03fe 0x6340bf825504ae 0x2f40f081dd0136 0x1de19e8b2f190a))) (q (q (w 0x3e5c292853b1985 0xe2c3888ba50372 0x316c1cc8077021e 0x6c03c81e5067a) (w 0x3394661407782de 0xcc0af826f00ee 0x5340b7801b03ca 0x1de558884f05aa)) (q (w 0x5bc00d81e501c5 0x77a00dc41300ee 0x7ec0f281dd10be 0x6c085811e80ef) (w 0x129401984848037 0x2060ba80810036 0x2040f280a502dd 0x85403640819f36)))) (q (q (q (w 0x3d544278f970bc2 0x5bc040801b1ea6 0x6c0b8817500f2 0x3d74558841302de) (w 0x6e085811f1f36 0x1b600d80211ab9 0x22ac5ea81a71c21 0x230c00d838506ba)) (q (w 0x29625c806c8103 0x337405ec0a70509 0x6c10581a5058a 0xf6449440e383ca) (w 0xc4c1378081136e 0x2064dd87191326 0x22c420f83d3139d 0x1e5423187230e26))) (q (q (w 0x17841378f711342 0x2f20a6c53b074a 0x112c1628f671cc6 0x2f60f2820b034a) (w 0x10ca0afc01b1fb9 0x204427416f8eb6 0xe9405282411ea6 0x232040ca6f02be)) (q (w 0x83453a8a1702fe 0x6c0108cc3040a 0x296040815f00da 0x213c0a682bf01c5) (w 0x2946618f531eba 0xe14040807902be 0x1c82040cf9700da 0xe94407885702de)))))) (q (q (q (q (q (w 0x7c459849c814b 0xe941c288c5034e 0x29b450b40e38b9e 0x5fc3af808d0e46) (w 0x69c00f80a50866 0x173c25c80e30d26 0x1b400d8021070a 0x57a052c15f074a)) (q (w 0xba431640e381c6 0x34c06785df0422 0x114413488d31342 0x36ac50b832f0142) (w 0x11e400f816509be 0x1a4c4278f55057e 0x142450380e08143 0x3b1479a8b5d0e32))) (q (q (w 0x2cc79340e1874a 0x3341e983d50422 0x285c26884d701c2 0x7c0b284df1b56) (w 0x1a4c050826f08f2 0x293c7aa884f01c6 0xe1400d80a50b9e 0x57c1d2808100da)) (q (w 0x11ac0e240a19986 0x29615f80bd0592 0x27bc059c497183d 0xe2c1a3810f15da) (w 0x2f60bf83a5139e 0x48c2818c0909d9 0x149429086890b52 0x26ac5d2878b1dde)))) (q (q (q (w 0x38638787110e16 0x1a4c57680b31081 0xe2c05e8347021e 0x3d540dc80e1139e) (w 0x9bc0bf81d9011a 0x173c4278a75142e 0x83410581a5014a 0x14ec0af83a5040a)) (q (w 0x6c01085fb070a 0x1e40f2808100da 0x867cb8cc30142 0xfb2040c2e306c5) (w 0x1714082408da07e 0x1c643858a070082 0x3342a08ec51782 0x69c10a8ff5003e))) (q (q (w 0x173c1c2801b01ea 0x213c0af83a51eba 0x71a00dc06d0042 0x7f453a40a191e6) (w 0x57c07a82151fea 0x84036801b1eba 0x6f42ce401b9f2e 0x6e558801a8043)) (q (w 0x12946e5858d0131 0x26617181b480db 0xa2052c32f01ad 0x398c4f740b38a6a) (w 0xe61078039058a 0x4da05ec11d01ed 0x19dc28e84a506f6 0x35e10b8c9e819b))))) (q (q (q (q (w 0x6e2e781110035 0x794483826308dd 0xfd401c880e81c7 0x48e19785608073) (w 0x6e08f801b1f35 0x31ca08fc2e30fe1 0x137437041379a0a 0x15741638d98829b)) (q (w 0x1344204415fa0f2 0x5c607d885282df 0xe0c6ba8c832099 0x6a0bac1e51dfe) (w 0x5fe1e8801b9fee 0x63600d84f90919 0x118424584ab0bb1 0x34740e9832103a2))) (q (q (w 0x3b8c07f81831bb6 0x346a0d2c01b091a 0x32ac02180371592 0x6340d288cf009e) (w 0x233a01bc01b1dc6 0xde01b810b176a 0x146c12380b10499 0x3b8c24484a505da)) (q (w 0x96c49240438036 0x228c0d3882f0bce 0x7a0dcc01b083a 0x20944c081a704b6) (w 0x6f600d841d1132 0xad403886a31151 0x1df43ad8b05156a 0x1c7c39086d90ed2)))) (q (q (q (w 0x108c0dc81bd0e32 0x10ac0c483051f0e 0x7c1f483f107e6 0x12342d381a70906) (w 0x1074771818d0086 0xa4a01bc01b006e 0x18442528db7033e 0xdc1498ee309f2)) (q (w 0xde01b84290036 0x91c27c84290085 0x88a021c01b094a 0x6a01bc037031a) (w 0xc6425640718686 0x6c5c983f10576 0x6f61a8801a831b 0x6a0e0c4070035))) (q (q (w 0xb0400d41c58572 0x766771801a838f 0x6a0f0c45d0035 0x65400d4197832e) (w 0x6260c4801a832b 0x6a0c9c1930035 0xf9400d418f831e 0x8161f0801a83fb)) (q (w 0x6a0bec17d0035 0x60400d420d8816 0x9061f4801a8303 0x6a14cc3eb0035) (w 0x5fc15842b587e2 0xae60bf834a8563 0x6a080c1010035 0xd5c00d425f84be))))))) (q (q (q (q (q (q (w 0xb161ef801a8583 0x6a15bc2b70035 0x2d8c00d42c9968e 0xba627d801a85ab) (w 0x6a176c51b0035 0x2ba400d4319906e 0xc5618a801a8687 0x6a1a5cc950035)) (q (w 0x294400d42bb8576 0xd5e633801a86a3 0x6a165c2cb0035 0x3bcc00d435d9ffe) (w 0xe16547801a86f7 0x6a1dccd010035 0x2eec00d42298452 0xf4e26c801a87a3))) (q (q (w 0x397a1eaccfd0035 0x132400d43d982fe 0xc7e18f801a87bf 0x6a190c3210035) (w 0x5fc21343e19e96 0x3960bf80e487cb 0x6a192c3250035 0x393400d43e9a006)) (q (w 0xfb62f2801a87d7 0x6a141c2830035 0x406c00d43f1a01a 0xa7e14f801a880b) (w 0x6a203ced30035 0x53c00d4409a03e 0xd361a6801a829f 0x6a1b0c3610035)))) (q (q (q (w 0x183400d440b9fe2 0xd9e1b3801a8827 0x6a20fc5b90035 0x1fd400d43db87b6) (w 0x10de245801a884f 0x6a21ccab90035 0xb7400d43dd87ba 0xe561ca801a85bb)) (q (w 0x6a170c2e10035 0xbac00d444b9d62 0x1146283801a85d7 0x6a1f3c3e70035) (w 0x3fc00d43ef87de 0x117625e801a81ff 0x6a233c17f08cd 0x299400d446b9e62))) (q (q (w 0x106620c801a88f3 0x6a215c42b0035 0x183c00d42f985f2 0x122e0bf86b2890b) (w 0x6a123c2470035 0x2d7c00d44b9945a 0xf60bf803c897b 0x6a145c28b0035)) (q (w 0x3a400d44c18c32 0x2ee05d801a81d3 0x6a0c1c1830035 0x122400d446188c2) (w 0x1236246801a8913 0x6a261cda10035 0xf1400d4495892a 0x24e049801a878b))))) (q (q (q (q (w 0x6a187c30f0035 0x2e4c00d412f825e 0xa06140801a898b 0x6a263ccd70035) (w 0x93c00d4185830a 0x12c6258801a849f 0x6a03ac0750035 0x40c00d4107820e)) (q (w 0x14e029801a8207 0x6a02ac0550035 0xddc00d42a7854e 0x62e0c5801a86ef) (w 0x6a264cea50035 0x2b8400d42a38546 0x216042801a899b 0x6a00ec01d0035))) (q (q (w 0x1cc00d425b84b6 0x1460bf80508037 0x99a039c17f04c9 0x3b620bfc37b082e) (w 0x125c1454265806e 0xb4c133c4b103c2 0x40405d82791a3a 0x8e43fb437b84be)) (q (w 0x237a20bc8a71152 0xb6c267c691074a 0x15cc13e8579159e 0x7c26d81290a76) (w 0xb4c1bd8305034e 0x3b0c068827903fa 0x3c1c2d68dfd0046 0xdc2da830f035a)))) (q (q (q (w 0x88c12f810104ca 0xa5c22442db84ca 0x6b4068827918e6 0x97c16d8101061e) (w 0x2c455342db806e 0x8c223c1e1088e 0xb6c1328037061e 0x99601b836d00ce)) (q (w 0x111416281ef0fdd 0x8c3488f4d0236 0x1140f2830f035a 0x97c08080370192) (w 0x1a441fa41ef84ca 0x99401b80c903de 0x1c43488f9c83df 0x1a4401c42db8192))) (q (q (w 0xb6c1b1838f0336 0x99401b80c903de 0xb4a01bc0371422 0x2bbc0d7403983ce) (w 0x8a064c0b108da 0x76476c41ef83b2 0xa7c01c81da84cb 0x7f4162826503c2)) (q (w 0xdc0ec825f03de 0x76e01a84f08073 0x106c0dd81b301a9 0xd0c0e9829b1816) (w 0x141407c83350026 0x2141ed8485098a 0x223c3a6881a8377 0x7be39186e30846)))))) (q (q (q (q (q (w 0x20944c0825b119d 0x7bc3af8db51132 0x7fc19781a7003e 0x5b40c4842b060a) (w 0x96e12082b507e6 0x3ec41e8847b0815 0x74c77381d108c2 0x6f416083350402)) (q (w 0x1d402181db04b6 0x3b6412dc039006e 0x15d42a3862c8537 0xdf40e8825500c6) (w 0x74c77382cb2112 0x6f416083350402 0xe412d829b0046 0x118201cc03700ea))) (q (q (w 0x27421b837d0376 0x624196832f05fa 0xbac1c78f87138e 0xdc03a81d90086) (w 0x2741e241d183ca 0x294256849702b2 0x624196832f1db2 0xa9c1c78f87138e)) (q (w 0xdc01c81e503a2 0x7640dd84368073 0x29634789a6813b 0x54404e8321065e) (w 0x1d40ec80430796 0x3b6401c80370446 0x62a01cc0390446 0x10dc20982f909f2)))) (q (q (q (w 0x18dc1cb409d83b2 0x106c1dc82590126 0xc8406c82290482 0xb8404e8197032a) (w 0x27608581d904ea 0xe401b81599422 0xe60b88762806f 0x5fa0b8c1b911b1)) (q (w 0x131415a824b0162 0x7f401140b1862a 0x6e610280228317 0x76404983b902c1) (w 0x5b403e808482c3 0x23520e5c1cb039e 0x237444788cb094e 0x74608184f0839f))) (q (q (w 0x2b40424229806e 0x16b212cc2bf08c2 0xc146b9905d04fa 0xa2c0f082ff00fe) (w 0xdec087815707fa 0x7c03380b105e6 0x64c12c85b50206 0x12b203fc0370452)) (q (w 0x8c0d684db05ba 0x64c12c825b8326 0x1fe03f80370452 0x95412b80710189) (w 0x29c18d80d110a6 0xe1c0ef8ae3015a 0x1fc0f2803f07c6 0x8a401b819304b2))))) (q (q (q (q (w 0xf601e8104807f 0x118203fc1851551 0x24c4508819f05d2 0x64c0ac8293176a) (w 0xfe01f80370832 0x36fa053c1750181 0x13e41ee820106e6 0x2b612c8437098a)) (q (w 0xdc0c9803f03b2 0xdc56e803e806f 0x3160a281e2806f 0xde01f866f006d) (w 0x12b201fc4f906ed 0x5660ec84b109ee 0x161463f829705ed 0xf742358013016e))) (q (q (w 0x131404284b707ce 0xaec0ac818d090a 0xfc27c803709e2 0x1c1328484807f) (w 0x121c2b9403f807e 0x32413341598b0a 0x10c05885b5034e 0x2c601b815900ce)) (q (w 0x3261e8847b0655 0x12542468471020d 0x74c10182df066a 0x13140648461005e) (w 0x764042843707b6 0x97c1334107806e 0x5fe262817e82eb 0x16d40ba84db0569)))) (q (q (q (w 0x5fa0c2c03f020e 0x92c0c2857700c6 0x16d40ba8315056a 0x8a0bac03f020e) (w 0x12b426d803f020e 0x2c40838175000a 0xf24240403f807e 0x5fe262801282eb)) (q (w 0x1fdc45484030845 0x16720c2c88f00be 0x12340a884f10606 0xdc30883e70ada) (w 0x99401f8ed909f2 0x10c0c5803e831b 0x6e42238240833f 0x12240c6803f032a))) (q (q (w 0x223a0cfc043033e 0x2c34037829d20b2 0x80c11881608407 0xdfc19282690056) (w 0xfcc16f841b068a 0x50c14b820082c3 0x3ddc27084808287 0x7343a681b68407)) (q (w 0x6141018ee8836f 0x50c0db86d90e32 0x5841208347037a 0x7c0b8830503b2) (w 0x17843124143834e 0x2c1416b881b106a 0x7c0a1882b1066 0x6942d381a702e2))))))))) (q (q (q (q (q (q (q (q (w 0xc84182848d1f8e 0xdc0c48197032a 0x7640c6803f02da 0x41740124143833e) (w 0x1b64134871906ba 0x1bc14881cb20b2 0x16840df8236804b 0x624308856d0b3a)) (q (w 0xc8419781ff1cf6 0xac1ae416183b2 0xa744474027804e 0x1f32012c06f004a) (w 0x205c4198dc9020a 0x59c3a98b0d004a 0xdfc1f9802703de 0x9346ed82410126))) (q (q (w 0x79c0b0831f0906 0xc8473d830503fe 0xfc0b68197032a 0x7c03a81d9033e) (w 0x63401b8143034e 0xae01f818b004b 0x1112082c03f0642 0x6340c1810504ee)) (q (w 0x12a082c02b004a 0x110477484e102ea 0x3b0c24f8f6f1e0e 0x133c54d4143803e) (w 0x9041a3814282c3 0xac082816d0372 0x6340cf8025034e 0x946fe8037007e)))) (q (q (q (w 0xc840de8334820b 0xfc082802b0046 0x2da012c025031a 0x9dc0c182270012) (w 0xc841b181911a3a 0x13c408380c90312 0x76401281fb0086 0x48c04c87a48057)) (q (w 0x814034409983ca 0x2d5419f856b0f2e 0x1a405585a080d3 0x7940fd802b031a) (w 0xfc0c48025006e 0xac0c483628057 0x2c32012c025007e 0x123476c402b834e))) (q (q (w 0x10c0e4403f89f2 0x6ea021c037004a 0x76421b83e702a2 0x3b64021807509f2) (w 0x15b4010403f807e 0x3b640ec8611096e 0xfc27c8025006e 0x744010c0250446)) (q (w 0x41c058825a804b 0x960108193004a 0x8a01bc08d11b9 0x2b4010403f886e) (w 0x840c981d9004a 0x8456e80248043 0x132427c8acc8043 0x52404284370826))))) (q (q (q (q (w 0x3f1a012c1d90042 0x524021c195032e 0x8404e80250042 0x1d1a010c0211422) (w 0x442012c195032e 0x2262034c02104ca 0xb1c2b9407581de 0x276262823a811b)) (q (w 0x2ae16f85d703a5 0x121426283db0026 0x2b60108069091a 0x2dc05682970585) (w 0xaec2428007013a 0x1a401f8021010a 0xfe01081111db2 0x2f72034cf3b0841))) (q (q (w 0x10dc2628201066a 0x994010803f0802 0xe94168403f9db2 0x8401f8110810b) (w 0x15c45878510807f 0x62c01f409d8932 0x93412340ad83b2 0xfc2528195032e)) (q (w 0x2c60568021082a 0x283a021c043007d 0x4bc064c68f1bb2 0x10e05880210086) (w 0x3be07f81c11bb5 0xa12021c0431db1 0x108c42340b7816e 0x41636c871907e6)))) (q (q (q (w 0x6140b3806f1dd1 0x9041a3837500ea 0x1c643ab8db5020a 0x6dc36e86d913d2) (w 0x19dc00f8b070772 0x2dc04980270012 0xc140ff832f01b2 0x6540cb8e7b0642)) (q (w 0x100401f816d0312 0x2c401080ad0086 0x3bc21a40279db2 0x12cc07f848d063e) (w 0x11ba021c1e50042 0xfc02181890d1e 0x10e76c8027015a 0x3b9a03ac099138d))) (q (q (w 0x1d47c3832f0302 0x79402182a70132 0x444056803f004e 0x19ac01086790042) (w 0x14c08840278042 0x9c0108101007f 0x1234055841e8087 0x9c021810300aa)) (q (w 0x840888ed90042 0x10c130803e8087 0x8433580270042 0x40c04b8054807f) (w 0xfc01380211db2 0x8433c80210222 0x9e27c806c8043 0x3c4449d403f9db2)))))) (q (q (q (q (q (w 0x2d52021c68f141e 0x10c278844f058e 0xfe01f80c9007e 0x32482f82350085) (w 0xfc0e28279004e 0x13e41a540279db2 0x223a013ced9004e 0x333c81f881b0f02)) (q (w 0xe9435e403f803e 0x257446f8db91232 0x1a3c50788a9106a 0x1b401a8d7b1fda) (w 0x9c01084f91db2 0xb3c64583d880a7 0x2464094909680ab 0x22a4400883512ba))) (q (q (w 0xd47f6868f00da 0x9c0108ed909f2 0x24e15682b480eb 0x1d434780e307e9) (w 0x1f22013c02700a6 0x2972029c86b1de2 0x21ac09485f315f2 0x12e434780351fda)) (q (w 0x1d6010826f1db2 0x76c03a808300a5 0x3b6425c868f0042 0x20d4347895d09f2) (w 0x14e013868f0c8a 0x46c43581631e25 0x1d602281e50d1e 0xfd423782e31e25)))) (q (q (q (w 0x1d404bc68f0236 0x3b6425c8053008a 0x1312013c4f9004e 0x4a40108ed5055a) (w 0x2462029c0351fda 0x14c03e80911596 0x9bc3478ed90042 0x84013868f12ba)) (q (w 0x1a3c454868f106a 0x7041c2843480a7 0x1140f28027012e 0x70c293402780a6) (w 0x19046b8852680a7 0x1b744f48a01071a 0x22a4094826f0e9a 0xd47f6895d106a))) (q (q (w 0x9c0b680210d1e 0x1d66e58730804f 0x7d42e880551c79 0x158c21740558626) (w 0x8bc19e81631ad2 0x9e0138ed8812f 0x1a24343853f0639 0x26ec31d834912d2)) (q (w 0x26340948ccd14ae 0x30c436c87190dba 0x2ae26e8f2c8133 0xe843f740ad9232) (w 0x1f246a983c90a66 0x237c48c80ad09c2 0x7c3478a0f1af6 0x2b6013866b006a))))) (q (q (q (q (w 0x21a449583a50131 0x2b434780351af6 0x9c2e180210cd6 0xe8204cc027160e) (w 0x134405440ad8a82 0x135c27586391802 0x4340b2893b170a 0x254448c80ad1e26)) (q (w 0x1b743478d7b131a 0x19dc00f81291862 0x19ac31085c3108e 0xc72054c0270132) (w 0x295c1fc853f0692 0x35ec1d2845b199a 0x4a461882430dba 0x170c0108035003e))) (q (q (w 0x9c054866b0c42 0x2660138b070132 0x26401080911fc5 0x15041d583268133) (w 0x26458340418082 0xf243e34099804e 0x24ec2078d7a8153 0xd4066866b003e)) (q (w 0x372c3b140ad8d1e 0x9a058c067033a 0x2c1c76c8099015a 0x19e4013c645004e) (w 0x2b633d80268133 0x38ca05bc66f004d 0xf24789409d813a 0x36e427084bb0f92)))) (q (q (q (w 0x35ec7f6891911be 0x2dc010868f141e 0x9c08580ad0086 0x2d4c21040ad8132) (w 0x5bc183830d075a 0x33638c87570193 0x9c347810b11bd 0x3c5c501818681b3)) (q (w 0xebc275840c81c7 0x28043448685184e 0x38cc39d84d1131a 0x9e401783b681df) (w 0x7f403d827b019e 0x1430986110312 0x1601d8139000e 0x1cec31c8a01184d))) (q (q (w 0x1424c8e3301de 0x2742002c305060e 0x38c4001849915b6 0x1421d80038e82) (w 0x110c78980e30242 0x3fb41da89a708c6 0x25744348951006a 0x13e425c85fb0352)) (q (w 0x3ec00c80210122 0x3c4a002c93b12e2 0x150416387c907fe 0xab4292809d1d82) (w 0x184450085550e7a 0x3c5c24c86dd0dbe 0x24ac231802108fe 0xa341888002805f))))))) (q (q (q (q (q (q (w 0x48478983c90f92 0x17ec01781270232 0x21a44a880210122 0x1433d892b08c6) (w 0x246427c897112ba 0x26405b80ad004e 0x15a001ced901b2 0xa002c0dd08c6)) (q (w 0x4142001cf050d1e 0xe4c467402f8a66 0xd4c00140578216 0xa843e44003804e) (w 0x7b40fb88df08ae 0x1a3c001893b03e6 0x31440f487c8804f 0x9c08d87ef0792))) (q (q (w 0xc02281e50d1e 0x1c41068378804f 0x12843f740718986 0x27605487ec8133) (w 0xfd4789834f0211 0x115c00181e50d1e 0x9c0f881eb083a 0xfac22c40278006)) (q (w 0xfd2054c1e514c2 0x794191810b0d1e 0xe013810b0006 0x3c12013c33b0c65) (w 0x92424240038006 0x77401680b8815b 0x31c40f140b783be 0x328a067c0210172)))) (q (q (q (w 0x3e2c14c40d9896a 0x9f421040dd898e 0x35c0ef40ef8746 0x84a04ac09503c6) (w 0xd34242835b04c2 0x2b409f81e281af 0xc22e80210172 0x3fe0758c7281f7)) (q (w 0x2b2c07c807d01b9 0x117415b83cc8203 0xc01080ad090a 0x404476c41038086) (w 0x19ac27c80430206 0x4160ab861a8207 0xc081810792f2 0xd4c00181930086))) (q (q (w 0x4b400b41038086 0x42614480a31dfe 0xc056845d1db1 0x1bc06c86fc8233) (w 0x3ec10b807d00b6 0xfbc33b8a3d163e 0x49206cc0030042 0x1c7448b8895131a)) (q (w 0x35b482e84dd0e32 0x2e460d411b8626 0x1f82091c00d07e2 0x1c7449c8899017a) (w 0xc4c6b6905d0236 0x48c1728103195e 0x7a05ec0210006 0x46417280bd01b2))))) (q (q (q (q (w 0x4dc08d40bd8206 0x35b407b40d9995e 0x1eec0f18d05021e 0x264c1788ec100fa) (w 0x22644dd87190e3a 0x36448589391302 0x841898035003e 0x12141568103195e)) (q (w 0x283c00180bd000e 0x131c25f8c6a817b 0x3e403e80a30ebe 0x3b6430d8acb0866) (w 0x19c05680030042 0x237402d801f017a 0x186a02dc8cf0206 0xc0108ed90202))) (q (q (w 0x19c05682e50626 0x41c05e805b0042 0xc0c98003017a 0x40c33c805680b7) (w 0x1f4062405780b6 0x54c26480dd098e 0x3b640018021006a 0x16c010868f1002)) (q (w 0x25e407f405780ae 0x16c00180570282 0xe633c803880af 0x15e001819300ad) (w 0x10e42bc80ab13c9 0x2b409180f31ae6 0x7ec081802107da 0x64c0ee81df005a)))) (q (q (q (w 0x283c001805703ca 0x36ec05380ca80b7 0x29e0f281df0fa2 0xb4053810900b5) (w 0xc0c981dd03be 0x1f7202bc05703ca 0x3ba02dce190eb2 0xfcc78988a91f9a)) (q (w 0x1a3c00f810f07a6 0x30342628f1c814f 0x18c431785f3155e 0x78c0ee8367018e) (w 0x177425c8123014e 0xc01083ef0efe 0x15c34789a71276 0x17cc606817e814f))) (q (q (w 0x31c55786310c5e 0xfbc3bf84b906ce 0x2e40ee81e30042 0x36006802103c6) (w 0x46433680a7108d 0xc22e80ac814f 0xc1c3c583ce8157 0x9f41c4905d0e16)) (q (w 0x21a408e872f09ae 0x3c4c46f88a91232 0x2b6037868f1af6 0xd46b9801f0c42) (w 0x46409180a700ae 0x13c42e180210006 0x29e79680a7006a 0xe8c292826f0951)))))) (q (q (q (q (q (w 0x3f346d5895d023a 0x7c3478f131152 0x19b43358021108e 0x9741ad8406817b) (w 0x4cc032862f0466 0x184c30280bd1a0a 0x1c24281c50042 0xc02b866d014e)) (q (w 0x34146b980ac80cb 0x1a3c6cf40ad803e 0x13c2056c0ad017b 0x8401a80ad0b86) (w 0x15c05386210006 0x1967968ed900ca 0xa0c20340a78cf6 0x1324202813d02f2))) (q (q (w 0xe633780210072 0xe40a080eb0179 0x19400180a702a6 0xe433d815280cb) (w 0x19479640398006 0xe145fa40659db2 0x114c1b48c3704ba 0x6cc11e85930836)) (q (w 0x13cc07681dd14ce 0x39ac1ea80a309ee 0x2b2c5818921094a 0x19402b80030156) (w 0x2b64098978814f 0x3b640328003014e 0x14a032c06506a6 0x64c032405388c6)))) (q (q (q (w 0x9c13c40658006 0x18140d582a30bda 0x131c0608479038a 0x2dc638812301e6) (w 0x8401c81530156 0x77c01681fb00ae 0xc03281e503ba 0x6ac30283fa804f)) (q (w 0xa8c13c833b08f2 0x92409180f30182 0x4c405b8c71056a 0x8401384f90972) (w 0x77c01681fb00ae 0xc03281e503ba 0xe60308484804f 0xc0c980271db1))) (q (q (w 0x3bfc5208016804f 0x77c01680a3026a 0x5e0f2828903ba 0x4d40608d0500fd) (w 0x194013801702fa 0x87451e40278006 0x42c055800301f6 0xaa457b80d480af)) (q (w 0x164c19b845508ee 0x10e416a801300f6 0x3cc07881c116a2 0xc6410e81dd06ae) (w 0x2940108123029e 0x42c055805708ba 0x1a32032c0270006 0x144c28c85f3078e))))) (q (q (q (q (w 0x70421c80130b26 0x1ea400683d301e6 0x10c278814f0632 0x2ac02b806509f2) (w 0x3b64013810b0006 0x10e04d81de801b 0x340528057843a 0xc0c98003004e)) (q (w 0x19625284cc801b 0x17745a485d509f1 0x53c00684a5155e 0x360018027006a) (w 0x2e841448219193d 0x3476c40278216 0x35a006c0030326 0x87c51e40358072))) (q (q (w 0x3400180ab01f6 0x87c0ee40398cf6 0x3264079809b8172 0x2bd40ae804c8147) (w 0x1ec026c4f104ba 0xad420381c50c0a 0x87c0af81dd18e2 0x28c23c808d197e)) (q (w 0x3401c81530156 0x2462051c0030042 0xab434788df091e 0x33c14c82b507e6) (w 0xe40a980210146 0x26c0f140a38006 0x28c26482b5028a 0xc010803902a6)))) (q (q (q (w 0x51415a4039801a 0x87c5a281dd0992 0xad204dc00d0006 0x85400140a38492) (w 0x16aa01cc039001a 0x13c45a48385194a 0xa0423481dd080e 0x1294735892101f2)) (q (w 0x2ac00680031606 0xc2c01c80ab00ca 0xe41a9800d0072 0x87c02140399db2) (w 0x75c4d68ec08087 0x3c4c48c88a90f92 0x10c01088470d1e 0x1c24282ad001a))) (q (q (w 0xc05680030072 0x3f8429040658072 0x10fc38c8639140e 0xecc2a0831114da) (w 0x3fb478988df0f92 0x10c33d868f1af6 0x194337814112f2 0x84001800d0072)) (q (w 0x4cc05580348073 0x86c0ef82c903ba 0x84001800d16ce 0x7740998118806b) (w 0xe41648b670436 0x42b201cc00d0006 0x417c62d8b39054a 0x4c0a7845d066e)))))))) (q (q (q (q (q (q (w 0x28f418c83570382 0x2bf472a802d0156 0x42c001800d0442 0x19430d828e80cb) (w 0x840558a3d01e6 0x395401682210216 0x3b64006800315fa 0xb4164811880cb)) (q (w 0x1940068e5515fa 0x32032c10b0006 0x132052c00302be 0x23403d841b0c0a) (w 0x8465f82150aee 0xad40e2835703f6 0x3cc0068b4518e2 0xb404d80a500ee))) (q (q (w 0xe40f281dd03be 0x3b6403280350006 0x11740e38394801b 0x77c01680210172) (w 0x794001800d03ba 0x77408280650072 0xc032803903ca 0xe00181931db2)) (q (w 0x3605784750935 0x10a201ac0030445 0xc0d340398006 0x1960018110809b) (w 0x223c465908311a9 0x40243b1407b9036 0x1ec3eb408d9ace 0x3654048805a80f7)))) (q (q (q (w 0xc4c38c8a570e16 0xe8c44a409b9376 0xe8c40b40a58fba 0x1ae40b740a78f9a) (w 0x68c76a8757059a 0xe7408b826f0db2 0x235403d86f9074e 0x232c3eb88df199e)) (q (w 0x210c46888cf111e 0x2572055c38f1036 0x9bc3f2893d0192 0x24452b89ff1946) (w 0x3c5c36c87570e32 0x1f4c06488a8815b 0x8fc056889b1132 0x1b642aa87190eae))) (q (q (w 0x24452b8f170dbe 0x2e61828424815b 0x27ec1c5870b0199 0x1d7c3528b4a817b) (w 0x243c48c807300d2 0x242c3ee88951c32 0x2b60108003015a 0x20ac41a826f0179)) (q (w 0x1f344108825102e 0x840568811104e 0xe8c02987e4815b 0x2c5450089e90042) (w 0x1f4c0ea889e80a7 0x3c5c36e80531132 0x294053887f0042 0x13400f8b0d015a))))) (q (q (q (q (w 0x194010838f0156 0x122c00082b08157 0x27a4373838d0dea 0x68c36e8ed5059a) (w 0xa541ce906d04de 0x333c46a807b074e 0x234444788cb0fae 0x84001881b1086)) (q (w 0x17c5ad87f68003 0x8ac050407b9152 0x41d41379063100e 0x1c64210807b13fe) (w 0x26c7238a570db2 0x38a203dc0911e2e 0xc010807b034e 0x108439b8eec80f7))) (q (q (w 0x391c38587b70e32 0x225470c82950716 0x2ac000802100f6 0x1fc203dc5fb00ca) (w 0x1e9c38c8b5b0e6e 0x27ec1c583110e16 0xac04dc8350042 0x1f3440b882b04de)) (q (w 0x4010800300f6 0x1ee2fd80650156 0xe8c02980310fbd 0x155c2c2859c8063) (w 0x61418988a30172 0x1b7436c87190062 0xac43f80211e2e 0x403d80a50006)))) (q (q (q (w 0x29c05585fb00ca 0x1942fd800100f6 0x23540b980368003 0xbc29240318fae) (w 0x118c1c58711174a 0x11cc0188b0904de 0x240c586826300de 0x1e41b18045036a)) (q (w 0x2ac00081e503f6 0x601c802100ca 0x1c6a017c22300dd 0x3c1c011804b068e) (w 0xde010849f0122 0x8c1a3802f16b1 0xc010888f199e 0xdc0268b0d0002))) (q (q (w 0x7c4025402f8002 0x37f4000802f0666 0x60008a110002 0x25403b800706c1) (w 0x840608eff02fa 0x44401840078006 0x13400f803511ba 0xbe44780210006)) (q (w 0xc6065879103bd 0x3e2a017c039005d 0x78c14c82b500fa 0x82c1c140378042) (w 0x254c01e896880a7 0x1b8426e88a30fd2 0xf601082510006 0x5343f4834112d1)))))) (q (q (q (q (q (w 0x4441288053007a 0xd4026801f1ae6 0xf6010802f0006 0xfcc1a886050c5d) (w 0x1e8482e8c03060a 0x1ee0c9811d04fa 0x1ec3f7849d0fd9 0x81c23180e080f7)) (q (w 0x1f8448589391262 0x1ea050c0030042 0x1bc01780a100a6 0x1942fd8d73003e) (w 0x401e8035009a 0x229c1a088a8807b 0x114029c7d31132 0x35cc00f802f007a))) (q (q (w 0x269a01ec035009a 0x3f4225880f0422 0x474785895107e6 0x3b0c02583470682) (w 0xbc6b980230b5a 0xf40038035003e 0xbc0298001009a 0x1c01a8d73003e)) (q (w 0x1e000804d007a 0xd1c831808701b9 0x841c4805b0716 0x4741c8403d8326) (w 0x27e401e405384fe 0x12fc029803da0ba 0x84000806f005e 0x16e41c84c080a7)))) (q (q (q (w 0x2d14021844b011a 0x5640108053043e 0xc0d3801f0326 0x4003803500ca) (w 0x10c0a381dc80a7 0x177c5554043843e 0xc4431887c720c6 0x47401e8021060a)) (q (w 0x383c04387dc807b 0x1e8c201826f0622 0xf43f787e50f96 0x85422884c10086) (w 0x69c00f806500a6 0x400180210326 0xd40378007005e 0x56402d8076807b))) (q (q (w 0x79400181930896 0xd40038001007a 0x1d1426a83c2807b 0x196408a84ed0f5a) (w 0x2d7429289e30086 0x11442018a070982 0x11f445188a902ee 0x35940d7846317aa)) (q (w 0x32fc0d38159003e 0x226c02280210326 0x17c3fb88a70fa6 0x22540018111113e) (w 0x401a806f007a 0x3b0201ec007005e 0x1c3c15687c90aaa 0x294c1c483510d22))))) (q (q (q (w 0x12c785811d07e6 0x8c7838347093e 0x8540d3801f0086 0xfbc03b803500de) (w 0xbc00080030326 0xe4010803d000e 0x77c16c83288003 0x1e0c984c7097a)) (q (w 0x12941768dcb1f8d 0x9c446b402f8006 0x446f80030d22 0x28042a08466807b) (w 0x9ac7178307131a 0x33341688a570dba 0xb445a180539862 0x1bc0108acb00fa))) (q (q (w 0xc0008429003e 0x1eb462c84ca80b7 0x391c25282ed00b6 0xc000842900de) (w 0x13458680650042 0xf40018429006a 0x1f44df8b7a80b7 0x8c0298541068e)) (q (w 0x10a40108ec30096 0x2c3402d8f070006 0xf4037804d003e 0x4214803500ca) (w 0x538006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,113262718353560),(1,1589363),(2,55497419014480169914902541066792263694),(3,1053940180078288943),(4,98967590600839),(6,9150670556726887178375),(7,98967590600843),(9,98967590600851),(11,8265073695708532654113),(13,106113409359986),(14,708172730073229160141054795798),(15,14362787926),(16,1589294),(17,1917106),(18,126454240165990),(19,7896138814784097435787),(20,4132543599405718667321),(21,819742003801505815),(23,1080993117078306954),(24,72542633447265416302870592),(25,1925315),(26,2040002),(27,480374538308458649909121646624),(28,1589431),(30,106665514041408),(31,38219645824560844143699809809333608480),(32,4464634531226933575705),(33,557137701925101506209078460561),(34,12214255649),(35,123707944321057),(36,524948239032007570891998462097),(37,15704719384),(38,1761474),(39,1058451475145834560),(40,6287829258592844106737360927113231),(41,7158201478599380566047),(42,3568530311641635819797157393001582385713922080),(43,869282149592866951),(46,128657894416490),(47,123707273224246),(50,1892546),(51,1695883),(52,215421214094086426219935694879),(53,132506923425997),(54,131957167767759),(55,1116998272919207993),(56,12953321629),(57,1072090532207275337998464704534),(58,8670902046637572571166),(59,6715330999843625779233),(60,704545),(63,8265006123571911639073),(64,8301908637060728823841),(66,299607786041963093164753674254),(71,71032878418060948203389088),(73,11946639403),(74,7896026206101379883147),(75,8892384612297599033489),(76,1013416577107951632),(77,306286367212524067836016878036502314164246),(78,9150598477136777117712),(80,2765605501617927071659490390876205019612774455),(81,7158138426005172338822),(84,67706967152371988178370593),(88,5030619476091376445091698645917718),(89,33853797202363193859080249),(90,5829819724262903169071),(91,62265583384414002365939759),(93,106115020046450),(95,72846451614919779897843870),(97,1008893188419813409),(104,94018043199622),(109,10182981059647096684565),(110,440754714468814994443537219598),(112,3467930593980750763120406401560156361378422831),(113,2454426607009606124568040807063574),(114,4206235996806088712202),(116,132504104444049),(122,123708078547097),(133,1581239),(134,123708078825625),(136,1892466),(137,19442231328228242143259605249863049250),(143,8301908618368694599708),(145,7600774714831592800303),(154,1008911880117420065),(157,4746383458970722491789617708376089),(167,12953313437),(170,74962293205222906729660587),(173,554659706595276793534137548833),(176,9150639008433979203639),(177,1085473624411078809),(181,131957100642448),(185,103669853607938883508887577),(189,36573806464473370882072601),(190,10671595675),(193,106115020177522),(195,103367622153040725921095702),(196,1286299),(199,10671579275),(201,1302683),(202,1269907),(203,1269899),(204,136904298741920),(206,581894384839842749094849404950),(209,38219483530618670629929661365341126678),(211,1761394),(214,1917109),(215,116561924391106),(216,255041945254986797511415685137),(224,12953559221),(226,15772000427),(231,56829527426901544016257403370200367135),(240,873796743262683250),(253,215),(259,93696215596118192817561625),(260,1121520015294079121),(273,2039922),(278,1121520015294079133),(284,106390084357094681826557981),(288,12617924778),(289,247723820377620494),(290,4206335084793312657414),(292,873792345753075846),(294,124804368777350),(295,465496586640511594948123082766),(297,14905419600110310195234),(309,86743637538542289527496718),(310,86446867004453584793501727),(312,1058459724771377216),(313,36574286124867380379582496),(323,1035927981061693487),(324,113810192195723),(325,1017928976453288050),(326,1072086299564918101250582765585),(327,4564072061425240857668656097787951),(345,309521583406471140555536924704),(346,11946770586),(348,1378164161628233746),(350,9150512885651294593079),(352,12013690994),(355,123709890822338),(360,26296202859673312393682958),(362,1058470721096138911),(369,123708078530713),(370,16107331696),(371,16624574865262352122691598),(374,13557194866),(381,869296444452053127),(384,195611150781955346336275677201),(391,15705063571),(395,19647258389713345988214801),(396,129205569691802),(408,869295894763405457),(409,15705047104),(412,71032029548008154830471199),(422,1053940179675463727),(424,12617859231),(426,123709488177312),(428,299607786041985620508739362830),(431,927847081589350431),(432,70729318477786623937232943),(433,105563720744993),(434,41210611604507597074156980532410581022),(437,7637861873705840361526),(438,131957100642510),(440,128658296512614),(448,1823976541990764550),(455,1008911880251703329),(477,15772385487),(478,1841990940500246534),(480,4612231018311381049395),(484,123708078497937),(488,15772303499),(491,1058470720894550154),(495,1008912432087941150),(496,113260100632654),(498,4206091864025759563782),(500,1116998823144915064),(501,106114483224721),(504,87421443268753),(506,1008911880251473953),(507,62265066808017147323080719),(516,1080951332146298992),(517,129207784521867),(520,14942425704640249831496),(523,871584747773041278242114682912),(531,129204562944139),(532,1499250),(534,1099002567986659442),(535,74962293200719305290121384),(540,14765670559),(542,1010265462141132823407404638240),(545,255044967754003262176997089294),(549,106665245671583),(550,255032575083620988169172074518),(552,16442933362),(559,8486511185785705512993),(562,8486511185786645037089),(568,124808731189362),(572,14094516383),(575,255041945144283810672975011862),(576,9150449851753615007760),(577,15235178610),(581,282280554021248159845097685010),(589,9150670556728431075470),(591,15705161806),(593,871584749322576784880501506073),(604,132506923581613),(608,134156190376050),(611,11946770591),(621,14161436786),(626,195611150781995882031524077590),(650,9150593972440189042721),(682,3481903),(704,9150449851754554531870),(724,194621209395299),(726,15705309280),(741,108202698242195238399959087),(745,79173159493711),(763,1117024664621465800),(814,8265069173412978876431),(860,15089887040847405711394),(861,1053965470992179231),(863,3514655),(864,3547439),(869,3318037),(875,3416349),(876,3383583),(881,3547423),(882,8855364983772758269967),(905,3547447),(906,2398346971400487747601),(920,711649014735487006),(924,3383631),(926,3481935),(931,1035908187906162790),(934,10551929453568162258970),(941,3514721),(942,1080944184179867760),(945,1116972981198831736),(948,3383655),(971,136355885326525),(976,61056435924611024069853206),(980,132506923581645),(981,106115490054193),(988,569510452266649154075951882262),(1030,1116978477548707933),(1041,26297162157928486757777430),(1054,819735405792378934),(1065,1008886590141939808),(1082,819742553758736438),(1083,1080987069697146934),(1090,129206509101195),(1099,12618009843414642122777),(1172,279794095989347741577211330592),(1175,1008905284121591904),(1183,1035926881885814886),(1193,8855473096552094556231),(1212,932332544376094855),(1215,9150621011627119288416),(1216,9150593972441799458873),(1219,2941215),(1222,3449209),(1235,123159127916668),(1237,3481959),(1243,11142297321521979711530),(1249,13892116495),(1250,932333094467477639),(1251,1008911880251637793),(1255,11437526296992653131814),(1256,14508844018487257410519054),(1257,846820507706706249576388157522),(1268,3449143),(1274,36574286156372784414244886),(1279,195611453197918226425913270294),(1280,3449175),(1283,3383639),(1288,1917111),(1289,9150593984536427307062),(1309,19647258394225192422604814),(1315,54408192786752015330115617),(1321,1053928081825734717),(1323,19647110820264355939139598),(1324,122105197422654854925770786),(1325,13023964330318157512736),(1326,14508844000472858901004302),(1328,1008893188419747873),(1355,13872496542762679066649),(1362,19647258394225192691040270),(1365,4464580488031405129753),(1367,1008918480274292890),(1371,13097638680886774136866),(1374,13872496542762075086873),(1375,13208332681418425950255),(1381,15772278926),(1387,1013396787845799966),(1394,279794095952431733781381193750),(1406,1013416029702013078),(1414,963870386419859479),(1418,3449191),(1431,106115020226720),(1435,123709823656095),(1436,9150598488137598763160),(1445,12986944727638752886809),(1452,16926990841650492131688462),(1465,711654513233231905),(1469,26599578080273431238426646),(1483,13893189767),(1490,3514711),(1497,15101239456),(1508,54103894787536067051593742),(1514,299615645461891771489036132384),(1539,1085473625686147217),(1541,132506721984657),(1544,1085473625417654417),(1550,215421214094086426220741001247),(1560,10551929453568162258958),(1573,106114214731921),(1574,869298094323531929),(1584,869296444452053046),(1586,8486213928416270622745),(1590,864795044317855900),(1593,131956429406352),(1602,87971601719435),(1603,129207784562858),(1611,8855446041971129401478),(1617,8486511180284925698087),(1622,927847083938684992),(1624,927828394320977935),(1626,255042247670909129261354000398),(1630,1080987069696950302),(1638,26296202859679909463449614),(1639,7600923336362504347663),(1646,87971601784979),(1660,1008919579114733632),(1666,87421443252359),(1705,123709555220625),(1706,5801279225698446291890249360736270),(1714,9150548930945954291766),(1716,132504104575136),(1721,1117015867252736089),(1727,127004197142558),(1731,14094123101),(1738,7600878300365559554063),(1748,1035907085978312783),(1749,1035941172315086919),(1754,871584748658485019619367772192),(1756,1117019159747502185),(1764,8486430102296889712670),(1765,15772278919),(1790,15704768542),(1803,927840490828922958),(1804,8486430115490425069607),(1813,1008893188151312417),(1814,15704653840),(1815,9150620988537844391975),(1817,100949106358957323512569887),(1818,11437373169657520111647),(1825,23878056036510077672480790),(1827,2398328957001978265617),(1834,1013416029702013070),(1882,8671019179814866772102),(1889,16644915320),(1891,37783396393906147640672288),(1898,14206428078128464511811598),(1902,14508844000472858901004305),(1911,108202661326189092844003375),(1916,12987052816778924843040),(1921,9150512868060786516039),(1923,15704965174),(1931,10551893420373096783894),(1932,86441406191725022686732313),(1952,240186664156269352916145717279),(1958,128652659474566),(1975,16108044400),(1976,113643491624268673533354039),(1979,9150512907648506642489),(1984,7600716159789227188321),(2007,8892344060109743456401),(2019,8855495607955443761286),(2021,927827291655610446),(2027,8265069192108837552161),(2028,8855446074956612452486),(2036,255042247670909137507758366745),(2074,8265069192107898028065),(2092,16926990787607296603275286),(2106,8855473083357954695207),(2130,12618117929806504124441),(2131,10551893420373029634070),(2134,505132735110898818910633672840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576202 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15243ad8ec70945 0x26c1c588250e22 0x9bc01588351066 0x14c3e688171056) (w 0xd4037803d00ca 0xae00184290042 0xae0158047071d 0x932023c00304e1)) (q (w 0x1b456582ed015e 0x14e0018067094a 0x3c1c0258ae51edd 0x9341248c8680b7) (w 0x129456582ed015e 0x1ee442806f8006 0x16a043c0010056 0x78400f811d001a))) (q (q (w 0x8c03381a7068e 0xd401580210096 0xf400180010852 0x10a40438f07010e) (w 0x64c03b40018006 0xc2148087061e 0x1da000c0010056 0x840c980070582)) (q (w 0x227c2218898800f 0x366ca88950fa6 0x1d5c77c869f152d 0x2574498895b131a) (w 0x3c647f486dd0db2 0x1a7c3af8ef88057 0x242c48c804100e6 0xac70c890f122e)))) (q (q (q (w 0x1f82015c0210006 0x1f743f687e501c6 0x408580210056 0x20940b988968057) (w 0x1f346e4882b1066 0x205a015c0210056 0xd46b9802b001a 0x84026801f161a)) (q (w 0x3603280010216 0x2af485283c10711 0x25744ad85410756 0xae50089e9131a) (w 0x14e431184af0051 0x3fa42e58e4313fe 0x2c54015826f08fe 0xc010801d0dba))) (q (q (w 0x244c11a8fae803b 0x2aac16885e11962 0x38644878917057a 0x7c0068021003a) (w 0x42c0268b0d006a 0x172a006c0650002 0x1d4c3b885250d06 0x9bc231807305a2)) (q (w 0x1f743f687e50122 0x7c0018021001a 0x4085804d161a 0x20ca006c03500ca) (w 0x1f346e4882b02f6 0x7c0328021001a 0xd4000810b009a 0x227c6b28cb4801b))))) (q (q (q (q (w 0x205c6ca88950fa6 0x13400f8035001a 0x4085802100ca 0x761b8895c801b) (w 0x3b0c0118bc90095 0x3478380210122 0x127c000810b006a 0x360068dfd001a)) (q (w 0xa6717819d1945 0xc25282ed0161 0x2b2c03e82d08057 0xac3f089390756) (w 0x19400680210052 0x40858b0d003e 0x1f2201ec04d006a 0x25ac04185df1816))) (q (q (w 0x1a446668aab1b72 0x1741a383ab04de 0x3b0c011804b003a 0x84026801f007a) (w 0xd403280010216 0x1b417683d6807b 0xc03380bf094a 0x4006803d0083)) (q (w 0x178424d8f6e807b 0x9bc1688aab00fa 0x3b0c025801d0756 0x84026801f007a) (w 0x19400680010216 0xbb403a403d806a 0x37f402dc067094a 0xf60068003007a)))) (q (q (q (w 0x7c586819d1131 0xc78381a70082 0xd44538817001a 0x36000810b007a) (w 0x243c3a380571b51 0xeac0708206807b 0x847e5880d08c6 0x3c0c29240418006)) (q (w 0x1d5c3898a07040e 0xf40208b4b0ebe 0x1e8425584510982 0xc0a78021023a) (w 0x42c00f80650bf6 0xd40268d730002 0x77201ec00d0326 0x1e8c020c10f043a))) (q (q (w 0x1d5c50384df0a4a 0x1f943e584630472 0xf43ee87ef0fda 0x42c00f8065029e) (w 0xd40268d730002 0x28201ec00d0326 0xf43f089390756 0x42c00f80650bf6)) (q (w 0xd40268d730002 0xf4013806e807b 0x13400680010326 0x254409d880e804f) (w 0x7c025893b1d86 0x69c02e86910216 0x340a78035004e 0x10a013c0010006)))))) (q (q (q (q (q (w 0x112c14787970982 0x840c98b37011e 0xc08882210216 0xd4026803d8002) (w 0xb41aa81468087 0x2cdc57e8e55058e 0x884021830f0326 0x4006810b004e)) (q (w 0x61c02087ac804f 0x2252020c10b09be 0xd4453804100f6 0x19444f8f0710ea) (w 0x160c2cc8757140e 0x13400f88a90a7a 0x9c3fb87d31132 0x4085800d029e))) (q (q (w 0x10411081988083 0x102021c001001a 0x134021800d007a 0x408580271e0e) (w 0x38ac001801a801b 0x6e000800d0186 0x34104822d16e5 0x42b2013c0010036)) (q (w 0x124249800f148e 0x7ec0138b39035e 0x1c45b983eb1aa6 0x400d800d03ca) (w 0xf663287e4804f 0xc1415683990899 0x7045978183086a 0x7ec58681e50006)))) (q (q (q (w 0x42c006804504de 0x9a020c0210002 0x1c401e80411766 0xc088800d03ca) (w 0xa2a00dc0010036 0x77416080f305aa 0x6c0f2819300ee 0xc000810b001a)) (q (w 0x42c0018006804f 0x6c00681e50002 0xc4c52e4001804e 0x233c651865d126a) (w 0x24470c4007904a 0x2afa006cf4114ae 0x254c4ab8c31130e 0x2ada00dc82f0dca))) (q (q (w 0x27fc2d482cd0736 0x30c41358ed51c86 0x41d44a2801b0252 0x2364372885d1226) (w 0x6e0108003105e 0x3ddc1d28e2f1c85 0x1c6568313001a 0x32f400f80210252)) (q (w 0x17ec026801f0036 0x1e43b803500ca 0x155438c839b00a9 0x5b436f86d920b2) (w 0x23744a6886512d2 0x840ce833904da 0xf9200dc1290bf6 0x27d400c836f0112))))) (q (q (q (q (w 0x1a4168892920b2 0x24e449a897f10a6 0xa400d88cf1302 0xbb403380210252) (w 0x13400f8003094a 0x20cc29d8bd48033 0x1604412882b105e 0x641b5401b9036)) (q (w 0xbb4026801f0036 0x8400384a500ce 0x1e01a80650006 0x232c46e80e311a9) (w 0x3408986888033 0xe9429d83591ee2 0x24412184d712b6 0x4a478b86dd131a))) (q (q (w 0x27fc0598524801b 0x3413784630b96 0x1b745008b1509a2 0x7c09480211e2e) (w 0x14943508daa801b 0x14ec3a987950d12 0x243c48b806900e6 0x640068f771c32)) (q (w 0x4a431080030042 0xd4003804d003e 0x27fc485400780ca 0x4a400389811946) (w 0xd4026801f0042 0xacc1b2400780ca 0x20cc29d88351d8e 0x3640d8581104a)))) (q (q (q (w 0xd4026801f000e 0x166452d8272800f 0x140e640199d8e 0x1d7c3ab86e30e72) (w 0x29641578aa48037 0x104435283bd0d72 0x6c26b8ef9087a 0x22a400c83b1075e)) (q (w 0x36540718121024e 0x229c5098895113e 0x20ec44d888f1132 0x13400f8007102e) (w 0xd403285fb0042 0x9e094802a800f 0x19c0138b9710a5 0x7c00184a505da))) (q (q (w 0x14ec00c4029809a 0x7c014800c8033 0xdac01a8007009a 0x1c252806705da) (w 0x1e00184290006 0x102a006c0510e99 0x1afc00640298956 0x8437d86ff13d2)) (q (w 0x122a006c1290006 0x9ac1cf830901ce 0xb440d1802b8602 0xfc3d881291862) (w 0x333c02683c9003e 0x1c00080031196 0xd446e88d11086 0x223c03288d504de))))))) (q (q (q (q (q (q (w 0xc0278acb0042 0x2974188809c807b 0x32c43dc826f010a 0x52c09482e30792) (w 0x1201fc0210002 0xa3438a83170e82 0x1fdc20183c90f5a 0x17c44f8d95112a)) (q (w 0xfc41d889b1152 0x321a002c0010042 0xbb46e580d1049a 0x7c00284a500ce) (w 0xc032803d009a 0x1601a80070bf6 0x47a01ec3a51c5d 0x46588a3b0806))) (q (q (w 0x843d3831104de 0x106001805a807f 0x10441a8ad7007d 0x20ac40d80070002) (w 0x1440b80031afe 0x1842002c0030852 0x3bbc15684990b4e 0x1cf44d582f51c66)) (q (w 0x333c3a9874f0d82 0x9bc03c835f039e 0x11c0108005008a 0x233c0328465006a) (w 0x27c0ad4007800a 0xc2528acb05da 0x39201fc005138e 0x149429380590a6e)))) (q (q (q (w 0x118c71990a705ea 0x2e9401f8fd70cba 0x1c442aa873d0d7e 0x14544c08e350e1e) (w 0x1942328ca3006a 0x84094800703f2 0x11400183630336 0xbd2003c00500f2)) (q (w 0xd1c010826f0126 0x13a42d3842c8083 0x1a244e98eef0ca6 0x844c68a01162a) (w 0x196c34440438006 0x1c1c3b482b90f16 0x8412283811dde 0x22c02040478006))) (q (q (w 0x4ac02186fb008e 0x273c1c5834701be 0xfc7eb8dc901c2 0xfd41b185fb0312) (w 0x20ac137881b1022 0x8402280031afe 0xd428a853b0b02 0x1c412800500f2)) (q (w 0x1c1718000800f 0x1600283630072 0x2d62003c1611d85 0xe604884e5007a) (w 0x2dec66689c31231 0x14ec1a380e30032 0x8c2d6801d000e 0x8419981291d86))))) (q (q (q (q (w 0xc0d3801f1e0e 0xf601a8065000a 0xf601e80051bf9 0xf601e80051421) (w 0x37f401e80050d75 0x1a44529403d800a 0x307472382e30132 0x1c33b801f0252)) (q (w 0x40a58021006a 0x3c1c0118347007a 0x127a01fc0050666 0x21401c807d0936) (w 0x24a400f8f6f0252 0xd47618007034e 0xccc01f801d04de 0xd1c00180211e0e))) (q (q (w 0x146fe80050046 0x284401e80010102 0x4cc4bc4005800a 0x1d7201cc06706c2) (w 0xb946828409012a 0x840c98038807b 0x1fa01cc0010006 0x5e0f28017138a)) (q (w 0xfc468280951f01 0x64c04a88530002 0x34141f8804d007a 0x37201fc0050002) (w 0x64c00183f703c2 0x10601080010246 0x92201fc03f18e5 0x401b82b5025a)))) (q (q (q (w 0xf2021c00303c2 0xf60008003034e 0x85c0c98c850085 0xc418980011a0a) (w 0x85c68283f1007a 0x31cc01080050002 0xf600280530063 0x1401e80390061)) (q (w 0xc400b803e8063 0x28a018c0050002 0x1340c9809503c2 0x41f88d050006) (w 0x120400c403d800a 0xa201fc7bb0f8e 0xa621383d108e2 0x164c1a8845502a9))) (q (q (w 0x1ea423c843918da 0x88c24184db0972 0xc440208133006e 0x840008cf9007e) (w 0x1344d3801f0446 0xa40c9803d00ca 0x83c00180050062 0x840c98029016e)) (q (w 0xf400280010006 0x174c00c801e8053 0xccc0d38f07000e 0xd4761849f0b5a) (w 0x1e01e80030052 0x1c01c800500f6 0x13a423c4007800a 0x18415a83471046)))))) (q (q (q (q (q (w 0x77c231810f00c6 0x9bc81a81dd016e 0x1e4022801702fa 0x1c22f813503ca) (w 0x40108065007a 0x3d40004007800a 0xc2148005000e 0x65c05d800e800b)) (q (w 0x17da003c0050006 0xb415581690922 0x42c0008021050e 0x2419b80d3000a) (w 0x14117803b05f6 0x1c7e3400f8002 0x2ec0078c4b0026 0x1400080030632))) (q (q (w 0x411783ea8027 0x344db4017800a 0x27440488d95121e 0x60c21882ad060a) (w 0xc17d800f0382 0x42c000822f0042 0x4a4071400d800a 0xf8442987630033)) (q (w 0x5c0068025107a 0x14085801f0042 0x4c0cb819502da 0x32f40328035009a) (w 0x24fc00c892e801b 0x31841ef83e91c2e 0x301c0b18d69077e 0x194010800d1822)))) (q (q (q (w 0x7c01a8001045e 0x36002810b009a 0x2a400bc1c11899 0x4002822f1896) (w 0xd400981890033 0x62009c00d00ca 0x14006801301d2 0x10ba009c36d001b)) (q (w 0x4c0b18d69067a 0x4117800d006a 0x3552006c065000a 0x1c2009c75f0dc6) (w 0x960028001044a 0xb42009c0131b69 0x30c40d88e430056 0x24e44858ca30252))) (q (q (w 0x24b442887bb1262 0x32c40018013104a 0x13400f8021001a 0x94085803500ca) (w 0x6c0714013800a 0x2264453889f082e 0x4c40b883b112a 0x17ec010800d1962)) (q (w 0xd4032804d003e 0x298400280250216 0x269a009c00d004a 0x4c02e800d0d22) (w 0x784263400d800a 0x4cc66e80030492 0x1410c819303ba 0x63c04a40138002))))) (q (q (q (q (w 0x42c682804d1fb2 0x34000821919ba 0x4a00dcc73000a 0x6c0b18d69000e) (w 0x14000800d0432 0x1400b8000800f 0x1c033802e801b 0x1a2c1cc8330802f)) (q (w 0x1cc29d800f0f2a 0x6b47a681290bc2 0x3dbc1878f071d86 0xc0108dfd003a) (w 0x4002822f0216 0xfac0068008801f 0x4002822f1896 0x1c033800e8013))) (q (q (w 0x140858035003e 0x16b40328017009a 0x8bc038400d802e 0x3400c8001000a) (w 0xd340ca8c96801b 0x8405a81e11596 0x1c033800d0006 0x36006816a801f)) (q (w 0x340038dcb001d 0x302c0048eb4801b 0x69c0888001012e 0x260018005000e) (w 0x9bc6c3816d05cd 0x4a41a384db0106 0x3c1c0118e2d003a 0x44401085790776)))) (q (q (q (w 0xc00381a7003e 0x3e00480050216 0x9c1768dcb1079 0x69c00f8223094a) (w 0x1c033810b0006 0x34012800914c2 0x1cc3af4017800a 0x3b0c00e81291df2)) (q (w 0x8400780171e0e 0x69c00f82230222 0x24530810b0006 0x5e002800d004a) (w 0xc64384830481 0xbbc17d87aa8033 0x1cc400c82ad038a 0x12943af82ed0d82))) (q (q (w 0x20ac6fe823904de 0x205c41a87f11066 0x4010801707be 0x69c00f82230222) (w 0x1c033810b0006 0x34012800914c2 0x1b2c06d4017800a 0x94c36b81a105ce)) (q (w 0x1b6c1f9816d09fa 0x164c1cf83a90612 0x3b74618824f155e 0x129403583bb05a2) (w 0x200c00781290106 0x24c42d68ca31272 0x24b442888990f76 0x52c0108017104a)))))))) (q (q (w 0x7c11181110002 0x42c0018007034e 0x34012800914c2 0xa240094003800a) (w 0x400380030432 0x4340004003800a 0x2c000c0050006 0x1600880008007)) (w 0x2003c0150001 0x1c0018f4d0066 0xa 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h40 h59 h61 h95 h109 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576202 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3950,(R u1 Z12 1),(R u1 Z12 1)⟩,Z791,Z1515,Z2732⟩,⟨⟨Z305,Z4028,Z305,Z305⟩,Z962,(R u40 (R u34 Z1810 34) 40),Z3087⟩,⟨⟨(R Z483 u2 2),Z4099,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3543⟩,⟨Z650,(R u82 Z1332 82),Z2344,Z3832⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3969,(R u1 Z100 1),(R u1 Z100 1)⟩,Z813,(R (R Z1629 u31 31) u64 64),Z2859⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u82 Z1008 82),(R u109 Z1886 109),(R u61 Z3184 61)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,Z1211,(R (R Z2191 u47 47) u59 59),Z3618⟩,⟨Z694,Z1399,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3881⟩⟩,⟨⟨⟨Z175,Z3986,Z175,Z175⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61)⟩,⟨⟨Z380,Z4062,Z380,Z380⟩,Z1069,Z1958,Z3339⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,Z1230,Z2233,Z3688⟩,⟨Z720,Z1433,(R u98 (R u82 Z2587 82) 98),Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z910 82),Z1746,Z3001⟩,⟨⟨(R u1 Z421 1),Z4079,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1114 82),(R u40 Z2021 40),Z3465⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R u18 Z1290 18),Z2268,Z3765⟩,⟨(R (R Z775 u95 95) u111 111),Z1479,Z2652,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,Z1528,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z314,Z4032,Z314,Z314⟩,Z970,(R u34 Z1815 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,Z1185,(R u34 Z2134 34),Z3561⟩,⟨(R u109 Z654 109),(R (R Z1364 u31 31) u59 59),(R u109 Z2359 109),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,Z1643,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z341,(R Z4049 u126 126),Z341,Z341⟩,(R u82 Z1012 82),Z1894,(R Z3203 u64 64)⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1215,(R u123 Z2210 123),Z3633⟩,⟨Z702,Z1403,Z2513,Z3899⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1694 65) 98),(R u123 Z2952 123)⟩,⟨⟨Z391,Z4066,Z391,Z391⟩,Z1075,(R (R Z2007 u104 104) u119 119),Z3395⟩,⟨⟨Z564,Z4147,Z564,Z564⟩,Z1239,Z2242,Z3706⟩,⟨Z726,Z1439,(R (R Z2616 u55 55) u59 59),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4015 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,Z1777,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1121 82),Z2064,Z3491⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u18 Z1302 18),(R u109 Z2307 109),Z3784⟩,⟨Z779,(R (R Z1495 u95 95) u125 125),Z2673,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3961,(R u65 Z30 65),(R u65 Z30 65)⟩,Z805,Z1538,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z320,Z4036,Z320,Z320⟩,(R u18 Z982 18),(R u98 Z1839 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,Z1190,(R u98 Z2148 98),Z3578⟩,⟨(R u109 Z659 109),(R u123 Z1371 123),Z2370,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,Z821,(R Z1653 u95 95),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,Z1048,(R u40 (R u34 Z1916 34) 40),Z3321⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,Z1222,(R Z2218 u111 111),Z3642⟩,⟨Z711,Z1412,Z2539,Z3903⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3999,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z894 18),(R u98 Z1732 98),(R Z2963 u125 125)⟩,⟨⟨(R Z403 u104 104),Z4071,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1082 18),(R u40 Z2013 40),Z3441⟩,⟨⟨Z593,(R Z4151 u126 126),Z593,Z593⟩,Z1268,Z2255,Z3722⟩,⟨(R (R Z750 u31 31) u47 47),Z1447,(R u123 Z2628 123),Z3922⟩⟩,⟨⟨⟨Z275,Z4019,Z275,Z275⟩,Z937,Z1789,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2096 109),Z3500⟩,⟨⟨Z620,(R Z4167 u126 126),Z620,Z620⟩,(R u82 Z1316 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3792⟩,⟨Z783,(R (R Z1499 u95 95) u125 125),Z2690,Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,Z809,(R Z1551 u126 126),Z2783⟩,⟨⟨Z330,Z4041,Z330,Z330⟩,(R u82 Z998 82),Z1852,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z519,(R Z4113 u126 126),Z519,Z519⟩,Z1199,(R u98 Z2160 98),Z3614⟩,⟨Z665,Z1394,(R (R Z2458 u47 47) u64 64),Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3982,(R Z165 u2 2),(R Z165 u2 2)⟩,Z825,(R (R Z1657 u95 95) u128 128),(R u61 Z2918 61)⟩,⟨⟨Z349,Z4058,Z349,Z349⟩,Z1058,(R u98 Z1938 98),Z3328⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1226,Z2227,Z3680⟩,⟨Z716,Z1425,(R u34 (R u18 Z2561 18) 34),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4007,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z903 82),(R u98 Z1739 98),Z2977⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1107 82),(R u40 Z2017 40),Z3460⟩,⟨⟨Z601,Z4155,Z601,Z601⟩,Z1282,Z2262,Z3760⟩,⟨(R Z771 u95 95),(R u61 Z1465 61),Z2636,Z3926⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4023,(R Z296 u66 66),(R Z296 u66 66)⟩,Z950,Z1795,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1161,(R u109 Z2109 109),Z3536⟩,⟨Z645,(R u82 Z1325 82),Z2329,Z3823⟩,⟨Z787,Z1510,Z2697,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z792,Z1516,Z2733⟩,⟨⟨Z308,Z4029,Z308,Z308⟩,Z966,(R u40 (R u34 Z1811 34) 40),Z3091⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3553⟩,⟨(R u109 Z651 109),Z1337,Z2345,Z3847⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3970,(R u1 Z101 1),(R u1 Z101 1)⟩,Z814,(R (R Z1630 u31 31) u64 64),(R u40 Z2878 40)⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,(R u82 Z1009 82),(R u109 Z1887 109),(R u61 Z3185 61)⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,Z1212,(R (R Z2193 u47 47) u59 59),Z3619⟩,⟨Z695,Z1400,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3895⟩⟩,⟨⟨⟨Z176,Z3987,Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z2932⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,Z1070,(R (R Z1984 u47 47) u55 55),Z3341⟩,⟨⟨Z556,Z4144,Z556,Z556⟩,Z1231,Z2235,Z3697⟩,⟨Z721,Z1436,Z2594,Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z912 82),Z1763,(R Z3012 u126 126)⟩,⟨⟨(R u1 Z423 1),Z4080,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1115 82),(R u40 Z2025 40),Z3467⟩,⟨⟨Z613,Z4160,Z613,Z613⟩,(R u18 Z1293 18),Z2269,Z3771⟩,⟨(R (R Z776 u95 95) u111 111),Z1481,Z2655,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,Z796,Z1529,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z316,(R Z4033 u126 126),Z316,Z316⟩,(R u18 Z971 18),(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1186,(R u34 Z2135 34),Z3572⟩,⟨Z656,(R (R Z1366 u31 31) u59 59),(R u109 Z2362 109),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,Z1644,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z342,Z4050,Z342,Z342⟩,Z1021,(R u109 Z1898 109),Z3317⟩,⟨⟨Z532,(R Z4123 u126 126),Z532,Z532⟩,Z1216,Z2211,Z3637⟩,⟨Z703,Z1404,Z2525,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1695 65) 98),(R u123 Z2953 123)⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3418⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1260,Z2250,Z3716⟩,⟨(R (R Z747 u31 31) u47 47),Z1440,(R (R Z2619 u55 55) u59 59),Z3918⟩⟩,⟨⟨⟨Z244,(R Z4016 u126 126),Z244,Z244⟩,Z922,Z1778,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4086,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1126,Z2067,Z3493⟩,⟨⟨Z617,(R Z4164 u126 126),Z617,Z617⟩,(R u18 Z1303 18),(R u109 Z2309 109),Z3787⟩,⟨Z780,(R (R Z1496 u95 95) u125 125),Z2678,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z806,Z1540,Z2753⟩,⟨⟨Z322,Z4037,Z322,Z322⟩,(R u18 Z983 18),(R u98 Z1840 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,Z1191,(R u98 Z2154 98),Z3579⟩,⟨(R u109 Z660 109),Z1381,(R Z2381 u126 126),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,Z822,(R (R Z1654 u95 95) u128 128),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z346,Z4054,Z346,Z346⟩,Z1051,(R u40 (R u34 Z1918 34) 40),Z3324⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,Z1223,Z2223,Z3644⟩,⟨Z713,Z1413,Z2541,Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4000,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2965⟩,⟨⟨(R Z404 u104 104),Z4072,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1087 18),(R u40 Z2014 40),Z3445⟩,⟨⟨Z594,(R Z4152 u126 126),Z594,Z594⟩,Z1273,Z2256,Z3724⟩,⟨Z752,(R u61 Z1454 61),Z2630,Z3923⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,Z940,Z1790,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2097 109),Z3517⟩,⟨Z621,(R u82 Z1319 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3794⟩,⟨Z784,Z1500,Z2691,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3966,(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,(R Z1552 u126 126),Z2795⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,(R u82 Z999 82),(R Z1877 u45 45),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,Z1200,(R u98 Z2161 98),Z3615⟩,⟨Z671,Z1395,Z2474,Z3868⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,Z827,Z1659,(R u61 Z2919 61)⟩,⟨⟨Z352,Z4059,Z352,Z352⟩,Z1063,(R u98 Z1948 98),Z3333⟩,⟨⟨Z547,(R Z4140 u126 126),Z547,Z547⟩,Z1227,Z2229,Z3683⟩,⟨Z717,Z1426,(R u98 (R u82 Z2577 82) 98),Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4008,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),(R u98 Z1740 98),Z2978⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1108 82),(R u40 Z2018 40),Z3462⟩,⟨⟨Z605,Z4156,Z605,Z605⟩,Z1285,Z2265,Z3762⟩,⟨(R Z772 u111 111),(R u61 Z1466 61),(R u123 Z2640 123),Z3927⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,Z951,Z1796,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,Z1167,Z2114,Z3539⟩,⟨Z646,(R u82 Z1328 82),Z2341,Z3826⟩,⟨Z788,Z1512,Z2700,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,Z793,Z1525,Z2736⟩,⟨⟨Z309,Z4030,Z309,Z309⟩,Z967,(R u40 (R u34 Z1812 34) 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4101 u126 126),Z491,Z491⟩,Z1182,(R u34 Z2131 34),Z3559⟩,⟨Z652,Z1341,(R u109 Z2356 109),Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,Z815,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z336,Z4047,Z336,Z336⟩,(R u82 Z1010 82),(R u109 Z1892 109),(R u61 Z3187 61)⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,Z1213,(R (R Z2195 u47 47) u59 59),Z3620⟩,⟨Z700,Z1401,(R (R Z2487 u104 104) u128 128),Z3896⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1689 65) 98),(R u123 Z2941 123)⟩,⟨⟨Z385,(R Z4064 u126 126),Z385,Z385⟩,Z1072,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3352⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,Z1234,Z2236,Z3703⟩,⟨Z723,Z1437,Z2604,Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4013,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z914 82),Z1768,(R Z3016 u126 126)⟩,⟨⟨(R u1 Z424 1),Z4081,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1119 82),(R u40 Z2028 40),Z3488⟩,⟨⟨Z614,(R Z4161 u126 126),Z614,Z614⟩,(R u18 Z1297 18),Z2270,Z3773⟩,⟨Z777,Z1490,Z2656,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,Z1532,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z317,Z4034,Z317,Z317⟩,(R u18 Z972 18),(R u98 Z1828 98),(R Z3123 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1187,(R u34 Z2137 34),Z3575⟩,⟨(R u109 Z657 109),(R (R Z1367 u31 31) u59 59),(R u109 Z2364 109),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3976,(R u65 Z125 65),(R u65 Z125 65)⟩,Z819,Z1646,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,Z1023,Z1901,Z3318⟩,⟨⟨Z539,Z4133,Z539,Z539⟩,Z1217,(R u123 Z2212 123),Z3639⟩,⟨Z704,Z1406,Z2537,Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3995,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R u123 Z2954 123)⟩,⟨⟨(R Z401 u104 104),Z4068,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3437⟩,⟨⟨Z588,Z4149,Z588,Z588⟩,Z1262,Z2253,Z3719⟩,⟨(R (R Z748 u31 31) u47 47),Z1442,(R (R Z2620 u55 55) u59 59),Z3919⟩⟩,⟨⟨⟨Z261,Z4017,Z261,Z261⟩,Z926,Z1779,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R Z2089 u45 45),Z3495⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R u18 Z1305 18),(R u109 Z2311 109),Z3789⟩,⟨Z781,(R (R Z1497 u95 95) u125 125),Z2679,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z807,Z1547,Z2768⟩,⟨⟨Z328,Z4038,Z328,Z328⟩,(R u18 Z985 18),(R u98 Z1841 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,Z1192,(R u98 Z2157 98),Z3602⟩,⟨(R u109 Z663 109),(R u123 Z1383 123),Z2435,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z823,(R (R Z1655 u95 95) u128 128),Z2912⟩,⟨⟨Z347,Z4056,Z347,Z347⟩,Z1053,(R u98 Z1936 98),Z3325⟩,⟨⟨Z544,Z4137,Z544,Z544⟩,Z1224,Z2224,Z3665⟩,⟨Z714,Z1421,(R u34 (R u18 Z2551 18) 34),Z3905⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z901 82),(R u98 Z1736 98),Z2966⟩,⟨⟨(R Z405 u104 104),Z4073,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1088 18),(R u40 Z2015 40),Z3449⟩,⟨⟨Z595,Z4153,Z595,Z595⟩,Z1274,Z2258,Z3756⟩,⟨Z755,(R u61 Z1456 61),(R u123 Z2634 123),Z3924⟩⟩,⟨⟨⟨Z288,Z4021,Z288,Z288⟩,Z948,Z1791,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2102 109),Z3521⟩,⟨Z632,(R u82 Z1322 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3799⟩,⟨Z785,Z1503,Z2692,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,Z811,Z1606,(R Z2804 u126 126)⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,(R u82 Z1000 82),(R u109 Z1880 109),(R u61 Z3182 61)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1202,Z2170,Z3616⟩,⟨Z677,Z1397,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3874⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,Z829,(R u34 (R u1 Z1663 1) 34),Z2922⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1064,(R u98 Z1949 98),Z3335⟩,⟨⟨Z550,Z4141,Z550,Z550⟩,Z1228,Z2230,Z3684⟩,⟨Z718,Z1428,(R u98 (R u82 Z2583 82) 98),Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4009,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z907 82),(R u98 Z1742 98),Z2990⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1109 82),(R u40 Z2019 40),Z3463⟩,⟨⟨Z606,(R Z4157 u126 126),Z606,Z606⟩,Z1287,Z2266,Z3763⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1467 61),(R Z2643 u119 119),Z3928⟩⟩,⟨⟨⟨Z300,Z4026,Z300,Z300⟩,Z960,Z1799,(R u123 Z3068 123)⟩,⟨⟨Z471,Z4097,Z471,Z471⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3540⟩,⟨Z647,(R u82 Z1329 82),Z2342,Z3829⟩,⟨Z789,Z1513,(R u61 Z2705 61),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,Z1527,Z2745⟩,⟨⟨Z310,Z4031,Z310,Z310⟩,Z969,(R u34 Z1813 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4102 u126 126),Z497,Z497⟩,Z1184,(R u34 Z2132 34),Z3560⟩,⟨(R u109 Z653 109),(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,Z816,(R Z1632 u64 64),Z2898⟩,⟨⟨Z340,Z4048,Z340,Z340⟩,(R u82 Z1011 82),(R u109 Z1893 109),Z3195⟩,⟨⟨Z530,Z4121,Z530,Z530⟩,Z1214,(R (R Z2196 u47 47) u59 59),Z3632⟩,⟨Z701,Z1402,Z2488,Z3897⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1692 65) 98),(R u123 Z2942 123)⟩,⟨⟨Z387,Z4065,Z387,Z387⟩,Z1074,(R (R Z2006 u104 104) u111 111),Z3385⟩,⟨⟨Z562,Z4146,Z562,Z562⟩,Z1235,Z2241,Z3704⟩,⟨Z724,Z1438,(R (R Z2615 u55 55) u59 59),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4014,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R Z916 u66 66) 82),Z1769,(R Z3017 u126 126)⟩,⟨⟨(R u1 Z426 1),Z4082,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1120 82),(R u40 Z2031 40),Z3489⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R u18 Z1299 18),Z2273,Z3774⟩,⟨Z778,(R Z1494 u95 95),Z2670,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3960 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,Z1534,(R Z2751 u125 125)⟩,⟨⟨Z318,Z4035,Z318,Z318⟩,(R u18 Z981 18),(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1189,(R u98 Z2145 98),Z3577⟩,⟨Z658,Z1370,Z2368,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3977,(R u65 Z126 65),(R u65 Z126 65)⟩,Z820,Z1649,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z344,Z4052,Z344,Z344⟩,Z1026,(R u40 (R u34 Z1906 34) 40),Z3319⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,Z1218,(R u123 Z2216 123),Z3641⟩,⟨Z705,Z1407,Z2538,Z3902⟩⟩,⟨⟨⟨Z194,Z3996,Z194,Z194⟩,(R u18 Z890 18),(R u98 Z1731 98),Z2958⟩,⟨⟨(R Z402 u104 104),Z4070,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3439⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,Z1267,Z2254,Z3721⟩,⟨(R (R Z749 u31 31) u47 47),Z1444,Z2623,Z3921⟩⟩,⟨⟨⟨Z262,Z4018,Z262,Z262⟩,Z935,Z1781,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2091 109),Z3496⟩,⟨⟨Z619,(R Z4166 u126 126),Z619,Z619⟩,(R u18 Z1306 18),(R u109 Z2320 109),Z3791⟩,⟨Z782,(R Z1498 u125 125),Z2680,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3964,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z808,(R Z1548 u126 126),Z2782⟩,⟨⟨Z329,Z4039,Z329,Z329⟩,(R u82 Z997 82),(R Z1850 u104 104),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z518,Z4112,Z518,Z518⟩,Z1197,(R u98 Z2158 98),Z3613⟩,⟨(R u109 Z664 109),(R Z1388 u95 95),(R u40 Z2453 40),Z3865⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,Z824,(R (R Z1656 u95 95) u128 128),(R u61 Z2917 61)⟩,⟨⟨Z348,Z4057,Z348,Z348⟩,Z1057,(R u98 Z1937 98),Z3327⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1225,Z2226,Z3670⟩,⟨Z715,Z1423,(R u34 (R u18 Z2557 18) 34),Z3906⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4006,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z902 82),(R u98 Z1737 98),Z2969⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,(R u82 Z1103 82),(R u40 Z2016 40),Z3452⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1280,Z2261,Z3758⟩,⟨Z761,(R u61 Z1457 61),(R u123 Z2635 123),Z3925⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,Z949,Z1794,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1158,(R u109 Z2103 109),Z3524⟩,⟨(R Z643 u45 45),(R u82 Z1323 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3800⟩,⟨Z786,Z1504,Z2694,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3968,(R u1 Z99 1),(R u1 Z99 1)⟩,Z812,(R (R Z1628 u31 31) u64 64),(R Z2805 u126 126)⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u82 Z1007 82),Z1881,(R u61 Z3183 61)⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,Z1210,Z2174,Z3617⟩,⟨Z678,Z1398,(R (R Z2484 u111 111) u128 128),Z3875⟩⟩,⟨⟨⟨Z174,Z3985,Z174,Z174⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61)⟩,⟨⟨Z374,Z4061,Z374,Z374⟩,Z1065,(R u98 Z1950 98),Z3337⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,Z1229,Z2231,Z3686⟩,⟨Z719,Z1432,(R u98 (R u82 Z2586 82) 98),Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z909 82),(R u98 (R Z1745 u66 66) 98),Z2994⟩,⟨⟨(R u1 Z420 1),(R Z4078 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1113 82),(R u40 Z2020 40),Z3464⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,Z1288,Z2267,Z3764⟩,⟨(R (R Z774 u95 95) u111 111),Z1478,Z2647,Z3929⟩⟩,⟨⟨⟨Z302,Z4027,Z302,Z302⟩,Z961,(R u34 Z1802 34),Z3071⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3542⟩,⟨(R u109 Z648 109),(R u82 Z1331 82),Z2343,Z3830⟩,⟨Z790,Z1514,(R u61 Z2718 61),Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
