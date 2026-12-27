import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172035) (lf 90119) (lf 90119)) (lf 15906218155) (lf 16309248211) (lf 3375385)) (node (node (lf 14295441557) (lf 138554169589866) (lf 14295441557) (lf 14295441557)) (lf 1482805) (lf 53332555816989) (lf 3359067)) (node (lf 121506572230797) (lf 103916399648923) (lf 66528037642343) (lf 9664659472)) (node (lf 352291) (lf 127008023109831) (lf 2007157) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 16443416725) (lf 3260709)) (node (lf 118208171548823) (lf 16443220149) (lf 139103053766813) (lf 3342697)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 942167) (lf 131953073193006))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 53332287348761) (lf 3309875)) (node (lf 119309428007061) (lf 828762948696850582) (lf 1585320401323098144) (lf 3342709)) (node (lf 53328528793617) (lf 9298023808194401697948) (lf 132507057873069) (lf 15369207836)) (node (lf 11879653513) (lf 15906480331) (lf 1711436585126035516) (lf 133053121708086))) (node (node (node (lf 792721505079378060) (lf 15705350250) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030800529) (lf 1008925627771322520) (lf 3547567)) (node (lf 50031738740763) (lf 101717107974297) (lf 958565) (lf 83572547584016)) (node (lf 88521357598865) (lf 581699) (lf 7852679267) (lf 123155906297886)) (node (lf 129205167038635) (lf 6510206993) (lf 3187075) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 7852466261) (lf 3375389)) (node (node (lf 1237015) (lf 16241328242) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 53332555767837) (lf 3539291)) (node (lf 121506572181645) (lf 103366643826842) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 434221) (lf 729161) (lf 68727597867061) (lf 100067235512366))) (node (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 96218677297294) (lf 5839151127) (lf 3211559)) (node (lf 14429905047) (lf 3825655847) (lf 123709890863261) (lf 3506539)) (node (lf 87971601793166) (lf 106115557187757) (lf 129758144512202) (lf 10201530392)) (node (lf 126455515512999) (lf 129207314800843) (lf 712759) (lf 102266795671606))) (node (node (node (lf 113811198713999) (lf 14630715482) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 66526963769417) (lf 3391803)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 123709823844512) (lf 3424633)) (node (lf 53328528777241) (lf 35738222010417) (lf 132507057627309) (lf 133051376877596)) (node (lf 15637749897) (lf 1062970472097464460) (lf 16980484317) (lf 12482797626))) (node (node (node (lf 1269909) (lf 983141) (lf 1269909) (lf 1269909)) (lf 63225878454323) (lf 1558296054712582170) (lf 3260741)) (node (lf 120407194837147) (lf 106115288703129) (lf 2007269) (lf 100065222246416)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 7718330451) (lf 128653464518686)) (node (lf 128655344107691) (lf 7584096273) (lf 3293443) (lf 119859653066816)))) (node (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 14564368595) (lf 3359007)) (node (lf 47832447000599) (lf 7852236853) (lf 123709890978005) (lf 3490145)) (node (lf 8117414157133615939732) (lf 1548349) (lf 1049465172316979368) (lf 105563317338136)) (node (lf 1876137) (lf 13490512009) (lf 134706483601589) (lf 113261375242286))) (node (node (node (lf 17043571204107) (lf 128657222615126) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622121) (lf 118761685926086) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 3691307031) (lf 9298167940976811344076) (lf 3285391)) (node (lf 18144022470681) (lf 103916399599773) (lf 1941613) (lf 100066027552796)) (node (lf 3825541159) (lf 128657491869899) (lf 8121131065) (lf 117659958689846))) (node (node (node (lf 113261375783055) (lf 128657893703776) (lf 113261375783055) (lf 113261375783055)) (lf 106114751783057) (lf 123709622509781) (lf 3277117)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 1974385) (lf 95668115193886)) (node (lf 58827026571307) (lf 13893189830) (lf 2072817) (lf 123157785346106))) (node (node (node (lf 1466519) (lf 128658296356966) (lf 1466519) (lf 1466519)) (lf 133602945179827) (lf 120960977617098) (lf 3162443)) (node (lf 12550660251) (lf 864792845361676440) (lf 128108608643271) (lf 113259361976336)) (node (lf 123705863938201) (lf 1745101) (lf 134706483716307) (lf 138549069316126)) (node (lf 4094042157) (lf 120410953392339) (lf 3514795) (lf 128655746220096)))) (node (node (node (node (lf 1006739467) (lf 15369617486) (lf 1006739467) (lf 1006739467)) (lf 1360112928808026126) (lf 16443449557) (lf 3490079)) (node (lf 10671562903) (lf 12685090997) (lf 139103053766869) (lf 3228003)) (node (lf 1302559) (lf 68723839311931) (lf 58830516477995) (lf 119856968712216)) (node (lf 125356406571176) (lf 1044953874296258696) (lf 991335) (lf 11677769774))) (node (node (node (lf 43433863553039) (lf 138552827412566) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 1777753) (lf 3457327)) (node (lf 119309428007063) (lf 100617327796375) (lf 9298154428528259072156) (lf 3482023)) (node (lf 18144022437905) (lf 106115557073053) (lf 68727060930605) (lf 113260167282716)) (node (lf 11879653543) (lf 630797) (lf 2072701) (lf 15369420854))) (node (node (node (lf 97316511015053) (lf 138553498501216) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 119311441666201) (lf 3440961)) (node (lf 50029859676187) (lf 66524816023593) (lf 133056612303075) (lf 3473789)) (node (lf 88521357631641) (lf 12953559201) (lf 16175177905) (lf 10603749406)) (node (lf 58827831861259) (lf 6510207053) (lf 1974465) (lf 128655343566906))) (node (node (node (lf 1728691) (lf 138553901154406) (lf 1728691) (lf 1728691)) (lf 12550856883) (lf 1810525) (lf 3490127)) (node (lf 51131384569877) (lf 1414163272303001626) (lf 127558852821158) (lf 126453501706256)) (node (lf 123705863905425) (lf 98531217821732469624815622) (lf 134156727894194) (lf 14362001443)) (node (lf 7315234829) (lf 16309199059) (lf 3162391) (lf 138551351017536))))) (node (node (node (node (node (lf 1161964990027087878) (lf 1876035) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 12685025453) (lf 1744981) (lf 3424537)) (node (node (lf 12147990677) (lf 133057014022256) (lf 12147990677) (lf 12147990677)) (lf 3825639475) (lf 68725718605909) (lf 3391835)) (node (lf 121508719730843) (lf 103916399583387) (lf 66528037642313) (lf 138548129792016)) (node (lf 417827) (lf 117661570236615) (lf 68727597867123) (lf 16107044899))) (node (node (node (lf 9887797121270329483274) (lf 13825409102) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768688294) (lf 1761367) (lf 3309861)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 139103322218709) (lf 3359083)) (node (lf 88521357615255) (lf 68723839311901) (lf 130307900334251) (lf 128653061865496)) (node (lf 127005875314855) (lf 120410416455883) (lf 942135) (lf 133052584837166))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 66526426882073) (lf 3326259)) (node (lf 119309428072601) (lf 101167352037526) (lf 15101305049) (lf 3252619)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 139104127639757) (lf 126454307012636)) (node (lf 15637815465) (lf 13758980237) (lf 16980549869) (lf 12214796342))) (node (node (node (lf 792721505079378056) (lf 16108003440) (lf 792721505079378056) (lf 792721505079378056)) (lf 132504104607889) (lf 1794139) (lf 3178821)) (node (lf 10404369013426366930954) (lf 106115288719529) (lf 1876195) (lf 85771570872336)) (node (lf 106113677910169) (lf 614467) (lf 7852679251) (lf 10604027934)) (node (lf 129205167055019) (lf 7583948817) (lf 3195139) (lf 12885450816)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 5973385237) (lf 3391773)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 3825639445) (lf 68725987057741) (lf 3318163)) (node (lf 121508719730829) (lf 103366643761306) (lf 132506789404873) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 860233) (lf 112434528969722038816768052) (lf 102266258800686))) (node (node (node (lf 112161729937549) (lf 14362124374) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 5839052823) (lf 3309863)) (node (lf 118209782210711) (lf 3825655831) (lf 139103322218653) (lf 3539307)) (node (lf 87971601760398) (lf 106115557187741) (lf 129758144512170) (lf 138548666662936)) (node (lf 126456052383911) (lf 119860593524939) (lf 13798705061769037660214) (lf 105565330604086))) (node (node (node (lf 113811198828687) (lf 138553095848026) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 53332287234073) (lf 3473723)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 1859683) (lf 3449251)) (node (lf 35736342732817) (lf 35737953509409) (lf 9298240007368016167084) (lf 10469965852)) (node (lf 8560118009301034123400) (lf 1695823) (lf 139104664527069) (lf 113262180548666))) (node (node (node (lf 1466517) (lf 1876088) (lf 1466517) (lf 1466517)) (lf 11289920813158069854242) (lf 1558295504352788506) (lf 3293509)) (node (lf 12550643867) (lf 106115288604825) (lf 1892455) (lf 102264245534736)) (node (lf 123708011454623) (lf 1679561) (lf 7718330419) (lf 131951999451166)) (node (lf 1417261) (lf 1728595) (lf 3326211) (lf 123158187999296)))) (node (node (node (node (lf 110512261177481) (lf 119860592590926) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417126) (lf 14832804051) (lf 3408159)) (node (lf 30238650327047) (lf 12416622771) (lf 123709890977997) (lf 3514795)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1080992018976014504) (lf 10201096216)) (node (lf 1482925) (lf 15638143177) (lf 1135041812513980628) (lf 117659421818926))) (node (node (node (lf 17043571204103) (lf 131955757547606) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 118761685926038) (lf 3359023)) (node (lf 84122774184073) (lf 101717107957927) (lf 8265136760400524181660) (lf 3375473)) (node (lf 18144022470673) (lf 139100906021037) (lf 68727060930667) (lf 102265050841116)) (node (lf 3825606697) (lf 630859) (lf 8121032761) (lf 119858981978166))) (node (node (node (lf 113261375897743) (lf 131956428636256) (lf 113261375897743) (lf 113261375897743)) (lf 132504104607919) (lf 119311441764505) (lf 3350935)) (node (lf 1269787) (lf 35737953542169) (lf 133606435250403) (lf 3375485)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 7584194665) (lf 100066161770526)) (node (lf 58827831877675) (lf 13893189774) (lf 2072801) (lf 12483076154))) (node (node (node (lf 1728663) (lf 131956831289446) (lf 1728663) (lf 1728663)) (lf 12550840499) (lf 120960977617050) (lf 3359055)) (node (lf 14698143899) (lf 1531963) (lf 128108608413863) (lf 117657408552976)) (node (lf 106113677893777) (lf 1876181) (lf 134706483716275) (lf 11677319203)) (node (lf 3288702989) (lf 133605092925651) (lf 3547567) (lf 131954281152576)))) (node (node (node (node (lf 2885787659) (lf 126457662455886) (lf 2885787659) (lf 2885787659)) (lf 97318524510375) (lf 14564368533) (lf 3522847)) (node (lf 12282175639) (lf 12416622741) (lf 121510733455517) (lf 3309923)) (node (lf 17044242358287) (lf 68723570860085) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 1368103) (lf 1663051) (lf 991319) (lf 15369355310))) (node (node (node (lf 25840603750411) (lf 123159932829786) (lf 25840603750411) (lf 25840603750411)) (lf 35737416605713) (lf 53332287348821) (lf 3506479)) (node (lf 119307817394325) (lf 828762948696850582) (lf 9298167940976408625308) (lf 3539313)) (node (lf 35736342749209) (lf 139100905971869) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 12416524455) (lf 7315628109) (lf 1711436585663037532) (lf 126456051843126))) (node (node (node (lf 97316511015049) (lf 15435874405) (lf 97316511015049) (lf 97316511015049)) (lf 132503030833297) (lf 123709622493337) (lf 3473729)) (node (lf 50031738724379) (lf 66524816023577) (lf 827491) (lf 3506557)) (node (lf 88521357631633) (lf 12953526449) (lf 16175145137) (lf 113260301500446)) (node (lf 90068884478223274941366282) (lf 6510207049) (lf 1843393) (lf 131953878499386))) (node (node (node (lf 945853788618670228) (lf 131957099724906) (lf 945853788618670228) (lf 945853788618670228)) (lf 133603213631667) (lf 53332555817045) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 1414163272302936090) (lf 127558852591782) (lf 128652524994576)) (node (lf 8265006124671624773776) (lf 118211393167559) (lf 134156727763122) (lf 14630469667)) (node (lf 11879686315) (lf 133605361377491) (lf 3211543) (lf 13825065027))))) (node (node (node (node (node (lf 1006706695) (lf 15435874371) (lf 1006706695) (lf 1006706695)) (lf 11879686285) (lf 5973385299) (lf 3522841)) (node (node (lf 99516339658901) (lf 16107110512) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 68725718605853) (lf 3473755)) (node (lf 103914654638229) (lf 846779546229620890) (lf 66528037642281) (lf 85772107743256)) (node (lf 811043) (lf 126457663258823) (lf 68727329415221) (lf 16241279011))) (node (node (node (lf 95118293082253) (lf 138552290541646) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 5973401683) (lf 3326245)) (node (lf 12282224791) (lf 1499191) (lf 123709890928797) (lf 3391851)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 130307900137643) (lf 131951596797976)) (node (lf 127005875364007) (lf 129206509478091) (lf 843863) (lf 11677925422))) (node (node (node (lf 96217938927759) (lf 131956025983066) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783085) (lf 66526963769429) (lf 3211577)) (node (lf 119309428007049) (lf 100617260679318) (lf 15101304993) (lf 3277175)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 139104127639725) (lf 128653330300956)) (node (lf 12416524425) (lf 15906611405) (lf 16980549853) (lf 138550679928886))) (node (node (node (lf 792721505079361672) (lf 16241279077) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3195205)) (node (lf 10671595675) (lf 106115288719513) (lf 1908965) (lf 86871082516496)) (node (lf 123705863954585) (lf 680003) (lf 7852679219) (lf 15369224222)) (node (lf 102266259734699) (lf 7584096333) (lf 3227907) (lf 113262583201856)))) (node (node (node (node (lf 4764917767) (lf 983107) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 6241820693) (lf 3490077)) (node (node (lf 30238650343447) (lf 16912449656) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 53332555702301) (lf 3375457)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 132506789404841) (lf 100065759117336)) (node (lf 1417385) (lf 14564270279) (lf 139104664576213) (lf 105564793733166))) (node (node (node (lf 112161730035853) (lf 15369683030) (lf 112161730035853) (lf 112161730035853)) (lf 35737416622125) (lf 119311441748167) (lf 3326247)) (node (lf 1253401) (lf 3691405351) (lf 139103053717661) (lf 3244397)) (node (lf 87421510402190) (lf 103916399665309) (lf 129758144315562) (lf 86871887822876)) (node (lf 1384489) (lf 128656686547147) (lf 8121131113) (lf 12214362166))) (node (node (node (lf 95668115996815) (lf 15369764960) (lf 95668115996815) (lf 95668115996815)) (lf 97318524493969) (lf 66526963769369) (lf 3506491)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3539321)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 1400875) (lf 1504245711217672206) (lf 139104664395965) (lf 117660227125306))) (node (node (node (lf 1728661) (lf 16912449637) (lf 1728661) (lf 1728661)) (lf 102816619602099) (lf 121510733439179) (lf 3342661)) (node (lf 14698127515) (lf 864792845495992488) (lf 7047274535) (lf 105562780467216)) (node (lf 88521223381137) (lf 1745097) (lf 7718199347) (lf 133051511095326)) (node (lf 3288703019) (lf 63228026216531) (lf 3350935) (lf 15369502784)))) (node (node (node (node (lf 109962438246537) (lf 123159127523406) (lf 109962438246537) (lf 109962438246537)) (lf 1360113478899417102) (lf 16443416787) (lf 3440927)) (node (lf 47832447049751) (lf 12685058227) (lf 139103322218715) (lf 3539297)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 1925227) (lf 113259898847256)) (node (lf 1876141) (lf 14564270217) (lf 1135041811574325428) (lf 119858445107246))) (node (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622097) (lf 118761685827734) (lf 3408175)) (node (lf 101715094462613) (lf 101717107957911) (lf 9298167940976811344028) (lf 3408241)) (node (lf 35736342749213) (lf 139100906021021) (lf 62129722712109) (lf 105563585773596)) (node (lf 3288670217) (lf 6241755211) (lf 8120901689) (lf 123157516910646))) (node (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 123709622509769) (lf 3375425)) (node (lf 17044376608779) (lf 66524816023605) (lf 128658297356515) (lf 3391869)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 1657386792527921200) (lf 102265185058846)) (node (lf 58827831894059) (lf 13893157006) (lf 2072769) (lf 15369453626))) (node (node (node (lf 1466523) (lf 133056342933606) (lf 1466523) (lf 1466523)) (lf 133603213615283) (lf 120960977551514) (lf 3408207)) (node (lf 14698373275) (lf 33539064422427) (lf 127008828350631) (lf 119856431841296)) (node (lf 123705863938193) (lf 125358554317000) (lf 133605898215603) (lf 12214255651)) (node (lf 7315267629) (lf 14430150867) (lf 3383707) (lf 133053792796736)))) (node (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 97318524510351) (lf 16443482325) (lf 3178789)) (node (lf 14429659287) (lf 16443187381) (lf 139103053766861) (lf 3342691)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 1630362445917470762) (lf 10201374744)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 991287) (lf 126455514972206))) (node (node (node (lf 43432789794827) (lf 14630559834) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446957) (lf 53332287348809) (lf 3522863)) (node (lf 101715094446217) (lf 101167352135846) (lf 1843297) (lf 3359091)) (node (lf 53328528793625) (lf 139100905906333) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 15637749927) (lf 7315496973) (lf 1711436585663037500) (lf 128655075131446))) (node (node (node (lf 97316510998665) (lf 15436914790) (lf 97316510998665) (lf 97316510998665)) (lf 106114751733905) (lf 123709622395033) (lf 3506497)) (node (lf 32437673615371) (lf 94300641405253634983526424) (lf 860261) (lf 3539325)) (node (lf 106113677910173) (lf 12953526433) (lf 132506990739632) (lf 117658348077086)) (node (lf 102816082665643) (lf 7583948873) (lf 138554573062336) (lf 133053390143546))) (node (node (node (lf 10537345173) (lf 133056611369066) (lf 10537345173) (lf 10537345173)) (lf 16308953267) (lf 53332555817037) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 1414162721943142426) (lf 127008761233574) (lf 131951059927056)) (node (lf 8265006124671490523280) (lf 127007486189767) (lf 1099011914909499570) (lf 1876003)) (node (lf 12684992683) (lf 14698602707) (lf 3277079) (lf 14362001475))))) (node (node (node (node (node (lf 1543626759) (lf 15704342595) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 7852433491) (lf 3293467)) (node (node (lf 954862087519273109) (lf 138554572243056) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852171315) (lf 68725987057749) (lf 3490139)) (node (lf 121508719763613) (lf 103366643826858) (lf 108807456308923179341512744) (lf 86871619387416)) (node (lf 434217) (lf 126458200129735) (lf 68727597867093) (lf 983075))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 5973401623) (lf 3162407)) (node (lf 14429708439) (lf 3825655859) (lf 139103322218701) (lf 3457387)) (node (lf 87971601793174) (lf 106115557187765) (lf 129207851638955) (lf 133051108442136)) (node (lf 100067236446375) (lf 129207314784459) (lf 843831) (lf 138550143057966))) (node (node (node (lf 113810124972175) (lf 133055537627226) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 53332287332377) (lf 3359035)) (node (lf 6789122479188201341064) (lf 1515577) (lf 15101272225) (lf 3309943)) (node (lf 35736342732825) (lf 1581121) (lf 130307900154029) (lf 131951865233436)) (node (lf 15637881001) (lf 14832738445) (lf 16980549821) (lf 105565599039546))) (node (node (node (lf 1237141) (lf 16242221170) (lf 1237141) (lf 1237141)) (lf 1466419) (lf 1558296054712647706) (lf 3227973)) (node (lf 102815008792731) (lf 101717107875993) (lf 1941733) (lf 95667175669776)) (node (lf 106113677910161) (lf 811075) (lf 64329148424243) (lf 126454441230366)) (node (lf 128654538801323) (lf 7584096329) (lf 3260675) (lf 117660629778496)))) (node (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 7852433429) (lf 3522845)) (node (lf 47830836387863) (lf 4094074901) (lf 68725987057693) (lf 3408225)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 128108608430249) (lf 102264782405656)) (node (lf 1482921) (lf 15638012103) (lf 139104664576181) (lf 11677491246))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 119311441748119) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 3691405335) (lf 139103053652125) (lf 3342701)) (node (lf 1318945) (lf 139100906021045) (lf 129207784521898) (lf 95667980976156)) (node (lf 3288670247) (lf 128657491853515) (lf 8121131097) (lf 113261912113206))) (node (node (node (lf 113260302041231) (lf 126458870415456) (lf 113260302041231) (lf 113260302041231)) (lf 132503030849705) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 9298240007367613317292) (lf 10603487262)) (node (lf 32438747504683) (lf 113813078204559) (lf 1139544861982818492) (lf 119859250413626))) (node (node (node (lf 1269911) (lf 16913309820) (lf 1269911) (lf 1269911)) (lf 12282405043) (lf 121510733373595) (lf 3342663)) (node (lf 120409073885339) (lf 833265998702641304) (lf 6912794663) (lf 9664225296)) (node (lf 106113677893785) (lf 1876169) (lf 13651113095330339110962) (lf 10604183582)) (node (lf 4094009387) (lf 12470512451469814947906) (lf 3482023) (lf 126456722931776)))) (node (node (node (node (lf 109962438312073) (lf 13825253454) (lf 109962438312073) (lf 109962438312073)) (lf 1360113478899384334) (lf 14832836821) (lf 3473695)) (node (lf 10256777044238889312262) (lf 16443154611) (lf 123709890977949) (lf 3162467)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 59930565173323) (lf 117657945423896)) (node (lf 1876149) (lf 15638012041) (lf 991347) (lf 123156980039726))) (node (node (node (lf 43432789811215) (lf 14362280022) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446959) (lf 118211594469526) (lf 3440943)) (node (lf 101715094462601) (lf 101717107859607) (lf 9298167940976811278492) (lf 3457393)) (node (lf 53328528793629) (lf 106115557138589) (lf 68726792478765) (lf 10469531676)) (node (lf 7046897705) (lf 761933) (lf 13872496542763149099064) (lf 12214640694))) (node (node (node (lf 79724190736521) (lf 15033368672) (lf 79724190736521) (lf 79724190736521)) (lf 106114751766673) (lf 123709622509721) (lf 3408193)) (node (lf 32437673631771) (lf 35737953443865) (lf 133056343867619) (lf 3416479)) (node (lf 53330676293649) (lf 12953559225) (lf 16175177961) (lf 105563719991326)) (node (lf 58827026554891) (lf 113813011087502) (lf 1974497) (lf 126456320278586))) (node (node (node (lf 1728667) (lf 15436021862) (lf 1728667) (lf 1728667)) (lf 16308936883) (lf 120410617757850) (lf 3457359)) (node (lf 981886983952629915) (lf 1414163272303001642) (lf 127558852821190) (lf 123154966773776)) (node (lf 106113677861009) (lf 1630279) (lf 134156727894226) (lf 12482723875)) (node (lf 7315365933) (lf 133605361361107) (lf 3244301) (lf 12885884992)))) (node (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 14832803989) (lf 3195173)) (node (lf 100615985504407) (lf 12685058197) (lf 121510733389981) (lf 3309929)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 1630362445917274154) (lf 15369175064)) (node (lf 100617059377319) (lf 58829174300683) (lf 942183) (lf 128654538260526))) (node (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 66526963769431) (lf 3162419)) (node (lf 119307280490633) (lf 101167352135830) (lf 6510321753) (lf 3309941)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 132507057873101) (lf 123155772080156)) (node (lf 12416589993) (lf 14832738507) (lf 1711436585662906428) (lf 131953610063926))) (node (node (node (lf 720655664502898824) (lf 15704342629) (lf 720655664502898824) (lf 720655664502898824)) (lf 132504104607913) (lf 1008925627905638600) (lf 3522881)) (node (lf 50029859659787) (lf 106115288719541) (lf 893029) (lf 3383707)) (node (lf 123705863954589) (lf 869298094524989600) (lf 1990771) (lf 119857371365406)) (node (lf 129204361732267) (lf 7584096335) (lf 3162371) (lf 12483231802))) (node (node (node (lf 12147957909) (lf 15704457322) (lf 12147957909) (lf 12147957909)) (lf 16308986035) (lf 68725987057755) (lf 3211609)) (node (lf 121506840682651) (lf 103916399648939) (lf 1908841) (lf 133050571571216)) (node (lf 319523) (lf 127008023060679) (lf 133605831098546) (lf 15435874339)) (node (lf 11611234445) (lf 16309215443) (lf 3293463) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a447c3fb0861 0x14f2448c6f70472 0x90c3c6489389be 0x8dc37648958472) (w 0x208a44ac8950dce 0x226642b889787be 0xffc218489b910a 0x227e2d387c2913b)) (q (w 0x1954308c6df0c21 0x10ca451c11d1143 0x7fc1e448a5813a 0x22a62268720914f) (w 0xd42455c6df0ca9 0x113439248ad9142 0x472457c88510a6 0x1f7c0a188b181c2))) (q (q (w 0xc22459c8490ede 0x1241e948b580de 0x213c2cc8856916f 0x197e2f9865e9173) (w 0x213a45dc5990e41 0x1972454c8771152 0x22f630c83530be2 0x1b2245fc0d30611)) (q (w 0x3843e846c98d96 0x1b362f986cc9183 0x2272461c4d309ed 0xffc21b48c58726) (w 0x232622c8374918f 0x21ca465c6df0c65 0x15fa466c8850b32 0x233e1ff843700e2)))) (q (q (q (w 0x484468c6110d19 0x227e2cc889e91a7 0x1eea46ac5990edd 0x227e44f88770b3a) (w 0x134c2b884370152 0x1b7c32348cf919e 0x19ac34586228c8f 0x23661b488d78316)) (q (w 0x1efa46dc381113d 0x77c0d448dd8b4e 0xb1415f81bb0332 0x14b41c088db0152) (w 0xdec1ba83a50b86 0x166442748df89d2 0x14a42b988de91c3 0x233c1bd8375074a))) (q (q (w 0x163c2c685c309d2 0x77c13e81a68ae7 0x13f427b81bd0332 0x166441788cf86fa) (w 0x14ac41b858f11bf 0x14a41d283750ae6 0x238e274858d0b86 0xb1c31e86cd0b6d)) (q (w 0x1e4c0d382bf0432 0x6641ea81df005e 0x13dc0cd81bd09fe 0x1604274837d09fa) (w 0x166441746cd839a 0x15fc03986cd11cb 0x14ac41b858f11c6 0x13a42c683a506ea))))) (q (q (q (q (w 0x1b362e185730a52 0xd4c471c8ab0c65 0x1e4c473c2370432 0x77c017812f058e) (w 0x6641ea80c9019a 0x13dc0cd81bd072e 0x1664417837d09fa 0x20dc2c7806d00e6)) (q (w 0x14ac0e685d11066 0x13a42c683a506ea 0x23a62e185730a52 0x1c5c47488df0afd) (w 0xdd43668439089a 0x13a4294852b074a 0x20a441b858f0b1a 0x1b362e185730ba6))) (q (q (w 0x239246fc3a908e1 0x15cc41b86cd09a6 0x1b3616382be8ae7 0x144a472c38107a1) (w 0x16743de48e9837a 0x23b61fd847091d7 0x21c2477c071086d 0x15fc47783810b32)) (q (w 0xffc2b9883110fe 0xeba478c5731062 0x1bc230847306d6 0xf4421b8431013a) (w 0x23c426a85710702 0x174c27485731062 0xafa2b9c58d0b8a 0xb12478c09b04fa)))) (q (q (q (w 0x23ce13e857f09ea 0x23d62b9859b10fd 0x186a47bc3a507a5 0x1b0c356461b8be6) (w 0x14f61b4853d0cce 0xc2a333c1e30451 0xfa438048f9839a 0xafa47ec85711f7)) (q (w 0x9ec18348ff84f6 0x240e11b83529203 0x241642284810e8d 0x166c44288e70f49) (w 0xb1c17880c9025e 0x77c01781a7057e 0x1cc036819907aa 0x6f41cb83930336))) (q (q (w 0x233c27b84fd0afe 0x14a41d2837506fa 0x17542e884e909a6 0x7342e1858f0b1a) (w 0x233c2cd8876919f 0x18e435c8616919f 0x241e18b874691cf 0x2426095806f0251)) (q (w 0x242e1a783170e79 0x243613f80f10611 0x1d52467c5a5119d 0x1f7a487c75103c6) (w 0x21da488c7d70b32 0x2212489c59b0b4a 0x166c42b49158b36 0x244e2698912922f)))))) (q (q (q (q (q (w 0x170c2b988cf0a56 0x166c3fb457391ea 0x23d62ea8573119f 0x13dc48cc5990fdd) (w 0x23d43f3837b118a 0x13a429483a506ea 0x1fc43fb858d0b86 0x2462462c5d50ae6)) (q (w 0x1fc43fb88c509a6 0x20ba2b9c5d50ae6 0x20da462c5990b36 0x231646288770b4a) (w 0x47a47ac0f308e5 0x24760a1891b81c2 0x1e9448fc59b0f25 0x166c2d487c29243))) (q (q (w 0x20dc2ce87b09247 0x71c15e49259246 0x852493c1a309f6 0x4fc37b492983aa) (w 0x5a4095492b8286 0x211c2698840925b 0x18fa497c5970b32 0x9ac30e863f8d9e)) (q (w 0x2ac09649318316 0x10cc20c85769267 0xc641a6493587e6 0x24e614e8594926f) (w 0xc6e2c4831b0b79 0x24ee11985050aa9 0x48249ec8e7023d 0x195249fc13d011a)))) (q (q (q (w 0xd3c17b89418c8e 0x13e24a1c1430632 0x22840904945834a 0x1a3a4a4c351128f) (w 0xc224a5c6d50dae 0x284095494d866a 0x1e4c0508126929f 0x12c09449518ea2)) (q (w 0x1e2402587ae92a7 0x1a46349869092ab 0x1ae433b49578cba 0x19e634986788cef) (w 0x256636a86d70cad 0x1b7c340495b86a2 0x19324afc68d12bb 0x1b5c32449618be2))) (q (q (w 0x1a1a4b2c61312c7 0x2574369496192c2 0x129c251837492cf 0x129e1d184748947) (w 0x18e2464c4531191 0x196c10b86398bde 0x17d4319821692d3 0x25ae13382f88c67)) (q (w 0x20e44b6c59b1119 0x208c2ce87ae92df 0x1f9c2d487aa92e3 0x1d4c2d4875c92e7) (w 0x18f62f9863c92eb 0x1f9c3d882cf106d 0x25e62d487c492ef 0xdd24bdc1a50589))))) (q (q (q (q (w 0x10fc3e1497d893a 0x1b524bfc7b50f62 0x17c430c46d58dae 0x1914368861e8be3) (w 0x245c41446198316 0x26062e987c4922f 0xda24c1c82d0331 0x21bc0cc49858cc6)) (q (w 0x1f342cd87de930f 0x262e2cd876e9313 0x115c492498d8eba 0x1d4c2ce876e931f) (w 0x62c2f686249323 0xda414588d68bdb 0xc2c03a83068517 0x49a46bc1dd0c4b))) (q (q (w 0x265607889938132 0x138c4cbc4e90af1 0x266e4ab83509333 0x88a4cec3fd0865) (w 0x12c096499f83c6 0x1fdc2cb87f49343 0x1eac2ce87f69347 0x1ed42ce8856934b)) (q (w 0x26a6269852a934f 0x49a4d5c96906a1 0x69411349ad81e6 0x19ce36f8672935f) (w 0x1b5c34149b18d1a 0x26d6269857e9367 0x185a4dbc38107a9 0x1341ea49b98cee)))) (q (q (q (w 0x26ee0d284fa809b 0x1d324dec1a50451 0x1d0a4dfc319062e 0x1f723ebc7d7062e) (w 0x1e9a4e0c749062e 0x4824e1c72f0646 0x186416e49c5917a 0x13a42bb461990d2)) (q (w 0x239c09049c789c6 0xfd421949c9842e 0x9b418349cb88a6 0x9e415f49cd864e) (w 0x1ada4e8c09b139f 0x10fc3d245ef8bde 0x121441d46b78f26 0x1a8a4e9c73f10b2))) (q (q (w 0x75417d49d58dbe 0x8d41a949d7863a 0x276e4b4835293b3 0x49a35ec6df0d79) (w 0x1a8a36fc0a102b2 0x64c17646a39156 0x25641a748ab831a 0x277e4ea86d293bb)) (q (w 0x15324f0c0e5024d 0xa64184454d89ce 0x250417c49e38526 0x177a4f3c34f13cb) (w 0xc30e89e98d9e 0x7440eb89eb8316 0x27be2c1876e93db 0x524f8c1d50431))))))) (q (q (q (q (q (q (w 0x27bc3b849f3872a 0x854471835093df 0x17842ef800293eb 0x178636a86b48bbf) (w 0x18d24fbc1fb03d1 0x192632489f98dae 0x27ee16682cf0e51 0x1e924a0c94105f5)) (q (w 0x1e324fec7df03aa 0x193a4ffc789059e 0x138c26b45f38be6 0x193e32386d289af) (w 0x16f40e685310a55 0x280e1d483d29403 0x25f2502c3e9103d 0x3d423944998932))) (q (q (w 0x281e35c86a692fb 0x80c1124a098c96 0x6e41124a0b83fa 0x283e0ea851e941b) (w 0x282628f8a0905f5 0x1a92508c6d70d49 0x1b3c33d46a593f2 0x1b3c338467b8cc6)) (q (w 0xe861b483a10cc6 0x1bf2338c3a908ed 0x27e644a87a1046a 0x1fda509c5330b81) (w 0x11441ba42d185a2 0x285621b843306f6 0x285e22a837b0869 0x11da50cc29d05e1)))) (q (q (q (w 0x131c0934a1b87f6 0x6a40dd82be943b 0x28862498374943f 0x1cd2511c49308e1) (w 0x105c1ba4a25863a 0x28a61f186ec944f 0xdd2515c38d0865 0xb12516c45108aa)) (q (w 0x6341784a2f84ce 0x28ce20983749463 0x13e251ac4911441 0x6ec0d44a37834e) (w 0x28ee50f82c49473 0x28f6052812700ea 0x17d62fa86d30b81 0xda400189e90cc5))) (q (q (w 0x173415085948cc7 0x27a613d82c48b9b 0x135251fc27b061d 0x266c26044d589c6) (w 0x12d41b884b69337 0x12de1fd8432896b 0x11cc520c41d0aed 0x5944ca4a4387ee)) (q (w 0x29161d483d0932b 0x1302515ca2b086d 0x292608e8a4791a2 0x292e23b83bf08e5) (w 0x15fa526c08f0239 0x13d426b4a4f84f6 0x294e13782be94a3 0x47a52ac6d70c25))))) (q (q (q (q (w 0xc6409f82f912ca 0x29661d6847094af 0x1a0252dc323069d 0x1a0623285f58bea) (w 0x5a52ec5330a35 0x29860e28a5f8722 0x22c4341ca550d05 0xdd252ac0e108d2)) (q (w 0x11a2531c45d08b6 0x11da532c39d01b2 0x3bc533ca4b075a 0x1a9c35c868494d3) (w 0x1ae629084650d4f 0xa841834a6b873a 0x35c08e4a6d852e 0x29c600b806494df))) (q (q (w 0x11a2539c381086d 0x15cc2bd4a7588fe 0x2836506822894ef 0x119c53cc95f0981) (w 0x29f62a1852894f7 0x11c53fc1610255 0x2a0e12085549503 0x2a0a542c27b0af1)) (q (w 0x15042894a838a0a 0x2932543c5910332 0xf7c3d04a898c36 0x68c28684f89517) (w 0x2a3e22684c0951b 0x1302548c13d0e15 0x19b41b44a938d1e 0x2a562cc879c8cdb)))) (q (q (q (w 0x28c3854a978f4a 0x2a6e4ac85c09533 0x49a54ec5d30f4d 0x234408e4a9f825e) (w 0x1a5432f8a5a9543 0x2a961ef87909547 0x1302553c1790991 0xc7417c4aa39546)) (q (w 0x2aae2ce87889553 0x66428684f90346 0x1e6c1ef87a10a82 0x13e415c81a6955b) (w 0x153a543c4d3150e 0x1e5c543818d0bae 0x10cc1c08791155a 0x16443cd83710862))) (q (q (w 0x16343d2857f0832 0x248454b84d30aee 0x2ab61c28430950f 0xafa557c38707a1) (w 0x6a415e4ab18152 0x15fc14b85949567 0x2ade2698ab58aee 0x2a1c1ba8543152e)) (q (w 0xf8c3734a878f36 0x2aee17182bc9573 0x14ba55ec073057d 0xdd41e0854703ca) (w 0x2afe0d184f88a8f 0x13f2560c0790af1 0x16f2474c4f711d2 0xa841844ac38b62)))))) (q (q (q (q (q (w 0x1e42bc8595158b 0xdd42a3854300ee 0x2a5c3cd84d3150e 0xdd22a3ca8707f2) (w 0x2a443a843f987f2 0x1e82543c0a7013a 0x38417e4a91954a 0x288e1d38a2285fb)) (q (w 0x11a2552c5810b75 0x28c2304ac781c2 0xda2564c431086e 0x132c2bb466b8cd6) (w 0x1d44072872e9597 0x4bc0a1814f12a2 0x19ec1b449518846 0x1a1e34986868cf7))) (q (q (w 0x2aba566ca5b0e5d 0xeac2944acf8a4e 0x27fc16d8a9895a3 0x1d423949ff8f1a) (w 0x144c51b4a998756 0x9fc0f2827d031a 0x134c3cd85d70afe 0x2b4e2a38a971352)) (q (w 0xeac2bf80751485 0xe042184a4386e2 0x290c56bc92115ab 0x134c29485770832) (w 0x16fa521ca970a8e 0x174455a4ad98c9e 0x290c1ba83a51522 0x14a43cd8ad30f2e)))) (q (q (q (w 0x290e2a38a9709a6 0x164a548c037023d 0x13a449c459389d2 0x165627485949273) (w 0x153a289c4e50a25 0x139c2a5454f89ce 0x144627285108a97 0x17324fcc34713f1)) (q (w 0x6040ed45cd883a 0x141e26e850683b7 0x14221bcc36106f1 0x13842c5450989ba) (w 0x9ae0c1826a8b17 0xfba29dc4df0a75 0x5fc0ce43ef86ca 0x133e0c284ce833b))) (q (q (w 0x1342266c1850999 0x2744e544d1830a 0x60e0c189309397 0x27b230cc7870c31) (w 0x17a400149318302 0x17ae2f580028bd3 0xa2f1c5e30005 0x179c00145e58bca)) (q (w 0x179e30e818a8007 0x62a30ec61f0315 0x188c0c5461f8c42 0x188633283688317) (w 0x16aa1b4c66906d1 0x1b1c2d546238d8a 0x182e36b860a8b57 0x1832301c6cb0c05))))) (q (q (q (q (w 0x1984302460d8d26 0x183e330860e8c0b 0x17e2330c6cf0d2d 0x1b3c31345f98d9e) (w 0x178e36885e28c4f 0x188230ec6d10c39 0x1b0c34c46218da2 0x179636185e48ccb)) (q (w 0x187a001c6b10005 0x1ac41b4461f8d62 0x17fe34585fe86d3 0x17a2303c68b0c0d) (w 0x1a2c33545e98d16 0x18b6329862c8cd3 0x190a318c6530c61 0x194c2f546438ca6))) (q (q (w 0x133e1b384ce8bd7 0x1342266c3670999 0x136c26744d186ce 0x133626d84cc899f) (w 0x1362268c4db09a1 0x13a42e644d989c6 0x194e03b83088b9b 0x16540c982a103ca)) (q (w 0xdc42e980790af2 0x26a4521879b07f2 0xfe654b854709a6 0x16f2335c0db1551) (w 0xd3a345c2f90c9e 0x7f40f34693862e 0x1dc34bc30f0612 0x1ac617a851e8d33)))) (q (q (q (w 0x1b0e13585e90c81 0x15fa362c4131481 0x47a363c579082a 0xf42365c3cd1372) (w 0x277c52e46cf875e 0x270c265839d0b82 0x124425286c50f2a 0x1b463d3853308f2)) (q (w 0x1b9c09d81751599 0xf8c3a8870b0992 0x197c3c480ab0146 0x1e8452e86ab0b3a) (w 0x1e7c2e987a70bae 0x1e942ed89ff0f1a 0x38418c868a8daf 0x293c055878b0ea2))) (q (q (w 0x99c2c0859d0f12 0x1b5c26586c70aee 0x1e541ce89210866 0x1e9c29987a514b2) (w 0x175c3d087910da2 0xdd42e985db0f1a 0x1a2e1fc879f0f36 0x2482368c3f31241)) (q (w 0x1b4434586d788a2 0x17b2345c79b06ea 0x1b5c56b49df8642 0x27b61cd83d28daf) (w 0x2a5c34586d10dad 0x11a2345c79b06ea 0x121406d85c112ce 0x140c46c46d1863a)))))))) (q (q (q (q (q (q (q (w 0x121453246d78a0a 0x2aa61f58aca9483 0x2ad44ea84cb0a35 0x1a042e083eb0da6) (w 0x1e6c23c84a91386 0x2992565c5b906e2 0x1cbc4e184850bea 0x5d455c45f58b72)) (q (w 0x197c44a83509573 0x17043a886dd02d2 0x1cbc4e185f5090a 0x2b2c264812f1572) (w 0x175c3c687a10a66 0x1e7c345839d0bb6 0x24822fac5b907f2 0x29ca55cc3bf11ca))) (q (q (w 0x24844ff8acb87d6 0x197c4ae8a5b08ce 0x3642e086dd0da6 0x16e439789c3090a) (w 0x1324ffc7a50f1a 0x27fc0ba89210702 0xd424ffc12f0ea2 0x1cbc4e184851536)) (q (w 0x27fc0b4815f112a 0x14cc55c84c9025e 0x176c2eb878d0f42 0x1a2c54b85f50f22) (w 0x17d62dc83f90f3e 0x225650384cb14b9 0x296a2f0c5e10b79 0x115c38582db028e)))) (q (q (q (w 0x170436e865f1242 0x176c3c684850646 0x23943c849ff8f4a 0x2a1255cc39b073a) (w 0x16f426587890b02 0x275436a8a5d0b3a 0x14cc1a786550cae 0xec410088a6959b)) (q (w 0xc4413d830703ce 0x118e3cf8463159a 0xc6c003803d0d85 0x1b5408e811f05f2) (w 0x195432b86110c8e 0x1e2c0708319069e 0x4ec2ce878908c6 0x14cc2af87730f1e))) (q (q (w 0x2ae43d282db0f42 0x2872231c3cb0f3e 0x44a361c0e5014e 0xd3c08f831101a6) (w 0x2974355865f0c36 0xf54474802f0996 0x1e4447283810786 0x1b0c3a8813b08c6)) (q (w 0x115c38582db1572 0x1e944ff872f1242 0x176c26384c30f1a 0x17d43458a970f36) (w 0xfe43cf87a10a66 0x17d61f5857a88c7 0x118e54e85d708c5 0x1b0e13e80a5057d))))) (q (q (q (q (w 0x1e2a3b9c2670d99 0xd3c397831901de 0x3a43a848a794b6 0x229c0a3813b0e5e) (w 0x28c21948a785b6 0x1e24453870b08ae 0x146c355859d0cbe 0x11c455a839b0996)) (q (w 0x14cc49083fb1496 0x175c3c687a70f42 0x1e6c3d285db0ba6 0x124c1b883f90f3e) (w 0xfe634584630f2a 0x119a231c65f069d 0x165c3d2468b92ce 0x1a024ffc7a3114f))) (q (q (w 0x119a54bc533073a 0x1a2c2df4a9d8d06 0xf32345c31d01b6 0x197c1aa4acd8cee) (w 0x159c23343558dba 0xd3a569c5bf0cd6 0x256c2df4ad79142 0x256e2c184850646)) (q (w 0x8042a74adb8296 0x10d256fc52f15bb 0x1bc2194ae18112 0x10cc037847295c7) (w 0x2b9e0b2894e95cb 0x16f2345c4850d15 0x2b643354ae98daa 0x158e242856d0ac6)))) (q (q (q (w 0x2b4a2b6c3eb0865 0x119a569c48501b6 0x44a575c0d9090a 0x10da576c11700d2) (w 0x120c3344aef86ee 0x2bce3cd819895e3 0xfba57ac14f1335 0xe74232467b8cf6)) (q (w 0x2be6050843295ef 0x2bee25684af06e9 0xfac294839b08c9 0xd3a57eca4309a6) (w 0x25443854aff82aa 0x10d4039843092a3 0xdfc28584f69603 0x25460aa89509607))) (q (q (w 0x151c582c4d31605 0x2c1e17082be8a8f 0x2c2658283ff1485 0x28c585c3ff0865) (w 0x1134385859d0f12 0x1e8c3d284390d6e 0x25443c64b0d914e 0x16ea587c5d912a3)) (q (w 0x2c3c2604b118b0e 0xc4447c878a9627 0x132c2df83190a42 0x174455a878d0f4e) (w 0x1a3c4ea86d50bb2 0x100c2038b130d1a 0x119406983eb0cf6 0x1e3c3cc879b08d2)))))) (q (q (q (q (q (w 0x1e8c584879f073a 0x2c3c260868d12ba 0x166c3ce83db07b2 0xf7c3d085991242) (w 0x101e45387a5161a 0x25423ccc4d30a51 0xfcc2bb48a78baa 0x174454548f98b1a)) (q (w 0x101c23f89518f4e 0x2c260518434880f 0x2b22586c58f0af1 0x2c145214b138ae2) (w 0xe9c2944b1587f6 0x31402f4b178a7e 0x118416083c30186 0xe3427a86e714b2))) (q (q (w 0x10dc1f0841909a6 0x2a4029857b0afe 0x11cc57180f300ea 0x1e243d183fb08e2) (w 0x16642ce85970f3a 0x11e425e87a50796 0x2b8e20387951242 0xed61dd83b50a35)) (q (w 0x1a82572c3fb15c9 0xdfc21846a18bda 0x252e4a584c09633 0x29a43c54b1b8b7e) (w 0x1b542df83191386 0x2c3c3c684c10d1e 0x2c542dc83fb0bb2 0xd3c4ab84c09387)))) (q (q (q (w 0xc64231869492af 0x2c3c3c684c108c7 0x15ec13d878b0bb2 0x1e744e185810b62) (w 0xfec2ce87890b32 0xf2c54585970f46 0x1e5449087a515c6 0xe4c21849c3880e)) (q (w 0x29a6521837f1186 0x12da4a8c9c312a1 0x165c3c487a30146 0x1adc226870b0b3a) (w 0x101c3ca89510872 0x3c0e544078f4a 0x13f41c784f88397 0xc3c19981e692a3))) (q (q (w 0x2a2e18b8af49387 0x2b42571c2a10b29 0x2c3e2698799077e 0xafa58ac27f061d) (w 0x34c4b54b1d80ea 0x90416c8936963f 0x1ac635884689643 0x132234cc0790d31)) (q (w 0xdfc5804b2388ae 0x1e741bf889c964b 0xfe422a87a50b32 0x1e5c44ec92113fe) (w 0x9ec15e4407880e 0x2a7654e811c964f 0xdd2594c5ed0d81 0x2cae24f849b8936))))) (q (q (q (q (w 0x14a429783c515b9 0x2cb629f852895bb 0xd3a597c54306e9 0x3b42394b318632) (w 0x2cd618c83509667 0xb1253ec3a714f9 0x3c0674b3784f2 0xcec19e8af29673)) (q (w 0x2bce18c899a8677 0xc1a4eec9dd0b7d 0x15fa59dc27b03c2 0x23408e4b3d8802) (w 0xf141e08470967f 0x2d0e13d83089683 0x2aca560cac10aed 0x46c2334b4584f6))) (q (q (w 0x134433085e68237 0x2d1e1d283d089a3 0x4a2569c31d15a5 0x1e4a5a4c04702b6) (w 0xe0427b4b4b8b42 0x11c543812a969b 0x4f40a987510dce 0x104446f46e7825e)) (q (w 0x2d461d188e4969f 0x7925a9c3a506e9 0x29c3a84b558402 0x107420a88de8ea3) (w 0x2d66595847496af 0x1d4604481210ea1 0x257423283eb086e 0x130434a868d0c36)))) (q (q (q (w 0xbc464870b0dce 0x23941ea839b074a 0x101c3c8879b0702 0x1cc21a4b5b8872) (w 0x2d3a5aecad50702 0xdf41e84b4f882e 0x2d861d488e496bf 0x101c3c88b5b16b9)) (q (w 0x2cb61d28b2c96b7 0xea446f807708e9 0x2d960548a7296c7 0xe8c1ba81a707e2) (w 0x1e6c5ae88e50726 0x20403d4b67837a 0x2da62c185be8103 0x119454383eb086d))) (q (q (w 0x12ca543c3d10736 0x9042f64b6b86da 0x2540904b6d847a 0x2dc6141818296df) (w 0x2aa652e8aa908c9 0x1afe33486bf0b15 0x289a5b9c02f07a9 0x2ae43584b75877e)) (q (w 0x25744ea86d50b82 0x1ac6299868d0d1e 0x1164342889511d1 0x1c2c5ae8ab9150e) (w 0xe0435884c10dce 0x1e8420387910f36 0x160455c8aa88d63 0x25744ea86d50b76))))))) (q (q (q (q (q (q (w 0x2256299868d0d1e 0x1b9c38582e51561 0x1e2413d88950982 0x1ac43c585dd0b3a) (w 0x1e9c3d08b5b0f3e 0x1e443cb89ff0f4a 0x2a455546b1880e 0x1e541fd8a730f17)) (q (w 0x1e944ff86b10f43 0x1ac649084070f22 0xdac1b680ed0975 0xea452188df08ee) (w 0x1ac454a44bb87f6 0xffc53446b18f4a 0x11940548aca912b 0x1e44346895d1572))) (q (q (w 0x290e2ce8789080e 0x1e5c52188a70981 0x1e9444a879f0f42 0x101c3c889ff0d62) (w 0x1ac63d28a951242 0x1afa3cfcb290b15 0x10ca148c2910812 0x16ea35fc3ff0152)) (q (w 0x11da148c5c10522 0x2c223d0c40101ea 0x16743ce87890702 0x1adc226870b0b32) (w 0x1ac420387910872 0x2392358c7a50f2e 0xffc53946b7875e 0x118454a809d114f)))) (q (q (q (w 0x1e444ff836b06e2 0x1e52521c7a5080e 0x12ec2a38b0515fa 0xfec3a88a728977) (w 0xf5401784bb0d6e 0x186c4ae8a950702 0x1b9c26086950d1a 0x1e6c52188c90e16)) (q (w 0x1e4435889ff0f2e 0x12ee21c87a5080e 0x15722a3c0951161 0x2482373c5c10a62) (w 0xdec36744bb8976 0x2d7454a470b86d6 0x1b3a3a8c4070f22 0x15ea521c37b111e))) (q (q (w 0x1d4448f4a698b02 0x1ac42e887a50976 0x1ac61df8a328977 0xe045a68b6709f9) (w 0x1e5423c8b628ea3 0x1e443cb84bb08fe 0x1d443ce491f880e 0x1e4448f84d90b3e)) (q (w 0x12ec23f8795080e 0x2d2c3d387a30f2e 0x76429047518f46 0x11e41fd8b328f3b) (w 0x1e543a8848f0e5e 0x1e5c25d87a708fe 0x247e2008b328ea3 0x2b523a8c7511241))))) (q (q (q (q (w 0x1bc5394a3380e6 0xe4c4744a8780ee 0x6e40d34aa989ee 0x173c1e088e49573) (w 0x2b242ba89270676 0x1e6c1b5837111d2 0x11e435b83810ba2 0x12ec3ca84810e5e)) (q (w 0x1e444ff88950f2e 0x23a219dc751080e 0xdac35b472f9626 0x1e6c19d858d0e5e) (w 0x27fc2e888950702 0x2aac20387910ea2 0x1e9454a89210f4a 0xdec3c584368677))) (q (q (w 0x2a1c26a88f908c2 0x237c3d283a31192 0x2b941fd847108e6 0x27fc25d84790f36) (w 0x101c3c8833b0ea2 0xdec462433b9242 0x9fc184440786fa 0x1cbe05281268977)) (q (w 0x10c23a8c96105f5 0x99c15e437b86f6 0xcee44e833a8f17 0x144a3c8c09f0255) (w 0x119a3cac3930386 0x134c474479781b6 0x16540c9854e8f37 0x26438647a58b86)))) (q (q (q (w 0x22560a181550ea6 0x2bca44ec3e90dd1 0x236c49248e988fe 0x24861ef87ae91b7) (w 0x119c1f58af912fd 0xa2a4ffc43912ba 0x6cc0f983b90816 0xd440f9c0fd01f6)) (q (w 0x27fc32a8609069e 0x1edc3ba87ad01b6 0x22544f0428b8712 0x53c0a187310ea6) (w 0xf8c3df440b825e 0xf843da88958bae 0x2a5622b843493ff 0x2aae3d783e30dd1))) (q (q (w 0x8d43df85d90f55 0xfa43df4acb8472 0x1efc1ef87b495e7 0x2a8e2478aa295fb) (w 0x1f02589c3df0f7d 0x2552594c5810af6 0x1e2402286e913fe 0x27fe2ec8b1292ab)) (q (w 0x239244ec0471139 0x1a344ae84650736 0xff43d9847f0982 0x29c44f8a7307d6) (w 0x15402889230f62 0x3943984b13841e 0x2c4c097814d024e 0x2c4e49187b1014e)))))) (q (q (q (q (q (w 0x296c5a5c2db0f85 0x123c26086950cbe 0x59c38687310f56 0x16fa5adc16102b6) (w 0x158c36a87c114d2 0xc742608a7b0d1e 0x1cc43d987a9091e 0x3cc03a80f100ee)) (q (w 0x2d6c09380d301ca 0x102c4ff87aa94d3 0x1ba402387af14d2 0x248c3d880a71626) (w 0x1efc44e892093ff 0x22764ff87c50ba2 0x2d744ffc59f0f75 0xffc3e0820f00a2))) (q (q (w 0x1ec405384390866 0x1f0a534c89d1246 0x5843868b13889a 0x10cc03b812714d2) (w 0x1ec4053889d0872 0x2b6c3d9489d9246 0x1cc41ff83fd0f82 0x5a40af84330dd2)) (q (w 0x1eac0538127143a 0x1f0c2e987c50bb6 0x2ca659489dc94d3 0x1c340a382db12b6) (w 0x10cc191848508ae 0x1d403b87310f66 0x8dc53480e501e6 0x1eac3e287c30f7e)))) (q (q (q (w 0x1ed42ed85d30bae 0x248c3d880a7113a 0x256e050870c913b 0x2552534c1e3061d) (w 0x11344ad489d913a 0x255625e87c312fe 0x1ed24adc4d30a5d 0x2d6e24084851302)) (q (w 0x1e2417d81cd0449 0x197c5a5834e96cf 0xc5c0b0870d025e 0x1eac0ad87310f52) (w 0x2274037812b02ce 0x2c4c2604b778dd2 0x2d6c0788b770d2a 0x1ed409780f30f66))) (q (q (w 0x1cc40b0870d125a 0x2274037812b02b6 0x24843df4b138dd2 0x2b2c2f98b669243) (w 0x130454586950456 0x2d6c18b828b062e 0x1cc40be87b30f52 0x227407280f301e2)) (q (w 0x12f4589805501a6 0xa2e44e8909068e 0x1eac58985d915e5 0xb6c594428b8516) (w 0x1dc0b2870d15b6 0x2d6c191890900ea 0x1f0c44e80e50e62 0x1efc12185d30f8a))))) (q (q (q (q (w 0x176c3d58b130bae 0x3cc3d9828b0f6a 0x1eac2ed87b48517 0x394398814b029a) (w 0x2492145cb130516 0x2274145812d014e 0x141e28385b68517 0x255a44ec54d0ab9)) (q (w 0x852565c44d05b6 0x3742f54adb91c6 0x2c4e18f834e95e7 0xa342df4b2985aa) (w 0x179a146c31f069e 0x2cd25adc22d0462 0x17a25b3c3191282 0x12941ba4b7781be))) (q (q (w 0x12045454b798952 0xc4c169834e96f7 0x8b4118818a96fb 0x2e061d288b696ff) (w 0x17b25c1c7b90331 0x87c55c4b8585b2 0x10642088576843f 0x8925c3c4d31573)) (q (w 0x6ac1144b898492 0x105c51041ab941a 0x89c4fb8228941b 0x28860d084f893ef) (w 0x2e2e260895f08c9 0xeaa5c6c275060d 0x2e3e297852b0782 0x17c03081c114bd)))) (q (q (q (w 0xce419b8b828383 0x7241cb8a7094bf 0x134c56f41c980ca 0x68411143978f32) (w 0x444104802a95bf 0x36c4eb4b91821e 0xba41758b829727 0x2e5e06c811e972b)) (q (w 0x1cb25ccc5d10ed5 0x193c5094b9b829a 0x11ca327c31d13ae 0x27725cec375082e) (w 0x25041a84b9f8646 0x6aa5d1c3171743 0x6340f441ab936e 0x14de29b85bc974b))) (q (q (w 0xe124d6c0a71359 0x2e9e21b8433071a 0xf8c37b4ba987fa 0x2eb61fd857e9757) (w 0xfec2bb82970afd 0x7be0f789ea975f 0x2e725d8c0c308c1 0x6941614b9d9496)) (q (w 0xc6418487cc9767 0x6f40d34bb58622 0xd425dbc4f709fa 0xbda5dcc3170296) (w 0x2d542944bbb8c92 0x29c0934b558a5e 0x2efe1c984fa977b 0x3225e0c38109f9))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1ba4bc38722 0x2f1e1c08bb6978b 0x21722f0c5e10aa9 0x2f2627184e5169a) (w 0x1482471c8e30425 0xe0427d4bcb8736 0x17942fb8022979b 0x17965dd82188047)) (q (w 0x10dc219837f1739 0x2e761bf84348bef 0x10d25e7c31113e9 0x1e42194bd18872) (w 0x270e4e1830897a7 0x84c17b819b0f15 0x15ea5eac63d0be6 0xefc1e94bd780e6))) (q (q (w 0x2efe1be8bbe97b3 0x14ba5edc38d070d 0x1baa1e0c52b0782 0x1f925eec7cb07c6) (w 0x2f863f58bdf87be 0x2f8e01c80430dc9 0x2f8c3ad80350de1 0x2f961ef87ea97c7)) (q (w 0x1fca5f3cbab1029 0x9c0324be987be 0x2f865f087f297d7 0x1fac3ab81410dd9) (w 0x2fbe1ef876097db 0xf7c40c4bf18eb6 0x2fd657e87ae97e7 0x2fde42783df10e5)))) (q (q (q (w 0x14aa5fcc48f0981 0x2fc43b54bfb8a82 0x1944958bec97e3 0xf7c4084bfd825e) (w 0xf843754bff9066 0x1d9446b81989803 0x30163b281989807 0x52c24283551425)) (q (w 0x1fb40cc43558646 0x15e43638938980f 0x302e078812c9813 0x1f92606c5d70fd5) (w 0x303e37687eb07c2 0xbb2608c3e10dd9 0x304e0dd82930566 0xe0a23bc07908ed))) (q (q (w 0x1d43974c1592a2 0x134c27e4c17858a 0x306e26984f89833 0xc1a608cc110fc9) (w 0x1dc2bd4c1d8532 0x30862e887f2983f 0x308e0df81bb0445 0x1bac3e883e10f95)) (q (w 0x309e2a2852a984b 0x281260ec2931839 0x12043a64a0587c2 0x3c43e84c2988fe) (w 0x204c1ef88449857 0x21242268718985b 0x1f442408732985f 0x17b434e84ce9863))))) (q (q (q (q (w 0x30d60728bbc9867 0x2ef261bc3ff174d 0xf7c37e4bbd81e2 0xb14110830e9873) (w 0x2b343424c3b84f2 0x29ea566c46506ee 0xfd41ba4c3d88fe 0x3106028812c987f)) (q (w 0x1c02621c3df0e29 0x311e4118c4587c2 0x30a439e848f1095 0x31261f088129853) (w 0x312e44183e90dfd 0xc22626c8fb1109 0x3c0314c4f80e2 0x2e3e0f18b8e98a3))) (q (q (w 0x214a2fac5810be9 0x1bc25d5c8151756 0x2eac502ca051872 0xdac1b684b89873) (w 0x31562eb87f298a7 0x12ea4e9cc2913a5 0x14cc3b44c1f983e 0x315e5088a5c9853)) (q (w 0x31660c681e91845 0x140611b85010aa9 0x316e12d82611809 0x1b9262ec0110191) (w 0xe742344c5f87c2 0x318e077847298c3 0x19040ce818704d5 0xbdc00485e90c56)))) (q (q (q (w 0x232c3238213042a 0x61e0ea834d0caa 0x191c10a801d05f5 0x61c32a8c659196) (w 0x31920c3c1d5069a 0x75428e4c6583aa 0x31a623f875e98cf 0x31ae1c9838d1185)) (q (w 0x143427c81a116a9 0xe5c100827f180a 0x31b626987990a5e 0x77c637c513146d) (w 0xe044c64c71831a 0x31d613e899098e7 0xe0c1b5840115a1 0x149463a857f07fe))) (q (q (w 0xeaa63acc7309a6 0x172c54c4c778802 0x31dc2bb857f156a 0x14ac639876506da) (w 0x172e2698c750782 0x1d403885f70705 0xdd43638c7307ee 0x1d9463a83c10b96)) (q (w 0x31d41e083ab09a6 0x31b22e5cc7309a6 0xfcc47c85770b22 0x2a6626983710d8e) (w 0xffc54c8b2f1569 0x172c3cc84d30eca 0x175c3b045cb931a 0x172c1bf898c9533)))))) (q (q (q (q (q (w 0x2cbe1b883aa8b97 0x14fe29f850b06e9 0x14fc289836b072d 0x301456085910b1e) (w 0x6f43b282010a4a 0x172c46184d309fa 0x1cc15f89908403 0xa5c14e858f156a)) (q (w 0x134c3b28ac10b22 0x15e43638594852f 0xa5c2dc80790b23 0x9f45db4c6d89a6) (w 0xdac2b98ad098e7 0x1dc410085150a26 0x15fc200857918da 0xa5c60281df18e6))) (q (q (w 0x230c26984fd037a 0x31b43b885d10b96 0x30140ef8c730afe 0x134c27e81bd052e) (w 0x1b1a100c5cb1186 0x2fec29f8c0504ee 0x230c27e81bd0eca 0x134c100852b0b96)) (q (w 0x2ad41b6879a852f 0x1e413b8c050a8a 0x230c27e81bd0eca 0x134c100852b0b96) (w 0x15142ca4c6d852e 0x163c2a74545980a 0x15e436385450326 0x14ac1e0829718da)))) (q (q (q (w 0x230c27e81bd0402 0xaf2100c4d30b96 0x1516161829780e2 0xd061a081930685) (w 0xd0e21f84430e35 0xd0c394844110ad 0x20a422687168687 0x172e0528c168b1f)) (q (w 0xd0e1a1858f106d 0x15fa2c7c39d1101 0xf7c3b54c1789aa 0x31ce100876c98db) (w 0x31d62cc85970ece 0x31de0e181bd044d 0xf4a63cc0f11265 0x2cfa63dc36b075e))) (q (q (w 0x6840cc4b3f8262 0x1d8263ec4e309aa 0x24ae49586e502ae 0x31fe12b825d1705) (w 0x2832640c0430f5d 0xb945ca4a0d88aa 0x24ae4958bec972b 0x14fa5c4c1df1711)) (q (w 0x271c55a453f89ce 0x19ee1b2867a956b 0x307a5f6c11917f9 0xc742b14bfd84fe) (w 0x2b2e0aa8aca8ac7 0x12ea1aac24306a9 0x11bc1d74c1f8b9a 0x216409b874c9907))))) (q (q (q (q (w 0x321e3ea8198990b 0x13020fbc1f711b1 0xf843814c898d22 0xb7c0cc4c8b904a) (w 0x1b42647c2e3191b 0xf8437c4c91873a 0x324e14a82be8df3 0xb1264ac0e50e5d)) (q (w 0x32660528c9784fa 0x1cd264dcc7b070d 0x25442894c9d8292 0xf8c3804c9f89f2) (w 0x1d82651c8231943 0x2c743974ca58bb6 0x259c5b44ca7814a 0x32a604f812696d3))) (q (q (w 0x1422655c1e50a55 0x11449645098d42 0x14ac1e0854e8d43 0x32be4358198995b) (w 0x2c7260acc1509f9 0x2c7605289a1014a 0x1482658c39d08d5 0x79c4e64cb3873a)) (q (w 0x28c15f4cb58326 0x32e613d8c08996f 0x1352353c6a70a41 0x9ec59385910346) (w 0x32f62548a2c9977 0x2082647c4e3191d 0x66265fc6ff07c6 0x9b40cc4cc189c6)))) (q (q (q (w 0x221c2c188829987 0x1d2c2428848998b 0x33261f186e2998f 0xc2230fc61f0ca1) (w 0x194607a897d00f2 0x11de07a84770611 0x147a665c1e30c49 0xfec2bb4ccd93da)) (q (w 0x334604585ea999f 0xc12669c57b0ed9 0x1bc187430581d6 0x10dc1c68a2699ab) (w 0x81c2954cd78866 0x69415e4cd9995a 0xb0c0d18cc299b7 0x23543b34cdd857e))) (q (q (w 0xc9c60281a311ab 0x17d42df4cdf8652 0x16643b345f588ce 0xb8c66f82bc99c3) (w 0x337e1948327180a 0x1db4671c5970edd 0x337e66f827b19cb 0x1d9a673c24b15bd)) (q (w 0x1da2674c7530b4e 0x2642675c76d0402 0x2ac5d94cdf99be 0x30746118cc099db) (w 0x71c14b8cdc99df 0x2a12678c1a309f2 0x174c3954ac5958a 0x33d64b4834c99e7))))))) (q (q (q (q (q (q (w 0x15ea67bc71f0331 0x21840cc4cf98d32 0xb8c660859099f7 0x33fe40c819899fb) (w 0x246c680c0d70e79 0x7545044d03823e 0x20541ce883a9413 0x34060708d009a0b)) (q (w 0x88a683c39d14a9 0x23438b4d09839a 0x7543de4d0b812a 0x3843964d0d8f52) (w 0x23c3d84d0f81b6 0x1bda688cd0b0e1a 0x246a689c139027a 0x66268ac21511ce))) (q (q (w 0xd468a4d17909a 0x292c66b84729a33 0xe4c4474d1b87f6 0x1c42bd438f871e) (w 0xe3c1ba841d0727 0xfec2398a4b1a36 0x224e4498554871f 0x2c3268ec0710865)) (q (w 0x7846134d1f84ea 0xc3c2938a4e984f 0x348607a87a10802 0xd5c16f8b3b19f9) (w 0x349620c89389a47 0xd3a693c23706a1 0x3362694c2cd0276 0x76a2acc52b0ab2)))) (q (q (q (w 0x34ae17b82f9003e 0x34b613e8bd7057d 0x27225ebc07117ad 0x10642c94d2f8086) (w 0x8d401a89c48b27 0x162c32186c09a63 0x24da143c28704d6 0x6fc13246439536)) (q (w 0x34ce2998c669537 0x347269ac27b0af5 0x64c5184d3780f2 0x34e63a884689463) (w 0x166418982d5030d 0x327a69dc5970b3a 0x794109818d0336 0x134c4d48d3d839a))) (q (q (w 0xd408f4d3f841e 0x75468c4d4181c2 0x20cc28087e69a87 0x20c2280c5d70bb6) (w 0x132c29885170a52 0x169c3d845178736 0x3a6074872e9a8b 0x13462c1858909a1)) (q (w 0x351e2df85c103ea 0x2bfa6a4c4870cd1 0xea44134d4b85b6 0xc7c4ef4d4d8a52) (w 0x1bcc022890893bf 0x4bc0a181570eba 0x15541f281f69a9f 0x313e627812683ef))))) (q (q (q (q (w 0x2940954d5181ce 0x1bcc02381671aa7 0x20a41ef83e91022 0x3a439d4d558bb6) (w 0x3a623f848f104e 0x1b026abc27b0f99 0x354439d46c196da 0x4bc0a1814f0eba)) (q (w 0x2db61a683530622 0x23fc6a8c073149d 0x24dc5b687cc9ab3 0x356e27588c496db) (w 0x357624584870cd9 0xbdc0f581cd1959 0xa5c5d94d2b9a56 0x25dc6afc1a5052f))) (q (q (w 0xd1c4178937058e 0x34f429549779ab6 0xedc3344d3d8bae 0x17042aa85870a06) (w 0x17bc69e85310b7a 0x195c32d88cb0daa 0x302415e4d618caa 0x34ac0d282671ac7)) (q (w 0x20c441784cb0f26 0x356c266869d0c62 0x18c41078d608c63 0x20ac3fe86550c8e) (w 0x20c42dc882f0996 0x20cc6ad84cd0d36 0x34ae3e688370bae 0x35962de8bd50db9)))) (q (q (q (w 0x17b43c98539039e 0x25dc16382d50b62 0xc6469589371642 0x1a743bc882b0f9a) (w 0x175c4198d5b099a 0x20dc2cb8835124a 0x34ae65c8d5892ef 0x24942cb883512ee)) (q (w 0x25de2dc84cb106e 0x260a6a4c48b1a91 0xf3c60a4d5984e2 0x156c27e8529044e) (w 0x24944a281a50aae 0x20bc26587930bba 0x155e41885b91ab6 0x15ac2b08a0105ed))) (q (q (w 0x1b5432a86470996 0x6b44c145618cae 0x7340e78bfb09a2 0x15e4133827105ee) (w 0x132c3bc882b0b02 0x7ac0f244d19062 0x14c41dd852b0a76 0x154426885bd0b7e)) (q (w 0x20d441b85dd124a 0x1b542ab820f0ac2 0x132c32a86570c8e 0x199435688310b72) (w 0x13463e68d5b099a 0x84a2b5cc950f61 0x17b40e787b19776 0xa9c16482cb0552)))))) (q (q (q (q (q (w 0x1e4c3ae873b0ad6 0x4bc6a78143029e 0xc642688b6d166a 0xd1c3bc882b0f9a) (w 0x20a46ad84cd0d3a 0x34ac41a42cb92ee 0x134641b89250b2e 0xb2e2dc84cb0596)) (q (w 0x155c49285d70c61 0x20d432a86470b72 0x14ea2abc8310ac2 0x20dc6a3831b0916) (w 0x2d6c41985d71052 0x155c11b8231045a 0xd1c3bc882b0632 0x133433286ad0cc2))) (q (q (w 0x195c36a82cb1ab6 0x69413e8d628a77 0x155e6ad882f0996 0x53c3ae856b0e75) (w 0x4bc41485618286 0x2d6c4198b290bae 0x20d42ab8793046e 0x20dc492859d0b2e)) (q (w 0xb2c26887cd0a76 0x1de441584cd0cc2 0xb2e2dc8d5b0996 0x13362c185891865) (w 0x14ee64f8ba50445 0x69464f818d19e1 0x854004819c8ad7 0x9cc18440098426)))) (q (q (q (w 0x70c29d458381d6 0x24944a281a5193e 0x356c41784cb0a77 0x3592318c2cb0a2a) (w 0x165c0c382c70b62 0x75441b89250b3a 0xc643188793046e 0x356c3bc87fd0f9a)) (q (w 0x18c616588330a66 0x132c416856b1249 0x15ae3188d5b105e 0x20d4332c699149d) (w 0x15ac41b89250b2e 0xb2c28a84cb0c62 0x17b436e85368ad7 0xb1c2d882d917aa))) (q (q (w 0x165c2ce8d3b030e 0x3a229bc1d50632 0x1b4c1a785bf025e 0x250c323875d0caa) (w 0x16242c8826705ee 0x14dc5ad828105aa 0x20ac3fe831903aa 0x20a416584cb0ef2)) (q (w 0x133c330869d0bae 0x20d42ab87931ab6 0x15ac49288370b2e 0x19943e640e98b72) (w 0x20d42ab80e90a6f 0x145441b89250b2e 0x3a626585b90596 0x69464f81c7052d))))) (q (q (q (q (w 0x20bc2658297928a 0x327a165c5d11ab6 0x2b022b5c19b035a 0x232c318cd3f0b86) (w 0x8dc41a882f0996 0x20cc49282cb0f26 0x20e441b85970ba2 0x1582332cd5b01d2)) (q (w 0xc4c5c24561825e 0x8dc1a88903062a 0x84c2b580088d5b 0x232c332883103aa) (w 0x20ac3e686ad0caa 0x8dc41784cb0ef2 0x20cc49282cb0f26 0x133c34e862d0ba2))) (q (q (w 0x16742b08d5b0b2e 0x20e42e98829106e 0x171c32942cb81d2 0xb2c5428a4f04f6) (w 0x20dc4928597106a 0x3a626580e91072 0x155c0e680090f25 0x327c0c681ad195a)) (q (w 0x17642ea882f0996 0x18b441a859d124a 0x20dc2cb84cf0d3a 0xb2e6ad80e90fce) (w 0x64c2b5c27d0b21 0x84c0e68cad0ca7 0xb2c0cd81a50f26 0x17546ad882f0996)))) (q (q (q (w 0x165c41a89250bb2 0xb2e07487e7106e 0x13e464f81c70a89 0x11142c385b68ccb) (w 0x16de1f283e70cd2 0x16b46a485530b75 0x1b5436485b70a06 0x1ff416586350c6e)) (q (w 0x20e42ed88291056 0x1a6c2ec88330baa 0x1f9c41b8597099e 0x222a9cd5b01d2) (w 0x155c3e6879303aa 0x63c0d681c71976 0x20bc26584f9193e 0x167449285d90baa))) (q (q (w 0x133c34e862d106a 0x3a43f388370b2e 0x16522dbc8311ab6 0x2a1452789cd082a) (w 0x84c0e681d50f9a 0x16dc0cd81a50f26 0x17546ad882f0996 0x20dc2cb8835124a)) (q (w 0x16de41880e90fce 0xf9c2d68d490b75 0x232c36a86b30aaa 0x20c429985b70c6a) (w 0x176c414882b0ffa 0x176441985d51072 0x20dc2cb84cf0d36 0x16de6ad80e90fce)))))))) (q (q (q (q (q (q (q (w 0x35244088ac71a99 0xf7c3ae85310a2e 0x1acc6aa855507ce 0x18d446585b31366) (w 0x134416585530f9a 0x165c267869b0b6e 0x132c41587fd124a 0x20e42ed88291ab6)) (q (w 0x20dc2ec88330baa 0x15aa165c0e90fce 0x8cc11785ed0502 0x133c2ab869d0f26) (w 0x20ac4928597106a 0x17546ad84cb0ef2 0x1f9c41b85d91066 0xe82074c2cb01d2))) (q (q (w 0x11fc245848707be 0xb2e14b88c48467 0xf9c11943a18aa2 0xd4432b86d51426) (w 0x74c2c386d68467 0xed42de831b0aaa 0x275436a85ef0a3a 0x190c32a86570cb6)) (q (w 0xed62998319126e 0x20ba1d0c3a11249 0x66c27f84ed09f2 0x102620484c089db) (w 0xbcc18d8d610315 0x17bc49d86570daa 0x18943e645178cb6 0x32b40f5820b0a2e)))) (q (q (q (w 0x66c10981cd0a56 0x17bc280882f0cca 0x1de441587fd0cb6 0x20dc2dc87930aa2) (w 0x16cc2d885e08a03 0x14c4280834d0a2f 0x231441b87931a7a 0x16e426887cd0632)) (q (w 0x18fc13582f68a03 0x14e429585e7039a 0xb542d985550a62 0x1954359834d1642) (w 0x140431a88cb12c6 0x165c26887cd0632 0x20ac15288370bba 0xe843f385510ef2))) (q (q (w 0x140641889250b72 0x164229cc1cd1201 0x734542827b14da 0x3a4699851d0f9a) (w 0x1f322a9c5330b72 0xed410983110a72 0x16b42d984ed0b7a 0x18f435986d30aaa)) (q (w 0x20d42a986ab13aa 0x20ac3fe88370b2e 0x1e4c3f380e90ef2 0x249428085330742) (w 0x14e607289928a03 0x20d446285510c61 0x155e46588370b2e 0x171c59d8cf11305))))) (q (q (q (q (w 0x15ae4168d1f150a 0xc542d986af1125 0xd441a986ad07ca 0x1f342ab86550d66) (w 0x165c2b088350ad6 0x20c4492859d118a 0x1e4c3f387791056 0x20dc2e988290742)) (q (w 0x222abc5011072 0x6b42b5c5e70c4e 0x84c29a819b193e 0x15440ea8c671a76) (w 0x14dc2cc89d51196 0xa944628597106a 0x3a43bc882b0ffa 0x249428a88370f26))) (q (q (w 0x14d62ab83a10fce 0x14de39d891f104d 0x1304244847b08f2 0x16d441a855783ee) (w 0xb641f385970b66 0x1584481835105aa 0x20a43bc882b0ffa 0x1a3432a88370ba6)) (q (w 0x20dc29a859d0d66 0xe843c985011072 0x26c16243a18fce 0x14d602486f28a03) (w 0xc8c5da80ef0e75 0x20d42cb88368b6f 0x178426988c48bc3 0x18de1d088310c63)))) (q (q (q (w 0x66c27a8b73042d 0x1ab6200897c8ccb 0xc6429985170769 0x20ac3fe8837076b) (w 0x27da28bc0e90ef2 0x1b5e0d286af8092 0xfa437983df1022 0x148401789ec9127)) (q (w 0x224c3c981d51252 0x20a449283df1022 0x1f3428b88390ba6 0xd3228bc51501d2) (w 0x1ad432f86d51586 0x25641a648938d76 0x15542d685b30b7a 0x249448083111126))) (q (q (w 0x14cc28e81cd106e 0x224e28a84d901d2 0x8a41e981cd1795 0x270a4acc1a50092) (w 0x1e4c33289e900de 0xfa440886f312b2 0x20a4492827b07be 0x145c44988390ba6)) (q (w 0x18dc28a84d909aa 0x1f9c07488cb13aa 0x2bc40c545178742 0xedc18f8321104e) (w 0x9ec2dd85bd0b6e 0x1f342d685050a06 0x1ff429983b50aaa 0xed607487791056)))))) (q (q (q (q (q (w 0xb642d985b50aad 0xd441a983e70512 0x20e42e988290ac2 0x20dc492859d076a) (w 0x1b4c31b851509b2 0x145c32a868d0d66 0x1de441587fd0742 0x11409443a18fce)) (q (w 0xede1dd853c876b 0x11e423f848f0a6d 0x231431882968777 0x1e4c2a88831124a) (w 0x140e3f383a1046e 0x8dc3c985510a75 0x140c28a87e70742 0x28c2282c8c505e6))) (q (q (w 0x15140f4827d0a02 0x135449281a50446 0x8ac179850509b2 0x1f9c1d082370f26) (w 0x2492280c5030a2a 0x3ac39d42cb8596 0x141618883230612 0x171c1c1836d1271)) (q (w 0xa741788309124e 0x2f5c04d806f0092 0x6946af8b37044e 0x136426a827f124a) (w 0x145428087cd0596 0x90c3c986f30a06 0x1f9c1d0822b046e 0x14d440842cb8aa2)))) (q (q (q (w 0xe8611383df07d2 0x92c1228d590579 0x69441a83a106b6 0x20a449288c50b2e) (w 0x91616588370bb6 0xcac509848f0e75 0x794656424b8622 0x249412285510ca6)) (q (w 0x134441b8597106a 0xe8616585d50c62 0x7340ea89010f99 0x13b42de82130622) (w 0x18f429985550b5a 0x275436986b30d56 0x24941d088310aa6 0x1e4c41b8597106a))) (q (q (w 0xb2c2ea8839048a 0x19a46a48b1089a3 0xf9636983e507ce 0xa0418d8d570b21) (w 0x134411783e50316 0x275435986d31276 0x1de441587fd0aa6 0x9143c985db1052)) (q (w 0x20dc2cb8835124a 0x20e41d088310a66 0x18aa268c2cb0baa 0x1b4c00485bb1a92) (w 0x75435589d50c7a 0x29c2004c5331a66 0x33f41be890103fe 0xd5c172835d06b6))))) (q (q (q (q (w 0x175459384fb1576 0xe6c62b44ed84f6 0x13d433283d10c6a 0x243e68cb509da) (w 0x13fc2d688110de6 0x15541f383df07d2 0x3a441587fd1276 0x9143c985db1052)) (q (w 0x16642ce88c5124a 0x14cc41b8597106a 0x175441c83a11062 0x2402004c4d10596) (w 0x14743e681cd0496 0x1ad44ea86d51a66 0x176c41480e90d66 0x92e2ea88390a66))) (q (q (w 0x1b4c1f2831b0315 0x8bc2998d3313aa 0x24040ff81c8845f 0xd5c172835d19fa) (w 0x9ec2ea8b2709da 0xeec3698aa48393 0xe6c52e89d519f2 0x20440e484f507a2)) (q (w 0x176c41480e907be 0x20c42ea88390a66 0x8bc3e6827b196a 0x2411582390de6) (w 0x14cc268824b1276 0x165c41a83a11062 0x9143c98925118a 0x17544148839106e)))) (q (q (q (w 0x20ac3fe82cb0bb6 0x2422004c0e90ef2 0xb1c3c540e9808e 0x9fc28241c9834a) (w 0x17643f385d11072 0x1b6c2da8c888473 0x255a122c5bf13ba 0x91612285b10b5e)) (q (w 0x912125c2671285 0x15842e888390776 0x1f9c2eb88290b3a 0x20dc2cb88350bb2) (w 0x1f32165c0091066 0x20d416583190472 0x20e43f388370b2e 0x2441985d10bb2))) (q (q (w 0x8e606e85de8013 0xb2e36a89b30be9 0x198a049c0930bbd 0x6420780070712) (w 0x47426085bf0772 0x1b4c07e80fb023e 0x191c30685f10d22 0x35c24782f90c9a)) (q (w 0x1a0c5324019863a 0xee624087968743 0xeee1a782a705f1 0xab610982ad05ed) (w 0xab21f2c3a916a9 0x1ec2156c8cb0c8e 0x195449b82a70552 0x1d72153c319055a))))))) (q (q (q (q (q (q (w 0x239c10a42ad9a22 0x11fc07082ca89a3 0x13fe60482be89db 0x2dfa280c4d31829) (w 0x25ac27645039a92 0x77c29644ed81c2 0x188433f844e8a0b 0x7ec103852c889f)) (q (w 0x3194119851e8a2f 0x19544ea81d50a66 0x8ce18c823706a2 0xbda29ac1d505ed) (w 0x224458453796e2 0x14f601280608a77 0x2c322a9c1c7157d 0x15522abc4d304e2))) (q (q (w 0xa6415e45618b66 0x10c48d45af852a 0x17d613e8b3c8b6f 0xbea306c39d141d) (w 0x18860ea89290c92 0xef400d81f90045 0x3f417d85c10116 0x183c2f986d514de)) (q (w 0xc7434a868f0c36 0x1684444401b81ae 0x11fc42440238b36 0xcc45c143bd911a) (w 0x7f41a2460f865a 0x862318c309061e 0xcea31bc12111ce 0x10a45504649844e)))) (q (q (q (w 0x2a72329ca7b0982 0x194e3298425084e 0x16fa192c61f0649 0xf7c441461f88fe) (w 0x66c00f82188cc7 0x19fe06c8a488ccb 0x1ad62d485a50f75 0x1b6e260847f1891)) (q (w 0x8923bcc1bf044d 0x1e4e0ee878b848e 0x1c323d8cc810ea5 0x1c423e6c9fb1696) (w 0x1c1a168c9fb05a2 0x2462118d110122 0x23c414c0430241 0x9340cf82269057))) (q (q (w 0x14a65a985289127 0x19fa473cb7716fd 0x271c433467f8902 0x250e43381989213) (w 0x255e11a803913e9 0x29d24acc3df1109 0x11fc37a496b873a 0x31a43b849778e06)) (q (w 0x1d1c19188869327 0xe861d08b969387 0x273624684890cd9 0x194a4f6c61b172d) (w 0x36c39c49fb81c2 0x68c2a24a019026 0xd4410882fa8a8b 0x1d2a108c65d0c9a))))) (q (q (q (q (w 0x1552507c7310b3a 0x96c29e4a498bde 0x2a7601281128a7b 0x1ea2550c3110419) (w 0x9c0874aa581c2 0xcf619e8a9c957f 0x27ea54ec085018d 0x21244468ac388fe)) (q (w 0x27f64fe887e95e3 0x199616186650bd1 0x2c3615482ab1a5d 0x18ce32a82b10c65) (w 0x2ce2588c5971041 0x19541dd4b3985ce 0xeee309861112c6 0x2cf61708271196d))) (q (q (w 0x1b2a5a5c3db1ab9 0x8325a9c36106c6 0x83601281e10a82 0x2db60a781570dc5) (w 0x17825b9c3df0fb5 0x11fc43c45e18046 0x2e9613a8308970b 0x2ed6198832d1809)) (q (w 0x2eee40e8533103d 0x20ba41cc9791071 0x1ce235ac6b51a8a 0x1ffc46c482f829e) (w 0x210a46cc83d0ef6 0x43a5eac88108fe 0x14a25fdc33f0412 0x1cd2294c3750a86)))) (q (q (q (w 0x75417e4c33826e 0x3126240873485fb 0x1fca2fcc5f91309 0x12045324c5797ca) (w 0x7543538ac694cb 0x31960fd81988d4f 0x31a63b685a30ea5 0x47a4ffc5a313fd)) (q (w 0x27b43444c8181ae 0x2996532813713db 0x1cf402181371a05 0x33c63e788130ebe) (w 0x34ee3ef81d510fd 0x1eca69ec59d195d 0x1b8a69fc8490b3a 0x21226a2c1370282))) (q (q (w 0x21fc446874b1726 0x35c4eb4d478fbe 0x1f7c446874b0ede 0x35365cb8cf093af) (w 0x21ea642cc850ee1 0x1dc26a7c7db03aa 0x22326aac7e11236 0x29026abc7c50b3a)) (q (w 0x2e6c37249ed93da 0x10c3aa4b9b9a8a 0x7542f24d458f96 0x356609b8a6e8bcb) (w 0x356e374859d0e01 0x340c6a6cd4d0e65 0x1ea42ce87de9ac3 0x35962cd88229ac7)))))) (q (q (q (q (q (w 0x359e39281550fe5 0x35a60a1813d0e21 0x35ae0a181550e0d 0x1efc6b6c59d1109) (w 0x1c342d387209adf 0x212433f874a8e43 0x1cec33f88269ae3 0x1ca233fcd710b36)) (q (w 0x1c126b8c59b011e 0x1cb26b9c13d026e 0x35ce6b987070292 0x208a6bac8630331) (w 0xf7c6bbc715089a 0x662457c8af1af3 0x11343ef4d7b907e 0x1c0422686e09afb))) (q (q (w 0x35fe2608d7707c2 0x108c2cd8af11311 0x1cac226888c95e3 0x1d546a28d4c9b03) (w 0x35f66be870e9a9b 0x166c4c6882b0e51 0x360e34a861b0846 0x25bc6c2c48f0e95)) (q (w 0x322a6c3c4230b36 0x36026c4c4c108fe 0x22326c5cd7f08fe 0x362c6c44d859b0a) (w 0x260e2cd89829b13 0x22be25e88af0981 0x209a408cd651021 0x1cea413c8490b36)))) (q (q (q (w 0x20c26c5c74b0b36 0x351c2cd873b1726 0x2e4e413896f1312 0x1ce2159c2b3193d) (w 0x20ca6c6c7150292 0x363e1ef8915922a 0x52639281490e8d 0x36464128bbb0b81)) (q (w 0x291e23f8a471161 0x35960568d831ac9 0x360e0b9825706bd 0x108c2f0891f1b0d) (w 0x35942604d8788f2 0x297443f4d659b0e 0x1a741cd83a9099e 0x1e1c4428af307a6))) (q (q (w 0x16942ec8989101a 0xfc21185a10b36 0x23c5268121005e 0x1a344ea86950c36) (w 0x262c6b28d870982 0xfc09e898c807f 0x1764443403f8846 0x25b234ec82507be)) (q (w 0xfe09e8af1007e 0x262e3e58a471025 0xfe22085b9007d 0xfe01f85d512d9) (w 0x3d43568c1f17ad 0x2a224b6c27b057e 0x1304184869501a6 0x4f44b68d8706ae))))) (q (q (q (q (w 0x108c2f0827b0882 0xcac45f865292db 0x25b4424867f08fe 0x4f42f0896f04f6) (w 0x166c04784410846 0x34aa01fc5d5007e 0xca459d465389a6 0x24d415c8bac8cff)) (q (w 0x271c2698c9f156e 0x9f455848bf87f6 0xdb420c8aac92db 0xfc4b68008948f) (w 0x2bc655c84609513 0x2e9a523ca471271 0x291e523857b056a 0x107452c4af387f6))) (q (q (w 0x15ea60fc93906e2 0x22fc60f8d6584fa 0x2a2400483fb15e6 0x2ffa544c03f0bb2) (w 0x2ffe01f8af38bb2 0x2aec60fc0710585 0x2e9a55dc2e30346 0x2ffc1fd8abb0152)) (q (w 0x307c5594a899512 0x2d5c49c4abb8352 0x176445f8abb1aca 0x1c45d64abb87f6) (w 0x2ffe26a8ab5126a 0x2aee1fd8abb16ca 0x2ffc6968b570b29 0x2aec0c782e316ca)))) (q (q (w 0x83c544800907f6 0x22c46784a89807e 0x2aee34a861b1a9a 0x261c643847f14a9) (w 0x2aec4574a559af6 0x33c255dc4bd13a6 0x186c4ae8d610236 0x2aec45786950d1a)) (q (w 0x295208dc4bd13a6 0x35ec67f8cfb073a 0x212c61786da94ab 0x1b6e6bf8d8912ee) (w 0x11fc070844d14f5 0x35ec4c38c87195e 0xb57827a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(4,1753174),(12,20771215915279992755492794126762762269),(13,480499473145944359174848778923432426545168),(17,1982551),(31,477900169350012179683788185625),(38,932353986195079312),(64,7859258829188887683222),(72,6715326495140123959319),(73,117570471175457090184601610),(116,113810192195729),(141,23021327174145999985354244610604197159515120205855),(164,8855139800492855271457),(193,34458075451054643992690728),(195,1271288134118283426971757827006145081196797986),(197,14905419600110310195234),(206,10847144912192706764806),(213,7933032296885276459150),(224,7342524800849396482188),(228,1040432130981044275),(229,70124486732194071539032209),(237,10994736874783114616842),(247,2028404386888390116774549011906566),(249,25942769225122153478127861994331950864809295323162),(251,33615797792288566055551687413644021402669643268130),(256,1094503917570736158),(262,596758130264273693579135918225),(264,1059696320886729280101571313679),(271,100067437764751),(279,11419330890557600452357785333550205835935274565666),(281,20771479611373918284407259527203119136),(284,117570471193471488694116358),(290,37783396411922745173442592),(293,443220316574990212290379595807),(309,1378164161762459699),(323,4427745561524495106099),(325,12215115830),(326,114859759342597481028821024),(328,517249969341432039186687935647780430217282),(331,1080990919330029743),(339,37781330205429361757511722),(342,7896026205551489368087),(345,72544072590555037188907176),(357,1032515441575152628765896966170),(360,105563317280823),(382,94904624852840169098043423),(386,846779546229620893),(397,14020088512500382261301),(402,2515266397298923014271456770277404),(413,1425454),(414,76472675437228434505547921),(416,1135012671898730652),(417,123159664853081),(426,309519165923762277076787503121),(436,14794739153262386675778),(444,12027736550504451858438),(445,972895731106570441),(455,8966167083895043580058),(457,134156727763095),(459,76171292834334579537576138),(464,264946977058585738679398146062),(474,788217906391629969),(475,2515288693821595332952751874785324),(476,12765583798204147130397),(477,86742825904327642453377050),(478,1135026960918650973),(480,129207784546474),(498,8670987648569691291822),(503,1522279351986061395),(508,1094498417932353582),(515,13893181639),(516,12987034802380415344672),(517,819708462857895969),(551,2434136767347830231678982132613144),(561,13023964301730452537376),(571,120410080772283),(588,1139536064883155144),(589,8412710713539419504797),(593,1139536065151606984),(595,990912328437964954),(602,1135030266232520860),(603,1094495120471548054),(605,133603280773274),(614,2535600817310809674953263623241762),(615,194621209362531),(616,1292559484488859662),(618,15705358563),(619,16242229475),(620,16242262243),(630,8458542304514273450104985848602655),(639,9298253512116161364118),(640,8966176092743230144678),(641,170157800778040553344717729201773397532706),(642,1062978718233125037),(643,62481017768964913116192491671568973864),(644,2434149150677748454006948261855266),(648,128108541313192),(649,131957033337000),(651,129206173704365),(660,76473229087284912872612040),(666,11585037196439035723823),(667,52174511276858908223245567086349860904),(668,87971601817753),(669,10552217703737335218207),(670,8892109854235006476430),(671,8892398125847945208020),(674,127005942538409),(675,86441553801713007995387935),(677,1135039063399415980),(678,1135037413930401964),(679,1135039063399170220),(681,1040455771153162409),(683,9335147005214604058805),(684,1135036313881682090),(688,13577348635934797013040),(689,4612203982417885093917),(693,411078048925814595148352666896638757109794),(694,118761685434451),(697,1139545412208287850),(705,103366643851421),(709,13724918087124272185396),(711,9298212923638247186507),(712,1135040711928217778),(713,138554908754137),(714,138554908508340),(725,14905509706191610757174),(727,103916131229862),(731,86441553765684210439553055),(741,100616455323807),(742,16443482301),(751,1751936541212622854),(752,1982678),(753,1769950939722104838),(754,32340979549720044529565710),(755,14315123789751604543522),(756,1823994135250550790),(757,1842008533760032774),(758,15089887040847405711394),(759,3481969),(760,3514655),(761,3547451),(762,133605831172279),(763,69823878784448976383066262),(764,10293733599277256081474),(767,3318039),(769,3449113),(770,3547417),(771,3318043),(773,3416349),(774,109411771653779054783848495),(775,6973711533059362496566),(776,3383583),(780,36269877760486248263516184),(781,3547423),(782,14499591230488700059682),(783,14020088509750865256508),(784,32340979549718945017839630),(785,14757935753601934344246),(786,12617998506),(787,3186983),(790,3350823),(792,76169411027718040785748122),(793,11843057419692470886414),(795,14206428078128464511811598),(796,3481903),(798,3547439),(799,3186995),(801,309517654212968340240143417392),(803,3383611),(804,96768164479022),(807,309519165923766777377276010522),(808,120960977436859),(809,9298253517067184988343),(815,3547457),(816,3187043),(817,1090003058870198351),(818,551307616501177689848308207397097110093830),(819,1058448728514674830),(820,14942313105852063088706),(821,11585118278274758623261),(822,15052993570294320398402),(824,1058466323049865370),(825,3383631),(827,3481935),(828,3514703),(829,34458075595187426402336840),(831,8966176071850697089197),(832,37782916774058281973399612),(833,2842911),(835,3514715),(837,4612208486017445355549),(840,3514721),(841,11806208973589243494429),(843,1053945129088696474),(844,128657021952174),(846,1135020368748052577),(848,1013406134097330321),(849,2974017),(850,2973999),(851,264948790484262715057731133471),(854,133605428519099),(855,8634008573885262643345),(856,1026942225236975816),(858,15436791990),(859,8634116677871190270156),(860,32342381650910976496189482),(862,3383667),(863,133605160050871),(864,112736502093620529255030818),(865,133603012305055),(866,133605831188693),(867,133605831123122),(868,3449209),(869,23879015370781403396653070),(870,100617260548153),(871,1053962173465329862),(872,4612172457219889520669),(874,3416445),(875,70730683775565250262589585),(877,871585958027251676400140951584),(879,968361341596418201),(883,114856845238965178563526716),(892,1035907085978312783),(901,1053962174002225353),(912,126456052252696),(919,100616052662426),(936,1562782060006162458),(953,100615380738099),(956,833262149673730190),(965,788225053955334286),(968,824246703410585742),(969,842269349196734606),(970,131957033476273),(971,12765561280206010277917),(972,1094504467595583690),(973,73451099037217024275710150),(974,13355924648406880313355),(975,2434178864865468816020628893401122),(976,133605361270971),(978,1103513866007642316),(984,7600878300365559554063),(998,100065759207481),(1003,8486340029205837258813),(1032,14362984526),(1043,14631485530),(1044,10551893420373096783894),(1045,86441406191725022686732313),(1047,7600761173241754034209),(1052,138552827887740),(1095,1094495120471548102),(1096,8264925050529462878257),(1097,824254950418817166),(1098,1013409977018531857),(1099,113257751650401),(1100,123159127720049),(1101,131956429406328),(1102,76171219020335035855536300),(1103,1884342),(1104,2629919),(1105,1445673074652561430),(1106,118761685926041),(1107,1094501717474140310),(1108,1035951069798907993),(1109,105565532897453),(1110,1292568831210160160),(1111,106394327491067840591265824),(1112,10551947470165694996502),(1113,708167595791306944670606041110),(1114,103366643826839),(1115,113813010899089),(1116,15436873824),(1117,126454038732824),(1118,1292568830941724704),(1119,5111768931523533828692627145810088),(1120,8264979067335235330075),(1121,1094503917638443206),(1122,1884374),(1123,133605092802710),(1124,1026940026482163865),(1125,3383599),(1126,16108011632),(1127,12885614656),(1128,2892063),(1129,1589788262728384526),(1130,15436333086),(1131,103366643802285),(1132,539769061058762446553242501160),(1133,13893165238),(1134,131953610063975),(1135,1058466873409683663),(1136,126458870571104),(1137,1445681871819456550),(1138,127008023109834),(1139,136128068075627420567365118791552516448262),(1140,309514329630174497402702397472),(1141,128655075254378),(1142,1094495670428688586),(1143,118211594469555),(1144,133603012305049),(1145,8966158066798841749654),(1146,120960977617055),(1147,129206509478030),(1148,1139544311555875029),(1149,79172891189345),(1150,123154966970481),(1151,1094477526137757846),(1152,1094478076094898346),(1153,11806425149669892284448),(1154,8855419025868775497821),(1155,8855139778499468304443),(1156,15369650290),(1157,792347517355601883927392223264),(1158,133603280773279),(1159,8670739917045080899614),(1160,15436562490),(1161,133606435217495),(1162,16107880560),(1163,15034138720),(1164,126456723087424),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,133605428519069),(1168,1080977172481187894),(1169,1491031),(1170,1753270),(1171,1040440377856114857),(1172,11142315338119512449038),(1173,1008911880251637793),(1174,1013397337400287374),(1175,1058470721632542810),(1176,264949393987766175309473579014),(1177,968374535870169230),(1178,1094498968695120022),(1179,11806479192865622130736),(1180,138554908508345),(1181,13577348635934796931113),(1182,1364608281359892494),(1183,10551974489564368805902),(1184,1445688469694529562),(1185,1089970077414260850),(1186,1044962122311065775),(1187,1445673074652528654),(1188,19647258394216945615552526),(1189,1715924790516842528),(1190,1139513522008596634),(1191,968361891486441614),(1192,127008761258150),(1193,932341340871843994),(1194,6715330998190666883126),(1195,23878683284360327426474001),(1196,131949449191503),(1197,1094503917571096746),(1198,3383643),(1199,2892123),(1200,2842939),(1201,3416379),(1202,2580767),(1203,3121499),(1204,1445681871819423758),(1205,104576695564622343550132250),(1206,133605092688055),(1207,16913186940),(1208,13825917006),(1209,117660630564928),(1210,117659959279646),(1211,9298140877039728304144),(1212,138550679928919),(1213,1040432131183337622),(1214,120960977617083),(1215,1008923976489705526),(1216,123707272953910),(1217,963869287847886969),(1218,14315123807345938333762),(1219,1135006073687965820),(1220,14362820666),(1221,36225641522068786905825204900550926358),(1222,14362591262),(1223,123709622239385),(1224,12215107614),(1225,9298140884736309698590),(1226,123707608785049),(1227,133606032556210),(1228,16309330098),(1229,29319845722916825407553568),(1230,120411020517526),(1231,1058448728581857446),(1232,932341340804694166),(1233,16241918016),(1234,12886392896),(1235,15033876576),(1236,1094504467595583658),(1237,19647258394225192422604814),(1238,120410952958111),(1239,1040432131049119886),(1240,2892111),(1241,3416411),(1242,1094503917571162290),(1243,127008023109774),(1244,2744607),(1245,1044962120432017583),(1246,1040432130981970062),(1247,1134992872366907451),(1248,8929061886975671803965),(1249,9298239962829606625341),(1250,19647110820264355939139598),(1251,16309330130),(1252,14508844000472858901004302),(1253,14430150809),(1254,123314123386407213708361757),(1255,102816686727318),(1256,102816686727321),(1257,1135030266030686301),(1258,3383659),(1259,777502513860754984205695148079),(1260,11806208971939372072977),(1261,19647110820272602746191886),(1262,37783211921949166198521888),(1263,123617277192009961460531234),(1264,87971601817750),(1265,102816753819802),(1266,1445688469694595098),(1267,19647258443769736931311642),(1268,1094477526070509718),(1269,247607957051759260403119505414),(1270,309517351944682983435171766286),(1271,1134993975368638494),(1272,11142315338119445266446),(1273,119308287082633),(1274,19647258394225192691040270),(1275,1053944579131490446),(1276,1080959577744744497),(1277,29319845736439718850330655),(1278,1053944579064004651),(1279,15436529779),(1280,8043708243427744768027),(1281,129207314800782),(1282,131955220938849),(1283,3481963),(1284,32644945066126123295170586),(1285,103915594293390),(1286,8412728729038447386839),(1287,12215091228),(1288,3416427),(1289,14020088508102268911676),(1290,68917073721256414755258518),(1291,1013428127551529110),(1292,1103487474238554264),(1293,1094495120404332698),(1294,1013429223841546390),(1295,8486326530506415726742),(1296,1044962122311000233),(1297,1058469622188753101),(1298,7084252354570109820987),(1299,1026942225639637192),(1300,864770300876283968),(1301,118211594494102),(1302,1026944424662982860),(1303,100616455241779),(1304,105565532823704),(1305,1040450275608486039),(1306,1026944424931451080),(1307,8560329705972183711912),(1308,126456253759655),(1309,1035928531555958934),(1310,1035928531287408799),(1311,1094477526070542490),(1312,104576695564619044209549341),(1313,73450877590710949338775753),(1314,129207314800838),(1315,623995230529843910560347267255),(1316,1914091971288039472),(1317,120410617782426),(1318,10551929440923711389721),(1319,1094498968359362743),(1320,133056142303399),(1321,101167352160406),(1322,2810212435535938036320714624203065208485437462),(1323,309504657042854804172140847118),(1324,8634067138824709456076),(1325,11806479192865420607517),(1326,13356005721448725102666),(1327,7121294492848293650486),(1328,109413823348873),(1329,1026944424662892697),(1330,32342344752912628957028366),(1331,1053962723422486682),(1332,1058448728716075162),(1333,32342381650910976496230442),(1334,134702725243050),(1335,10551803340134145040406),(1336,60452784991338113027678348),(1337,1040449725517127830),(1338,12765709902292852490266),(1339,9335146991469098057834),(1340,1562802403186245664),(1341,29319845736440270149648410),(1342,1139539913509396685),(1343,716156463458951310),(1344,932332544308986001),(1345,13577348635934797078569),(1346,1099011914909311159),(1347,127008023109787),(1348,41875611035034611982395860892678086681),(1349,29319845722916825340444701),(1350,1085494518957400233),(1351,12987052816778924392473),(1352,10551893412126692425745),(1353,1873550777474809888),(1354,1013428126947156118),(1355,309519165923766794971811274812),(1356,132501755133982),(1357,8855301948225745174700),(1358,55617266144289887205113992),(1359,87421510402081),(1360,8707655931444491026493),(1361,37782510927659966457446429),(1362,6863008500583537827867),(1363,1013430876934185105),(1364,8855477612254001307846),(1365,927841588461051958),(1366,8486475169637500305608),(1367,1035945575932575944),(1368,118209849516210),(1369,8486331036855090659496),(1370,1135040711928479954),(1371,76171292811814382176207058),(1372,133605831155925),(1373,23021327174145999985354244610604197140272660078614),(1374,116010826260658),(1375,66498483964537087903039633),(1376,16376553698),(1377,37782510941182860168790047),(1378,73450582312183786861117594),(1379,12765561280205473407007),(1380,67707778953249512037597367),(1381,4464548965583463874585),(1382,60147454136610015368790030),(1383,71032878427068147458179243),(1384,8707921672962785788108),(1385,940939013525403965817992208413),(1386,1040450275608510671),(1387,1292568831210225696),(1388,1418702609883824188),(1389,1445681871819456526),(1390,9298240006267967611082),(1391,1040428282691272873),(1392,118761685827607),(1393,138554908508349),(1394,1094495670428696791),(1395,1013428124329910414),(1396,1878069771875745852),(1397,12765709898993713274909),(1398,990895282853224588),(1399,118211594076231),(1400,8966135556498494390424),(1401,963883582907752534),(1402,29319845722916825407553565),(1403,12765628834750780817487),(1404,972895731106177177),(1405,1139536064882999453),(1406,1080987068085690422),(1407,11806353092076122865689),(1408,14497276102),(1409,1085494518957662409),(1410,8966203116541158547657),(1411,824258249557745814),(1412,972895730301067417),(1413,133605160050838),(1414,23878388113937700028153887),(1415,73450951463264434129682638),(1416,133054732378190),(1417,11806479192865420779552),(1418,133603213525146),(1419,1085496717980950733),(1420,1040450275608510665),(1421,37783211944482009621430304),(1422,932346290217803935),(1423,1414228699687387195),(1424,96718677800186443045756969),(1425,1013430876867133593),(1426,127008090284233),(1427,1094477526137757862),(1428,11806479223652350337056),(1429,1026942225773822109),(1430,1085496717980852429),(1431,119861063303371),(1432,11806479192865622130720),(1433,120960977617053),(1434,11806479192865622065184),(1435,102816619479190),(1436,65288746528717261354746001),(1437,8966176069101918019757),(1438,1094492919233421465),(1439,10551785325185745502233),(1440,130306826453197),(1441,1094478076094898330),(1442,73450729886136926427529384),(1443,129206509478086),(1444,932332544577454225),(1445,123315045737123898500702274),(1446,1044962122311327951),(1447,1058466323519676623),(1448,1040451924875927757),(1449,2914887322415409610766),(1450,1058470170803519662),(1451,41875103893086548683103082900248322073),(1452,8412701696994047139994),(1453,117269494144196338226946082),(1454,127008090284239),(1455,127007486197961),(1456,1058472920723677391),(1457,129207382008015),(1458,1040449725517127863),(1459,37781330205425513064038426),(1460,12802603403636021887036),(1461,8265136760399987286172),(1462,702640713217089569),(1463,10551929453568162258958),(1464,34458075464566542386429992),(1465,1080966171660509242),(1466,1026942225639629000),(1467,122407096840658888262115334),(1468,1026944424931295389),(1469,29319808829428677921341469),(1470,11806208973589042167833),(1471,122105197422654854925770786),(1472,1058459725644292241),(1473,819754099772031030),(1474,9298194897145512566875),(1475,1094503917571219669),(1476,1085496714558021774),(1477,29319845736440270149992480),(1478,1094478076094881962),(1479,8670987648019868377263),(1480,66498447071048940483936400),(1481,777502515631912663149721124911),(1482,869296444452053046),(1483,10551947455322220896270),(1484,139098825031710),(1485,711654512695975969),(1486,1040450275608436886),(1487,37783211921949165929889821),(1488,19647258443765338347929626),(1489,19647221500734295821754394),(1490,1094478076094881946),(1491,1035946125889749142),(1492,1035948325248549014),(1493,1080987069696835680),(1494,1094498968963571890),(1495,1094498968963571893),(1496,8265118742702674354337),(1497,1040432681274695830),(1498,6973711525362110013470),(1499,1040455772025569454),(1500,11806208973588706598929),(1501,8855491110951476633678),(1502,118210050654367),(1503,1040450824827379878),(1504,1040455773166624934),(1505,65289410746611903719719060),(1506,8523422700980582056135),(1507,8523413693780991590574),(1508,125908511481958),(1509,1630414672719790122),(1510,1044962121573064870),(1511,57124143269719434202447886),(1512,118210788769881),(1513,118761685672086),(1514,9298212975316300472413),(1515,16376553623),(1516,121509928083598),(1517,126458401571015),(1518,927843787484307514),(1519,927847083938684992),(1520,1080987069697228864),(1521,927828394320977935),(1522,1008911877231206464),(1523,1008919575893254240),(1524,1080969470195392576),(1525,7563957791726800871560),(1526,67706930240854047609593887),(1527,1008893185533534238),(1528,1080987069696950302),(1529,125907906732129),(1530,1080987069697146934),(1531,1080990369439334479),(1532,12987070831177165439005),(1533,41875144472763757057525538908229812372),(1534,134156727582907),(1536,837748702038319162),(1537,56826413414915290053197854),(1538,810742502202261534),(1539,864790096045736000),(1540,1135040711928258738),(1541,102815008735374),(1542,132504036835392),(1543,1008919579114733632),(1544,927847086019059776),(1545,105565532872871),(1546,1040455773099507878),(1547,1094503367748239538),(1548,1094503917571063974),(1549,1094503917638443174),(1550,102816753819818),(1552,139101106733120),(1553,101716571013289),(1554,1008919578712080442),(1555,1139539913509134509),(1556,8633787863964255625246),(1557,1008893738108059706),(1558,1080983771161567322),(1560,8264979100320718872634),(1561,7084252339176946802719),(1562,118208238706845),(1563,1094501167718318230),(1564,131956429406352),(1565,6899906538516784529551),(1566,37782510941183411468107802),(1567,1026938926702100680),(1568,7600842272125008134288),(1569,927825093706129432),(1570,79172891058255),(1571,113259362320481),(1572,7084252339178893434944),(1573,1090003060883603553),(1574,131951059992673),(1575,846779545021571226),(1576,6494015110253986848910),(1577,1135028616763613340),(1578,123707943944256),(1579,1080987068756779072),(1580,1053944579802652841),(1581,8892141388778314014750),(1582,65289410570967669760229521),(1583,711647912471945246),(1584,12765628834750780792858),(1585,990912328639144093),(1586,1026919682966642856),(1587,13355929156955920621615),(1588,133053122068510),(1589,1094503917571219657),(1590,1080950778497720350),(1591,72544072590563283458965672),(1592,594282251772298576948570202283),(1593,1058472916629209118),(1594,129203220455454),(1595,128104850071694),(1596,968376736504078478),(1597,1053962173465305230),(1598,8634098642579275219111),(1599,7121262966551994310710),(1600,10551803340134145040398),(1601,1053963822531436699),(1602,9298167906338033598497),(1603,837768498281513018),(1604,1932097572630626336),(1605,1135020365459718241),(1606,8412584594056745943208),(1607,1022423230701822124),(1608,37782916841612276182507549),(1609,851281496925184150),(1610,100616052662429),(1611,133602945056918),(1612,133602945056927),(1613,70730646931632093518160014),(1614,7084252339176946802713),(1615,1080990919329906854),(1616,79172891189327),(1617,113259362320497),(1618,106113476067358),(1619,101167351988383),(1620,824246703410593945),(1621,8707921672960638042284),(1622,9298240006267967209642),(1623,98967590600824),(1624,12765628834200420999194),(1625,13355924648408021327914),(1626,8633945524040772264110),(1627,968375087236792473),(1628,9298253512116429856951),(1629,623995230677291748065262600361),(1630,8412728729038313152669),(1631,1089984369185931377),(1632,124806650757288),(1633,8412557571359201657000),(1634,9298249016208954138736),(1635,981870489063325789),(1636,702640714290946076),(1637,129205234262191),(1638,13356375032561155268650),(1639,1099011914909573335),(1640,123615100178952994213257226),(1641,9002956961759147999262),(1642,102816283967639),(1643,8412710711340798935190),(1644,9298240006267967250602),(1645,1040432681274720431),(1646,69823878640316744065187990),(1647,869298644481982494),(1648,126454441386014),(1649,10604142622),(1650,16241639454),(1651,1040437628540108969),(1652,126456052301854),(1653,1040418382992457758),(1654,8523364137141049614495),(1655,8375664084311025746090),(1657,123705259687960),(1658,19647258430254539801411598),(1659,810742502202212376),(1660,9003105611335123484846),(1662,623995229164649726271867469996),(1664,981870484633411611),(1665,86446239585456102966550542),(1666,8265123242997524987979),(1667,264946977058585753522872246294),(1668,96768768655403),(1669,963853886832238615),(1670,8633913996085943459883),(1671,711654509138894875),(1672,963870386016215063),(1673,1008885483583037465),(1674,225322920576877649162462814222),(1675,1008905284121591904),(1676,225322920576877649162462814225),(1677,8966144560948835467414),(1678,118761685926067),(1679,1139544311555645621),(1680,8966176086144348250290),(1681,623995230714212259459847610546),(1682,138554908549305),(1683,11806425149670160719904),(1684,11806208974138932191257),(1685,1135040711928275127),(1686,134156727550135),(1687,23878056036510077672480790),(1688,19647110815760756311769105),(1689,109412398870107956040917039),(1690,1099011913835569335),(1691,14497276083),(1692,27808651491857247890653210),(1693,1053944575439527979),(1694,98967590600759),(1695,14631223386),(1696,86441553675605619815735313),(1697,264946673646399610962649014289),(1698,7600896314764337471503),(1699,777502515631912647754544775215),(1700,122408351372412926619615298),(1701,11806461196059701379097),(1703,8855491099955487432747),(1704,1094498966815826071),(1705,100616052662414),(1706,708177871660773671217211375630),(1707,16912924796),(1708,10551974491763392094230),(1709,12214992912),(1710,123315045737123898500644930),(1711,127005942538415),(1713,12483739706),(1715,8855301930079440609313),(1716,864774697848676383),(1717,711652310518341665),(1718,16107044919),(1719,16107618416),(1720,83568722436119),(1721,711654513232846881),(1722,1080962878159519856),(1723,927825092632322126),(1724,927825093706129497),(1725,981883686357368922),(1726,837753100084912186),(1727,106393072869272050417238048),(1728,1134990677303369817),(1729,7121289990348513452177),(1730,1134992876058189917),(1733,14362574876),(1734,7600761203479598972961),(1735,131955757424719),(1736,940910601039015841510602686524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a5ffcd551095 0x262a36dcbe311a6 0x2952469c8251aee 0x8ac1af8339066e) (w 0x1b6c0b988d31a5e 0xafc15e80890336 0xfc1ff8af291a7 0x134c4698aba9317)) (q (w 0x234e15f857f0112 0x10da52ac3391b05 0x30be1618c1f89ea 0x176455d8a550db5) (w 0x30bc1bf8af08db7 0x1b6c04484370866 0x12f446982710332 0x1afa469c9c70bb2))) (q (q (w 0x9f42bd89390832 0x2bcc056898b11a6 0x234e09e803f1512 0x46c5ab8a551409) (w 0x46e2ec813d015a 0x2e9c0cc80890db5 0x9c408d83eb138e 0x2bcc056820f1566)) (q (w 0x234c09e803f1512 0x46c4c58a468237 0x46e01f8af311a6 0x25b236dc4190af9) (w 0xfc579811b05c6 0x1f84070884a8237 0x262e054800891a7 0x2aa421a4a47807e)))) (q (q (q (w 0xe045e485751513 0x10d2559c4eb14e6 0x5e00b8a61072a 0x28ea530c9d30981) (w 0x135255dc4ff09a6 0x9f427f8abb114e 0xfc10780090152 0xdc4230411b8236)) (q (w 0x2bc616f8cfc9577 0x19fc5788ab10011 0x13d4463467f84f6 0x1354579c0a913d2) (w 0x19fc65a80090b22 0x83c08d867f84f6 0x166443a411b807e 0x275c43f48758b2e))) (q (q (w 0x2d5e2cb870093af 0x643a54c2f8dfe 0x20343c38869111a 0x165c4414cf18fbe) (w 0x361400d874a99f7 0x1f7c4068787111a 0x123c00d4cfd827a 0x1f743c2888b0e92)) (q (w 0x4f467e85971016 0xe045e48a888037 0x1f840ea88809513 0x33ec1ef8b1099fb) (w 0x2f245548a3299ff 0x21da519c4eb0702 0x353643a88890b3e 0x291442480e11879))))) (q (q (q (q (w 0x208c539838107d6 0x35e261ec13d07be 0x30f421c84350702 0x2b43ef888d110a) (w 0x245238cff187b 0x355601f811b0bb2 0xd5c088801b14c1 0x1b402a82bf06ba)) (q (w 0x12c40268a8700f2 0x10d42088a45168e 0x11346aa8a730702 0x4f425e820f187a) (w 0xfc00485d90236 0x225c442401b948e 0x176408d804d99fe 0x29862758a8880ab))) (q (q (w 0x46c00d84d900aa 0x291c01f80090bb2 0x291e08d8d4c8037 0x2c44411401b8036) (w 0x13de27284f69513 0x1892588ccfb1109 0x273c1ab83d10a4e 0x241c08a6109b2)) (q (w 0x46c01f80551316 0x6e52385d90036 0x221201fc59910b9 0x167c43940558b2e) (w 0xd7a1abc8830237 0x10d24c5c32b02e6 0x3844094a478702 0x48408e80431a8a)))) (q (q (q (w 0x10dc1c68460987b 0xdfc5704cfb8866 0x3226644864c95c3 0x6a618cc310f9d) (w 0x1764636401b8baa 0x302267fc01b0eb6 0xfec5b242b38566 0x2a455982be96cb)) (q (w 0x161c2d681f69aab 0x16ec18d83e7045e 0x1acc369893b1426 0x7de2998c6713aa) (w 0x7dc26580a914c1 0x1d644c68b651326 0x1dbc3b887630e9e 0x7de10087690ed6))) (q (q (w 0x7dc2c3c5970ed9 0x1d5467f85d90ede 0x6c3b78ce10036 0x1bc15f4ce18baa) (w 0x9ec66f8cff8612 0x358600d8ce119ca 0xf7c4c98b650eb5 0x1aa434884c1131a)) (q (w 0x1da40e685330a3a 0x32e432989010996 0x17643b585970eda 0xb8c16f8c050652) (w 0x35843b7844d19c2 0xc226b2c01b0ee2 0x35e613d8d7781d6 0x35946b985970eda)))))) (q (q (q (q (q (w 0xb7c6028329015a 0x35843b78ce105c6 0x135465c4d658036 0x35942cb876d1676) (w 0xb8c602876f0652 0x338400d8d6105be 0x99c00c401b8baa 0x1c5c6aa8c4299c3)) (q (w 0x176439287290b36 0x166c0044c438036 0x35862cd8c4c9aab 0x1f3a621c8f11885) (w 0x1d226b2c73301b2 0x1e1443287dd19c2 0x17842cb8cb71016 0x1c9c2cb872899c3))) (q (q (w 0x31342cb8c4a9b07 0x17841378cb6989b 0x250a6c3c545195e 0x17842cb8cb704de) (w 0x15146268a551b0e 0x6c6218d830bb2 0x294e04d8a528a8b 0x33862cb8ce11115)) (q (w 0x1d2c6c3c5970e91 0x99c6784d89826e 0x36242f08ce1196e 0x151400d8c431b06) (w 0x32dc03580ca8a8b 0x165c3934c438146 0x362645d872899c3 0x353447885450036)))) (q (q (q (w 0x68c0cc45458a8a 0x364e0518b3d0586 0x1dac1ef81f70eb5 0x7de2a287550bb2) (w 0x23540fb854519c9 0x8bc2b541f78a8a 0x1acc369893b0636 0x34cc35589d50c7a)) (q (w 0x134c39181d50a66 0xa9427582b30996 0x1ca438987090e3a 0xb8c16f8cf703d6) (w 0x1764392870f0e56 0x22ec00d81f705ca 0x6c0fb82e50e52 0x7dc172872919c2))) (q (q (w 0x1ca20f5c5d50036 0x27440f541f78036 0x7de0fb822f85ca 0x165c2cd867f0e4d) (w 0x6c0fb81eb041e 0x7ae12b80608037 0x85200dc22f0035 0x5bc1af41f7927a)) (q (w 0x175400d416f8656 0x2e4c1a18c888037 0x20ca117c4bd13a6 0x211218dc7250882) (w 0x169441944419426 0x169439d454590e6 0x166443c467f8e86 0x22384c88d0d67))))) (q (q (q (q (w 0x1b0c00d471d9ac2 0x19ac4b087968e77 0x1cec2ec8c4c8cd7 0x1e5e2d080088e77) (w 0x1cec00d8167194d 0xace26982b28e77 0x10dc67d84f50db5 0x24f62cc887e8db7)) (q (w 0x1c725c9c35d0e75 0x2a1c028471d8bb2 0x14605581270256 0x2e4c00d820f0e3a) (w 0x6a60d485ca8e3b 0x6c1078b930e3a 0x325238ec73b05c6 0x3cc3974c4d82ce))) (q (q (w 0x3632670c1671913 0x4ac023822f1b1e 0x31346708167014a 0x1764159801b0e3a) (w 0x8be39d82e505c6 0xffc35f86db0b95 0x12f411780ab04fa 0x1c740b3873b05ca)) (q (w 0x1c740b381a90036 0x1cec171801b041e 0x83c02885e0845f 0x6a45c9822f0036) (w 0xb8c00d820f1726 0x8bc2f046db8e76 0x6a4543804c8e3b 0x176438e80ab024e)))) (q (q (q (w 0xb8c11786db02ce 0x13600d820f0e76 0xe3a0d4c3bf1905 0xcb42c1422f89ca) (w 0x160e0ac8538871f 0x22d2048c2a50121 0x9b456246db80e2 0x1cee13f8d208e3b)) (q (w 0x324a106c25b0419 0x137428448b58532 0x6160c284cc89bb 0x33e2266c27b1a45) (w 0x137c1db450984fe 0x2b1609f8d30876f 0x32ea00cc1370031 0x134c2bb4b93831e))) (q (q (w 0x836198820c989b 0x190a0c2c4e10309 0x175426646438632 0x2a8e0a78aa2899b) (w 0xafc09183590611 0x1342f0835d04f6 0x1b0c2f041238036 0x3c462743598036)) (q (w 0x178413d8af10652 0x13400d812306b2 0xd7405589ce8247 0x2ef4091804d0036) (w 0x6e00d8123009a 0x136379859b0e01 0x79a091c983195d 0x175400d435983f6))))))) (q (q (q (q (q (q (w 0x1bce2ed89170037 0x1db24c1c27d0afd 0x21523aec75d0b42 0x6c2ed88570b2e) (w 0x1dac098874695e3 0x1341f18810989f 0x324e1058cac9907 0x327a4cfc19f133d)) (q (w 0x313c3924cad834a 0x135465a8590989f 0x328c4424cbb84f6 0x33864ae8aea9947) (w 0x2982672ccf110ad 0xe6c4764a339466 0x193c504847913a6 0x214418e80d70a66))) (q (q (w 0x33c639f87d10ec2 0xc7467bc0d705f1 0x2164678885299f3 0x13d4692857c99e3) (w 0x172c35f827d086e 0x20ea2bec0ab07fe 0x21445f38d4316ca 0x2c6658c837496cb)) (q (w 0x15b22bec57d194d 0x6c42c456d8872 0x186c29d47a78f4e 0x260e1fd89828a77) (w 0x60c26d84df18cd 0x8640f88285035e 0x75449482fd05f6 0x258c5088639035f)))) (q (q (q (w 0xa1607086130c2e 0x214a26dc26705f9 0x24a64428833087e 0x1d7a4afc95f18c1) (w 0x3182690cd0f1a02 0xa142db4d2381b6 0x9e45584d318086 0x350e379833a9a67)) (q (w 0xcea6b0c59710ad 0x6c45c4af195e2 0x133405488fe9b1b 0x350c57885d51976) (w 0x32d45798590899b 0x9ec6a184cd0ca6 0x192266c5d515e2 0x363419d4017802e))) (q (q (w 0xd7436146538bb6 0x33e44b285b695e7 0xafc5308267102a 0x260c41d8a618152) (w 0x1764678873f09a6 0x4bc2ea87a70fa2 0x194c579876106ba 0x6c2ed86f315e2)) (q (w 0x214a65ac4cd0676 0x2d9637b87d116ca 0x18ec41d85f11a81 0x66c0d18217117e) (w 0xd45b280a90586 0x32d40b986f71122 0x4bc1ae8af30ec2 0x176442986f30baa))))) (q (q (q (q (w 0x133419d801b0fa2 0x5ce3298af10bb6 0x1c6c41d813114c1 0x1cfc26988f11306) (w 0x1d843d387d119e2 0x194c57881730afa 0x176c2ea86f30bb2 0x1e9e266833b0036)) (q (w 0x214c4488d1316c9 0x66452a8be69123 0xafc0d18ab304e2 0x213442980a90586) (w 0x17643298af10f4e 0xcec00d85db0de6 0x9405480168f4f 0xacc38d8cf11122))) (q (q (w 0xd6c17282e3191a 0x5cc2be87610f4e 0x1bcc4268af10ca6 0x1754266833b0036) (w 0x66200bc5db0bb2 0x9f46a6417383ba 0xacc55888c48567 0x33ea159c0171abe)) (q (w 0x9f4054857b0832 0x3534266c3ff0d7e 0xacc17285db118a 0x1bce054899c8ca7) (w 0xb942ed84cd1aa9 0x88c64781df09b2 0x194c656835b034a 0x176415982e3002e)))) (q (q (q (w 0x22409e81208f4f 0x13342e582c5131a 0x1474355861b04fa 0x2214394887f0a66) (w 0x77c26c87a7111a 0x132c647802f039a 0x69465682270446 0x176c2ec85d50ca6)) (q (w 0xb941ae835b002e 0x245a1aec2b305c6 0x88c0ef84d9099a 0x345c32981a5195a) (w 0xd6c17282e306ba 0x176c00b82b305be 0x35ac3ab40178bb2 0x54c37642b39ad2))) (q (q (w 0x1f1c0aa870e82a7 0xb9638e859085c7 0xd6e13d8a1f13d1 0xf521aec15b0e5d) (w 0x2a451d451d9936 0x11453f465384f2 0x11fc4a5861e8f4f 0x22fe18c87dc9123)) (q (w 0x28124a5c0790589 0x5c2ee49838f4e 0x7345e7499d897a 0xc22502c30f0612) (w 0x238c1a84a1f84f2 0x54e0a9871091c7 0x295603e816d018d 0x10e421f84330011)))))) (q (q (q (q (q (w 0x29fe619875694c3 0x2ac603a806f1475 0x25c20180ad19f5 0xc33e85fd07de) (w 0x22c448d80070bd6 0x29ec34a83eb0c36 0xfbe07084bd0982 0x2cda201c3f30af5)) (q (w 0x30403d467d8152 0xffc35f896d099a 0x2314054887504fa 0x5b40864ab3897a) (w 0x78c13c830e95e3 0x2d9662487e895e7 0x15fc53b851509a9 0x1dc4628ba710ea))) (q (q (w 0x2acc4ce807500de 0x53c0a1872c90eb 0x50c3ad499d94fe 0x12842394a7f8fca) (w 0x1fbc0a18766979f 0x287a619c59917cf 0x32c43f24c49866a 0x31a646c7f10fd2)) (q (w 0x26724f9c0cb13e6 0x4402f4c8f81d6 0x32d618b8aca9937 0xbea65dc6531189) (w 0x9f451d4cf193fa 0x33e64628d4d0152 0x67c14d80c105e1 0x25b435f82c500f6)))) (q (q (q (w 0x3534054827d07fe 0x33e600b8cf9118a 0x135428a8a770bb9 0x23145d38d4d0afe) (w 0x1bc03a8017097a 0x32a267cccf900ee 0x17444454d1382b2 0x36360b680609a87)) (q (w 0x21026c7c5d110f1 0x17441724d958b32 0x9ec18781e309aa 0xb9667c8d4d1976) (w 0x11fc65dc3190489 0x16643f78d8f1b2f 0xb9467c80171222 0xfbc29d869485cb))) (q (q (w 0x174467c43ef8982 0x9242a0855c8a77 0x93c0cf82229b1f 0xb961728d949b33) (w 0x2af2281cb290a05 0xfec4624abd80f2 0x366e1728d4d08e6 0xc2420085cd1a69)) (q (w 0x32ec43c4d9d84f6 0x24446cfc5990fde 0x15ec20e89389b43 0x36826d1c27d0d86) (w 0x5c6cd84791b3a 0x33e42e882e51a9a 0x36845c2884085cb 0x1dc2bf4b858b32))))) (q (q (q (q (w 0x353426a8d9b80ea 0xb926d0c2e51b3b 0x14446c74da59562 0x24e40cf836d1982) (w 0xafc162857b053a 0x1d403780771b36 0x33e41728da50ba2 0x1b82172cd4d1b42)) (q (w 0x28f2288c15702aa 0x30cc1724d8f825e 0x363e1728d8f002e 0x1bb26d0c6c50961) (w 0x5365b68735029a 0x1bc072812b008a 0x5c5598c33025e 0x1fb2172cd8f05ca))) (q (q (w 0x2232559c7650286 0xc642764b6d8ba2 0x2a468d4d8f92c6 0xd3c3b982f89b4b) (w 0x14d23b9c65d0c9a 0x174c3b8453584ce 0x36a609d87149b4f 0x5ca6d5c12f0991)) (q (w 0x36b61138229037e 0x24e2201c58d0805 0xffc2bf458d88a2 0x30fc50a4daf84fa) (w 0x2a45d44a15942e 0x240c11b89689753 0x13de27b8aa892d3 0x1364554c0a9118d)))) (q (q (q (w 0x25f61fe897c987f 0x28b26d8c3a31459 0x2441564db3874a 0x115443583748123) (w 0x23941d484d8855b 0xefc35b4db59466 0x1ac456e4db791ca 0x1efa6dcc6c5156a)) (q (w 0x52c3704aab9556 0x210c32787ce9b77 0xdc41fb8a588c9f 0x51c0a886e287ef) (w 0x2c2e0538b0a9b7b 0x1c926ddcdbb0e09 0x23d26dfc6fd02a2 0x81401648f58802))) (q (q (w 0x370e1918a129b83 0x27726e2cbc5111d 0x14cc28f4dc78b02 0x1f6c6e187e09b93) (w 0xf5a6e5c7330fb2 0x218c1ba43d7875e 0x36ee6de8dba9b9b 0x36f638781470e65)) (q (w 0x212a6e7c2d10f55 0x3746440882518c2 0x3242220c4411085 0x1f943fc8c918a66) (w 0x1fcc39a87e90fe2 0x1cb4648876a9ba7 0x32463af875b0ed2 0x1b8e09f81350dc5)))))))) (q (q (q (q (q (q (q (w 0x206a6eac0e108cd 0x37526ebc8230b32 0x190a6ecc8b10d06 0x1f9438a824305b6) (w 0x2eec40f86f11046 0x2eee18c8aca8c87 0xe1605583850869 0x1d5c3b78bbb0e0d)) (q (w 0x29fc40a4bbb8ec2 0x21440a187f094ff 0x37760a187e89bb7 0x8f414182ab0305) (w 0xd3c45882f90366 0x197c30d85f3166a 0x38418c8d910dba 0x205c40f88130fca))) (q (q (w 0x259c5094ddf8eb6 0x34143b08319158e 0x1fac429883b10a2 0x22434387729bc3) (w 0x37766ee875e9bc7 0x1cf26edcddb0ed1 0x1cf26f2c719028e 0x1d5a6f3c75f026a)) (q (w 0x4c639a87110262 0x34e26f4c13b0e09 0x37ae1ce80db063a 0x1c8a6f6c5a70f55) (w 0x11026f7c7f102aa 0x377a6f8c7e90632 0x21fa6efc82514fe 0x2844f048eb91d6)))) (q (q (q (w 0x1f424f0c12f05c6 0x1b1425c4df387be 0x37d658784d3078a 0x255a6fbc1d51bd5) (w 0x228a6fcc1d50632 0x12c26fdcd29011a 0x1bda6fec36b06da 0x1446288871b02a2)) (q (w 0x21fc4fe839d1a71 0x205412288229bff 0x380e3418c609c03 0x377441d4e059522) (w 0x134c1e28da09c0f 0x365c3b74da1961e 0x378c6304e098ec2 0x38442889a71a0e))) (q (q (w 0x1a1c3b987c29bc7 0x318459880890556 0x363c43f86571a0e 0x3847008de3048a) (w 0x3012704c3191c12 0x19dc1e6802f0a7a 0xfac1bb84650d0a 0x2cf421984351672)) (q (w 0x2eec1ce89910146 0x24ac09784b50ed2 0x2eee23c8e0914fe 0x2eec0a186bf134d) (w 0x26925ddc4791c12 0x37525ddcbbb0d7e 0xc6446a80e10ea2 0x246648c87f68ea3))))) (q (q (q (q (w 0xefc29681cd0ea2 0xfac20984b1078a 0x11e45dd8da1155a 0x14b62eb8b0b1bfa) (w 0x1fa46ee8cbb1091 0x175c23c852d1076 0x169c3d9452d9616 0x14b62ec852c8ea3)) (q (w 0x22346ab89af1709 0x16dc017833b04aa 0x3744344861b17fe 0x50c1f0870305e6) (w 0x1dc442580e10ff2 0x26be23c8859104a 0x175c4d78da10e11 0x14b62ec852d1616))) (q (q (w 0x1c263f283191b21 0x15f40b281690c85 0x1d6c411859d0f5e 0x2aac2ce8ca08c87) (w 0x13142be49af9ade 0x2c624d7c9af1557 0x26bc3214b19938e 0x2f124d7c4790a5a)) (q (w 0x271c21884a50952 0x2a5c36883eb141e 0xc64475839d0a66 0x2eee23c89a51ade) (w 0x2eec4d781690af9 0x26be29684790c86 0xc6454b83eb1631 0x1d5c3b484a50952)))) (q (q (q (w 0x190c4d78c910ed6 0x1652321c52d08f2 0x15ec0c1841d0502 0x37540e9826707d6) (w 0x257459082fb05f2 0x1b74369865f0be6 0x208c38483190b3a 0x205c40f881d0fca)) (q (w 0x1c26070855f08f2 0x190c38486bf1775 0xffc55a46438a5a 0x190c362c4d50d8a) (w 0x2240d282c08c87 0x29bc133833b058e 0xbe4327813514b6 0xc641798d010e7a))) (q (q (w 0x4ec16d8b308c9f 0xdfc21a80a30e32 0x2aac3af864f16f2 0x17cc69f85991082) (w 0x212436e865f0c36 0x20fc42287e91be2 0x190e29684790c86 0x1674097857d0f5d)) (q (w 0x377c4118dd71c02 0x35ba327c3190abe 0x205e4d3870987be 0x56c6518d971755) (w 0x205c1c2857d025e 0x50c1228958870b 0x193c1c28de118da 0x11e46fe84b50632)))))) (q (q (q (q (q (w 0x30b441d438597c2 0x14b432183850afb 0x25c2321c5db070b 0x5c40b464f802e) (w 0x14b432189af8c9e 0xf7c41d4385870a 0xfac1cd86808c87 0x37d41ff8aac8d03)) (q (w 0x2ab61c28aab98a6 0x2c641cb85310d01 0x227a340c479161e 0x129425486810d7e) (w 0x14b41c28681955a 0x64c15c85909643 0xdfc2a78951086a 0x2de415ccb0f09a6))) (q (q (w 0xc643f689a50fde 0x166455684a91642 0x1a02556c52d070a 0x14b455687f70632) (w 0x2c2c5f34681870a 0xbcc2cc884f170a 0x14b43408da11136 0x138c2c84681870a)) (q (w 0x176c3404aad832e 0x368400b889e9643 0x1a061c286811642 0x2c3c56e83c50755) (w 0x212449785991082 0xe16340852d070a 0x10141ec83db0cf5 0x206c2d387ae8a5b)))) (q (q (q (w 0x21c42d387bc8d03 0x284c4b38c609037 0x13b64b184ec925f 0x136c2bc49678c26) (w 0x1a9c34484cb0be6 0x136e070839d18c2 0x1daa17ec2af05f9 0x237443946a79852)) (q (w 0xe1435f8d5691bb 0x2b7609a8de8870b 0x269a590c4c30709 0x29fc1224b8587be) (w 0x1f9418c88150b06 0x378c3b04bab9046 0x269a5ddc319048a 0x9546844bc58816))) (q (q (w 0xe7419d8d39034a 0x1d8442880e109b6 0x66c2f2833a97cf 0x32dc1618bb304ce) (w 0x184032802f018a 0x2f9c0a1876918b6 0x2f140518b3d0b2a 0xc645dd812f1256)) (q (w 0x2fb22f2c59d0bba 0x13045d98255018a 0x1bb426d868d0676 0x2b1c1f0859512ba) (w 0x1eac1ce80a3167a 0x17943f587f10eae 0x136e2ee84390b3a 0x1dbc6c781431525))))) (q (q (q (q (w 0x136c2f2c7f710ae 0x11e45d584390b06 0x368425883c7096a 0x2c846fe841708c2) (w 0x377412243c7870a 0x1fa441d83190b06 0x11e423083c71092 0xe1420b8dfd096a)) (q (w 0x365442443c79642 0x56464a889e89b7 0x367a549c41708c2 0x2a4c2f288e11866) (w 0x12d426d843908f2 0xf1c59083851bfa 0x179657b8768878f 0xf1a549c017134d))) (q (q (w 0x17641e3464f8c9e 0x2a4c00b864f0e12 0x18321e3cb21078e 0xe7452e460d8a66) (w 0x1d463a888408c9f 0x29e60a18a79158d 0xe7453c85830ee1 0x21643fc88251102)) (q (w 0x368435945839096 0x11e4230888d0b06 0x105c6fe84b50872 0xe1659083c7070a) (w 0xf1c2c1c69d10b1 0x1f121c2c3851642 0x16643a543c78b4e 0x1d6a34ec7d7062e)))) (q (q (q (w 0x21c23ebc8131bb2 0x174c1c24871927a 0x283c69188ea927b 0x283a53cc95d1a7e) (w 0x2b1e4d389a5029e 0x138c0c884e5146d 0x2bde6f78850946f 0x34e2590c5d10709)) (q (w 0x7545d5c0db062e 0x2eee428873f1a0a 0x378a5f3c6bf12e1 0x1fac39f8761062e) (w 0x21fc65a872297db 0x1a344ae8c610e8a 0x16d41a74bff915e 0xf7c3a38885062e))) (q (q (w 0x119c53d86890cbe 0x2ffc051843307d6 0x343c40b8bed17d2 0x1cfc09a876097d3) (w 0x2f9a4cec99d0fd6 0x2c842be899d17d2 0x2f9e585893d08f2 0x1d8457d8ae11a0d)) (q (w 0x11e4426881510a2 0x1f5c5708afa97d3 0x17923ebc4791032 0x2e746e645e59baa) (w 0x1a3445783df0146 0x1f5c40b85e512ba 0x12b458c83eb17d2 0x12b623c8385095e))))))) (q (q (q (q (q (q (w 0x375c44d859917ed 0x1c6a256c4ad0bcb 0x2bec09d837f1612 0x21344d387eb0ec2) (w 0x26440a189a48faf 0xdfc21a80a3115f 0x1f5c55982b315f6 0x24640a188b88faf)) (q (w 0x12b43eb8ae191aa 0x2f9c585893d070a 0x24f4590857d1642 0x1c1c0518772895b) (w 0xc5c6308acb0d0e 0x1d5c3b787691322 0x89a2becd0f0e5a 0x27406447d784aa))) (q (q (w 0x1724587493d80fa 0x1a76179869c8b93 0x134c1e288f90965 0xdac5b543c5961e) (w 0x1f941ef8c208967 0x172429d889e961f 0x2dae16a85e68a77 0x22e201fc03f10d5)) (q (w 0x12b41c285c90ba6 0x1fa40a7873c8b93 0x12b429d85c897cf 0x54c3f544ad870a) (w 0x169c3da41538a22 0x14ee1bf8bb68a23 0x1c244b845c989a6 0xe142ea84ac8e13)))) (q (q (q (w 0x2eee5dd87ea895b 0x1a32417c82f0fc9 0x2b1c4b884c114f2 0x197c115834c94f3) (w 0x1a240e682c70446 0x318469c8bb3034a 0xc5c19d80a3109e 0x11842cc8d0501b6)) (q (w 0x1fac39f8bbb134e 0x12cc42b8851102a 0x12b4261841708f2 0x13043488772958f) (w 0x1ce441783171777 0x260a5f4c7e51402 0x1e041f749838146 0x25746818c61007a))) (q (q (w 0x1a5434683650c36 0x343c2608a7b0afa 0x157c2118983133a 0x29e40518be9054a) (w 0x132c6d743ef8872 0x15f61ce81d50a42 0x1d1443d823716f5 0x27542be47818fe2)) (q (w 0x1fca2bec4c10d1a 0xf7c69c8907920e 0x15f40978ca901a6 0x13022bec1d5073a) (w 0x15f44ce8d0f12be 0x2fa41f7833b0f02 0x11e45638a790146 0x12cc2308b210872))))) (q (q (q (q (w 0xfbe25684c3082e 0x17922bec3df1bad 0x130c59083ef078a 0x21d21e2c4ad070a) (w 0xb3c3d980a31766 0xcec32f834f058e 0x2a2c26082370d2a 0x1cf4422814f062e)) (q (w 0xf1442487e91076 0x11e426184b308c2 0x2c8425684170872 0x232426689a6878b) (w 0x12bc25584ad109a 0x1c221f7c385078a 0x10b427b44b3899a 0x232427189c7007e))) (q (q (w 0x12ac59084ad0966 0xfbc1c283c5095e 0x12d21c2c3850baa 0x132c32743c58bae) (w 0xfac1f7c9d5156a 0xc8c6e58a970da6 0x1f8439987c70fb6 0x283a256c7cb0fb2)) (q (w 0x355c4758d6f1b86 0x1f341a786570daa 0xb2c32b44b3934a 0x1c1c0a3872c899b) (w 0x355a098c13115ba 0x12cc2f2ca0f0646 0xf1435f8479134a 0x4c2259c4b50986)))) (q (q (q (w 0x12d426284b3177a 0x11e41c283c5095a 0x131626284b48967 0x355c475892f1add) (w 0x364507478192e2 0x26942f289910f02 0x13d427f45e588f2 0x9ec05182c5086a)) (q (w 0x12d44ca84570bca 0x227c65c8c428bcb 0x115c26285e509aa 0xf141c284ad0966) (w 0x335a256c479096a 0xdc4209841d0726 0x130c55584ad06e6 0x7340fb4373896a))) (q (q (w 0x1d3409a87f883ef 0x34fc1638d5e8727 0x314c69383f9069e 0x110436e865f096a) (w 0x1fa4425873d0646 0x49a1fcc84508f2 0x1d7c38c80a101e2 0x3652220c135028e)) (q (w 0xf14262844107f2 0x1cf442483850f9e 0x36521e2c3730fd2 0xdcc42483c51bea) (w 0x11821b9c4b50bb6 0x5ca1e2cdfd082e 0x12ec612417384ea 0x12ec35f8d6287f3)))))) (q (q (q (q (q (w 0xdcc07f8107070a 0x2dfc0458b76882f 0x186c1a98c3d023e 0xc7c26086950cbe) (w 0x1f7c1228d7d05b6 0x1d546a287d10e1e 0x1ddc3e987c90f8e 0x41c1c283f88883)) (q (w 0xa345ad40ff81fe 0xf140b680fe820f 0x3fe20b83730bae 0x1a441e2c4c1134d) (w 0x2a464b43f98c76 0x105e1c28d63034a 0x269c4b883e11ab5 0xc2c0b98308895b))) (q (q (w 0x12ce2eb84ac82e7 0x69425ac0a90589 0x105c25984c584f6 0xbfc1ff857a8967) (w 0x91468b45e595be 0x17944c38caf180e 0xcb418884790b9a 0x95407584bb0662)) (q (w 0xdcc20b85d70966 0x6645598d168967 0xcb419885cd0bca 0x24ac12a80eb0976) (w 0x3fc20b8bbd0966 0x309220bc3730bae 0x91462244b38bae 0x28140698e048bcb)))) (q (q (q (w 0x1d84256823504f6 0x205442887eb0dee 0x34c0fb478197c6 0x8d41888a051202) (w 0x2f8c3ad86f11c02 0x380c37d41f784f6 0x1c02378c3e1023e 0x28141888235048a)) (q (w 0x317c37880d31686 0x322c13d8be303ee 0xcec3c084ad1822 0x11e425985d7177a) (w 0x7de20b80ff070a 0x47a256cc951ac5 0xb9c6c944b39c06 0x1bc659e87d5190e))) (q (q (w 0x943c0c07d0219 0x1ea425980d30de2 0x1104122859d0622 0x1f7c25687551a8a) (w 0xcec0fb80ff08f2 0x1f843e587d9082e 0xdcc2eb87d10f8e 0x9fc34b40ff870a)) (q (w 0x12ea220c0e703ef 0x12cc06982450622 0x11e419d804311d6 0x119429684c0895b) (w 0x184c30889b30d1a 0x10d41f58acc8a5b 0x1b5408346f18866 0x1a5434782170cbe))))) (q (q (q (q (w 0x1bc421c84c107f2 0x20a404482b10126 0x203443487c30a5a 0x12cc06f84ad0f0e) (w 0x264402188eb073a 0x269c2af842312e2 0x3fc2eb84410676 0x269423c8373082e)) (q (w 0x79c18740939aae 0x9ec6bc81030662 0x105c1b9809301bf 0xc44122409381fe) (w 0x1f3c4248d3f1af2 0x212c3f485d71076 0xdcc1c284790126 0x50c4f087548127))) (q (q (w 0x269a07fc7c70fa2 0x105c22041078bae 0x3fc08388af06e6 0xdcc04983850bae) (w 0x175c04980ff01be 0x1b141c28373082e 0x37e288884e8127 0x24a07fc0e70dbd)) (q (w 0x2a0c0c240938bb2 0x281c369864f0b76 0xc84342895d0bde 0x14cc1ce8a9708ca) (w 0x12a465e8b18830b 0xfac6f983f9894a 0x1f1c3ed87df030a 0x1f543e587d90fc2)))) (q (q (q (w 0x193a20bc4eb08f2 0x35bc220c685140e 0x355c475839d08ca 0xfac23c84cb12e2) (w 0x130c5928b78895b 0x218c0c2886a8a23 0x14440c2c8610fda 0x2c641f589711aae)) (q (w 0x13ac23c84c50986 0xc32262c4a9094a 0x12b2186c311039a 0x2de41fc837f187e) (w 0x14ec5bc43f989c6 0x355c0c283f9098a 0xfac275847912e2 0x61625283f9156a))) (q (q (w 0x61454285cd1af1 0x24c20b85dd07f2 0x1f6a0c2c38506e6 0x12ea1fcc7cb1be6) (w 0x35e469f441781d6 0x1bd40098398895b 0xcc46bd83e30a1e 0x2de41bf84ad065a)) (q (w 0x190c422883f197a 0x61440988450f9e 0x4e0498373070a 0x105a0c2c59d10d5) (w 0xe662ed83f90656 0xe62256c81712e1 0xdcc00983850126 0x4c20b89108027))))))))) (q (q (q (q (q (q (q (q (w 0x227a049c38506e6 0x24c26a85cd150a 0x4e1c280131222 0x2442049c2eb02dd) (w 0xae4009416f9b42 0x2de46b185d71222 0x1f541b984a9197a 0xe14009816f070a)) (q (w 0x105c0818b1482df 0x5bc00981e306e6 0x28dc2e48db88207 0x40c2eb889f09a6) (w 0x32f435f42b98026 0xdcc15c827b155a 0x368444f42b982de 0x194a1b9c0130572))) (q (q (w 0xae41b980131b42 0x2a42009c16f0206 0x174c0094103827e 0x1f2c2e88b7282df) (w 0x5bc1c280130fa2 0x1cd41d087f08573 0xe162e8801286e7 0x5be1c2816f0959)) (q (w 0xe16396814b0dc9 0x214a1ccc82f1029 0x1dba262c747029e 0x1d4a287c8570286) (w 0x1faa296c7b50286 0xe74378453b961e 0x17141ff8d348b77 0x4e0b780130572)))) (q (q (q (w 0xe120b7c3111291 0x168c44442b98dc6 0x165c3e143858b3a 0x17261c287c10b8b) (w 0x279a321cce50edd 0x2ecc16282c704ce 0x6fc4a14653834a 0x1b8e112833a8d8b)) (q (w 0x24668880910ea5 0x1f2c3ec83a10e65 0x18cc4e243a18f9e 0x8dc58682371206) (w 0xc8c2df46338086 0xabc15589e68deb 0x20be03b8126902f 0x19b2457c8670a21))) (q (q (w 0x2cc2223c4470896 0xcea225c91b1142 0x260e163895f9abe 0x2f4a4cacd27069e) (w 0xe143e084b50152 0x10d4263882e938f 0x2ac6a6838114e6 0x27862f083850f82)) (q (w 0x33d24f3c1690b95 0xbc3d1819b058e 0x24b435089e7194e 0x2ac00b87f502d2) (w 0x24b62f083850f82 0x175c44189e1197d 0x175c441492d925a 0x5c3fa824313c3))))) (q (q (q (q (w 0x27824f3c3850f82 0x1a843d18a37846e 0x5c3fa89e70dfe 0x17841c287c10156) (w 0x32545de89c093cf 0x6940284a7982d2 0x24b453c8d4d0b96 0x178400b87f513ce)) (q (w 0x222a028c3850f82 0x1d241918a798ba6 0x279c496805102be 0xe143e080170fea) (w 0x330c0d6819c80a3 0xb0c162862b1462 0x85400f819b0bd2 0x1844465811f042e))) (q (q (w 0x2b1432a80890116 0x4fc01a823506a6 0x154c4cf84d8835b 0xb145188cc3037e) (w 0x2712315c1a51766 0x2a4315492d805e 0x1c9c16d81ad0676 0x22243c2880b10ce)) (q (w 0x5c3fa8d4d09d6 0x1db41c287c10bc2 0x69459b41ad80a2 0xe0465f89e093cf) (w 0x29e24f0c0a3152a 0x4fc30886551662 0xb6c3ee80510eda 0x1f0400b87f50e4e)))) (q (q (q (w 0x1de253dc889070a 0xa4c53982f1009e 0x6945d982c51296 0x66c4a585f6809f) (w 0x195406988cb042e 0x35044ec811f108e 0x13c3d18035046a 0x1db409f8d4d10ce)) (q (w 0x1c9c16d87dd00a2 0x1f042f080170fea 0x30bc53d8889070a 0x178461781ad0152) (w 0x35344f083850f82 0x13e1c287c10bc2 0x28d43a48b97108d 0x219c30884c9115e))) (q (q (w 0x13c0bc80510eda 0x28c54a837f08ae 0x17846a683850f82 0xcec0d289c6835b) (w 0x115c00b87f5046e 0x35342f085d71106 0x2af23bcc3850f82 0x5c3fa8353058e)) (q (w 0x178405184570866 0x1de63bc83850f82 0x10cc6a681a51295 0xe143e080a308ae) (w 0x6b432a49c78bc2 0x271c3d180430ef2 0x28c54a83811042 0x17846a683850f82)))))) (q (q (q (q (q (w 0x13220d6c0510eda 0x6b409a8749115e 0x1fd46a6817908ae 0xe143e085e1002e) (w 0x6b602780510eda 0x1e8c00b8a370fe9 0xe143e08d4d034a 0x10c4db88208ef3)) (q (w 0x1de44ed89c7805e 0xb6c028876d0276 0x5c3fa81ad0e4e 0x1e8c0cd88890bc2) (w 0xe143e08d4d034a 0x43c03582c48ef3 0x47c09080d30112 0x1f74075811293b3))) (q (q (w 0x19541a78b310622 0x9c44589d90c22 0x22bc2648a2d0ba6 0x13c6a6886702ea) (w 0xb6c028876d0276 0x5c3fa81ad0e4e 0x22241c287c10bc2 0x11545ce48af8ef2)) (q (w 0x2e5c0448847146a 0x17846a688670242 0x29e24ecc0510eda 0x1443b6813b14b6) (w 0x1f0400b87f505b6 0xde24f0c889070a 0x20841cd83cd07ba 0x17ac6da84750cde)))) (q (q (q (w 0x34c06a808b108e 0x47c0908b9713b2 0x278432a86110ce6 0x1e1440588af0e92) (w 0x4ec6a684eb0046 0x1443b681ad0e4e 0x1f042f080170fea 0x6b62eb8883070a)) (q (w 0x9bc25a4379805e 0x224c11382471286 0xde40d689c70676 0x35341c287c10ef2) (w 0x13c028876d0bc2 0x6c11b87f4809f 0x13c42a83850f82 0x1014212867a80a3))) (q (q (w 0x85c0058096835b 0xecc2fc426f8242 0x208402183cd04de 0x232c33983770702) (w 0x28c32a84350c22 0x11342da872706a6 0x202c4328d4d1112 0x50c01188350872)) (q (w 0xe143e0801b0fea 0x6e02788550eda 0xe143e080170fe9 0x9241238c4a84df) (w 0x1c9c16d89c486f3 0x224051876d0566 0x13c42a8bb319da 0x22242f0826f068e))))) (q (q (q (q (w 0x88c11589bd005e 0xe143e08d4d034a 0x1db415989c48767 0x1f0404480ab0146) (w 0xd1c0278855070a 0xde44a143dd84de 0xf7416281bf0526 0xbc11583b3058e)) (q (w 0x13c42a89bd0446 0x1f046a681a50bc2 0x7ec3624379870a 0x45457d888a83f7) (w 0x25444e083190767 0x136417b806b00ea 0x77c0ff81fd0fba 0x734137886703ba))) (q (q (w 0x694162826706f2 0xf761c287c11a9a 0x20841ef855d1105 0x13644dd85230702) (w 0xf744a18553038e 0x13c42a86550c8e 0xb1414981fb0bc2 0x1f046a681a50586)) (q (w 0x198a1eec379070a 0x2cc4410888b0ba2 0x18ac4dd87dd0702 0x215443382e7038e) (w 0xf742f08347009e 0x35340d282c3058e 0x148e13783850f82 0x1ac03a89510765)))) (q (q (q (w 0x1f744e084d91662 0x250c0ee81df03fe 0xf741a783110a46 0xb1c1bc826f10ce) (w 0x69416182c50526 0xece1c287c11a9a 0x55c3b680450dfd 0x7ec11383b30286)) (q (w 0x215416182c50526 0x35340d2826f009e 0x2a41bc83850f82 0x7ee1c287c10bc2) (w 0x84a1bcc4d10241 0x8c41a42138362 0xc2e18587dc8767 0xe143e080a90765))) (q (q (w 0x2c0d881ee8767 0x47c10b8215003e 0xa2430d863d0242 0xb6616c888883df) (w 0xb1c10c830d069d 0x9e459b82bf0336 0x9bc017811f01a6 0x1f041d981fb0f46)) (q (w 0x26dc2f0430d870a 0xc366a6830d07bb 0x29ca1eec3dd1a99 0x35342f084d187fa) (w 0xf74017891d108e 0x13c42a830d0fba 0x350a186c26f0766 0xf321eec26f063e))))))) (q (q (q (q (q (q (w 0x357427784c11362 0x8410c8325033a 0x8e42f4801f01aa 0x189c2f6863d0086) (w 0x73417a830a8043 0x2d6c010800b0432 0xd3c18883dd16fe 0xe143c2880b10ca)) (q (w 0x13c42a83db0086 0x34c137822d0462 0x1e8c30d88290c7a 0x912010c82103f6) (w 0x21946a180d59aba 0x9bc02788551016 0xb7404586648617 0x17b430e86450616))) (q (q (w 0x1e14405886516fe 0x8c41d983850f82 0xb1c0fd87a3045a 0x2222185c26f0692) (w 0x20a4010830b05aa 0x10c137863d0c36 0x20841ed81fb0f46 0x350a010c04f10aa)) (q (w 0x1a5426088890a06 0x1e1440588650042 0xf6c0fd87a304de 0x8602788551042) (w 0x1a7c16a85890a0d 0x222c6ae8d490bda 0x353444484eb0ba2 0x21543c2880b10ca)))) (q (q (q (w 0x8b41188551009e 0x130413781fb0f46 0x197436486910617 0x20841ed80210cb2) (w 0xc2a010c04f10aa 0x185430886c90d1a 0x1e8c0218021023e 0x215441083db03f6)) (q (w 0x7c2f54021809e 0x47c10b82150016 0x10c30888cb1052 0x219416c89de803f) (w 0x9bc1a983510f0a 0x21942e8888b1aba 0xb6602788551016 0x195400f8d5d1a85))) (q (q (w 0x1e14405886505b2 0x20841ed81fb0f46 0x7e010804f10aa 0x1a5432f81ef06a5) (w 0x8400f84c11336 0x202c43288210086 0x9bc02788550f0a 0xc3200fc1fb0f46)) (q (w 0x1a5432f863d0c36 0x7c02788550982 0x211c23f8d428043 0x13c42a85e109a2) (w 0x7c0108d4d0766 0xe046a6401f8eda 0x20d421c83b3086a 0x6a010c01f0046))))) (q (q (q (q (w 0x21544448449088a 0x6e0fd87a3009e 0xfc4423847f0b75 0x15242a0837510fa) (w 0x10cc027885510ce 0x22fc06a42d98766 0xa0417085ed19ba 0x202c43288671286)) (q (w 0x21541c287c10f0a 0x3561d9826f009e 0x15742798d370589 0x10c1c287c105b2) (w 0x1e8c3b680211042 0x6c115843506fe 0x353421c83b303f6 0x8600f8023106a))) (q (q (w 0x68c28682e70395 0x8c406a8d428397 0x1c9c0e58449045a 0x13c42a8889089a) (w 0x7ec3d182350dfe 0x7c00d822b04de 0x6e1c287c11a9a 0x6e00d80211a85)) (q (w 0x11ca00fc2c71545 0x8d467a819b1296 0x56c39386ff05b6 0x24cc09386df005e) (w 0x11e424780f30e92 0xc646cb8245108e 0x1e8c137804f10aa 0xe143e083b303f6)))) (q (q (q (w 0x350c3ee88890036 0x39c0ad81268043 0x123c122888881ab 0x9bc02788550646) (w 0x276c0cd8b3685b3 0x3fc393888905b6 0x8d40738933005e 0xb643a480d50dfe)) (q (w 0x1f0401085d11116 0x1e8c1d9801b070a 0x6e2f0826f03f6 0x15aa010c1b709b9) (w 0x66c4ed40e78426 0x1c9c5df82db036f 0x2d1c464841106ea 0xe0452384d9005e))) (q (q (w 0x208451989b714e6 0x219c44485e107be 0xecc137804f10aa 0x1e8c00d888300a2) (w 0x7bc1a8401b83f6 0x3532028c65f06a6 0x394689401b8036 0x1db4393874903df)) (q (w 0x6c0a18155029e 0x1f04027885504de 0x42c032401b870a 0x43c05f8064809f) (w 0x49a109c02703f7 0x29441ea416382c6 0x78c02482290a56 0xb661c68a4484df)))))) (q (q (q (q (q (w 0x192185c47f08c9 0x278c178430d8412 0xd2613c8cd4864b 0xe1607a807314cd) (w 0xf521d9c4411481 0xb943fb43dd8442 0x10462e88c5687e3 0x13f2220c7e50ba6)) (q (w 0x80c1864445834a 0x1126341846a861b 0x373a26ecb890331 0x112448d44f38f9a) (w 0x259417d444981c2 0x140e09d8dfa89fb 0x1e2a165c4850595 0x10a408e450783be))) (q (q (w 0x148e2548abe8853 0x47a2a4c47f0981 0x6fc0324551917a 0xe8661883a08aa7) (w 0x15ae41885a90f79 0xaac158c2b113b5 0x2c3415889c48b13 0x64c13242b18086)) (q (w 0xca431245bb831e 0x10c56d45f983ba 0x47a315c2371206 0x120423446598c22) (w 0x87e10f83d488d3 0x198e198832d0331 0x1d4a332c02f023d 0x4843a9466f8282)))) (q (q (q (w 0x1a0e48587e88cf7 0x10f621d843d0cd9 0x27aa234c0db08d1 0x6d400281f1051e) (w 0x4840588353015e 0x8ec11f8b6a800b 0x2dd2058c351069e 0x6d61e983d5071a)) (q (w 0x214a0f8c1350d25 0x6942e9828f99f2 0x35d414c82be8cdb 0x1a7e0cf88631986) (w 0x184408f802f1415 0xafc1638a5b0caa 0xc04078876b026a 0x1fcc336888701a6))) (q (q (w 0x1a7c19887470652 0xc0451f83568603 0xc060d2869f03fa 0x6941ab469f943e) (w 0xd5e0ee83011202 0x2ff44428cc5173d 0xb7c14e8c4f0fe6 0x1d1c44382c705c2)) (q (w 0x3d44228485139e 0x221c0cf83571aea 0x1d1c07883010cda 0x2c4216fc69f01d6) (w 0x35d216fc2df13d2 0xd3a180c2e105ce 0xc4456b4005800a 0xadc25a891486af))))) (q (q (q (q (w 0xd3a15ac2df056a 0x1354527466d9146 0x78c59381a500e6 0xad416f83490d3f) (w 0x2a42d08832856b 0xad615a888305be 0xefc008802d00bd 0x32c149807a85bf)) (q (w 0x2dc03882a28d8b 0x313413783410d8a 0xf541d789cb070e 0x379c3f4426f8092) (w 0x314529898e8683 0xf0c0cc86c580be 0x307406546c994c6 0x1b7e5c081e314c6))) (q (q (w 0x115c1c3897b131d 0x1b7c0d48c7b0992 0x1bc0cc807500d2 0x1241ea88b701ee) (w 0x6a604c812a81ef 0x1b1236fca630991 0x1b160248a63004e 0x13240808c9b16f1)) (q (w 0x12407b81990d8a 0x12436488b681ef 0x107c137805e8203 0x12e401686b1083a) (w 0x9be1df804905be 0x153c137840716f1 0x40426483bf0332 0xf5445b85d301ee)))) (q (q (q (w 0x93412382550092 0xb7c51a40f784a2 0xe8c53184c9092e 0x4040d480f68203) (w 0x3de45b8049048e 0x3144c78d2d0bc1 0x16ec2ca845700be 0x26c4c7410188b6)) (q (w 0x258c2cd89d68353 0xb140cd82170c6a 0x6fc17685e104fa 0x2411581a9018e) (w 0x263a137c02f08ae 0x9bc03580c1057e 0x6a657686250352 0xd1403e80eb0a45))) (q (q (w 0x298c0d48203067e 0xcec080835900b6 0x176c1d283c30b76 0x11745318b750bae) (w 0x40607480f70ba6 0x6a63e783410d05 0x272c1c38c4d0bc1 0xebc3588375083a)) (q (w 0x2a6a137c4c9077e 0x1f402f80d1040a 0xf3c1378c530022 0x13242eb85db01ee) (w 0x22aa102c5d30202 0x3440648a9b0136 0x107c03e84b881a3 0x8141ea805b01a2)))))))) (q (q (q (q (q (q (w 0x175c26485db077e 0x40607b85d30202 0x1ac102c57b0bc1 0x17c1e7843101a2) (w 0x16ec6e085950022 0x125c2368491146a 0x298c2eb84c90bb6 0x3dc2e981010746)) (q (w 0x40618c862080bf 0x1b421985950409 0x344033841f00d6 0x3462eb85bb0986) (w 0x6e427c84d30bc1 0xf2410382650a96 0x115c531879517b6 0x16c02c80d10992))) (q (q (w 0x174c2eb83d307a2 0x1d2a02cc05f01ee 0x16202fc7f7026a 0x3843ed40598bb6) (w 0x35a43f540d1908a 0x6e61278ade81ef 0x299a102c049136d 0x3172103c0f50d32)) (q (w 0xe54513426f82da 0x43216fc0c70196 0x4bc095434181d6 0xe1e02183cc86b3) (w 0xe56170826d057d 0xebe11582370c91 0x366411182490331 0x4ec07b440784da)))) (q (q (q (w 0x3de159871b0ec2 0x214a016c3c30059 0x8dc3fc431b8636 0x264c3b0445d910e) (w 0x20a44dc838688db 0x16ee0f1852a8973 0x1cfa310c3e10099 0x214442c88151bee)) (q (w 0x1a0e4e987d11076 0x184406c842915d5 0x19543b7842992ba 0x103c3cf46b18b36) (w 0x1bd4146822d081f 0x1824369833b01f6 0x1e1c06c84291abe 0x16a43b787c310d2))) (q (q (w 0xb1c242859b0b42 0x296c19183510366 0x17040fc840e8d8b 0x3f407d86f5051a) (w 0x36421486090da6 0x1b143bf876710b6 0xc8c52d83510366 0x12142cd85a50b42)) (q (w 0x3ee2cd86b10fee 0x3f60708285023d 0x1d2c0fcc3311af1 0xa1601180fb0b36) (w 0x862aa838b0041 0x166c2d482850f85 0x34c3088a4c850b 0x1dbc4f187290caa))))) (q (q (q (q (w 0x36b4170822b06a6 0x6945938227058e 0x19fa1c5c4e309aa 0xe2c2698a6901d6) (w 0x8c13d859b0846 0x103e48980228717 0x68c0cc832d0e95 0x8c13d86968853)) (q (w 0x19fe075874a8c13 0xbc1c5840f0c12 0x166c33f438b8b36 0xd3c4a3876e881f) (w 0x2c9c4f482c70112 0x6ec4f181988c13 0x18dc21487668cff 0xafc34f80890676))) (q (q (w 0x734304819b0cfe 0x103c5a18a3f0622 0x9ec69584e30716 0x169401182851246) (w 0x233c07d85b90b36 0x4aa011c59b0fbe 0x3ee025895300de 0xbe46ea85670c3d)) (q (w 0x184c4b189b30daa 0xa1623f891b01c2 0x2a8c66081f90e71 0x5c3f282c705ce) (w 0x204c1fd8c6283f3 0xc44565847908fe 0xb6c55187391af2 0xe2e00b87e5089a)))) (q (q (q (w 0xb140fc84f517a1 0x2cf465b80a30b22 0x2044172838b0e2a 0x9ec40a88251046) (w 0xd3a0fcc5d10bae 0x323c4248d85099a 0xcc418880d301e2 0x330446b8af30e76)) (q (w 0xb84173835b09aa 0x23c404d82c71972 0xe2e44687f704f6 0x16046c28b9f0e95) (w 0x142407880eb191e 0x32e44bd84d30d2e 0x9ec478809b058e 0x166c207c88d0fee))) (q (q (w 0x34d40d1829d05e2 0x1dc16282bf0012 0x10a613d806f150e 0x1ca2266c3811551) (w 0x1334004859b081e 0xe2c394440f8ba2 0xe2e2e8840f05ca 0x274c4ce8dc71a69)) (q (w 0xc4402580f500ee 0x235c5058a690662 0x13540dd8199058e 0xb1415f835b072a) (w 0x174413d8aad09fe 0x174442c87eb0136 0x2e7a207c38b0e36 0x160439f899d13a6)))))) (q (q (q (q (q (w 0x14240758c2b01ea 0xafc26982c70d2e 0x103c04d897b09fe 0xe2c3f588590e36) (w 0xe2e13d85d105e6 0x215c47084cd122d 0x34b433f82c4881f 0x28fc0fe827b17ae)) (q (w 0x1ab442445099686 0x159e2c085cd1122 0x10a45a183110a12 0x166c446827b155a) (w 0x1744266800902aa 0x29415988908c13 0x1084356807b0fd2 0xa842ca85cd082a))) (q (q (w 0x2d0c28483110b02 0xd0c30487f90852 0x9ec2e88aad099a 0x1056207838b015a) (w 0x1422210c3110acd 0xafa214cd3500ee 0x35e436d874b003e 0xd0a00fc27b0842)) (q (w 0x10a400f84390d7e 0x554446827b155a 0x103c20a83f105ca 0x7e42e8838b015a) (w 0x1a6200fc0170bae 0x25ec5428d3509a6 0x20420fcc2b704f6 0x25ec34c88f3086e)))) (q (q (q (w 0x82c4d4438b84f6 0x6641c581e11676 0x6ec6eb81f9053a 0x1b6a0fcc819056e) (w 0x1d6a1c5c34903fa 0x238c05288f11b52 0x73434f833b046e 0x1f9440f83110692)) (q (w 0x7e415f819b002e 0xafc36d801f04f6 0x20420fcc27b03f2 0x7e60fc89e90152) (w 0x7f433f8cc1132d 0xa640dd827b147e 0x15e42e38cb8881f 0x13d41eb441584f6))) (q (q (w 0x15c4505835b136a 0x3d40dd829d1982 0x24e41b882c5081e 0xafc27184290b8e) (w 0x26d436743d784f6 0x1cb416587708843 0x195c308811f0ebe 0xb2c30945098caa)) (q (w 0x1cd43f487f9023e 0x36ac284834f0eae 0x24e420c83d7005e 0x34c07a80f10bba) (w 0x103c2e385cd0662 0xa7466082c70622 0xafc0dd84e30852 0x1082165c27b058a))))) (q (q (q (w 0x1d5a1ebc93906e2 0x267408f876b12d2 0x18ec2f883d70ba6 0xf54163802f0432) (w 0x73419d835b09ea 0x235c48680d301ea 0xb2c5a189011af2 0x10a414e85711982)) (q (w 0xafc0dd819b09c6 0x2d0a165c27b058a 0xafc16584151b36 0xdb42ca42cb84f6) (w 0x68c0f38527155e 0xd240548b270d3e 0xa842e3838b1982 0x1b6c6a884e30852))) (q (q (w 0x134c56743d78596 0xd3c467441583ce 0x2632210c6110caa 0x2e4409784210242) (w 0x10546d68049005e 0x17342ca836d06e2 0x18c41eb82c7056e 0x19c1c582a10b8e)) (q (w 0x10a41a4806f014a 0x354427180a90012 0xb2c04486db0622 0x7c13d801703f2) (w 0x3f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(2,239478555724302879372056982676053456799775627191435274),(4,1753174),(9,1094496220117393614),(11,1581239),(12,2535548817783202240660741470543901),(13,1982578),(15,133603213631566),(16,61146921975065661993044060364001869858),(17,58034269075629479643529248),(22,111611974221965),(31,1884389),(38,14362476560),(39,66800125195689629997736072),(40,71946493676246668789299004826024402958),(42,16107069552),(44,68917073685209472639901841),(47,864776898415435807),(64,7859258829188887683222),(72,963870386419859479),(73,7121285482350571135129),(88,7870367244415686452791706793541649),(104,8855419042361449373723),(106,842260552030011537),(111,126458871070816),(115,411078048925822023393198867443441444667426),(116,113810192195729),(123,1008911880251703329),(125,113811198836895),(126,2312459641489936854962547059843086),(127,968376734893449369),(128,309517350985362228406894411790),(129,10551893430268634284049),(131,16174727264),(141,131956831314032),(145,117659825176744),(152,864778000343957537),(164,8855139800492855271457),(166,864776900026572833),(169,1008911879848984609),(177,869282149592932502),(183,57124143269711187126960142),(185,73450656103665879947215002),(193,34458075451054643992690728),(194,1876023),(195,1271288134118283426971757827006145081196797986),(197,14905419600110310195234),(206,10847144912192706764806),(212,792347518684199853932508037176),(213,7933032296885276459150),(214,4206308057702352912456),(215,4036862325767564787850139144829966806031745038),(218,1026942225639661710),(219,50475051297868320851886094),(220,1085494515534741673),(224,7342524800849396482188),(228,1040432130981044275),(229,72846303851798961763590289),(237,10994736874783114616842),(245,7121222423158084190348),(247,100615985537177),(248,11806208973589243486237),(249,25942769225122153478127861994331950864809295323162),(251,1094503364862263450),(253,4462667431979057076604786407776396),(256,1094503917570736158),(258,1040449725315539089),(259,1053962723153895598),(262,8892389092256384262289),(264,1059696320886729280101571313679),(265,4462667440744359578133654846775441),(271,932353986732105895),(279,1094502817254269082),(281,20771479611373918284407259527203119136),(284,117570471193471488694116358),(290,37783396411922745173442592),(293,443220316574990212290379595807),(309,1378164161762459699),(311,65289410557456870878118033),(322,2535585955985303143781221217329166),(323,4427745561524495106099),(325,12215115830),(326,114859759342597481028821024),(327,1080990369439998064),(328,517249969341432039186687935647780430217282),(331,1080990919330029743),(339,37781330205429361757511722),(342,8302012232500166361208),(344,23878683261842879380979743),(345,864778000075071521),(346,1080966727188471920),(348,711654512695713825),(360,105563317280823),(364,1058466323519627465),(367,564567458592767445992035500180),(369,7084387477404552478753),(370,126456119107681),(382,777458686794466667999950790679),(384,8855270421928506237040),(386,846779546229620893),(389,12765709902292852555850),(390,851275448067432584),(397,8855446079355061403737),(402,7084391999150887223448),(413,1425454),(414,76472675437228434505547921),(416,6936818032816577216652),(417,123159664853081),(420,102816619511959),(426,309519165923762277076787503121),(427,1292637001266692128),(428,87421241901089),(429,8966153550553756844182),(430,824246153520562321),(436,14794739153262386675778),(441,38883813485617791311710777597212483598),(444,14508844018487257410486286),(445,972895731106570441),(450,1053962723153895575),(451,12322780866295170981919),(455,12550840477),(457,9298023790048297885727),(458,842273747780182166),(459,76171292834334579537576138),(460,8265069192108703334433),(464,38884462676264130927638662805811617806),(471,747675611052908593),(473,309519165923793816569373777949),(474,788217906391629969),(475,307042076882487431396084695084),(476,12765583798204147130397),(477,86742825904327642453377050),(478,1135026960918650973),(480,129207784546474),(482,12987516734269788192800),(483,138550679928935),(494,932353986262294695),(498,8670987648569691291822),(503,68626507051319342068935786182552019023),(504,1035933479693197376),(507,8966171583096624423118),(508,1080987069697179706),(513,1139544310817661106),(515,596756014607177867081553363110),(516,12987034802380415344672),(517,819708462857895969),(519,73449217253123432000053402),(520,1139533863912595520),(523,133603280773277),(542,123314123386405015691821122),(544,139102046912576),(546,1040455772025577647),(547,123314123386405014953541657),(548,27506087995559712257204238),(549,309512515282083774287235506190),(551,2434136767347830231678982132613144),(558,9298239982621621100591),(561,13023964301730452537376),(564,12765583798203610259485),(566,9298167939323516395550),(571,120410080772283),(588,1139536064883155144),(589,8412710713539419504797),(593,1139536065151606984),(595,990912328437964954),(598,131956429406390),(601,264946977058585738679398121486),(602,118209782366374),(603,1094495120471548054),(604,23879015370789649801011222),(605,133603280773274),(610,8855446047466539458593),(614,1094501717474140343),(615,194621209362531),(616,1040451924875927702),(618,15705358563),(619,16242229475),(620,16242262243),(621,15436824666),(622,72846451628415734097707150),(630,1032515439619671655611281924127),(633,105565331324985),(635,1080990919330308294),(638,1292566082363932698),(639,9298253512116161364118),(640,8966176092743230144678),(641,2398346975798534291481),(642,1062978718233125037),(643,1058442131310518414),(647,1008893186003181601),(648,8523422706478744264861),(649,131957033337000),(651,129206173704365),(654,8634112174271495790734),(657,68009641239055374371422353),(660,76473229087284912872612040),(662,8264961087019841667105),(666,11585361481450796834863),(667,52174511276858908223245567086349860904),(668,87971601817753),(669,1139533864853045312),(670,8892109854235006476430),(671,8892398125847945208020),(674,131956832125040),(675,86441553801713007995387935),(676,12987070831177367224352),(677,1135039063399415980),(678,1135037413930401964),(679,1135039063399170220),(680,19647110820264355939172366),(681,6826056503580221866120),(683,9335147005214604058805),(684,1135036313881682090),(688,13577348635934797013040),(689,4612203982417885093917),(693,128657223237738),(694,118207567044691),(697,1139545412208287850),(702,126457662546017),(705,1135030265225683068),(707,133051511152670),(708,19647073926784454924361742),(709,13724918087124272185396),(710,9298262518767942295737),(711,9298212923638247186507),(712,1135040711928217778),(713,138554908754137),(714,138554908508340),(725,14905509706191610757174),(727,103916131229862),(731,86441553765684210439553055),(733,1062978719843836079),(738,12214755382),(740,1982646),(741,100616455323807),(751,1751936541212622854),(752,1982678),(753,1769950939722104838),(754,356564513825135201233100308512),(755,14315123789751604543522),(756,1823994135250550790),(757,1842008533760032774),(758,15089887040847405711394),(759,3481969),(760,3514655),(761,3547451),(762,133605831172279),(763,69823878784448976383066262),(764,106115422871725),(767,3318039),(769,3449113),(770,3547417),(771,3318043),(773,3416349),(774,896306371543924372040243961903),(775,6973711533059362496566),(776,3383583),(780,36269877760486248263516184),(781,3547423),(782,14499591230488700059682),(784,117657408643151),(785,14757935753601934344246),(786,12617998506),(787,3186983),(789,279798327561762288056119066655),(790,3350823),(792,76169411027718040785748122),(793,34155069282441135797829663),(795,14206428078128464511811598),(796,3481903),(798,3547439),(799,3186995),(801,623989486508630527713980334112),(803,3383611),(804,96768164479022),(807,109412398870107956041179215),(808,120960977436859),(809,4685689757393953241241532473016346),(812,1860004240370647054),(815,3547457),(816,3187043),(817,1026924631440031901),(818,1288108110657085466),(819,1058448728514674830),(820,14942313105852063088706),(821,37782326473739374294351901),(822,19647258430245742634549270),(823,6715326464901339422737),(824,1058466323049865370),(825,3383631),(827,3481935),(828,3514703),(829,86444911428887246354432014),(830,118210050842790),(831,8412557572458243481754),(832,126457663111246),(833,5111746643766496111482519551737903),(835,3514715),(837,4612208486017445355549),(840,3514721),(841,11806208973589243494429),(843,1053945129088696474),(846,1035913680564756539),(847,73449143452635238231269527),(848,1013406134097330321),(849,2974017),(850,2973999),(851,8855491084563197567006),(854,133605428519099),(855,8634008573885262643345),(857,138553901154425),(858,15436791990),(859,8634116677871190270156),(860,32342381650910976496189482),(862,3383667),(863,133605160050871),(864,112736502093620529255030818),(865,133603012305055),(867,133605831123122),(869,23879015370781403396653070),(870,100617260548153),(871,1053962173465329862),(872,4612172457219889520669),(874,3416445),(875,70730683775565250262589585),(877,12617998487),(879,8412728728487684472985),(881,96768432914478),(883,114856845238965178563526716),(888,534855082268526168386226962446),(889,120411020517559),(892,1035907085978312783),(900,131955221250145),(901,1053962174002225353),(910,8966135536155247419546),(912,126456052252696),(919,100616052662426),(936,126458468417626),(942,133055269552158),(953,1059731987518848873676346228762),(960,6936696433977169485964),(968,824246703410585742),(969,842269349196734606),(971,1753203),(972,1094504467595583690),(973,73451099037217024275710150),(974,13355924648406880313355),(976,133605361270971),(978,1103513866007642316),(979,788217356233130129),(984,7600878300365559554063),(1003,1085463728604979342),(1032,14362984526),(1035,19647258443769185967489047),(1037,128658296979562),(1043,14631485530),(1044,10551893420373096783894),(1045,86441406191725022686732313),(1047,116009215451286),(1052,138552827887740),(1080,15705358442),(1082,1080990366688026721),(1095,1094495120471548102),(1096,37783211944481459865616416),(1097,824254950418817166),(1098,1013409977018531857),(1099,113257751650401),(1100,123159127720049),(1101,131956429406328),(1102,76171219020335035855536300),(1103,1884342),(1104,2629919),(1106,118761685926041),(1107,1094501717474140310),(1108,1035951069798907993),(1109,105565532897453),(1110,1292568831210160160),(1112,10551947470165694996502),(1113,708167595791306944670606041110),(1114,103916131229846),(1115,113813010899089),(1116,15436873824),(1117,126454038732824),(1120,8264979067335235330075),(1121,1094503917638443206),(1122,1884374),(1123,133605092802710),(1124,1026940026482163865),(1125,3383599),(1126,16108011632),(1127,12885614656),(1128,2892063),(1129,9298140900131283918875),(1130,15436333086),(1132,539769061058762446553242501160),(1133,13893165238),(1134,131956831862896),(1135,1058466873409683663),(1136,126458870571104),(1137,19647258394225192691089440),(1138,127008023109834),(1139,136128068075627420567365118791552516448262),(1140,309514329630174497402702397472),(1141,15704965226),(1142,1094495670428688586),(1143,118211594469555),(1144,133603012305049),(1145,8966158066798841749654),(1146,133605428519071),(1147,129206509478030),(1148,1139544311555875029),(1149,79172891189345),(1150,123154966970481),(1151,1094477526137757846),(1152,1094478076094898346),(1153,11806425149669892284448),(1154,8855419025868775497821),(1155,8855301932278463569979),(1156,15369650290),(1159,8670739917045080899614),(1160,15436562490),(1162,16107880560),(1163,15034138720),(1164,15436611648),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,133605428519069),(1168,1080977172481187894),(1169,1491031),(1170,1753270),(1171,1040440377856114857),(1172,1080987070233444441),(1173,1008911880251637793),(1174,43221496380180544797007894),(1175,309519165923766794971609792538),(1176,264949393987766175309473579014),(1177,968374535870169230),(1178,1094498968695120022),(1179,11806479192865622130736),(1180,138554908508345),(1181,13577348635934796931113),(1182,7969961801733878521992),(1183,10551974489564368805902),(1184,1445688469694529562),(1186,1044962122311065775),(1188,19647258394216945615552526),(1189,116010759012502),(1190,1139513522008596634),(1191,968361891486441614),(1192,127008761258150),(1194,6715330998190666883126),(1195,23878683284360327426474001),(1196,131949449191503),(1197,1094503917571096746),(1198,3383643),(1199,127005942538286),(1200,2842939),(1201,3416379),(1202,2580767),(1203,710651029405472784137509625887),(1204,34154552733070276633559054),(1205,104576695564622343550132250),(1206,133605092688055),(1207,16913186940),(1208,13825917006),(1209,117660630564928),(1210,117659959279646),(1211,9298140877039728304144),(1212,138550679928919),(1213,1040432131183337622),(1214,120960977658043),(1215,1008923976489705526),(1216,123707272953910),(1217,127005874397230),(1218,14315123807345938333762),(1219,1135006073687965820),(1220,14362820666),(1221,7121285486749087408273),(1222,14362591262),(1223,123709622239385),(1224,12215107614),(1225,9298140884736309698590),(1226,96722588789153246367678496),(1228,16309330098),(1230,1008911880251736097),(1231,8670811988390934077609),(1232,932341340804694166),(1233,16241918016),(1234,12886392896),(1235,15033876576),(1236,1094504467595583658),(1237,19647258394225192422604814),(1238,120410952958111),(1239,131956429406401),(1241,3416411),(1242,1094503917571162290),(1243,127008023109774),(1246,1040432130981970062),(1247,1134992872366907451),(1249,9298239962829606625341),(1250,19647110820264355939139598),(1252,14508844000472858901004302),(1253,14430150809),(1254,123314123386407213708361757),(1256,102816686727321),(1257,1135030266030686301),(1258,3383659),(1261,19647110820272602746191886),(1262,37783211921949166198521888),(1263,123617277192009961460531234),(1265,102816753819802),(1266,1445688469694595098),(1267,1040434330542137494),(1268,1094477526070509718),(1270,309517351944682983435171766286),(1271,1134993975368638494),(1272,11142315338119445266446),(1273,55616786528941771532173456),(1274,19647258394225192691040270),(1275,1053944579131490446),(1276,1080959577744744497),(1277,29319845736439718850330655),(1278,1053944579064004651),(1279,15436529779),(1280,8043708243427744768027),(1281,129207314800782),(1282,463043377573595008880301309966),(1283,3481963),(1284,32644945066126123295170586),(1286,8412728729038447386839),(1287,12215091228),(1288,3416427),(1289,14020088508102268911676),(1290,8412728725739107090582),(1291,1013428127551529110),(1292,1103487474238554264),(1293,1094495120404332698),(1294,1013429223841546390),(1295,103366643867802),(1296,1044962122311000233),(1297,1058469622188753101),(1298,7084252354570109820987),(1300,864770300876283968),(1301,118211594494102),(1302,1026944424662982860),(1303,100616455241779),(1304,105565532823704),(1305,1080990919330291919),(1306,1026944424931451080),(1308,126456253759655),(1309,1035928531555958934),(1310,1035928531287408799),(1311,1094477526070542490),(1312,104576695564619044209549341),(1313,73450877590710949338775753),(1314,129207314800838),(1315,1040450275608486038),(1316,1914091971288039472),(1317,120410617782426),(1319,1094498968359362743),(1322,6789108968389319205000),(1323,309504657042854804172140847118),(1324,8634067138824709456076),(1325,11806479192865420607517),(1326,13356005721448725102666),(1327,7121294492848293650486),(1328,945838393240854617),(1329,1026944424662892697),(1330,32342344752912628957028366),(1331,1053962723422486682),(1332,1058448728716075162),(1333,32342381650910976496230442),(1334,134702725243050),(1335,10551803340134145040406),(1336,60452784991338113027678348),(1337,1040449725517127830),(1338,12765709902292852490266),(1339,9335146991469098057834),(1342,1139539913509396685),(1343,8265069192108837552161),(1344,932332544308986001),(1346,1099011914909311159),(1347,127008023109787),(1348,16242032718),(1350,1085494518957400233),(1351,12987052816778924392473),(1352,10551893412126692425745),(1353,15033966688),(1354,1013428126947156118),(1355,309519165923766794971811274812),(1356,132501755133982),(1358,55617266144289887205113992),(1359,87421510402081),(1360,8707655931444491026493),(1362,6863008500583537827867),(1363,1013430876934185105),(1368,126456119541915),(1370,1135040711928479954),(1371,76171292811814382176207058),(1372,133605831155925),(1373,1008925627301560472),(1374,14161477815),(1375,66498483964537087903039633),(1376,16376553698),(1377,37782510941182860168790047),(1380,67707778953249512037597367),(1384,8707921672962785788108),(1385,940939013525403965817992208413),(1386,1040450275608510671),(1388,1418702609883824188),(1391,1040428282691272873),(1392,1035951072483721249),(1393,138554908508349),(1394,1094495670428696791),(1395,1013428124329910414),(1396,1878069771875745852),(1398,990895282853224588),(1399,118211594076231),(1400,56825306493165181198278796),(1401,1058448729051619482),(1402,29319845722916825407553565),(1403,8634085138375918829601),(1404,972895731106177177),(1406,1080987068085690422),(1407,11806353092076122865689),(1408,14497276102),(1409,1085494518957662409),(1410,8966203116541158547657),(1411,824258249557745814),(1412,972895730301067417),(1413,133605160050847),(1417,11806479192865420779552),(1418,133603213525146),(1419,1085496717980950733),(1421,37783211944482009621430304),(1422,932346290217803935),(1423,1414228699687387195),(1425,1013430876867133593),(1427,1094477526137757862),(1428,11806479223652350337056),(1429,1026942225773822109),(1430,1085496717980852429),(1431,119861063303371),(1432,11806479192865622130720),(1433,120960977617053),(1434,11806479192865622065184),(1435,102816619479190),(1436,65288746528717261354746001),(1437,8966176069101918019757),(1439,10551785325185745502233),(1440,130306826453197),(1441,1094478076094898330),(1442,73450729886136926427529384),(1443,129206509478086),(1444,932332544577454225),(1445,123315045737123898500702274),(1446,1044962122311327951),(1447,1058466323519676623),(1448,1040451924875927757),(1449,2914887322415409610766),(1450,1058470170803519662),(1451,9664618512),(1452,8412701696994047139994),(1453,117269494144196338226946082),(1454,127008090284239),(1455,127007486197961),(1456,1058472920723677391),(1457,129207382008015),(1458,8043645193034236928064),(1459,37781330205425513064038426),(1460,12802603403636021887036),(1462,16174252152),(1463,10551929453568162258958),(1464,34458075464566542386429992),(1466,1026942225639629000),(1468,1026944424931295389),(1469,29319808829428677921341469),(1470,11806208973589042167833),(1471,122105197422654854925770786),(1473,819754099772031030),(1474,123157517049935),(1475,1094503917571219669),(1477,29319845736440270149992480),(1478,1094478076094881962),(1479,8670987648019868377263),(1481,76171292807286590339997865),(1482,869296444452053046),(1484,139098825031710),(1485,711654512695975969),(1486,1040450275608436886),(1488,19647258443765338347929626),(1489,19647221500734295821754394),(1490,1094478076094881946),(1491,1035946125889749142),(1492,1035948325248549047),(1493,27808651491859996669722653),(1494,1094498968963571890),(1495,1094498968963571893),(1496,8265118742702674354337),(1497,1040432681274695830),(1498,6973711525362110013470),(1499,1040455772025569454),(1500,11806208973588706598929),(1501,30409133005208674505372812331022811162),(1502,118210050654367),(1504,1040455773166624934),(1505,65289410746611903719719060),(1506,1008906376451637281),(1507,8523413693780991590574),(1508,125908511481958),(1509,1630414672719790122),(1510,1044962121573064870),(1511,1139531116342124698),(1514,9298212975316300472413),(1515,16376553623),(1516,121509928083598),(1518,927843787484307514),(1519,927847083938684992),(1520,1080987069697228864),(1522,1008911877231206464),(1523,8043645193034236903457),(1525,7563957791726800871560),(1527,1008893185533534238),(1528,1080987069696950302),(1529,125907906732129),(1530,1080987069697146934),(1532,12987070831177165439005),(1533,41875144472763757057525538908229812372),(1534,134156727582907),(1536,837748702038319162),(1537,56826413414915290053197854),(1538,810742502202261534),(1539,864790096045736000),(1540,1135040711928258738),(1541,102815008735374),(1542,132504036835392),(1543,1008919579114733632),(1545,105565532872871),(1546,1040455773099507878),(1547,1094503367748239538),(1548,1094503917571063974),(1549,1094503917638443174),(1551,8523418197380820164758),(1553,101716571013289),(1555,1139539913509134509),(1562,118208238706845),(1563,1094501167718318230),(1564,131956429406352),(1565,6899906538516784529551),(1566,5801308950768048777592174132060182),(1568,7600842272125008134288),(1570,79172891058255),(1571,113259362320481),(1572,1139513522344140954),(1574,1099011915513651410),(1576,6494015110253986848910),(1578,123707943944256),(1580,1053944579802652841),(1583,711647912471945246),(1586,1026919682966642856),(1587,13355929156955920621615),(1588,133053122068510),(1589,1094503917571219657),(1591,72544072590563283458965672),(1592,594282251772298576948570202283),(1593,1058472916629209118),(1594,129203220455454),(1595,128104850071694),(1596,968376736504078478),(1598,8634098642579275219111),(1599,7121262966551994310710),(1600,10551803340134145040398),(1601,117661569777777),(1602,9298167906338033598497),(1604,120408805474463),(1605,1135020365459718241),(1606,856725237389638869256136818714),(1607,7084391984306607366177),(1609,76171182140359338062487722),(1610,100616052662429),(1612,133602945056927),(1614,7084252339176946802713),(1615,1080990919329906854),(1616,79172891189327),(1618,106113476067358),(1619,101167351988383),(1620,824246703410593945),(1621,8707921672960638042284),(1622,8855477611151603654824),(1623,98967590600824),(1624,12765628834200420999194),(1625,13355924648408021327914),(1627,968375087236792473),(1628,9298253512116429856951),(1629,37783396411922745173434400),(1630,8412728729038313152669),(1632,124806650757288),(1633,8412557571359201657000),(1635,981870489063325789),(1636,702640714290946076),(1637,129205234262191),(1638,13356375032561155268650),(1639,1099011914909573335),(1640,123615100178952994213257226),(1641,9002956961759147999262),(1643,8412710711340798935190),(1644,9298240006267967250602),(1645,1040432681274720431),(1647,869298644481982494),(1648,15237573604870793191453),(1649,10604142622),(1651,1040437628540108969),(1652,126456052301854),(1653,1040418382992457758),(1655,8375664084311025746090),(1656,777497073694638756173210673178),(1657,123705259687960),(1658,19647258430254539801411598),(1659,11584825526706189361181),(1660,131956831871073),(1661,8265109735504090431638),(1662,9298212957725321977899),(1663,846779546632380594),(1664,981870484633411611),(1665,86446239585456102966550542),(1667,264946977058585753522872246294),(1669,963853886832238615),(1670,8633913996085943459883),(1671,711654509138894875),(1673,824246153520562329),(1674,225322920576877649162462814222),(1676,225322920576877649162462814225),(1677,8966144560948835467414),(1678,118761685926067),(1679,1139544311555645621),(1680,981871590654828571),(1682,138554908549305),(1683,11806425149670160719904),(1684,11806208974138932191257),(1687,23878056036510077672480790),(1688,2312459641490674747247342876098591),(1689,118210050850999),(1690,1099011913835569335),(1691,14497276083),(1693,1053944575439527979),(1694,98967590600759),(1695,14631223386),(1696,86441553675605619815735313),(1699,777502515631912647754544775215),(1700,122408351372412926619615298),(1701,11806461196059701379097),(1702,1982694),(1703,8855491099955487432747),(1705,100616052662414),(1706,1753209),(1707,16912924796),(1708,10551974491763392094230),(1711,127005942538415),(1712,15033327712),(1713,12483739706),(1714,8043618171433854951451),(1715,8855301930079440609313),(1717,711652310518341665),(1718,16107044919),(1719,16107618416),(1720,83568722436119),(1721,711654513232846881),(1723,103366643826845),(1724,1094478076094898333),(1726,837753100084912186),(1727,106393072869272050417238048),(1728,1134990677303369817),(1729,16241590296),(1730,1134992876058189917),(1731,133051376934940),(1732,15436283928),(1733,14362574876),(1734,6493961063209630810252),(1738,126458467917914),(1739,37783396411922195417620512),(1740,1085468127255675049),(1741,16309305499),(1742,15705358491),(1745,9298253509369194274975),(1746,8966144560948835704986),(1747,123705662341150),(1751,133605831139511),(1752,68917073739274662092333259),(1753,71032804631086303169601739),(1755,8634116679520659103951),(1757,702645114417717281),(1758,6862891440529069260833),(1759,8855121781696299016225),(1761,114852565058373786924490781),(1762,601708682971479263127449272524),(1764,13356005721448724906026),(1769,5111761502069282085085689812615227),(1771,15436726350),(1773,8634085138376321482785),(1778,8043483061248158343201),(1781,309517351981630540618521722909),(1782,105565330923584),(1788,309517351501898090115840081937),(1791,38883691835734473333646765805460217882),(1795,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc162840f1685 0x10fc260406784f6 0xade34f82be83f3 0x2eb41fd8c1f09a9) (w 0xe2e5e7899c8597 0xf5e12e82eb06bd 0x1cd43ab81330dd9 0x114415641338572)) (q (w 0xae60bb83d6855b 0x72a1aec0e506b9 0x5d429141cb84c2 0xf5e2428dea84c3) (w 0x30f202cc17900b1 0x5b410941798232 0x6be07081ae8427 0xd411a88ad023d))) (q (q (w 0x10562ed8858881f 0x13ea210c20b0a99 0xcbc6604429838e 0x3cc68d43338666) (w 0x148e01789b68a13 0x1f42293c0db0e7d 0x2d941b942e385c6 0xdce3f487eb0fca)) (q (w 0x15363b08a8f0edd 0x159e18c89671239 0x1f822b8cbfb0221 0x1dc4440884b1a62) (w 0x5dc00a45cd904a 0x105a066c0cd0196 0x70c56f4177866a 0x3843e541c39442)))) (q (q (q (w 0x32c219ac75b1026 0x359408f460981c2 0x9fc2bf461f9a06 0xe74224463b87fe) (w 0x1dc442587e11102 0x163c4254699904a 0xf1e1e388788b1f 0x1fda358c2db0e35)) (q (w 0xf7c4b8450f8a1e 0x1b2620c85948d8b 0x25c4475839d0a35 0x239c02846f59a7e) (w 0x5e4021808b023e 0x91434a831f0c36 0x1c3c6be847f0a92 0x1f2c3bb87c90fa6))) (q (q (w 0x90c37246ff8f9e 0x2952393c7570ed6 0x5b449e473b813a 0x1d9e464893c8e93) (w 0xace09782b3001e 0x67c4cf81bf164d 0x1de601383c88eef 0x207a3bfc47f1049)) (q (w 0x26923c2c76b0086 0x1e2e34a865f06a6 0x1bd23cac09d00f5 0x2694269834f0d46) (w 0x1f8237ac4cb113e 0x1e7e4df87330646 0x44a3bfc77f1025 0x1faa3d1c16d004e))))) (q (q (q (q (w 0x8dc19d43f187e2 0x1fac0a586f68f83 0x13020a6c14d0e7e 0x11e437347cd9696) (w 0x1b9e1fd822f08e6 0x1f4e38382db0edd 0x24020f9c38903e5 0x93460241e783ce)) (q (w 0x174c07b4389848e 0xbfc61180c68fbb 0x31a23fac07100d6 0x267407581771892) (w 0xae20bbc5d50ba6 0xe2462842b999be 0x3c39d898c9017 0x17745f5889c9043))) (q (q (w 0x1fd45348821038e 0x3c0bb818d01d6 0x4bc1c482b9133a 0x9c159875c8feb) (w 0x323c20b807d021a 0xae44ce87610eca 0x2632159c7f5025e 0x1f41308a63127a)) (q (w 0x6343b2834501d6 0x26423aec2b9001e 0x189436d8221166e 0x4bc159875d1016) (w 0x105c2c3417782ee 0x176c09882b38ede 0x35ca3fac1770ebb 0x5dc3fa87610566)))) (q (q (q (w 0x3dc1958d728567 0x684674432b8ec2 0x30523facbb5033e 0x12d44c8480b8c76) (w 0x88c17f8821931a 0x4c419683890fea 0xaca17fc32b0bb6 0xe3c17742b3831e)) (q (w 0x1d7407b801706be 0xace17f82b3025e 0x9b6136827518d1 0x208213ac2b30712) (w 0xacc13a83070436 0x9b4183427585fe 0x4c46b98ca48567 0xba4601427584ea))) (q (q (w 0xca460242ef86be 0x94415c82ef064e 0x22ac0d288d48573 0xbbc4e8899085df) (w 0xae460281dd0446 0x334a177c12f04ea 0x121454b859707d6 0xadc1fd897485ff)) (q (w 0x263215bc5970eda 0xca623c84c908ae 0x3d453382b7061d 0xc443b482ff0ebe) (w 0x1d6c3b7876b0ee2 0x15ec2c342b78bae 0x1dbc15b8a6900ee 0xcae0168060856f)))))) (q (q (q (q (q (w 0xa6415b88b70092 0x64c14a82a1065e 0xae44ce872d05de 0xcaa15bc12f04ea) (w 0xbbe45b80490f26 0xa601680290759 0x441d88a350ca1 0xa4665876500ca)) (q (w 0x1db2014cccb05de 0x27540b9864f0ad2 0x24bc54b86d301a6 0x1daa016c7651426) (w 0xc8c242802d0bae 0x369c665875f0ed2 0x11dc3ad82b90eae 0xbbc39682b70052))) (q (q (w 0x4bc13a82b9133a 0x9d40c781768053 0x17bc2b0834c805b 0x5ce36e86d90cbe) (w 0x1dbc0b983290b81 0x1a9c3b882b90eae 0x1d5c3b883230ed6 0x243c15941778572)) (q (w 0x174c179820f02ee 0x5de1c482550456 0x86e10d85af1321 0x1dbc17f80f50ebd) (w 0x86c18787690ee2 0x1d9402c875b0ed6 0xcbc15082950622 0x1dba10dc2550712)))) (q (q (q (w 0x5dc10d82b398ea 0xae4396899d0052 0xa6016812f04ea 0xb45da826d1aed) (w 0xb45da8c030052 0x1f41a040298052 0xffc2668c16805b 0x80446a417784fa)) (q (w 0x8040bb89908403 0x86e3b28a350026 0x86c1b584551485 0x371446a42018402) (w 0x28d4249849108aa 0x26343b282010026 0x86e671876d0403 0x33e067829b0191))) (q (q (w 0x36606c8d0f0e65 0x9b625587410945 0x36668080d90f9d 0x9d639c83170fc9) (w 0x1ca214dc1d51039 0x1ba215bc7f71a52 0x1eca15cc7ab027e 0x10a459342ef954a)) (q (w 0x4d43a342ff8346 0x110c38343298ed6 0x7fc480432b8ede 0x7cc26041ff8412) (w 0x19543468351069e 0xc5c30986110c16 0x53c2e988568413 0x215c0ab87008683))))) (q (q (q (q (w 0x353461b88c482af 0x9f4037897a869b 0xeb62698d9a8713 0x2312214c12f00c1) (w 0x7c2221c5e1075a 0x10ca23bc3171282 0x2e12229c3f308a6 0x208c6d784a38ba6)) (q (w 0x22143cc84d3074a 0xdfc6358b008957 0x1b1c55c8d1c8ac3 0xb4457f456987e6) (w 0xa9a168c7290fee 0x53c388458783aa 0x1cfa328c7050e36 0xb641ba46d9828e))) (q (q (w 0x2b6417d4739969e 0x1d7604c87a68e83 0x346a3b2c5970fed 0x1fba3b6c7ed014e) (w 0x25ca3c9c7e70b4a 0x1e4c3fac4d30bea 0x29a23b6c0f30eda 0x2f0c51a479384fe)) (q (w 0x4c45228a2314c6 0x237c3f6812f133a 0x16943fa87ee9043 0xeb468d45a58846) (w 0x1fb42698bad00e2 0x37b23fac5a50fce 0x1f9c1fd86711752 0x1fbe3fa87ef0b4a)))) (q (q (q (w 0x1fac3fc831d1635 0x2084511849908f2 0x10e439c82d911be 0x15ec25b8ba70b02) (w 0x1d4034806f0f8e 0x1fbc076873501ea 0x1f9c1fd876d0fda 0x2e9216cc7f50b4a)) (q (w 0xc9c5c645a5864e 0xae615c8752864f 0x1ce65c38c6b06e9 0x1423b6c0e108d5) (w 0x1daa3f6c235006a 0x330a01ac6fd006a 0x139416182c5038e 0x1ca409d876e8fdf))) (q (q (w 0xc36186833e8feb 0x22c2410c3a516a9 0x2a82418cb311142 0x20d61a9834f0456) (w 0x19a423c2e11539 0x2156527807700e6 0x1cc432c06f0ce1 0x21f62cb801a90cf)) (q (w 0x115c35f801700be 0x220e00b899d0262 0x5c445c59b00bd 0x13e244ec8830012) (w 0x71c64f455b8ab6 0x23cc21b41c789f2 0x1d0c05488a387fe 0x1d2c2cc8a0f1b16))))))) (q (q (q (q (q (q (w 0x22b64f28b308e87 0x1b431889e30195 0x1fc31848af80ee 0x361a03fc8af00f6) (w 0x14aa318c74b0e86 0x22c16e47439926 0x60c2f486450b2e 0xb76141818b0c3a)) (q (w 0xc642ef80b10f85 0x2c63d687750f6e 0xbe401986470caa 0xc640ec82dd14ae) (w 0x8fc3d687750f6e 0xcc058423b8476 0x17c432a811f0062 0x8ec17d864d0c8e))) (q (q (w 0x168404b40318632 0xb5c32085fb04d6 0xa0c16e85e90bc6 0x191c08f82f90066) (w 0x19540ec81d30c22 0xc64018835116ce 0xc63d687750f6e 0x73449181ab0011)) (q (w 0x47c17d87af005e 0x195430886471522 0xce18c840f0676 0xc640198031069d) (w 0xce2af85c88063 0x8fc2f3863f04d6 0x2cd41a781d30506 0x258c32a82fb05f2)))) (q (q (q (w 0xc408e86130c22 0xc618c87b70eea 0xc41dd88170239 0x29c28440318632) (w 0x242d1801b10d6 0x26da058c59d0b52 0x37fc3ef41ab808e 0x170c2e884aa83a7)) (q (w 0xdd41ff8c4d156e 0x167443585610ad2 0x6c26985a90012 0x766152889f0b46) (w 0x302c2d480a70011 0x1fdc18b82d08477 0xf84380816702c2 0xe7423486890cbe))) (q (q (w 0x34fc2ce81d910fe 0x1b420b3c2a50162 0x29c095423f8a66 0xb762d4800905a3) (w 0x1fdc27984631afd 0x1d2c0ae815902b6 0x1674152882302ce 0xb746ab89b7025e)) (q (w 0x2444f85d1077a 0x167405882a50b52 0x56411d87de82b3 0x56615281070b3a) (w 0xd540aec5d31aad 0x1fdc2798a0f0e02 0x5ac573815f02d2 0x2c469f85a90012))))) (q (q (q (q (w 0x22140ec887f054a 0x225a0b3c59d02b2 0x227c2d48009136e 0x269c2ce8159110a) (w 0x2416882a502ce 0x29c45341598b52 0x59c251882282cf 0x16742d48009113e)) (q (w 0x5ae2d1801b054a 0xa940b585d11add 0x8ee050816282d7 0x29d426080d3153d) (w 0x19d433989b30d1a 0x10e421b8377079a 0x29c1de86f107fe 0xe7401785d7134e))) (q (q (w 0x227c0ac81671046 0x16a400485a30036 0x34fc2ce81d910fe 0xa940b58d570162) (w 0x132c31d87de85a3 0x19d45088a5d0c1a 0xffc21b8377079a 0xbc022833b014e)) (q (w 0x5640b38823073a 0x242d1801b113e 0x34fc0ec887f0b52 0xa940b58d570162) (w 0x32842ce82d1110a 0x59c41182d1110a 0x242ce876f113e 0x168c00d82a50b52)))) (q (q (q (w 0x28b423c83c48163 0x1a4469f8a4b08e6 0xc432e80d301c2 0xa942d48009166a) (w 0x4fc21c859d10d6 0x5ae2e88d5682b3 0x94c38087f702b2 0x16743b782a504aa)) (q (w 0x26920acc22b05a2 0x355c0ecc5870bb2 0x21fc11582a50ba2 0x168c00d84d30676) (w 0xc40b542dd8b3a 0xfec09f8d3f01c2 0x94c0ac87010fee 0x16a400482dd04aa))) (q (q (w 0x21fc168876f054a 0x16742d1801b09a6 0x11cc1bf849a82b3 0x34fc1fd888f1496) (w 0x34c06b80e10e96 0x1c043fb813f0062 0x16a4004825504a6 0x21fc43582d10ede)) (q (w 0x16742d1801b09a6 0xa942e88d5702b2 0xc40ec833a8063 0x134c43f85d11aae) (w 0x16742d1801b054a 0x50408340318456 0x15644fe4107854a 0x2ebc69f4159839a)))))) (q (q (q (q (q (w 0x1c0465781071a32 0x2694131825f04b2 0x17446ab8159054e 0x6c15285a90012) (w 0x16743b782f30b46 0xcec018822b05a2 0xe0410f8bc0820f 0xeec18c8d5682b3)) (q (w 0x5644118a910ba2 0x2ebc09f8d3f01c2 0x94c3808caf0fee 0x41c12a824f0492) (w 0xa942d480090062 0x16743b785a30036 0xc641dd403185a2 0xabc15588ac820f))) (q (q (w 0x1fdc18c81071162 0x1dbc69f80e10bb2 0xa946ab82d10b3a 0x175c2ec850e82b3) (w 0x5620ecc59d02d7 0x76616881d90ba2 0x7641fd8d9b08e5 0x168c00d85a90012)) (q (w 0x13c45a0855c83b3 0x1bc543843714b2 0x241fd847309a6 0x87e2d1801b0b52) (w 0x175c2e8850f02b1 0xc40ec821f0bb2 0x2dd20acc2d10b3a 0xf445ae8db718d6)))) (q (q (q (w 0x1b9a0ecc0130702 0x17cc36a857b163e 0x2c6c34a868f0b02 0x269c6ab83190982) (w 0x17642eb85d10fee 0xfec23c80310872 0x1674435815903b2 0x6c15285a90012)) (q (w 0x8246ac40318b46 0x283c4d387f701ae 0xdfc5958a350bb2 0xc425b888f0112) (w 0x203443482d10ede 0x5640ec84790f0e 0x16a4004859d10d6 0x5ac2d1801b054a))) (q (q (w 0xa9444f859d05a2 0x96c0128d8c8063 0x5ae04688b082b3 0x2c210fc04b136d) (w 0xce40cc42538232 0x13c44774259866e 0x325212dc5770af6 0x594654425f82be)) (q (w 0xa9e343846484c7 0x36ba157c3e110ad 0x35342af888909aa 0x174467c885685a3) (w 0xba40cc42dd8ba6 0x1d0c66540938126 0x10fc5fc433983c6 0x7ee0b681fa86ab))))) (q (q (q (q (w 0x111a1ddc29312f5 0x80c67743c58bd6 0x6941118cdb060e 0x10fe46787e6881f) (w 0x9f44bd80170152 0x118e00b878d1346 0x5c0f4809b1461 0xc9600b832503d3)) (q (w 0x22ea234ca190af5 0x1c7c51683a511ca 0x28ca24dc7150e52 0x36242af84d90bae) (w 0x133438a44a38e2a 0x12ac2ce870c8957 0x1ca46c484a30036 0x10b455b449b8936))) (q (q (w 0x1c7c2dc8d830f36 0x175c6c4845108aa 0xd2c4ca44a399e6 0x16f436e81730cbe) (w 0x31646af434b8b62 0x8ac11b8a710676 0x196c2d68a488957 0x5cc49b84f18b7a)) (q (w 0x1674386834b0956 0x1c3c18c87230a66 0xf8c37080270957 0x1ca438786d10e0a) (w 0x1426391839d0a66 0x15ec660842d05fd 0x2b8c198832d150a 0x6c386827b1af2)))) (q (q (q (w 0x10b639485970b3a 0x1b4c1f583ef0035 0xc8c6e18a970b2e 0x10b438243ef890a) (w 0x28b422a850907de 0x126c39484510e3e 0x1c942ed8711098e 0x1c8c2e9872b0bae)) (q (w 0x27dc19d43ef8946 0x1ca448f887c885b 0x14261f787190986 0x1b843868d350955) (w 0xf8c2de859d0b02 0x132c28d89d50da6 0xfec1cd83c3156a 0xc8c2cb801b11da))) (q (q (w 0xfbc38c85090c62 0x1c4439587250a66 0x174c2eb84c3098e 0x1c7c51684550bb6) (w 0x128c391872908a2 0x2d121e1cd890936 0x1afc38643ef9726 0xf0c3948d830b3a)) (q (w 0xd440b984f08787 0x115660c801a82e7 0x11f623d847d1309 0x1c3461a85a90e2d) (w 0x19446b5812f192a 0x70224dc71b068e 0x6a251c3d5004e 0x1ce457244ab975a)))))))) (q (q (q (q (q (q (q (w 0x13c62ce8728898f 0x208a276c4ed0035 0x215a284c701006e 0x146e3b787010282) (w 0x2442acc08d0785 0x125624a84728ac3 0x342a2bbc57f0035 0x7c6a645598ab2)) (q (w 0x15fe27583cb113e 0x21dc543897b1249 0x15fe03780750afe 0x19f22c3cb150b91) (w 0x28fc2f08d4d034a 0xd322bfc57f0b0e 0xd3644f88c50152 0xe242d6c67d0bc1))) (q (q (w 0x170e2bf834d034a 0x17ae2e3841915c5 0x1d431284330af6 0x172449283ff00de) (w 0x161e2c385c38b86 0x161c51f81a50b59 0x161e2e1857f069a 0x175c15745ad83c6)) (q (w 0x170e41183e3110a 0x17c602287010096 0x299c1fe84010bc1 0x6a2fdc5ad01ea) (w 0xcb4182461d962a 0x944657805f04e6 0x1dbc10e8247049a 0x26c49242478be2)))) (q (q (q (w 0x93603e80c90e92 0x15c3318b790225 0x298c126800f0022 0x1fd4075807d04c2) (w 0x1dbc43587f700be 0x17e2ed812f0be2 0x1d2c39480931315 0x215c2878a65027a)) (q (w 0x91c2c381dd00be 0x16b443f886b005e 0x212441185f10ede 0x17e2e187010bf6) (w 0x24e2f0867d0b91 0x2232089cc370035 0x231c41b42478ba6 0xf34044842b06ee))) (q (q (w 0x1aa430d86790242 0x202c2658cb30d56 0xd340e682210126 0x21241ce805f0b0e) (w 0x21fc01788230bf6 0x17e2f8876f0b5a 0x10dc2bd85eb0db5 0x93613f83ff0862)) (q (w 0xbfc6af809b0649 0x249446289e70712 0x88404985ad049a 0x236a126c05f0afe) (w 0xf2c049824d003e 0x17e02f857f0442 0x12ec049c5c715c5 0x9fc6cd85790d8e))))) (q (q (q (q (w 0x9464458008849b 0xc164d287571106 0x4bc4c682011645 0xc9609a86308403) (w 0xd364ce81310402 0x2692128c2511319 0x8041a682511106 0x1c42100c99d0262)) (q (w 0x374c3e342518936 0x1b9409d86e0869b 0x54409f87068857 0xc6417c41518856) (w 0xc6417d442b81c2 0x15fe18c82848937 0x269a2c3c9a90035 0x6a2d6c0170bb6))) (q (q (w 0x9c400d43fb87f6 0x9de13b801a84e3 0x6a2bcc5790035 0x134c00d457b8af6) (w 0x9fe13f801a89a7 0x6a26cc55f09b1 0x15cc00d45758aea 0xfce1f9801a8ae7)) (q (w 0x6a200c4010035 0x9ec00d43ff87fe 0x9f613e801a84f7 0x6a2e1c9350035) (w 0x157c26b45c99436 0x178655a801a89af 0x6a2f5c9e90035 0x2adc00d45f194ee)))) (q (q (q (w 0x18fe47c801a8bf7 0x6a322cb050035 0x1b0c00d46519186 0x198e363801a8cb7) (w 0x6a33cc7990035 0x2b0400d46c3911e 0x1afe35f801a8d8f 0x6a368cb450035)) (q (w 0x2e1c00d46e18f42 0x1b9e48f801a8dcb 0x6a1cbc3970035 0x2ff400d44bb8976) (w 0x1c3e604801a8e0b 0x6a38accb90035 0x333c00d45918b22 0x1c7e542801a8e2f))) (q (q (w 0x6a391c9010035 0x2e4c00d4743964e 0x1e3669a801a8e93 0x6a3ccc8ff0035) (w 0x2cec00d471d8e3a 0x12de25b801a8f37 0x6a117c22f0035 0x347c00d47a19a36)) (q (w 0x202e5eb801a8fcf 0x6a2abc5570035 0x13fc00d481792b6 0x1ab6356801a89ff) (w 0x353241bc8f10035 0x157c54448778abe 0x22266d1801a90fb 0x6a1adc35b0035)))))) (q (q (q (q (q (w 0x17d400d488b9b5e 0x100e201801a8beb 0x6a447c96d0035 0x366c00d48979b4a) (w 0x4e009801a914f 0x6a20bc4170035 0x23b400d43f787ee 0x22be6bc801a915b)) (q (w 0x6a45bcdc50035 0x7dc00d48bb9616 0x22f647a801a83ef 0x6a45fca3f0035) (w 0x1a7c00d48c3936a 0x231e60d801a8d3f 0x6a46bcb430035 0x157c2c9401f803e))) (q (q (w 0x19e033801a8abf 0x6a165c2cb0035 0x133400d45939332 0xbfe17f801a899b) (w 0x6a473cae50035 0x1bd400d41e783ce 0x5de0bb801a8deb 0x6a31dc63b0035)) (q (w 0x1ddc00d41ff83fe 0x159e2b3801a8eef 0x6a0ecc1d90035 0xc9c00d45a58b4a) (w 0xeb61d6801a864f 0x6a12dc25b0035 0x1ce400d48a39146 0x59e0b3801a8e73)))) (q (q (q (w 0x6a16cc2d90035 0x15a400d47938f26 0x114e229801a8ad3 0x6a1c4c3890035) (w 0x326400d485590aa 0x1406280801a91db 0x6a234c4690035 0x131c00d43ef87de)) (q (w 0x936126801a898f 0x1f6a00dc2010035 0x171c2bc4201920e 0xfac64648ef8666) (w 0x464058828a91e3 0x23d61fd8a6691e7 0x106c082829f010d 0xffc219807b0176))) (q (q (w 0x29c5de827f0976 0x4b461d828a80f7 0x21e0788253014e 0x2ee07983fd0bed) (w 0x1cd2041c0830229 0x4163f887e507ae 0x1d2a08ac3eb0c11 0x1d4a096c8570772)) (q (w 0x176c3d5429f8516 0x106e1b58aba87af 0xa7a25dc5d50f55 0x2640924609827a) (w 0x174c29684ba824b 0x4dc3a944bb8516 0x23e62ed828b0f6a 0x1cc247fcc7f00c9))))) (q (q (q (q (w 0x107c16f48f991f2 0x4d414f441f86e2 0x23e639888f90f56 0x240647c873b1249) (w 0x241e09782e911fd 0x39457882990619 0x2e606080b901aa 0x1dc06ac0750af5)) (q (w 0x9842e28939061b 0x12ec09780b90a5a 0x1eac48080c111f2 0xa645c140c186e2) (w 0x2e429645c5837e 0x4bc3dc80c114c6 0x1eac48088f90976 0x9c5318bc48173))) (q (q (w 0x23e43dc87ab0172 0x2e5401289068173 0x2e648088f90172 0x4bc04c807d0191) (w 0x1322060c8f90172 0x2da423341098212 0x1ea41f6831901c2 0x27436d880b0012)) (q (w 0x11e408584970f66 0x12ec3e289390992 0x1f0c0128b950f56 0x4bc47c81090192) (w 0x42425284c88213 0x1eac06087530a5a 0x23e40978025172a 0x432060c0b91202)))) (q (q (q (w 0xbac52f810980de 0xfb605a88f9025e 0x2bc445585c500c9 0x2d447c812f00de) (w 0x2d648080c107da 0x24041a3855305d9 0x4bc05a80cf0182 0x23fc3d542ed8172)) (q (w 0x30405a80cf05da 0x1e0205ac12f0172 0x1eaa05cc8f9025e 0x23e405c8a5f0816) (w 0x10cc49240b98f6a 0x1dc52f835f018a 0x39429687ab00de 0x3c47c812f0172))) (q (q (w 0x2e605a805700b6 0x116c08b8ae30619 0x132405f803303f6 0x16c02b80b916f2) (w 0x23e425d812f0f72 0x15ea02bc0b50022 0xa8414a80b980ee 0x10a41018b830066)) (q (w 0x30605a8057001e 0x445bc80bf0991 0x2de401386de817f 0x30408740cf8022) (w 0x2de405f80cf022e 0x4447c812f0f72 0x39409440bf816a 0x4bc52f87ab0a5a))))))) (q (q (q (q (q (q (w 0x15c05a800f11f2 0x39409240c1817e 0x49602b88f9025e 0x2cc1af805d0211) (w 0x49429687ab016e 0x23e4060812f017e 0x7ac5ca40b3816a 0x107c22f40b7825e)) (q (w 0x4bc3dc80b7019a 0x114c5ec8374816f 0x3c01980b70026 0x49429687ab00ae) (w 0x1ee447c8b2b017e 0x15e05980b50022 0x9c0128b9505bd 0x23e409787b900ae))) (q (q (w 0x2fc092852d0f56 0x31fc1af40578166 0x23e40978085017a 0x1745ca835e8167) (w 0x2cc02b8117004a 0x304092852d0f56 0x23e409780b5017e 0xa2c33787b480af)) (q (w 0x2ce02b86e90bb6 0x15c059828b0571 0x1d4c09d83d680af 0x2ce02b870d0516) (w 0x1ed205ac2670af5 0x15c38680b30c12 0x1eac279800480af 0x1eac2798b30800b)))) (q (q (q (w 0xcc00940b380ae 0x129c3d940b7924a 0x4a05ec0d301c2 0x2d7449240bf892e) (w 0x3364c780c1913e 0x28b44db80bd0cc9 0x24943088b5d0986 0x3340598655113e)) (q (w 0xa2c3a980570f72 0x174c3e287a90bb6 0x9ac0c481da817b 0x275421582fb0c9e) (w 0x2b405986550c8e 0x19042fe84cf012e 0x17a4001869b0c5e 0x1eac18c87ad0eea))) (q (q (w 0x1efc2cc892301c2 0x22c401e80410bae 0x1d4c02b85b71236 0x1f0c3d480330516) (w 0x1b9a001c0bd0f5e 0x1ecc019803d892e 0x2fc59140038006 0x2cc0b889230012)) (q (w 0xcc00186110caa 0x26042ed87a9017a 0x2f626983388007 0x2f43de853302e5) (w 0x1f1402b84170622 0xcc00185d30f86 0x1efc2ed87ab0486 0x29743de40cd8bae))))) (q (q (q (q (w 0x23945a384cb0736 0x236c5ae8a2d09ee 0x1e243f686ab124a 0x1ebc2cc87bb019a) (w 0x1eb43ba87b7112a 0xa2c3a980570f72 0x1efc2ed87ab0f8a 0x3362e985d70f86)) (q (w 0x23940758db303ed 0x672060c9250182 0x27144ed86270016 0xc7c19085b30bce) (w 0x1aec0b985551276 0x8dc3db87ad00a2 0x932084c77500ae 0x1efc29987bd09a6))) (q (q (w 0x42406087b0824b 0xa2c3a987b9041e 0x1f0c3df85db0f56 0x174c3e287bb024a) (w 0x30601980030bae 0x183c0b981a1075d 0x1eac3e280570622 0x175c3e187bf0bb6)) (q (w 0x49420b80030ba6 0xc2e985d70f8a 0x272c27941098066 0x15ec18886f515c6) (w 0x105c373824d07fe 0x424024827f017e 0x249409280c10f12 0x175c3e285db00ae)))) (q (q (q (w 0x1ba401980030ba6 0x1f0c2cc87bb019a 0x2fe0188d628007 0x3063fb83410e95) (w 0x173a066c1570fed 0x53c3e8410984da 0x20ea092c7c70e66 0x36c42441298a4e)) (q (w 0x55436c41578e96 0x55464e87ea82ab 0x52c3a5415584a2 0x12541c5414b8e02) (w 0x229c03887a08313 0x7ae3dc81db8956 0xbc3d889f70f11 0xe9c3d782cb0d96))) (q (q (w 0xe3420c83750746 0x10dc25b857b06ee 0x3cc03780750ea6 0x11cc1cd80d30d5a) (w 0xfec3dc8057115a 0xbe42c080b483ef 0x15c3d4831d1636 0x283457e40b58f8a)) (q (w 0x7ee3d787b903ee 0x127c24e80b50e61 0x1d4c08e808919ae 0x186c1fd80d30516) (w 0x1ed426086950be6 0x10e402b87b9141a 0x1f1205ac1f708f2 0x1cc425085d90166)))))) (q (q (q (q (q (w 0x232414f805714de 0x2d43d08a4b0112 0x186c32f83fb0f52 0x28343da84c10d2a) (w 0x11e421c80570f72 0x12059c1fb03ee 0x474090801d0bb2 0x1e8446480890e1a)) (q (w 0x1dd43db846f077e 0x181430d865f0f5a 0x28343da84c10d2a 0x11e421c80570f72) (w 0x7ec145875303ee 0x19ea002c0b30dc2 0x11bc3d08089014e 0x1ed426086950c36))) (q (q (w 0x10e402b87b9141a 0x7601781f708f2 0x34c08f80f30ea5 0x6d4017801d0b92) (w 0x1ed426086950c36 0x10e402b87b9141a 0x1600281f708f2 0xfec56a886509a9)) (q (w 0x7600284b703d6 0x2ce0f584d3113d 0x186c53789550ea5 0x15c2df8b1b0dba) (w 0x1ed425b808908f2 0x2cac398831d146a 0x13541bf84990f8a 0x1ee400286c303d6)))) (q (q (q (w 0x6414f40b583ee 0x2d42c0857b04ce 0x1eb43ba87b70f52 0x1ed4595873107f6) (w 0xdfc24c87c5146a 0x1436181eb09aa 0xe1405981f70f72 0x7400284b70166)) (q (w 0x665a384d8800b 0x212200ecc770331 0xef442b40b38b2e 0x7ae167834e816b) (w 0x1fe20fbc39d1091 0x21aa0fdc79f144a 0x13a438f82518b2e 0x424437426b89c6))) (q (q (w 0xdbc1888319062e 0x61a084c4e709d2 0x21842cb85330696 0x174c655898710d6) (w 0x138c27589450676 0x200c3be84e709ca 0x301c3ea8109054a 0x9ac0ca81970322)) (q (w 0x32b43e085d710c6 0x138c2eb8863007e 0x6540cb8191180e 0x6160c287b88213) (w 0x115c57c41098212 0x94438f818484d7 0x21aa0c2c4e909c6 0xa9c32642518b32))))) (q (q (q (q (w 0x206417b847f073a 0x2f2413383eb107e 0x48c2c989090e2e 0x32ac43081d50b2e) (w 0x213427384e90676 0x6143ea83190212 0x6540c88987180e 0x138c128886b032e)) (q (w 0x251401887b884db 0x138c128885d04da 0x17440c287d509ca 0x48c5a68bf28063) (w 0x42442684e509c6 0x218c0ca81970322 0x2fca018c03f0062 0x16a42d3882d1792))) (q (q (w 0x218c01880170f72 0x213201fc0310bb2 0xc6018803f0bb6 0x1f1a01fccf11311) (w 0x1fda084c1fb0f3e 0x16a414541859166 0x16a400441918012 0x65e039837a832b)) (q (w 0xdd20fdcae30af5 0xc446442518062 0xa9e0188a2c84db 0x66215cc0310bf5) (w 0xc459541998062 0xbb601885f685bf 0x1e8217bc03119ad 0xc45ac430d8062)))) (q (q (q (w 0xd060188a14863b 0x36c21a5c031112d 0xc46d9436f8062 0xdee01888b686eb) (w 0x32f21c2c0311469 0xc45bc438b8062 0xebe01884dc871b 0x1620dac0310369)) (q (w 0xc463240598062 0xf5e0188528877b 0x19fa1f6c031080d 0xc40ec44078062) (w 0x102e018873883b3 0x131a12cc03104b1 0xc4288441f8062 0x2ee01880ba8853))) (q (q (w 0x1d9a067c031019d 0xc40ed445b8062 0x117e0188a0c83b7 0xd3a00ec0310039) (w 0x165c406403193be 0x12562eb880088df 0x3b4088449988fe 0x2cb4205449d85be)) (q (w 0xd8c3b644a589a6 0x107420f44a786ca 0x191458b871704a2 0xd8c185441d89a6) (w 0x174c400430b86ca 0x12ee1ef8800883f 0xf9220fc3df083d 0x134c5e344c389a6))))))))) (q (q (q (q (q (q (q (q (w 0x107e20f8808898f 0x1f9c61381c30331 0x2f626980bd03c6 0x70e1d684010ce1) (w 0x12da26ec59d1019 0x138e26e87ad0152 0x138c15383891495 0x138e26e87ad07f6)) (q (w 0x3b4021888316a5 0x3cc1d187590ff6 0x117c52588ad01a6 0x1eb43c783fb054e) (w 0x1eb427186f309ba 0x166c40643a389ba 0xe8c272c7fd09c7 0x20142cc880c8747))) (q (q (w 0x12ec1d1c3a309cf 0x1a3426044e99012 0x1afc30884390a23 0x50c501802f023e) (w 0x11e406980f30eb2 0x5c3f188df0ce2 0xe8c40084dd0f5a 0x13a43fd84e507f6)) (q (w 0x139427487fb02ee 0x139a1d1c4dd0f5a 0x2ea21d1c3a3083a 0x13a60bb80a91146) (w 0xe8e26e87ad0746 0x149e05580f30619 0x14121d1c3a309c9 0x366466045058a82)))) (q (q (q (w 0x1ff2282c5050a5e 0x11fc12245298b36 0x137435f87ac8a5b 0x13fa294c80d0a52) (w 0x9f42c8455584e2 0x1b9415c80730aaa 0x14a426e87ad09a6 0xd8c24c86b88a53)) (q (w 0x1ffc407836506ce 0x126629488070746 0x33bc38a4555839a 0x257418584948b27) (w 0x164c3e489370caa 0x88c163822b0492 0x5c3f181a51abe 0xe8c3ff84dd0f5a))) (q (q (w 0x31e43ac430b901e 0x7c1e68387005e 0x1a1433b859b0ffa 0x1f2445f80d308d6) (w 0xc2c3c7849903aa 0xd8c1b0880d0aaa 0x1ffc26e87ad06ca 0x174429488070746)) (q (w 0x12ec404430b89ce 0x134c40344958616 0x281c2cc8a5d100a 0x13fc069846b0d0a) (w 0xd941b3836300ce 0x1eb413d830b1012 0x1ffc407880d09ba 0x138c3fe80a90746))))) (q (q (q (q (w 0x107a1b3c4dd0f5a 0x1eb21b3c3670616 0xd9e1b384dd003e 0x201220fc4d3052d) (w 0x13943fd8599136e 0x291c4024499901a 0x1c4c2cc80a308ae 0x11240a1813b1002)) (q (w 0x5c3f1836506c6 0xe8c3ff84dd0f5a 0x13943fd83670f92 0x133451d44e3901a) (w 0x1d64055804b04fa 0x13743d6802f09c6 0x126624c84e50ff6 0x26f440781cd0935))) (q (q (w 0x38400b87e30ba6 0xf7c40086890be6 0xe1c3c7830b1012 0x1ffc25386850cee) (w 0x12641b387c90746 0x13743d6836306c2 0x197c5dc449b89ce 0x1cdc37786890486)) (q (w 0x34c0af816908d6 0xd8c05589330256 0x202400b87e306ca 0x1ffc1b387c90616) (w 0x1d6426e87ad0746 0x12ec24c42438936 0x1392185c30b1012 0x1cda121c30b0486)))) (q (q (q (w 0xd9423580db04be 0x19d44d984a70eb2 0x1264121802f079a 0xe8c3ff836306c2) (w 0x13743d683670f92 0x33da121c499092a 0x11bc121430b862e 0xd861ba88e48487)) (q (w 0x14aa1b1c0f515e5 0x1b1c1d587a507ba 0x144c1b5836d072e 0x19440de85d70ba6) (w 0x6f62698bb708aa 0x9f40c985d30b21 0x694269885503ca 0x198a0c9c455037a))) (q (q (w 0x1e94363436584fa 0x64c2c383c10a7e 0x134c32881bd06ca 0x9441be83aa8327) (w 0x64c26983c1102e 0x8940c68c6e837b 0xf3c2eb854f19b2 0x205c2c3827d0756)) (q (w 0x198c1b681930782 0x6f62e984d3037a 0xd961be83a504a1 0xd9e15c83ff0705) (w 0x134c1b28ad106d6 0xd9633c85d30326 0x7940cc801d1441 0x9fc13e827718e2)))))) (q (q (q (q (q (w 0x198c56885d7079e 0x19e41b2836d06e2 0x760de819309a6 0xdc40f2c5d7072d) (w 0x6f400e85250ba6 0x174c1b3819286cb 0xdac0f2419386ca 0x6f400e85250ba6)) (q (w 0xd9e0c7859483cb 0x8844108855034e 0x134c36382510ba6 0x14940f2819307a6) (w 0x761b281bd003a 0x743638367193d 0x7941288193165a 0x7626985d306ca))) (q (q (w 0x1fe20c9c24319a1 0x14540ea81050882 0x80c13241058796 0x3ac19f41a794e2) (w 0x83c0d3818f031a 0x174c0ba802706d6 0x9c0ba8aed0bae 0x6f62ed87f882eb)) (q (w 0x6f20f2c4150ff1 0x6f609e88590276 0x202101c3a90b91 0x1534383408187ea) (w 0x12c420982f68443 0xbde27e811c84cb 0x1c4437681390ead 0x2a4268413982a2)))) (q (q (q (w 0x3941ae8c4082a3 0x6f43b84365814a 0x239c51182a6837b 0x29f4205436787f6) (w 0x2e721bac4d3096e 0x6621cbc2510816 0x17446388cab0342 0xdac2e88c708343)) (q (w 0x66428684ac8747 0x9dc0d088c70746 0xffc31d888b0aee 0xf042a18679074a) (w 0xdd41cb801d06d6 0xae20d0c4d30c7e 0xae626983ff0ad2 0x5c6b741a18342))) (q (q (w 0x24f40e280ca86eb 0x5c603e845702e2 0xbda0e2c97b0675 0xeb46a784770556) (w 0x1f6c3b580d30b46 0xca407a82010e8e 0xaae07680f30fe6 0xeb46a786cd08ed)) (q (w 0x1dac03a806f01a6 0x1fcc07a87470fb6 0xaac3df80ed01e6 0x207a155c0550676) (w 0x145c37e83a90206 0x320401782250a0e 0x7c40ef86550c22 0xb1c14e81bb0332))))) (q (q (q (q (w 0x5c3f982bf058a 0x17d426a857b1562 0x1dc03a806f01a6 0x1d1c07a87db0ed6) (w 0x3cc00b87f30652 0x2374439859f01da 0xaac4bd8d6e8207 0x40c03a806f06ea)) (q (w 0x40c1a589148207 0xff405482ec83bf 0x1efc0ef85a11066 0xd2a0efcd6d0206) (w 0x40c2a288dd0236 0xd3c0d985368207 0x7c632f85f306a2 0x7e2081c1df0205))) (q (q (w 0x25ec67c41df91a2 0x56c0af8c3883f3 0x84e109826c82bf 0x802112c2530f7d) (w 0x10e40618af51a66 0x40c48287470fe6 0xaac5238cf88557 0x287c10042ab90a6)) (q (w 0x1fcc4948af50622 0x40c42989050e8e 0x1fcc4d089f90556 0x1cbc0b0809902c6) (w 0x30e411282631a26 0x894397826302c2 0x53c5308bba82c3 0x1fcc3a387db120a)))) (q (q (q (w 0x58e44280170402 0x58c429826b1229 0x34c03b80f101ca 0x26604c810302c2) (w 0x8920b0c5a90f7d 0x69447640998132 0x89605381a082c7 0x52648281490981)) (q (w 0x1efa041c8b50105 0x87c08d42638b46 0x6de16381b6843f 0x252c6df89f9005e) (w 0x29cc0d589b7157a 0x1fcc10f833b0236 0x46e04c8263002e 0x15ec28a85f11a49))) (q (q (w 0x22ec32d827d02ee 0x4bc61a421f87fe 0x29cc10f88dc84c7 0x46e48a811b07fe) (w 0xaae429831b0291 0x29c41980a502c1 0x32540af811b8236 0xee20afc2530f7e)) (q (w 0x214c15581490ada 0x61a0a4c747108a 0x58c43d833b13f2 0x15416d85990342) (w 0xa943c18885119a 0x5c3f982f30402 0x2640af80a50e4a 0x353c4ab41618486))))))) (q (q (q (q (q (q (w 0x16840b1801d0676 0x1bf40b088330a8a 0x1a440a4811b103e 0xbcc10087730d0e) (w 0x5c3f9814701b6 0x29442287250e8e 0x46e081809902be 0x27c443d80550759)) (q (w 0x66c1a786551196 0xcec51e802f058e 0x1cbc0958ca70b96 0x52408d81690d42) (w 0x51c3b986870d22 0x5c05287f30402 0x36c17980990e4a 0x40c422815f0e8e))) (q (q (w 0x15403d40999ade 0x2643ed80f1122a 0x26622b843280f7 0x46e0f588a116dd) (w 0x16403180cf00c1 0x223c2c6857a80b3 0x174c13e83ff0d7e 0x1866b687bf122a)) (q (w 0xc4418c88af0fb5 0x182031c0170fe6 0xd42a8406180aa 0xd63b5833b13f2) (w 0x5c400a83911529 0x33e04e8015927a 0xcec3c289b71229 0x47c017828f12f6)))) (q (q (q (w 0xb1c1a786550c22 0x1fcc0a1827d057e 0x214c03d876b002e 0x21ea0a4c09b00c2) (w 0x13340d0881f1a62 0x50c1528103108a 0x1ec3b580170fe6 0x2b0a0afc06110a6)) (q (w 0x18c4e141618286 0x18e00b87f3110e 0x94576847913f5 0x40c422803502da) (w 0x1dac00b87f30286 0x1f6c030885300f6 0xb1c0a48311115e 0x20cc0fc88370602))) (q (q (w 0x26c030885304fa 0x33e40af833a806b 0x22bc3ed803503f2 0x26c13e806110a6) (w 0x245201ac1490622 0x2cdc15a8a391146 0x52401a820113a2 0x14b201ac0170136)) (q (w 0x33ec201888700c6 0x21141ff80a9110a 0x1fcc0a1827d0206 0x214c03d876b002e) (w 0x35bc48a803500c2 0x18e1218930806b 0xda20a4c2430bd1 0x90c334415f8486))))) (q (q (q (q (w 0x7ae121898482e3 0x178a0fcc2430bbd 0x90c14842018486 0x61e12181868523) (w 0x8ca155c2431a91 0x90c11c42338486 0xbb612183b68473 0x142180c2431399)) (q (w 0x90c22340518486 0xca6121844e8637 0x7ca1b4c2430879 0x90c3e641f38486) (w 0x8261218208872f 0xf121d1c24308f9 0x3ac45f42438486 0x1fcc16d88848757))) (q (q (w 0xd5c41443b7802e 0x19621abc0890db6 0xd3c033865501a6 0x3e426043c186ae) (w 0x1844301868d015e 0x2342818b3f0c2a 0x1daa07cc143059a 0x13146b3814301fe)) (q (w 0x1daa07fc8530fe6 0x21ec3c289050966 0xcec06980eb01e2 0x233415a80670342) (w 0x40c422881f1ade 0xdd403080ff10a6 0xf2c00f8d6e81ff 0xf0207fc0ff0207)))) (q (q (q (w 0x1e14188813b076e 0x1b6c19d87250ed6 0x35bc15a80a30156 0x1fcc07f8103103e) (w 0x46406c40ff86ea 0x2fe15280be81b3 0x2272081c0a91145 0x4642b043758232)) (q (w 0xd4417a8214876f 0xf061fd847285eb 0x13221e2c1b50025 0x115c2ed8393071a) (w 0x1dc409781bd0e56 0x160c3fc43cd86d6 0x1dc41e688590286 0x45c02d81b4879f))) (q (q (w 0xba404280cb018e 0x97412b8987066e 0x10ca0dac7f9025e 0x434062c0c500ee) (w 0x3c03e825906be 0x9c09781b500ca 0x1cac64281430ff2 0x21640a08703027a)) (q (w 0x6d61e78771079a 0x1b413789cb04a1 0x9b4642825d8866 0xe4a19bc5db036a) (w 0x9b43b8833704ba 0x6d60da81bd0e56 0x1c0c09f814103c9 0x11220a0c771036a)))))) (q (q (q (q (q (w 0xfec34c41b587d6 0x234c36541bd87d6 0x34c2a841e58b1e 0xd5c3fc425d940a) (w 0xb2c4254337802e 0x3ac3a6896f14ca 0x220419b85eb00ce 0x22342cc887909a6)) (q (w 0x10c13d82c70e2a 0xd2219bc7e1003e 0x2240cd8637039a 0x10c19b87990e86) (w 0x1caa19bc7e1003e 0xb6c4b787990146 0x1174446825d058e 0x9ec19b88590bae))) (q (q (w 0x7c02180170ff2 0x7f4457425d8fc2 0x274417082e7130e 0x4ec00d872b0756) (w 0x4ee00b87f90232 0x1aca0fec25d0675 0x1f8438a888d09a6 0x25bc0dd867c84bb)) (q (w 0xcde0f38299130e 0x19a1c9c0a512f5 0xcdc518809f01e2 0x135413d80170726) (w 0x77420743378e2a 0x1c5426a827b03fa 0xe4e3f083370ee2 0x9ec0d284b512dd)))) (q (q (q (w 0xd5c00f43cd89aa 0xa644c381bb0bd6 0xe4c1e6833b03ce 0x5c3fc83370ee2) (w 0x9743f08715058e 0x7f617981fc83cf 0xd2212ec27b19fd 0x7f413d82bf0d3e)) (q (w 0x79a0fec2f303ce 0x7f43b8865b05e6 0x1dc4052806683cf 0x1dc407881e70276) (w 0x2dc209dc1e70276 0x44a0f3c1b303da 0x1e720fec0a5043e 0x167402b4337873e))) (q (q (w 0x1f1c0a187548693 0xe4e069811e86af 0x2eca05dc0a70175 0x2240b7439f8776) (w 0xe8e1f383a282df 0x62c4a481f50b81 0x184432a828d13be 0x62e09086130daa)) (q (w 0x1f1a0facb7f12bd 0x2c21ddc7e901c2 0x4f600b8057027a 0xf3600b85a300ad) (w 0xf3e5ae841b0d6d 0x4f400b84f100ad 0xa74149857a827b 0xa761e1871a8527))))) (q (q (q (q (w 0x16b21eec5970fbd 0xbac39d413d827a 0x192175c13d001e 0x6640128af1018a) (w 0xd7c174809d00fa 0x964175812f027a 0x157c1e2406585d6 0x43425780750546)) (q (w 0x174136849d15da 0x1cec065801100b6 0x34f41748085013a 0x4bc00b8057027a) (w 0x964032825705d6 0x2c402b405d85d6 0x4dc5494065802e 0x1742ed863100ca))) (q (q (w 0x63c04e89f280bb 0x15c2ce851a80cb 0x1762ed805d002e 0x352062c5970af5) (w 0x114c2ca80d587fe 0x1742ea823b0142 0x16c1af4257827a 0x35406380650542)) (q (w 0x253c12b82e900d2 0x174050823b025e 0x1bda02dc3cd027a 0x51439a405d92ee) (w 0x143a032cdbb0dda 0xd5c3e840c78b2e 0x8a40df83bc827b 0x6240a04145844e)))) (q (q (q (w 0x3dc04e83fd01da 0x116a0a0c05b133a 0x62624f82df0022 0x62408882950ae1) (w 0x4bc03e83fd0f2a 0x16c495899d01ee 0x26740a080ed0b72 0x115c45240ed80b6)) (q (w 0x5061fe805b0262 0xff40a084971665 0x4bc4d640ed81da 0x53c3a540ed81da) (w 0x50602d85970eca 0x6262e584f50aed 0x10dc0c4825300ad 0x4bc02381410226))) (q (q (w 0x1d40aa80a1029a 0x1fc20a0c05b00ee 0x50409541bf820a 0x16c0aa80a1025e) (w 0x50605083588257 0x44c21b8189134d 0x11c6b0807700ea 0x534097812b0282)) (q (w 0x49c02d81550142 0x16c0aa80a1025e 0x1941e1412b84c6 0x20bc135406580b6) (w 0x4bc03280a18142 0x282032c12b04c6 0x20bc21940a1825e 0x374a0a0c12f014e)))))))) (q (q (q (q (q (q (w 0x1d408987c71186 0x5d4318814700ee 0x175c2e982a7143a 0xcec1e1805b0026) (w 0x2840a080a70d42 0x18c40a38764814f 0x29c097805b186a 0x4bc07480a10786)) (q (w 0x196032812b01da 0xe34050c197142d 0x4cc22b80a78992 0x16c09781391256) (w 0x4ae192830481d3 0x1324050821b071a 0x2b84032805b025e 0xcea0a0c05b00ca))) (q (q (w 0x115c57041758092 0x506032805b0282 0x69c0c7818d067d 0x9c2518aed0092) (w 0x29a0cbc36b0952 0x174c2eb8197054e 0x3a40a080f70262 0x29e032805b025e)) (q (w 0x202a074c7f50fed 0x9c0898aed15c6 0x4c2648451054e 0x4bc2e980a701da) (w 0x19407b81390262 0x2b820a0c87700b6 0x4c591806500b6 0x4bc053814110ee)))) (q (q (q (w 0x1dc55f40a781da 0x1f44e5843304a2 0x31c0094141813a 0xe3412883bf11ca) (w 0x272c03280ed00b6 0x116413741a7814e 0xcec1c48348844f 0xe741e485311412)) (q (w 0x34c1d68ddb0762 0x143c2cb8a7f1c0e 0x115c5438311027a 0x9c0a0810f022e) (w 0x4bc1138251034e 0x27403280ed00b6 0x43e03e80a71396 0x43c49584570029))) (q (q (w 0x274032805b025e 0x132409a821a802b 0x267418284570c62 0x19402d812f002a) (w 0x10a4095821a802b 0x19402d812f0992 0x82c2a5410f814e 0x165c00e83b10792)) (q (w 0x9c2eb819715da 0x43c15380e90716 0x3dc09881390ba6 0x3b403280a7002a) (w 0x43200ac05b025e 0xb2032c085065a 0x5409780250662 0x16c495899d01ee))))) (q (q (q (q (w 0x3c2a9873a804b 0x4bc07580650332 0x24ac4ce80f7002a 0x202016c02500b6) (w 0x3c128819904e6 0x3ac04e807d04de 0xb4013826d08b6 0x3dc4ce892b004a)) (q (w 0x3e00a805b025e 0x32403f80110719 0x1dc03c806d0992 0x16c097809d0866) (w 0x3c22b85d3002a 0x940678132804b 0x3c02d812f08ae 0x10cc2cb83fe804b))) (q (q (w 0x13c10e8052804f 0x42c05083910382 0x10c418784c9071a 0x34dc184802700e6) (w 0x4bc074801501d6 0x940988139001e 0x1b4062402780b6 0x984035838f0d92)) (q (w 0x540758027054e 0x3c09880e90ba6 0x3e02d80250272 0x3c00a812f1779) (w 0x560ad8c34801f 0x2bdc0a785390e89 0x4bc25e87f11bb6 0x3c00b856a804b)))) (q (q (q (w 0x92419d4025804a 0xb62fc833a804f 0x5c2027c1dd0675 0x13041ec81f5081a) (w 0x1a345be8353015e 0xe5a02dc6550c02 0x19543468b7d0bda 0x2524308822d0462)) (q (w 0xc6404780431056 0x1ae05e833a80cb 0x1b608c8ac30045 0x862039c8c11075) (w 0x48203cc18102fe 0x12044fd407f8c36 0x245c3ef88490e96 0x2eca040c0090b36))) (q (q (w 0x77c2a3408f828a 0x5ec4f940a188fe 0x2be13e897a814f 0x8b40f840bd83d2) (w 0x326329833a818b 0x8240c285b70112 0x1f7c3a583170902 0x21a43c3884910ae)) (q (w 0x26742cb87650066 0x23a067c0d90232 0xe82047c1a5073e 0x6840478653005e) (w 0x357c163866d0112 0x3b610780d908c6 0x26943e282450f85 0x274c08480ed134e)))))) (q (q (q (q (q (w 0x2fc08c899d0102 0x3b606783cb0ba2 0x1d1442884810411 0xe841b981af10be) (w 0x184c508896301b2 0x187c30b863900f2 0xae2085c119133a 0x42e19d810b0ba2)) (q (w 0x12340b881f506a1 0xc5c18582c70506 0x6a410483db0912 0x1f3c3f487b30e7a) (w 0x1e4085883d1076 0x18444b186390caa 0x10c30f86130c2e 0x20405f80ed0676))) (q (q (w 0x36408c899d0796 0x1f5c28440cf819e 0x15fc44640d9805e 0x69406c80ed8ba2) (w 0x10c076410b8796 0x143c3ef810b0676 0x1d94019884910ae 0x23a076c1190b2e)) (q (w 0x1c3a085c089005e 0x43626981a100e2 0x26240d2827d0969 0x43e05f80e105de) (w 0x1bac259802f0fad 0x11fc08683e10fb2 0x358c3f081a51abe 0xe0a08bc7d11312)))) (q (q (q (w 0x357c2228951021a 0x269a095c4d3034a 0x1f0c6ab83190a5a 0x3642594131934a) (w 0x3661e5887f016a 0x79411181e915dd 0x1544225822b037a 0x4ce16383cb0232)) (q (w 0x22437d805d1a0d 0xbc01b808f0fae 0x3642cd80090266 0x6942318d5f0256) (w 0x174408781170262 0x2fc07683cb041e 0x1bac3d1826c806f 0x1f641ce83e10de2))) (q (q (w 0x4c18880a30342 0x262423f82450dfe 0x38417788d30fbe 0xf2c06980730776) (w 0x28c37f40138086 0x26246b187e10342 0x1763e887c70fbe 0x1ce3fb85671119)) (q (w 0x360439582db00b5 0x16e1ed856710da 0x1c443fc844d0a91 0x43404480a300b6) (w 0x1cc2cd80090342 0xb6c14e405b8d1a 0x21640d0844b0146 0x16c3f5891710ae))))) (q (q (q (q (w 0x10c1e5805d0262 0x1f444b587d880b7 0x21fc5ea8cba80bb 0x17469888510fe2) (w 0x18e403c805b0b9a 0x184c30b86111366 0x10c2e88013023e 0x46405f80370676)) (q (w 0x4e07680cf0796 0x3c004859b0a1d 0x4e08c8013006f 0x1040908089015d) (w 0x1984267833703f2 0x18444ea83db03d6 0xb1c421834f0caa 0xf2c2758d5f0256))) (q (q (w 0x1f3c18c883d0ef6 0x106425848b090e 0x1c6430886551a95 0x16e04480a302f2) (w 0x27c4005823905f5 0x1844465864702f2 0x7ac46c8b290caa 0x27d4118822d07b6)) (q (w 0x16c0d0884303aa 0x122c020833b0086 0x212c18c8245090e 0xf2c4138d3f0ba2) (w 0x21243e7883d0ef6 0x4c41d8e070fd2 0x194a005c11901da 0x22432940138152)))) (q (q (q (w 0x2e2eb800a8083 0x258c41881c90855 0xc6402088b10c26 0x4ac05e404181c2) (w 0x6946af85d10446 0x2c43e405b84aa 0x1524348821080bb 0xc6421c833b050a)) (q (w 0x22345ae80e10082 0x1e5c3b288570fbe 0x174402e80738b2e 0x2be1b08b5c80bb) (w 0x17601985d700b9 0x2f6412877f0489 0x208c05e85d71029 0x1f2c3f288250632))) (q (w 0x1942067c5d10016 0x198c128837d0a16 0x3662698b2d04fa 0x3b602e84cd019d) (w 0x6d4564410d9312 0xdac1b8839b005e 0xe0435b88e507aa 0x21f))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123707273224246),(2,986406528108871734),(4,1753174),(5,72846304009433745954824223),(7,1761313),(9,4685768987975241482012069843959834),(10,118208171581585),(11,1581239),(12,1022430928625516659),(13,864778000343646241),(14,1058472921126355058),(15,102816619053134),(16,61146921975065661993044060364001869858),(17,58034269075629479643529248),(18,128649974784033),(19,132503030833198),(20,6899870500373311791134),(22,106115422855214),(24,8296297847301297351307029624668192),(25,1491059),(26,131949046661146),(27,123158188507169),(30,123709756252274),(31,777497074727710497187314499610),(32,4685689757393031021134186086137887),(38,14362476560),(39,102815948431406),(40,8782530966035846037480816169443342),(42,16107069552),(43,12214255649),(44,68009715026031669142495374),(45,596756922002532365852302516338),(46,4888632708671743974312644161306655),(47,102816082419832),(48,16107970672),(49,32342455257719094366240774),(50,11419096710951787217666372131024796263469493248025),(51,842273745968218226),(53,8855495628299160141870),(54,58033051464419825246535711),(57,343043011858456577046452378637660651257887),(60,166029410197518),(61,16107430000),(63,1950076232918024206),(64,67707889642707956455964703),(65,66497672402373436857565324),(67,118210050777247),(71,1040432130981806222),(72,963870386419859479),(73,16443408573),(76,1013428127752462486),(80,2535600811265774689941711489335327),(83,37222278560234260733345524105107112080),(87,1058472921126330575),(88,450590),(89,14630674522),(90,1135030266030391389),(91,121510666289334),(92,134152365236338),(93,127008291610783),(94,5111707024241493631745852722085920),(95,16174759991),(96,1139516269310967841),(98,589388003034407264476092094394349966934048),(99,1008911880251400225),(100,4685689749835030899639020742246426),(102,1008911879311917089),(103,596756922445344300562418761759),(104,8855419042361449373723),(106,134154848264306),(108,8892389116447921987698),(111,126458871070816),(115,411078048925822023393198867443441444667426),(116,864778000075259937),(118,40047679149445878182712700126730911775),(123,1008911880251703329),(124,240186966387719739778397323289),(125,113811198836895),(126,2312459641489936854962547059843086),(127,1080982120619196528),(128,309517350985362228406894411790),(129,127008022913138),(130,475416127140564098874016751663),(131,86745039536134485736423450),(132,1135012671697158205),(133,1040432130980765711),(134,40047679149438926637875425745830150175),(135,318542681440176249310051911290638389477407),(137,1035946125620854898),(138,104579868404599722252656671),(141,299607786041985620508739362830),(145,117659825176744),(146,8265006138415385100321),(148,8265123215508995792923),(150,104580348240637964166250555),(157,1135009922716500082),(164,222653386407942),(165,702640714760593441),(166,1008911880117420065),(168,1040451924875927735),(169,1008911879848984609),(170,1008911880117485601),(171,981870488727281691),(172,8892109852585470599310),(174,15100985468),(175,1805998431794724936),(176,37782510941182860571664415),(177,1040432130981879922),(179,1040449725315407986),(181,86441553675610017862246425),(183,57127316186261854995341326),(184,1824012830304206920),(185,309521583996838996413585424416),(186,113809185431598),(187,1053960524197716082),(193,34458075451054643992690728),(194,708167596012793995236951728150),(195,155186539809358292502740654338078587346978),(196,571991774098003852970551402610),(197,4561052310175672571901300630257953891300851726),(200,14362787999),(201,15089589791725851959306),(202,1753143),(204,12081004712),(206,10847144912192706764806),(208,1058472920454709362),(213,1040449725315408017),(214,4206308057702352912456),(219,55918980662457585532928014),(220,1085494515534741673),(223,579413972580693492851651600431),(225,1058472920723611762),(226,1040432131183132718),(227,1080990919330046118),(229,8892371075658583056529),(233,4746544413541805826861177466486810),(236,1040453024588947570),(237,124259512541298),(243,34458075464566542386470955),(247,100615985537177),(248,71946777714161043026866710741162213408),(249,386577386038335460941741772061737450971162),(251,981850696645730379),(252,213857293385734),(253,9298113891732022509682),(254,1035946124077424754),(255,842273747243212914),(256,216056316641286),(257,8670956121173276180594),(258,1040449725315539089),(259,1053962723153895598),(260,47688082829932397421023843468236267546),(262,8892389092256384262289),(265,544759209444174086139865669777),(271,968387731620356210),(272,106393736979084699435794462),(274,1058472920454783090),(279,1049459124130234482),(281,2535581007247792759326507889188896),(287,37783101309053012942479389),(289,247617327592064447122667290630),(290,37783396411922745173442592),(291,15100510328),(293,443220316574990212290379595807),(294,15168135282),(296,14228750536),(297,1302583),(301,9003060573691461648498),(302,846779546632380530),(303,123707340349597),(306,76170591772482038731997334),(310,119311441690777),(312,100617462112370),(314,7600923335263932358715),(315,12148170866),(317,102816619585650),(318,12282388594),(319,12550824050),(323,4427745561524495106099),(325,12215115830),(326,114859759342597481028821024),(327,1080990369439998064),(328,63140865398124028221031242144504447048),(329,115461137539186),(331,1080990919330029743),(333,8634004010904221769771),(334,118207701319704),(335,12214255646),(341,14942425704640249831496),(342,1013429227600052344),(343,123153356021777),(344,23878683261842879380979743),(345,15771877406),(346,1080966727188471920),(347,96721149803507756529279007),(357,70730241089731879131857010),(360,1053968771071795320),(364,1058466321841143872),(366,139103657451640),(367,121510733349021),(369,8265006138415116664865),(370,126456119107681),(374,37480722275694266527842348),(378,6491118808599484406086204083363854),(379,18136064199188913963876374),(382,777458686794466667999950790679),(383,8523287577596651708530),(384,15052993577442286829597),(390,986406526230118514),(397,15052993577442018426905),(398,986399382491603098),(403,869297544567799922),(404,297135835857889432578000748568),(405,711652309981650974),(409,1139535512979595432),(410,8043708259925788049435),(412,9298240006267967332527),(413,1425454),(414,76472675437228434505547921),(416,1013428127551553686),(417,123159664853081),(421,986406528176308338),(422,5111761502069282085085691826634816),(426,106390084357094681826557981),(429,8486344547653704138866),(430,100615985537169),(433,1058466321506164911),(434,927842140230508701),(435,8670983145520625279090),(436,15052993577442018517068),(439,8302021240799134081227),(442,100615783194655),(444,14508844018487257410486286),(445,69823546729544850863652978),(450,123709890977992),(451,12322780866295170981919),(452,1040432130981847154),(457,1288114707726852110),(458,842273747780182166),(459,1010265462141132823407404638240),(460,8265069192108703334433),(463,1040432131384664214),(465,14315182362938596630619),(469,842273747042017394),(470,129208119681138),(471,8892389088408227872910),(473,309519165923793816569373777949),(474,788217906391629969),(475,8301854571868054609943),(476,12765583798204147130397),(480,990912328974418034),(483,138553901629564),(487,70730683852144038261678232),(491,9335110971468507898056),(494,12483190842),(498,8670987648569691291822),(502,72844680538322124993282214),(503,623992510446623662559943049330),(504,1035951072483926080),(505,118211795902578),(507,8634067138824910782578),(508,1080987069697179706),(509,120410953375858),(511,14430134386),(512,14698569842),(515,842274846687944858),(516,12987034802380415344672),(517,1058472920589369458),(519,69823841746828046554751146),(520,1139533863912595520),(523,103366643654770),(525,123159866613912),(526,8892389116448727556210),(527,8855495628298892206194),(528,1135037413930401981),(533,94905288935630121780789279),(534,1053944578527313966),(543,14362869824),(545,15772336283),(546,1040455772025577647),(548,27506087995559712257204238),(549,309512515282083774287235506190),(553,968391028141899890),(559,1013431426891849943),(561,127005874454574),(564,63475689912756135013843058),(566,9298167939323516395550),(594,8892389116448593272946),(597,1017933926738837618),(601,264946977058585738679398121486),(602,118209782366374),(603,986407080079573106),(604,23879015370789649801011222),(609,71032915284523648158122098),(611,71032915266509249380204658),(614,1040449725315604594),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(621,15436824666),(628,1053962723757842546),(630,1032479775902164654429017956383),(633,105565331324985),(635,1080990919330308294),(640,8671010163818981802098),(642,72846451511323793389117610),(643,1058442131310518414),(647,1008911880251441185),(648,1855536378965327904),(654,8634112174271495790734),(657,127008023109647),(659,986406528176349298),(662,37783396411922195417628704),(666,11585361481450796834863),(668,87971601817753),(669,1139533864853045312),(670,8892109854235006476430),(676,12987070831177367224352),(680,19647110820264355939172366),(683,9335110974215340597362),(684,1013393482733314071),(685,1085494518957351078),(689,4612203982417885093917),(693,128657223237738),(694,118207567044691),(697,1139545409791606890),(698,124808731189362),(700,134155586650226),(701,134154512908402),(702,126457662546017),(707,1062978720179241074),(708,19647073926784454924361742),(709,13724918087124272185396),(711,9298212975317508284491),(712,1135031362992357490),(722,869297544567668850),(725,14905509706191610757174),(726,1581152),(727,103916131229862),(731,86441553765684210439553055),(733,1062978719843836079),(737,1017931727581134962),(741,100616455323807),(752,1135031365140103282),(754,356564513825135201233100308512),(757,842273746773524594),(758,15089887040847405711394),(759,3481969),(761,3547451),(762,124259512279154),(767,3318039),(771,3318043),(773,3416349),(774,896306371543924372040243961903),(776,3383583),(780,36269877760486248263516184),(781,3547423),(782,102815746965618),(784,117657408643151),(785,14757935753601934344246),(786,12617998506),(787,3186983),(789,279798327561762288056119066655),(790,3350823),(792,1277980),(793,34155069282441135797829663),(796,3481903),(797,124259243876466),(798,3547439),(799,1139534964968824946),(801,623989486508630527713980334112),(803,3383611),(804,96768164479022),(807,109412398870107956041179215),(809,4685689757393953241241532473016346),(812,1860004240370647054),(813,101167351980146),(815,3547457),(817,124259109585010),(819,1058448728514674830),(821,37782326473739374294351901),(822,19647258430245742634549270),(824,1058466323049865370),(825,3383631),(830,118210050842790),(832,126457663111246),(833,5111746643766496111482519551737903),(835,3514715),(837,4612208486017445355549),(840,3514721),(841,11806208973589243494429),(843,1053945129088696474),(846,1035913680564756539),(848,1013406134097330321),(849,2974017),(850,2973999),(851,8855491084563197567006),(854,120960977428594),(855,8634008573885262643345),(856,8264825958692135903289),(857,138553901154425),(858,15436791990),(859,8634116677871190270156),(862,3383667),(863,118761685704818),(864,112736502093620529255030818),(866,113261912399969),(867,16376414322),(868,138554908549300),(871,1053962173465329862),(872,69520134538887693346340978),(874,3416445),(875,70730683775565250262589585),(877,12617998487),(881,96768432914478),(883,120960977182834),(888,534855082268526168386226962446),(889,120411020517559),(892,1035907085978312783),(898,134153036587122),(900,131955221250145),(901,1053962174002225353),(903,1135031363327901810),(906,9298176929482153582706),(910,8338770595064497520754),(911,1099002566443196530),(912,126456052252696),(913,846779546565165170),(915,8855301933380122583070),(919,100616052662426),(928,37783211921946417352228890),(929,842274297670320242),(932,76170960554222431746990194),(936,126458468417626),(942,96217938993297),(946,12885844032),(953,1059731987518848873676346228762),(955,8670811988390866919538),(956,8707854107422428995729),(965,13024266107226715193376),(966,1098993770350174322),(968,824246703410585742),(969,1058448728514576498),(971,1753203),(973,8670816494190054449266),(979,788217356233130129),(984,7600878300365559554063),(1001,711652308370792478),(1003,1085463728604979342),(1006,1139516269445447713),(1015,8597025012095827361942),(1029,16375799922),(1032,14362984526),(1037,128658296979562),(1043,14631485530),(1044,10551893420373096783894),(1048,309512515282083774287235506198),(1050,792352958149339777467081490464),(1052,138552827887740),(1059,55315034689386229911437448),(1066,124257364795506),(1075,129207314800791),(1080,15705358442),(1082,1080990366688026721),(1083,1884275),(1086,13825368142),(1092,9298154424128266035314),(1095,118209849516146),(1096,37783211944481459865616416),(1097,824254950418817166),(1100,123159127720049),(1101,131956429406328),(1103,1884342),(1104,2629919),(1106,118761685926041),(1107,15167873138),(1108,1035951069798907993),(1110,990912328974811250),(1111,846779546565058674),(1112,10551947470165694996502),(1116,15436873824),(1118,120960977199218),(1119,842273747041992818),(1122,1884374),(1125,3383599),(1126,16108011632),(1127,12885614656),(1130,15436333086),(1131,846779546565034098),(1133,13893165238),(1135,1058466873409683663),(1136,126458870571104),(1137,19647258394225192691089440),(1138,127008023109834),(1140,309514329630174497402702397472),(1141,15704965226),(1142,100616455315570),(1143,9334903784442890092658),(1144,856725237389661394958237040666),(1145,1491103),(1146,8634062633025789968498),(1147,129206509478030),(1149,79172891189345),(1150,123154966970481),(1153,11806425149669892284448),(1160,15436562490),(1162,16107880560),(1163,15034138720),(1164,15436611648),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1168,1080977172481187894),(1170,1753270),(1171,1040440377856114857),(1173,1008911880251637793),(1174,43221496380180544797007894),(1175,309519165923766794971609792538),(1180,138554908508345),(1183,10551974489564368805902),(1188,19647258394216945615552526),(1189,116010759012502),(1190,1139513522008596634),(1195,23878683284360327426474001),(1196,131949449191503),(1198,3383643),(1199,127005942538286),(1200,2842939),(1201,3416379),(1202,2580767),(1204,34154552733070276633559054),(1207,16913186940),(1208,13825917006),(1211,9298140877039728304144),(1212,138550679928919),(1213,1040432131183337622),(1214,120960977658043),(1215,1008923976489705526),(1217,127005874397230),(1220,14362820666),(1222,14362591262),(1223,123709622239385),(1224,12215107614),(1225,9298140884736309698590),(1226,96722588789153246367678496),(1232,932341340804694166),(1234,12886392896),(1235,15033876576),(1237,19647258394225192422604814),(1239,131956429406401),(1241,3416411),(1243,127008023109774),(1250,19647110820264355939139598),(1252,14508844000472858901004302),(1257,1135030266030686301),(1258,3383659),(1262,37783211921949166198521888),(1265,102816753819802),(1270,309517351944682983435171766286),(1271,1134993975368638494),(1272,11142315338119445266446),(1274,19647258394225192691040270),(1277,29319845736439718850330655),(1278,1053944579064004651),(1279,15436529779),(1280,8043708243427744768027),(1283,3481963),(1284,32644945066126123295170586),(1287,12215091228),(1288,3416427),(1289,14020088508102268911676),(1300,864770300876283968),(1301,118211594494102),(1303,100616455241779),(1304,105565532823704),(1305,1080990919330291919),(1310,1035928531287408799),(1312,104576695564619044209549341),(1314,129207314800838),(1325,11806479192865420607517),(1330,32342344752912628957028366),(1332,1058448728716075162),(1333,32342381650910976496230442),(1334,134702725243050),(1335,10551803340134145040406),(1337,1040449725517127830),(1342,1139539913509396685),(1344,932332544308986001),(1347,127008023109787),(1350,1085494518957400233),(1353,15033966688),(1356,132501755133982),(1363,1013430876934185105),(1374,14161477815),(1377,37782510941182860168790047),(1380,67707778953249512037597367),(1385,940939013525403965817992208413),(1393,138554908508349),(1396,1878069771875745852),(1401,1058448729051619482),(1409,1085494518957662409),(1411,824258249557745814),(1412,972895730301067417),(1417,11806479192865420779552),(1421,37783211944482009621430304),(1422,932346290217803935),(1431,119861063303371),(1432,11806479192865622130720),(1433,120960977617053),(1434,11806479192865622065184),(1435,102816619479190),(1436,65288746528717261354746001),(1443,129206509478086),(1444,932332544577454225),(1448,1040451924875927757),(1451,9664618512),(1453,117269494144196338226946082),(1454,127008090284239),(1455,127007486197961),(1456,1058472920723677391),(1457,129207382008015),(1462,16174252152),(1463,10551929453568162258958),(1469,29319808829428677921341469),(1471,122105197422654854925770786),(1477,29319845736440270149992480),(1479,8670987648019868377263),(1484,139098825031710),(1485,711654512695975969),(1488,19647258443765338347929626),(1489,19647221500734295821754394),(1491,1035946125889749142),(1493,27808651491859996669722653),(1496,8265118742702674354337),(1497,1040432681274695830),(1499,1040455772025569454),(1500,11806208973588706598929),(1504,1040455773166624934),(1509,1630414672719790122),(1510,1044962121573064870),(1511,1139531116342124698),(1514,9298212975316300472413),(1518,927843787484307514),(1519,927847083938684992),(1520,1080987069697228864),(1522,1008911877231206464),(1523,8043645193034236903457),(1527,1008893185533534238),(1528,1080987069696950302),(1530,1080987069697146934),(1532,12987070831177165439005),(1536,837748702038319162),(1542,132504036835392),(1543,1008919579114733632),(1545,105565532872871),(1553,101716571013289),(1564,131956429406352),(1570,79172891058255),(1571,113259362320481),(1578,123707943944256),(1580,1053944579802652841),(1583,711647912471945246),(1587,13355929156955920621615),(1593,1058472916629209118),(1594,129203220455454),(1598,8634098642579275219111),(1600,10551803340134145040398),(1601,117661569777777),(1604,120408805474463),(1605,1135020365459718241),(1610,100616052662429),(1616,79172891189327),(1619,101167351988383),(1620,824246703410593945),(1623,98967590600824),(1627,968375087236792473),(1632,124806650757288),(1635,981870489063325789),(1636,702640714290946076),(1638,13356375032561155268650),(1645,1040432681274720431),(1648,15237573604870793191453),(1649,10604142622),(1651,1040437628540108969),(1653,1040418382992457758),(1655,8375664084311025746090),(1658,19647258430254539801411598),(1660,131956831871073),(1662,9298212957725321977899),(1670,8633913996085943459883),(1674,225322920576877649162462814222),(1680,981871590654828571),(1683,11806425149670160719904),(1687,23878056036510077672480790),(1688,2312459641490674747247342876098591),(1689,118210050850999),(1693,1053944575439527979),(1695,14631223386),(1696,86441553675605619815735313),(1699,777502515631912647754544775215),(1703,8855491099955487432747),(1705,100616052662414),(1706,1753209),(1707,16912924796),(1711,127005942538415),(1712,15033327712),(1713,12483739706),(1719,16107618416),(1720,83568722436119),(1730,1134992876058189917),(1733,14362574876),(1738,126458467917914),(1739,37783396411922195417620512),(1742,15705358491),(1747,123705662341150),(1758,6862891440529069260833),(1764,13356005721448724906026),(1771,15436726350),(1778,8043483061248158343201),(1788,309517351501898090115840081937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25bc0b085d7122d 0x1fe45618c0c822f 0x4340768009022e 0x27453940ed8ba2) (w 0xe6c017844907d6 0x1adc47283d50836 0x175c086c38116ba 0x1745ae84a51ac6)) (q (w 0x1ea202ec0ed019e 0x215a067c0ed032a 0x2b0c3da41179586 0xb3c04a88308257) (w 0x45e4bc81170256 0x1fe43fb80a10fd5 0x17442eb81170f56 0x17406780ed0012))) (q (q (w 0x286266882680bb 0x17400588130166 0x1e5a005c05d1a7e 0x3c48b405d801e) (w 0x2c0a185d7019f 0x2c0078009119e 0x3b6054808e8017 0x21f408bc3df00a9)) (q (w 0x165c446412b9ac2 0x2c09541318082 0x16dc45089948267 0x4c4446833b0632) (w 0x4c62cb88850ba6 0x21f209cc5d31049 0x4cc00583dd0262 0x174c42541318066)))) (q (q (q (w 0x4c405941338632 0x12602480ec8167 0x1304010847b05d9 0x1441f386950d76) (w 0xc4c4ca4051846e 0x18440e7865500a2 0xbc48d8d150aa2 0x12419d8237136e)) (q (w 0x13642dc851511fa 0x28cc07080730872 0x1e1c424885716ba 0x165c3cb805510d2) (w 0xf74059800b09d6 0x28cc00c82ac8093 0x165c3cb8b5d0702 0x2cc00580490033))) (q (q (w 0x1263b2805d0066 0x12400580d10069 0x146047833a806b 0x22642cd81030011) (w 0x2ce36289a680e7 0x1ce024803500e6 0xbc2068c0490205 0x71c62c85750132)) (q (w 0x6945d9839f12f6 0x34606889888133 0x25bc076c0a90131 0x7400580410ba6) (w 0x106068804900e6 0x2cd468a85d319f9 0x10419d82370086 0x7401a86110caa))))) (q (q (q (q (w 0x106068804900e6 0x246c458810b0675 0x10606880410b6e 0xcea068c3190271) (w 0x2240ea80998132 0x184432388b105f6 0x207406889950caa 0x1043e583351022)) (q (w 0x7401a800b0232 0x3b2020c04900e6 0x4cc4fa40d1803a 0xcec11b804303aa) (w 0x1f3c421882701a2 0x2c01a80411026 0x1060248073003a 0x3463e1810702b9))) (q (q (w 0x5ac394898f154d 0x25c43e18ca101a2 0x8fc3e240ed81c2 0x167400187310ba6) (w 0x2dc6b1839d01da 0x1044758d3f12e2 0x12401a8073003a 0x13dc269810e806b)) (q (w 0x1f6c48a8b5d0702 0x1ce26689888083 0x840e685310b0d 0x240c18a831301ce) (w 0x17bc31c8655132a 0xa9427586170c22 0x2ce40914021846e 0x11e40b68557067a)))) (q (q (q (w 0x1b44fd8d71111a 0x2404084430816 0xbc38081a111ee 0x61448e8d410112) (w 0x215c20f833b0042 0x10403988690f0e 0x4640058049006a 0x166c51980088043)) (q (w 0x12400584d30042 0x1abc3804021806a 0x240a036c1a507d2 0xcec4fe823701ce) (w 0x265418a831300da 0x185c30886390caa 0x1e1c43482a509d6 0xec0fc83a280db))) (q (q (w 0x23c004833b13f6 0x2240178007136e 0x215c0368185123a 0x10403988690f0e) (w 0x4640058049006a 0x43c00440078042 0x1cc01080070b36 0x2452003c0350092)) (q (w 0xc641234021899a 0x22404789fc8077 0x22c4020c2fb005e 0x195430886471236) (w 0x1b6070803b132a 0x1b42cd84cd0011 0x1c00e802100e6 0x28401a80490016)))))) (q (q (q (q (q (w 0x2492003c0350092 0x572010cd3f021a 0x263c01784f30896 0x13dc2698021136e) (w 0x24946b188db16ba 0xd4024800b1a7e 0x745f24007800e 0xa942318d310fe2)) (q (w 0x1f944d287c70fd2 0x2c00387f30092 0x1fc429180fc8043 0x118c1528a3309a6) (w 0x1f1c3f480491aaa 0x8400580070fee 0x2622003c007134a 0x245a010c007001e))) (q (q (w 0x50c01ac00f003a 0x10ac14385bc80db 0x1aac4ea85f30da6 0xcec14b84cb0c9e) (w 0x14cc4978a090906 0x174c1ce888d0632 0x166c48b891510fe 0x50c00780091022)) (q (w 0x8403680e1054a 0x8600380490016 0x209a036c09b12f5 0x86003800f0042) (w 0x2492039c00f1249 0x86003800f0042 0x1c0a180490069 0x2060a180ce806b)))) (q (q (q (w 0x8dc080408f800e 0x174c017833b12de 0x21fc02c86d701c2 0x1344c4882701d2) (w 0x3c004812f0b36 0x23c0308035027e 0x1c01080490036 0x3c49281190016)) (q (w 0x3c00488cf000e 0xabc5ab4007800e 0x12d2005c59710fa 0x223416381cd0496) (w 0x6942e88d5f0446 0xc6c1cb402184aa 0xf6416985ed006b 0xa040ac8cae8093))) (q (q (w 0x12439486190396 0x8b44468b3100a6 0x1a3417a85d10462 0x185c30886390caa) (w 0xcec3c38869054a 0x6745bf89aa80b3 0xe5a047c2d705a6 0x197434883d90486)) (q (w 0x524314808f1662 0xc6404581930402 0xc741d3826c811f 0xb8404280110196) (w 0x14c0ac8caf108e 0x23c39481cb02da 0x48404485d1111a 0x35c06e874b00b2))))) (q (q (q (q (w 0xa94275811901a6 0xcec3c3886910fa 0x462cb87970042 0x9a402cc0490c31) (w 0x2cc417c8231045a 0x17444468319166a 0x18444b186550d1a 0xa94008811f0c26)) (q (w 0xcec3c3886910fa 0x10c2cb87970042 0x1f7c42b80210676 0x1c2cb879710fa) (w 0x21f408b80330016 0x4614b833a8017 0x17d2005c00b1ac1 0x216003802189a6))) (q (q (w 0x1c20e89250016 0x18fc1bd408f8016 0x134c53e840b1aaa 0x2c4ac85dd000e) (w 0x1ac44e240a1811e 0x245c0d080890146 0x107c19d8043046e 0x23c4d3885310ae)) (q (w 0x2e82047c00b0142 0x1c425540a181a6 0x2044038c4d30342 0x2e005808f000e) (w 0x19c2047cb610f2d 0x6944bd894b00ea 0x2c047800680eb 0x2e003800b0386)))) (q (q (q (w 0x1c00582d90eca 0xe9c15686f28017 0x2de3798006811f 0xcec32a80430cb1) (w 0x10bc18c8653132a 0x11d4238888d01a6 0x221405b845f0ba6 0x208c3ef808f0bae)) (q (w 0x1e5c2cb80070016 0x2de042808f8066 0x134c05b81db1249 0xe12047c007011e) (w 0x23c1d48b6316be 0x1d94005c0070016 0x2e00589a5010a 0x17400540818102))) (q (q (w 0x20401e8630810b 0x214003800b026a 0x2e005800f087e 0x159400989fd0e81) (w 0x22343a5864301ae 0x4e08c85970f2e 0x2c1ee85d10212 0x206019812b08f2)) (q (w 0x2c26c8b030f2d 0x8cc222833a810b 0x215c43f888d06fe 0x165c3cb805510d2) (w 0x21401983f909b2 0x1c04084a105be 0x20608c80c70016 0x165c0098d8510ad))))))) (q (q (q (q (q (q (w 0x2c1ee85d10212 0x1e5c1fe8b328027 0xcc00380810026 0x32040208a6e8027) (w 0x265432a86110c8e 0x1063ef80d7062e 0x29ba009c0130255 0x123c32982090112)) (q (w 0x4a040c31901ae 0x1e5a009c76500ba 0x216019800702a2 0x2d4413640138026) (w 0x16fc204815e811f 0x1b7431185ab0556 0xf6411681f10d2a 0x27f402189f507b6))) (q (q (w 0xc64623805b0676 0x21a427585d1111a 0x208c15288570fbe 0x32044b2803e816f) (w 0x31e3ef80d7062e 0x32e411805b1889 0xb7c1fb877904a1 0x14c41cd855d0a16)) (q (w 0x7c43558c670a42 0x1343a5822b045a 0x10c4ab80c713ea 0xc64065833b13fa) (w 0x1f7c43485d1111a 0x208c152887f10ae 0x143c26580b70846 0x1c00580130232)))) (q (q (q (w 0xda40b8818a819f 0x376213843b097e 0xa0409180530a79 0xe5c39485ed02da) (w 0xf641ed80dd00ca 0x8b411881f10d2a 0x13406389f50e96 0xcec4fe89570086)) (q (w 0x174444680cb0632 0x1f7c3c388690232 0x2a342118823054a 0x143c00980b7019e) (w 0x226c00588570232 0xf4c5038bca80cb 0x31c01f802f0c96 0x1f7c3a580d7062e))) (q (q (w 0x1d2c04089fd10fe 0xfe3ef878710d2 0x100413e806d08d1 0x27c2036cd5f18b2) (w 0x66c290802f0d4a 0x2d7c27d839b07aa 0x1b9a040c37d0a16 0x223401f808105be)) (q (w 0x54443f87df0ba2 0x1b419d89fd0996 0x177201fc00b000e 0x2062008389179e) (w 0x223405bc4a10dcd 0x1d2c040833b0466 0x17d401f88850082 0x21a4009800700ca))))) (q (q (q (q (w 0x215c3ef81190a1e 0x1f0a01fc00b10fe 0x19644d803f017e 0x35c07c808f0e51) (w 0xada040cb5d0872 0x130422c86950cbe 0x31e21c847905be 0x2063e180811249)) (q (w 0xf0406981070239 0x2dc4468319018e 0x2d741fd8a730112 0x2043a587c3124a) (w 0x1f7c42b803f00ca 0x1c00981190a1e 0x1960098102807f 0x355202dc05b0675))) (q (q (w 0x20601f806580ca 0x249205bc59d0009 0x4c00380b70102 0x22009c081007e) (w 0x2dc492403f861a 0x4c03287f68103 0x27d2009c013134a 0x27f402182370076)) (q (w 0x175c44282970676 0x13642cb887d0fbe 0x1962eb80128077 0x4a05bc5d30025) (w 0xee3b2800b0076 0x1244249845f06f5 0xb2c49c82c0818f 0xf04054827d01aa)))) (q (q (q (w 0x1d2a065c0c707ee 0x24542cd8041007a 0x19405b80cb0012 0x1c01d80130016) (w 0x32e2e980ca816f 0xec05b87f71aaa 0xee009800b000e 0xf400d40b780ba)) (q (w 0x1c009803b016e 0x216042803b8232 0x166c48a80411b15 0x2c24b80418012) (w 0x1c01d81510026 0x1b9c02040b780ca 0x21403280b702a2 0x233c003800b0076))) (q (q (w 0x1c01d81510012 0x2c01e83748017 0x2e0098007010a 0x263c25b403b8066) (w 0x34408e80890ab2 0x1406383c101a6 0x4c4928d630102 0x1e003803b0016)) (q (w 0x2692009c457096d 0x22b2003c00b000e 0x14492403b86de 0x2d74063803a807b) (w 0x2c03980068083 0x2e2408baa800f 0x2442032c00710ed 0x38426d4085800e)))))) (q (q (q (q (q (w 0x22404a803e816f 0x223416e889e807f 0x174c4274095800e 0x2c1a063c59910ea) (w 0x1c06340cf84e2 0x1c44f80950ba2 0x25600380950d66 0x195c59882c7111d)) (q (w 0x21242eb885709da 0x9040c140c78632 0x10ac59a8283047a 0x184c30889630caa) (w 0x44a068c8311162 0x221406bc0d10112 0x21a400382a5018e 0xf2c3ef8849012a))) (q (q (w 0x79c59a40dd80ca 0x195421582fb1662 0xc64309861112c6 0x10e435f40e781c2) (w 0x215c276868f0a92 0x31c3ef40ed9092 0xf4c1d28340818f 0x47c01780ed01f3)) (q (w 0x2214068808901ce 0x19406e8823018e 0x38444f82a510d2 0x2543ef83191092) (w 0x31e00388c5000e 0x37648880e11b29 0x38618c852d11c1 0x24442eb80ed9b2a)))) (q (q (q (w 0x166442d80d681fb 0x166442082a5119a 0x31c1e5891101fa 0x35e0038065012a) (w 0x39c08f802f01f1 0x375c42d80d10112 0x365415288cd0b32 0x35c48880fd01da)) (q (w 0x31c04a800701ba 0x2314003889f00ca 0x2ba430940c7800e 0xc6441888b10b62) (w 0x1a1c08a85e081a3 0x34404487730b86 0x16e42eb88cd0a66 0x3462cc88410632))) (q (q (w 0x38406881771bad 0x21c416885991082 0x1c04280b709aa 0x231403280c7012a) (w 0x2de003889f000e 0x16f2063c0d30695 0x2312068c4e109be 0x2dc0328007018e)) (q (w 0x6cc0f68058818f 0x1a3417c8b350506 0x184c30889630caa 0xc6408e866d05ee) (w 0x2e9a06bc78710d2 0xa941e580d70112 0x160458d40d787f6 0x12dc06a84790872))))) (q (q (q (q (w 0x1354054820311be 0xc6406b88230bea 0x11e42df40d787f6 0x15ec26a858106ce) (w 0x1b5417c82670956 0x2e9a06ec3fb12c6 0xec41140e18796 0x22425b845f01c2)) (q (w 0x215c06e8613023a 0xee1fd831901ae 0xb6c04480130539 0x195c3098b31023a) (w 0x1664172884f01ba 0x31c462803b0632 0x2540328007010a 0x4e003889f016e))) (q (q (w 0x1a34233856d0a91 0x11fc30986111366 0x1c00989188077 0x3c00388c48027) (w 0x3c46240078026 0x141c44981988027 0x12142b2866a80cb 0x2fc38440858d16)) (q (w 0x2562ed80171526 0x2de23f85d51aad 0x5c3da85d91241 0xca04ac5db012a) (w 0x5c49240c7802e 0x3761ff8a7281af 0x31c04a808901ae 0x5c05b84c081c3)))) (q (q (q (w 0x16b405bcb5d0872 0x1ecc45886110d1a 0x2540708925000a 0x38600b87a9018e) (w 0x26dc34a802f00fd 0x2a1c1e084790982 0x29cc0448b5d0872 0x104549807f87f6)) (q (w 0x39e063809501ae 0x17cc19d82fd1161 0x23f434a82050c36 0x221469f84bd016e) (w 0x28cc26988eb0b3a 0x38405f85ad002e 0x25406380e701ae 0x5c03980171ac6))) (q (q (w 0x960128850812b 0x25600b8095113d 0x25400b829f0162 0x10e45ae88a8812b) (w 0x2b4c42440b78686 0xcea05fc7df111a 0x78c19d40c7833e 0x386111833a81af)) (q (w 0xcea073c24f0675 0x11419d40ed834a 0x14e1078052808b 0x1b42025c04b0675) (w 0x83c5db40f9841e 0x406611833a81fb 0xcea083cb8f0675 0x268419d410b8cce)))))))) (q (q (q (q (q (q (q (w 0x43e58e833a821b 0xcea08ac6a10675 0x33bc19d411798fa 0x476107835a8233) (w 0xf92091c20f1479 0x2bcc19d4131841e 0x4d610786968267 0xcea09cc3af0675)) (q (w 0x29a419d413d876a 0x50615a833a827f 0x81a0a1c5bb0675 0x6e419d4145841e) (w 0x53e66d833a8293 0xcea0adc3ed0675 0xa419d415d8f4e 0x57e3bb833a8053))) (q (q (w 0xcea0b0c20f03a5 0x1f5c19d416b8eba 0x5e63c9833a82e3 0xcea0bdc3890675) (w 0x103c19d41818672 0x17e02f833a8307 0xcea0c2c20f07dd 0x83c2634087810e)) (q (w 0x65e282833a8317 0xd920cfc3630675 0x58c19d41a5841e 0x69e673833a82c7) (w 0xcea0d4c20f0985 0x3ec19d406580ca 0x1d603a833a81f7 0xcea036c06d0675)))) (q (q (q (w 0x107c19d41af8dae 0x6d600780088367 0x2120dcc485125d 0x14e40a640858ac6) (w 0x5340b58154837b 0x5ae0dd8198829b 0x27ba0ddc0f30219 0x54a0e0c095000e)) (q (w 0x116022812f037a 0x2c20a9c095000d 0x2352058c095000e 0x22e20dec095000e) (w 0x6f414581c399f2 0x2c414541c78162 0x25400382b28393 0x1460528050839f))) (q (q (w 0x71c0e7804b0392 0x1364008803283a7 0x31ca0e9c1c703a6 0x26320d9c1b30516) (w 0x71c0e98753099a 0x7760588095000e 0x3b421641df8392 0x6cc0ee804b03be)) (q (w 0x25400381c703a6 0x2940dd41b38162 0x71e025842c8377 0x257a022c0451aa5) (w 0x3dc0ba806505c2 0x11609780451256 0x15c02281af1255 0xa7a022c0950162))))) (q (q (q (q (w 0x2312032c0b102a6 0x19443b81bd043e 0x254003898c82a7 0x54c0d980af035f) (w 0x146025805083a7 0x74e032815303a6 0x8ac39381750c91 0x1dc4353831902e6)) (q (w 0x1dbc3aa876b0ba6 0x3b40d98095000e 0x74c0a9806508c6 0x19407681d3038e) (w 0x3c0d7417582a6 0x3b40e981c702ea 0x2c40a9817500ae 0x1dbc172806482eb))) (q (q (w 0x1c54c8095000e 0x14720d7c175012a 0x31c09c41b382ee 0x43c03b88ed0526) (w 0x43602580a5021a 0x5d408681bb0365 0x19443b81af0096 0x12c43380748097)) (q (w 0x175c236407580ca 0x260c3b8831913ba 0x118c3aa81c100ea 0x5d42e88095000e) (w 0x19402880650096 0x2f043cb40518096 0x194076805109b2 0x43463940518096)))) (q (q (q (w 0xcac2a48a9880eb 0x1d7c13e81c50136 0x197434885d10ee2 0x118c3aa87711662) (w 0x1334004895f058e 0x1c03a85d100da 0x1940ba8051012a 0x1c03a81c70096)) (q (w 0x12c02880ed012a 0x112028c06502ea 0x5d402580fb0bae 0x6f2022c051025e) (w 0x5dc4c6404b8392 0x73c3a9876f0b2e 0x1460588095000e 0x1b1a036c00f1319))) (q (q (w 0x25426985dd0ae6 0x23ea03ac1530a2a 0x1e5c42b89b7008e 0x54c03a80550b2e) (w 0xa2c028407580a2 0x13d44a540fb8162 0x2940798a450ce2 0x1440a980450262)) (q (w 0xbc4015808281e7 0x30c132817d1462 0x1dc0d18127168e 0x29cc0d5894b157a) (w 0x2541c08b5d0156 0x3cc02881530ba2 0x20e06c81528057 0x3ec041802b0f2d)))))) (q (q (q (q (q (w 0x2ec4397402b80ea 0x10dc55e83f500ee 0x2d740558a331606 0xac26c87970702) (w 0x1d602880fb02a6 0x174420088891179 0x1361f4804c8107 0x68c23440c39502)) (q (w 0x9f432d840111da 0x22140bb80a50186 0x2dc04f80c281b3 0x242cd888509d6) (w 0x3ec03a8177122e 0x30e0a980510056 0x362c0728b490099 0x36441380c316f6))) (q (q (w 0x262448b8885046e 0x166c02280950fee 0x3ec03a81770012 0x136015815300a2) (w 0x7bc6a389610259 0x13ac0228425016e 0x2de2cd805102a6 0x152447480c50d29)) (q (w 0x25bc4138319016e 0x34ec02685d10106 0x26242cd88690fee 0x1d40bb8009122e) (w 0x2c404a802b01f6 0x72015c051008a 0x59c004404d8352 0x1440a985970b36)))) (q (q (q (w 0x2bc3cb804c80eb 0x1360158153008a 0x195401789d51999 0xc642998b3513ea) (w 0x8dc2e9817712de 0x175c43f88850032 0x1f0c3fb804d1a76 0x25401580750fbe)) (q (w 0x660a980450162 0x25417181ef0249 0x72015c0b100ae 0x1e44394404580ba) (w 0x1d2c0a58147008e 0x25464a80750fee 0x6402b812f00a2 0xa4426040198162))) (q (q (w 0x640038bf0808f 0xf7c43e404d812a 0x64058892080a3 0x2be04f815c80eb) (w 0x1f2a028c01900a1 0x2e8205bc0190536 0x1f2c50080b704ea 0x30e2061c019012a)) (q (w 0x1ec02640c586ba 0x33e2028cd6100a2 0x14403a807b82c6 0x642be40d9809a) (w 0x25400c8bde81e7 0x9d4050830c81f7 0x2dc61c835d0186 0x8dc00c80950f96))))) (q (q (q (q (w 0x3ec03a80ab0342 0x3cc028804d01b2 0x64408407587be 0x1ea03ac07507be) (w 0x2c403a87bf00a2 0x1d4466407b809a 0x2c06287468143 0x211443d8d4f073a)) (q (w 0x1efc05585270342 0x1f6c04a87f30162 0x28448a8019103e 0x1ec026807500a2) (w 0x13203dc8b900eb 0x2c403a87b502c6 0x2e8a050c07b00a2 0x30e41ae873f0252))) (q (q (w 0x149c0d0885103aa 0x245c42982370156 0x2543f5807b0142 0x1d405887b50fa2) (w 0x13600c804d00a2 0x8dc59a86a30c19 0x191c29a82bc80a3 0x238c32a82c70336)) (q (w 0x75411b8d27030e 0x1ee00c8bdc80eb 0x141fd80ab174d 0x21dc46280190162) (w 0x7f446240a1837a 0x6f443b804b016f 0x3160b48c888097 0x45205bc877016d)))) (q (q (q (w 0x740df40a5814a 0x3661ae80c50fd2 0x59465340f39452 0x134010801c81f7) (w 0x2a404c40218096 0x26343a9859718ea 0x1c02680b10ede 0x32204cc04b012a)) (q (w 0x2ec055831702ae 0x165c3cb87df0e96 0x26412f804b08c6 0x12c0e48163009a) (w 0x1446d340998132 0x31d40658ceb0ebe 0x1d543ab875b0b2e 0x1dbc4c687530ed6))) (q (q (w 0x12c02680190162 0x32604c8095000e 0x1ecc68680db1741 0x1cc40028225062e) (w 0xc0198925046e 0x2c404a87ab0f52 0x1f943b280f2821b 0x43400c80950f8e)) (q (w 0x13402580990192 0xd7405f874a81e7 0xf8c5ab40bf818a 0x191c4ae86d5017e) (w 0x223459a86550cae 0x6443e8237021a 0x2fe2e985970fbe 0x9f41ff8189086d))))))) (q (q (q (q (q (q (w 0x2ac03d8169021f 0x43203dc10d1312 0x32407980bf0042 0x86026804b0132) (w 0x43e0b480ab021d 0x21fc02885d312dd 0x2440888270b36 0x43400c80c5021e)) (q (w 0x32407980bf00f6 0x84026804b0132 0x66c51782f880a3 0xe432a89ab0c8e) (w 0x210c18b8bb901b6 0x238a01cc7450df6 0x75411b807502fe 0x1d418b8cc880eb))) (q (q (w 0x8dc05880c30072 0x6429380ab034a 0x144641804b09d6 0x3cc05f807b0042) (w 0x12c0268019021a 0x13403080c90132 0x254003806d0043 0x12e00980208073)) (q (w 0x2bc09e80e502a9 0x174010404d825e 0x166c060810880a3 0x27c431a896305f6) (w 0x1441d6802503aa 0x34c01785cb0336 0x1340aa8ca90f22 0xd740da80950056)))) (q (q (q (w 0x15c01c804b025e 0x112012c0b10042 0xe40258025018a 0xae058802100ae) (w 0x8dc67a819b0b95 0xbc163834d0212 0x2543c880fb0ba6 0x294062812f06ba)) (q (w 0x8402b8039004a 0x11601580190162 0x2543e380d90fc9 0x582026c0a50032) (w 0x20444b78157198e 0x37942e981090b36 0x144022804d1b7a 0x9406280a50056))) (q (q (w 0x3c00c809506ba 0x15c0258039036a 0x332012c0b10042 0x3c641402b8b36) (w 0x245401280210032 0x1744010c021001e 0x2540038ce2804b 0x11e4373846c8073)) (q (w 0x1dbc3b88319048a 0x1c3b087570eaa 0x175c01c8025012a 0x165c02d40398042) (w 0x1dbc62f80210032 0x643ad80b10ea6 0x2a6404a8007037a 0x11604a80070042))))) (q (q (q (q (w 0x12e069830d1a41 0xb5426085ed0601 0x19541ed834f0b6a 0x191c11682310d22) (w 0x12c17d8ba10c9a 0x28c0ea85d70ec2 0x842cb898d19d6 0x1d3c05887530ede)) (q (w 0xc5c00c875b0ec6 0x1c3aa87570e5a 0x11e4110404b812a 0x34c69083c10196) (w 0x1a4467581d505f6 0x165c4c68c750c8e 0x1f4c34986550cba 0xc5c02281bd0096))) (q (q (w 0x1d4c3b780390e5a 0x1c3ab87550162 0x1c0368019012a 0xf6401a4007812a) (w 0x21dc05d8796806b 0x2145b64039800e 0x165c3ef88490e96 0x1941ae80390042)) (q (w 0xf845ab4039800e 0x358401c801910fa 0x1160ea89568073 0xe601085d70071) (w 0x1c0588c9500ad 0x2540a6404b825e 0x303a025c04b000e 0x1a026c019012a)))) (q (q (q (w 0x166437c405186ba 0x16e00c8dd7188a 0x166443c8d971081 0x231400a805a80db) (w 0xf6c0d64015800e 0x1a441dc83d90a92 0x21240ab87730d0e 0x1b4434888d0e96)) (q (w 0x22e400a869d004a 0x246448888c50156 0x6404a80a11bae 0x175c00380650072) (w 0x20c01040158042 0x196a012c0070072 0x19202dc0070072 0x18844084025804a))) (q (q (w 0xe40b1406d922e 0x194003801500eb 0x194028804c80f7 0x20e05581a0809b) (w 0x2f2036c01900d9 0x1f2c41188250632 0x1144bb40858032 0x322c18c85e517aa)) (q (w 0x11600c80851802 0x216437b8df910a1 0x20c02287d1102a 0x14403d804d00da) (w 0x5401c85d10032 0x9400380650042 0x13603a8006808b 0x166c3f880830011)))))) (q (q (q (q (q (w 0x1f943fb87e9020a 0x1c00c80950f8e 0x304c280406d8072 0x134c02d80830e1e) (w 0xe42e88019012a 0x1f8202dc0070042 0x2a03ac7df048a 0x1d34425858f19fa)) (q (w 0x21240ab81608017 0x21403a800b048a 0x134036805b0d06 0x94022810913a6) (w 0x6404a80650ba2 0x842eb8021002a 0x254028802a8017 0x2c0588057036a))) (q (q (w 0x2f9c2cd8160802b 0xeb4341810913a6 0x32a406981230ba2 0x12c00a81550732) (w 0x4bc0108019012a 0xe40038025036a 0x175c058800b00ae 0x2e17980078042)) (q (w 0x14bc1d485d517c1 0x1c06b84d70302 0x1c07a8178802b 0x23bc2ee4015802a) (w 0x21dc391815f04f6 0x35c00a8347113e 0x4dc0144015800e 0x1a00cc0071736)))) (q (q (q (w 0xcb40034021865e 0xa60f08006804b 0x1a015c0d7000d 0x3d4003403984fe) (w 0x12e0778006808b 0x1a026c0f1000d 0xc1c003405181d6 0x16e184800680af)) (q (w 0x38a032c30f000d 0x13c003406d8016 0x1d613c8006809f 0x1a03dc331000d) (w 0x17ac00340838606 0x2565368006810b 0x1a04cc0f9000d 0x189400340a18c3a))) (q (q (w 0x2ae59b8006814b 0x1a057c107000d 0x42c00340b18e0a 0x2f64f180068177) (w 0x1a05fc715000d 0x1c7c00340c18db6 0x31639180068187 0x1a064c743000d)) (q (w 0x1e3400340cb8e92 0x35e38e8006819b 0x1a06cc79b000d 0x1ab400340db8232) (w 0x396106800681c7 0x1a075c11d000d 0x4cc00340ef9a66 0x3ce20b800681e3))))) (q (q (q (q (w 0x1a07ac8af000d 0x19f400340f9826a 0x41645f800681f7 0x1a083c13f000d) (w 0x50c00341098282 0x43646b80068217 0x1a087c145000d 0x2c011402d805a)) (q (w 0x8e4be80068017 0x1a00fc01f000d 0x56c00341158666 0x47620380068233) (w 0x1a033c067000d 0xbfc0034123872a 0x49e31d8006824b 0x1a094c1ff000d))) (q (q (w 0x1694003412d82be 0x4c61938006825f 0x1a099c7ef000d 0x215400341358302) (w 0x4e61268006826f 0x1a09ec183000d 0x614003405f80be 0x21e0438006827f)) (q (w 0x1a035c06b000d 0xeac0034141833e 0x4ee09d80068287 0x1a07fc0ff000d) (w 0x2534003414584ba 0x21fc6e4888c800f 0x13540ed86b4828f 0x7a00ac9ff002a)))) (q (q (q (w 0x22e4084887707be 0x4740774015802a 0x35c2c840fb81f6 0x135443b85d104fa) (w 0x11444f80150282 0x208c0fb887e802b 0x2cbc0cb40d7828e 0xafc06682991272)) (q (w 0x4542ee806f00ee 0x4b406283cb015e 0x21dc00f827d020a 0x227c00b80150056) (w 0x135443b8136802b 0x66200ac89f002a 0x15e2012c02500f6 0x175c09a407b95c6))) (q (q (w 0x1f1452087ae819b 0x1ecc00187bd0e62 0x44e03781128213 0xaea03dc07b00ad) (w 0x1bc0cc80c70202 0x33401580570042 0x1d407880570416 0xf2c00f84d70216)) (q (w 0x56015889f002a 0x114010c0f1113d 0x135c08988c480af 0x8400a8057015e) (w 0x227c02780fa802b 0x21dc0824021918a 0x3672010c89f0042 0x1ea00ac021002a))))))))) (q (q (q (q (q (q (q (w 0x165c02f40218cc6 0xffc364825a80af 0x45c4928b5d179a 0x4e408385d5025e) (w 0x15ec1ff892480f7 0x16c03d85dd0b8e 0x11440fd407b802a 0x174c4928b5d07fe)) (q (w 0x54019805b00f6 0x1c24549407b809e 0x120453540af8bb6 0x23ac4b888f51a7e) (w 0xfac2658925134e 0x171c318857b0af2 0x16c08385dd000e 0x73403d8033015e))) (q (q (w 0x162c3c386c0800f 0x16f42ce82c90906 0xd4408480d11426 0x197c34386d3069e) (w 0x147c35586a913aa 0x23d42998d3f073a 0x35bc6ab88eb12e2 0x1c2e98925134a)) (q (w 0x16c18881071322 0x73403d8033015e 0xe2003c06500e6 0xd52003c0070066) (w 0x1fe439a87eb0d1a 0x1ee5b7811b0c22 0x2be15083ff0af5 0x2b8c1b884210ab9)))) (q (q (q (w 0x143407383ff0af6 0x542e880af0332 0xcc02d804f000e 0xcc01c89250056) (w 0x2492003c0330142 0x16e00a8007150e 0x25fc3da83231121 0x2863e287b30f56)) (q (w 0x174c02d80b301fd 0x34fa057c9250066 0x355c47589710766 0x229c31884cb1322) (w 0x20c07f804501e6 0xcc02d802b000e 0x1a059c925015e 0x20c07940c7808a))) (q (q (w 0x269a066c033000e 0x23ac4b88d3f14ca 0x29c0b8802f1322 0x13d449c8461031e) (w 0x10cc21b84190d92 0x1dc03480b11456 0x3340378631114e 0x16c01580070106)) (q (w 0x2cc2e885d70bb2 0x1a606380150066 0x2492041c47f0a21 0x64549406980d2) (w 0x6600d86310bb6 0x69c098802d0331 0xc8c0dc402d802a 0x23ac4b88d3f134a))))) (q (q (q (q (w 0x18c40578d6f1aae 0x1c0698051008a 0x540358069005a 0x28202dc03300b6) (w 0x26442c0800900f6 0xc4427a857b086e 0xe403780770c62 0x294017805f114e)) (q (w 0x11407086e300a2 0x16c2e885d7005a 0x1c0348033002a 0x9dc04a80b8805b) (w 0x52401680270332 0x1a4019801500b6 0x14400c402d800e 0x1e0038033005a))) (q (q (w 0x4426c80570175 0x6600a800701da 0xe0c1b680931015 0x43405e8199024a) (w 0x7c1e580c9010a 0x3b413e84b5009e 0x9f4016c13d02f6 0x5400380110032)) (q (w 0x4cc2d780c08023 0x136454684f90332 0x44076802b009e 0x156a00cc015000e) (w 0x464013814f01b6 0x44076801901c2 0x2fa00cc015000e 0x6413e895f005a)))) (q (q (q (w 0x5400380110ba2 0x1c0438796800f 0x1c04381908023 0x6400881628033) (w 0x21f2003c015000e 0x18c10c40118086 0x68c0148198802b 0xafc1628065017a)) (q (w 0xcc00b87648033 0x2ac0db80ee804f 0x444b4402b8152 0x184077819b058e) (w 0x1c01380a90156 0x338c3cb80330256 0x8c402480308023 0x1a34013c035045a))) (q (q (w 0x75c10c402d8caa 0x22c3168193033a 0x189c0ce80148063 0x2c4a00ac23116b6) (w 0x1a5432f801505a6 0x22c1188031006a 0x10c01686111052 0xca200ac02d1196)) (q (w 0x186452d403187b6 0x3946c2874b051a 0x72c0518123195e 0x8c40168b570e52) (w 0x1e5c152822d046a 0x21a43c380170eca 0x1b542e88597111a 0xd630886550c26)))))) (q (q (q (q (q (w 0xa2419081b100b1 0xd4c1a88217008b 0x18e432a868d006a 0x1d9415286170c22) (w 0x22344348787002e 0x6201ac5d10b2e 0x47c04480d300ea 0x1c02180351052)) (q (w 0x212200cc59710ae 0x12e41cd839d063a 0x10e43a5843506ee 0x17b430c839714b6) (w 0x1a3432a88690f0e 0xd602181210c22 0x32bc6c2805302b1 0x215c01a8281051a))) (q (q (w 0x195430986d5111a 0x1c02181210c22 0x43c42440358e52 0x34c01dc03b009f) (w 0x2d5c39480a3006a 0x8b411a8231002a 0x5c3b284eb054a 0x223442b88690f0e)) (q (w 0x2a342cb887f0ba2 0x4400c84d91606 0x10c09080330f2e 0x1144e24035800e) (w 0x1a3401a8d2f1292 0x10c15281210c22 0x1e1c00b8765000e 0x165c446885710d2)))) (q (q (q (w 0xd601980110ba2 0x11623f848f00d9 0x1bc433984390105 0x146021839d070e) (w 0x40068045009e 0x2dfc2ff8607012e 0x223427580150112 0xa9443f88690f0e)) (q (w 0x8c05a4001800e 0x14641c3400d88f2 0xfac1bb82190ade 0xb0c21984350336) (w 0x10e431e86730d7a 0x1b7436982c70506 0x342df89dd1636 0x10c0008585063e))) (q (q (w 0x21fc4468857000e 0xec08f40018112 0x215c00380430002 0xd40158089111a) (w 0x16843cb87650032 0x442e880170b2e 0x175c00380430066 0x338c43b887d0022)) (q (w 0x1d9411b802a8003 0x5c00380550f2e 0x26dc3cb400d8066 0x36000800d005e) (w 0x21da008c07501f1 0x1524446400d801a 0xbc200cc8571092 0x249c0778a87017a))))) (q (q (q (q (w 0x2d745a3826d00ea 0x8e00b87970702 0xdc423283eb1591 0x257447286b70736) (w 0x174400c80b50d1a 0x10e426c8b030702 0x165c424879716ba 0x8c3cb81510bae)) (q (w 0x21dc000800d0066 0x3600b83f08003 0x1a000c05d0001 0x3ec3cb4023821e) (w 0x4403a80650052 0x40268033000e 0x227c26981268003 0x4e2008c9250002))) (q (q (w 0x412015c00109a6 0x18ac2a881cd01a6 0x400f8bef0086 0x5ba017c007046e) (w 0x1f4c07581450086 0x1c11b802f058e 0x2f844668001003e 0x34c033402f81ee)) (q (w 0x1c414811f0112 0x1c0218001003e 0xba019c001003e 0x442e8802b0ba6) (w 0x1c3401387c4805f 0xb2013c7b70f6a 0xf1c06f872110b6 0x1a3403c80270b4e)))) (q (q (q (w 0x185c30886390caa 0x9e02189c51052 0x1f140018a5b0e61 0x1cc46708654806b) (w 0x198c57181448077 0x9f426980c3017e 0x4448c80458002 0x7340a1404f805e)) (q (w 0x6340cd83450432 0x2640648145031e 0x212029c0070002 0x73410c819b0182) (w 0xb1c1a78311018a 0x184431c865500a6 0x7c02180330c2e 0x15602280070002))) (q (q (w 0x15402bc04511a9 0xbc00880f7009e 0x240c07f88c480ab 0x18e432a8053058e) (w 0x10c01986170c22 0x15c000801f000e 0x175c0178045009e 0x114009801100aa)) (q (w 0x2fd2009c02f0022 0x407f80070c66 0x3dc49285d112e2 0x184449f402f934a) (w 0x21a43948787005a 0x13e021859d0562 0x1ecc226878b0a91 0x1c3400287c3002a))))))) (q (q (q (q (q (q (w 0x355c02787750f6e 0x427989a711d6 0x4c4b884eb000e 0x13e01789a501ee) (w 0x1a3416b81d10091 0x5430889c506f2 0x1ebc38687b50242 0x16a43ba87b70f62)) (q (w 0x2404888390ad6 0x4c275802f009e 0x564d280f7000e 0x9a024c5d101fd) (w 0x34ba013c2cd011a 0x12e430884ef005a 0xfac5c5402d9052 0xddc21c8437009f))) (q (q (w 0xb404480510de2 0x1eec3a8847f073a 0x9c3ba87b7000a 0x206c1e380df0e42) (w 0x1a0400080070086 0x269407b8013005e 0x264400a86b5002a 0x3fa013c5d3002b)) (q (w 0x400386330bae 0x1ecc4f68730805b 0x1ef43e280050006 0x40038043005a) (w 0x4c01389a512e2 0x26440398925002a 0x7c5f78b98800b 0xb1c0cd80c8802b)))) (q (q (q (w 0x1c11b8903042e 0x402440278002 0xb42e88914805b 0x195429d8027005b) (w 0x10c30b86110c72 0x1400f80070066 0x12017c0f70002 0x560178001002a)) (q (w 0x14a017c0010205 0x4c01784d50e1e 0x1c021801504fa 0x185c31c8001003e) (w 0xbe00280f70066 0x18c4413804b01f1 0xd0c48b8bf90a92 0xcc308868d005e))) (q (q (w 0x3dc13e80070026 0x400280150276 0x408188d4802b 0x560028015131a) (w 0x147c26581cd0041 0x31541ce85330c9e 0x174c09d80230fd2 0x400f827d0fe2)) (q (w 0xcc3098a11002a 0x1d5c0098005001e 0x18e432a80268043 0xcc02186170c22) (w 0x8e000801f000e 0xc4419180f50e59 0x14cc3b78173004f 0x8c3b485d30276))))) (q (q (q (q (w 0x175c07f8021046e 0x140008007001e 0x10fc009c0150026 0x8c2eb89148043) (w 0x6d42cd80e8805f 0x140098015005e 0x16009898d0042 0x4e002828b04a6)) (q (w 0x56009802b0385 0x86003804d01f1 0x4009827d000a 0x11405b4015802a) (w 0x413e8020805f 0x17440028021805e 0x842e98013002a 0x227a002c013000a))) (q (q (w 0xf2c00f80070316 0x3f2009c0050002 0x134c33183d706fa 0x41e5801f000e) (w 0x1ad200ac0010072 0x41e5801f0026 0x2692009c005002a 0x1b3a00ac3cb003e)) (q (w 0x1a44260847901c6 0x5448189a70cba 0xe0400380ff0836 0x7c2798b5d0872) (w 0x174c00080050796 0x7c44f40138026 0x4c00080050796 0xf2c00f89250ba2)))) (q (q (q (w 0x4e3ee8001000a 0x5600080150009 0x204020807f10ad 0x41e5801f124a) (w 0x8dc49689b68043 0x7c00a84f301fe 0x1400380010796 0x1adc2eb841a805f)) (q (w 0x2d74003818b005e 0x41e5801f124a 0xea017c0050042 0x11841db80350006) (w 0x29cc38583eb07e6 0x8469f802f0112 0x24946ab818b16ba 0x7c2798013000e))) (q (q (w 0x1400080150796 0x141e5801f1322 0xf2c00f889f0002 0x7c0398001000a) (w 0xe00080050796 0xc14581670329 0x400283cb003e 0x141e5801f113e)) (q (w 0x162ed80038002 0x176407f83df1525 0x5c49280030002 0xc00b89710006) (w 0x841e74005800a 0x176c0158017124a 0x5c4c88003000a 0xc00b889f0006)))))) (q (q (q (q (q (w 0x141458253000b 0x5c0398003002e 0x403840038006 0x2712002c89f124a) (w 0x1b12009c9c90552 0x24944d38d6f0316 0x5644f8001000e 0x7c1e5802317c1)) (q (w 0xac1478bf10002 0x400a801f0796 0x150441a800c802b 0x2fc66081290052) (w 0x14c16382e705c2 0x185c30886390caa 0xc00380330086 0x42e88045003e))) (q (q (w 0x11446a8011002a 0x3600a80110ba2 0xffc45240118ba6 0x227a00ac0010006) (w 0x340008005003a 0x82c41a8918800b 0x3304094802901b2 0xb1c17382e1017e)) (q (w 0x184431c865500a6 0xc01980430c2e 0x1140038001003e 0x14008804511aa) (w 0xa006c073000b 0x33c0b540118136 0xa40088085057e 0xc000827d0286)))) (q (q (q (w 0x4002801b001a 0x148c2c48012800b 0x35bc319823712e2 0x3600389a5124a) (w 0xc000809d01b9 0x2484009c9250023 0x1744006c00d0f6a 0x861c9803e803b)) (q (w 0x157423c8531008d 0x184c36a822f0782 0x296a014c6110d1a 0x36141918bf903e6) (w 0xa4069804b141e 0x184430586550d1a 0x1e1c4348d570c26 0x20a2014c22b0102))) (q (q (w 0xf641ed80290042 0x269c4b882b10086 0x3400e8007134a 0x23c5ae400d8002) (w 0xf44928003001a 0x1014018400d8002 0x1a34232801907b2 0x11fc30986111366)) (q (w 0x84c378401990d2 0x34c00c88290112 0x12cc115874b0e02 0xac41ce8a6507c2) (w 0xc05680070086 0x6623f859d0846 0x2741cd804f14e5 0x2d741c0843907a2))))) (q (q (q (q (w 0x355c23f801912e2 0x26944d388eb1a7e 0x34000800303b2 0x664928005003a) (w 0x34c0b6807d0221 0x1ebc1f084b30dd2 0x11fc00180070f62 0x1ecc00081d90022)) (q (w 0xc441918731124a 0x1f143d9847f048a 0x1eac3da87bd0f86 0x1400e800d0032) (w 0xf7c5cc400d913e 0x3600689908023 0x660008411003d 0x3400c80230059))) (q (q (w 0x7600084e88033 0x400f83cb021d 0x2c0044021800e 0x114c49c80d48013) (w 0xc0518cb700ce 0x209a005c00104fa 0x4ec010800b0012 0x400680050032)) (q (w 0x2e00e898c8013 0x460008011003d 0x4ec4c980270489 0x1d843b7800b0022) (w 0x400680090eae 0xb9c0654009800a 0x22005c0030002 0x115c00a4009806e)))) (q (q (q (w 0x3600489250006 0x3421f80231229 0x8c06988f08023 0x7407f80670866) (w 0x26cc00884570146 0x2400180330c26 0x3400f83cb000a 0x9408640118002)) (q (w 0x1a9410a40158096 0x24542cd823701ae 0x2c0e68015087e 0x6d400d85d30286) (w 0xf2c2eb8011001e 0x1c02180050012 0x2e000800d003e 0x2c2404284f5017d))) (q (q (w 0x115c0518cb70ba6 0x2634000827d0006 0x2e0058009001a 0x13542e9870f027d) (w 0x24006827d0016 0x160008007000a 0x134033400791e6 0x40028007013e)) (q (w 0xe2ec80018006 0xe00189af0001 0x400180170025 0x176c0008017113e) (w 0x2 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h40 h59 h69 h73 h95 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4085,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1109 82),(R u73 Z2109 73),Z3432⟩,⟨⟨(R u73 Z489 73),Z4161,(R u73 Z489 73),(R u73 Z489 73)⟩,Z1288,Z2333,Z3733⟩,⟨Z706,Z1479,Z2652,(R Z3916 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2965,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R u98 Z2163 98),Z3493⟩,⟨Z545,(R u82 Z1332 82),Z2365,Z3800⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨Z950,Z1874,(R u63 (R u59 Z3030 59) 63),Z4030⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,Z1200,Z2230,Z3560⟩,⟨Z607,(R Z1391 u123 123),(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z786,Z1549,Z2783,Z3954⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4144,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1227,(R Z2275 u124 124),Z3620⟩,⟨Z634,Z1423,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z808,(R u34 (R u1 Z1663 1) 34),(R u59 Z2914 59),Z3972⟩,⟨Z1058,(R u40 Z2020 40),Z3318,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4095,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3451⟩,⟨⟨Z512,(R Z4165 u124 124),Z512,Z512⟩,(R u18 Z1299 18),Z2342,Z3741⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),Z2671,Z3920⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1810 34) 40),Z2978,Z4017⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2186 59),Z3500⟩,⟨(R u73 Z554 73),(R u59 Z1350 59),Z2370,Z3808⟩,⟨(R (R Z774 u95 95) u111 111),Z1528,(R (R Z2747 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R u63 (R u59 Z3037 59) 63),Z4034⟩⟩,⟨⟨⟨Z336,(R Z4131 u124 124),Z336,Z336⟩,Z1212,Z2240,Z3591⟩,⟨Z613,Z1395,(R (R Z2483 u104 104) u111 111),Z3860⟩,⟨Z790,Z1617,Z2795,Z3958⟩,⟨(R u82 Z1012 82),(R Z1955 u104 104),(R u128 Z3217 128),Z4051⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4149 u124 124),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1242,(R (R Z2300 u47 47) u61 61),Z3637⟩,⟨Z648,Z1432,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),(R u59 Z2926 59),Z3976⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 Z2031 40),Z3325,Z4069⟩⟩⟩,⟨⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1132,(R u98 Z2145 98),Z3460⟩,⟨Z522,(R u18 Z1306 18),Z2356,Z3762⟩,⟨Z720,Z1500,(R Z2697 u124 124),Z3925⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),Z3001,Z4022⟩⟩,⟨⟨⟨Z302,Z4119,Z302,Z302⟩,Z1187,(R (R Z2217 u111 111) u123 123),Z3525⟩,⟨Z590,(R u59 Z1361 59),Z2376,Z3823⟩,⟨Z778,Z1534,Z2753,Z3944⟩,⟨(R u18 Z972 18),(R (R Z1904 u69 69) u97 97),(R u59 Z3075 59),Z4039⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4136,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1216,Z2250,Z3602⟩,⟨Z617,Z1404,Z2513,Z3868⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),Z2859,Z3963⟩,⟨Z1027,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),Z4056⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4153,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,Z1265,(R (R Z2323 u111 111) u125 125),Z3661⟩,⟨(R u73 Z656 73),(R Z1446 u124 124),Z2623,Z3906⟩,⟨Z816,(R u98 Z1739 98),Z2946,Z3980⟩,⟨(R u18 Z1087 18),Z2091,Z3337,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4107,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3465⟩,⟨(R u73 Z539 73),(R u82 Z1325 82),Z2361,Z3769⟩,⟨Z724,Z1504,Z2719,Z3930⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1850 u104 104),(R u63 (R u59 Z3023 59) 63),Z4026⟩⟩,⟨⟨⟨Z310,Z4123,Z310,Z310⟩,Z1192,Z2223,Z3540⟩,⟨Z601,Z1381,Z2380,Z3830⟩,⟨Z782,Z1540,Z2768,Z3949⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1918 34) 40),Z3177,Z4043⟩⟩,⟨⟨⟨Z382,Z4140,Z382,Z382⟩,Z1223,Z2258,Z3616⟩,⟨Z622,Z1412,(R (R Z2539 u81 81) u97 97),Z3877⟩,⟨Z804,(R u128 Z1648 128),(R u128 Z2900 128),Z3967⟩,⟨Z1043,(R u40 Z2013 40),(R u128 (R u127 Z3299 127) 128),Z4060⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4157,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u73 Z1273 73),Z2329,Z3686⟩,⟨Z690,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z821,Z1770,(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R u18 Z1095 18),(R u73 Z2100 73),Z3422,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4088,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1113 82),Z2117,Z3434⟩,⟨⟨(R u73 Z491 73),Z4162,(R u73 Z491 73),(R u73 Z491 73)⟩,(R u18 Z1290 18),Z2335,Z3735⟩,⟨Z707,Z1481,Z2664,Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u67 67) u97 97),Z2966,Z4009⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4112 u124 124),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1177 u95 95) u119 119),Z2170,Z3495⟩,⟨Z548,Z1337,Z2367,Z3801⟩,⟨Z751,Z1516,Z2733,Z3935⟩,⟨Z952,Z1880,(R u63 (R u59 Z3031 59) 63),Z4031⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,Z1202,Z2233,Z3561⟩,⟨Z610,(R (R Z1392 u95 95) u123 123),(R u128 Z2473 128),Z3854⟩,⟨Z787,Z1550,Z2787,Z3955⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u128 Z3214 128),(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R Z404 u104 104),Z4146,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1228,Z2276,Z3632⟩,⟨(R Z643 u9 9),Z1425,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z809,(R u34 (R u1 Z1666 1) 34),(R u59 Z2915 59),Z3973⟩,⟨Z1064,(R u40 Z2021 40),Z3319,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3452⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,(R u18 Z1302 18),Z2343,Z3756⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2679,Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1811 34) 40),Z2989,Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4116,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1182,(R u59 Z2190 59),Z3505⟩,⟨Z557,(R u59 Z1351 59),Z2371,Z3809⟩,⟨(R (R Z775 u95 95) u111 111),Z1529,(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1900 u69 69) u97 97),(R u59 Z3042 59),Z4035⟩⟩,⟨⟨⟨Z346,Z4132,Z346,Z346⟩,Z1213,Z2241,Z3594⟩,⟨Z614,Z1399,Z2488,Z3861⟩,⟨Z791,Z1623,Z2801,(R Z3959 u124 124)⟩,⟨Z1021,Z1958,Z3220,Z4053⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4150 u124 124),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R Z1259 u9 9),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨(R u73 Z650 73),Z1437,Z2594,Z3902⟩,⟨Z813,(R u98 Z1735 98),(R u59 Z2927 59),Z3977⟩,⟨Z1076,Z2064,Z3327,Z4070⟩⟩⟩,⟨⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3462⟩,⟨Z529,(R u82 Z1316 82),Z2357,Z3763⟩,⟨Z721,Z1501,(R Z2699 u124 124),Z3926⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R Z3012 u124 124),Z4023⟩⟩,⟨⟨⟨Z305,Z4120,Z305,Z305⟩,Z1189,(R (R Z2219 u111 111) u123 123),Z3536⟩,⟨Z593,Z1369,Z2377,Z3826⟩,⟨Z779,Z1535,Z2755,Z3945⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1906 34) 40),(R u59 Z3080 59),Z4040⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4137,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1217,Z2253,Z3613⟩,⟨Z618,Z1406,Z2525,Z3873⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R u40 Z2871 40),Z3964⟩,⟨Z1032,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4057⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4154,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u73 Z1267 73),(R (R Z2325 u111 111) u125 125),Z3680⟩,⟨(R u73 Z657 73),Z1447,Z2630,Z3907⟩,⟨Z817,(R u98 Z1742 98),Z2947,Z3981⟩,⟨(R u18 Z1088 18),Z2093,Z3339,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1156,(R u98 Z2158 98),Z3467⟩,⟨(R u73 Z541 73),(R u82 Z1328 82),Z2362,Z3773⟩,⟨Z735,Z1507,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨Z917,Z1852,(R u63 (R u59 Z3024 59) 63),Z4027⟩⟩,⟨⟨⟨Z314,Z4124,Z314,Z314⟩,Z1196,Z2224,Z3542⟩,⟨Z604,(R Z1388 u95 95),Z2381,Z3832⟩,⟨Z783,Z1545,Z2776,Z3950⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64),Z4044⟩⟩,⟨⟨⟨Z385,Z4141,Z385,Z385⟩,Z1224,Z2262,Z3617⟩,⟨Z628,Z1413,(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨Z805,(R u128 Z1650 128),(R u128 Z2903 128),Z3969⟩,⟨Z1046,(R u40 Z2016 40),(R u128 (R u127 Z3300 127) 128),Z4061⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4158,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1274,Z2330,Z3697⟩,⟨Z694,(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨Z827,Z1777,(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R u82 Z1103 82),Z2102,Z3424,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4091,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1114 82),(R u34 Z2119 34),Z3439⟩,⟨⟨Z497,(R Z4163 u124 124),Z497,Z497⟩,(R u18 Z1293 18),Z2339,Z3738⟩,⟨Z709,(R Z1494 u95 95),Z2665,Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u67 67) u97 97),Z2972,Z4011⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2173 59),Z3496⟩,⟨(R u73 Z550 73),Z1341,Z2368,Z3803⟩,⟨(R Z772 u111 111),Z1525,Z2736,Z3936⟩,⟨Z961,Z1881,(R u63 (R u59 Z3035 59) 63),(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,Z1210,Z2235,Z3582⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),(R u128 Z2477 128),Z3855⟩,⟨Z788,Z1552,Z2788,Z3956⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R u128 Z3215 128),Z4049⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4147,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1230,(R (R Z2297 u47 47) u61 61),Z3633⟩,⟨(R u73 Z645 73),Z1426,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨Z810,(R u34 (R u1 Z1668 1) 34),(R u59 Z2916 59),Z3974⟩,⟨(R (R Z1070 u69 69) u81 81),(R u40 Z2025 40),Z3321,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4099 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R u34 Z2135 34),Z3456⟩,⟨⟨Z518,(R Z4167 u124 124),Z518,Z518⟩,(R u18 Z1303 18),Z2344,Z3758⟩,⟨Z718,(R Z1498 u125 125),Z2680,Z3923⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2997,Z4019⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4117,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1184,Z2198,Z3506⟩,⟨Z565,(R u59 Z1356 59),Z2374,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨Z970,(R (R Z1901 u69 69) u97 97),(R u59 Z3073 59),Z4036⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4134,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1214,Z2242,Z3595⟩,⟨Z615,Z1400,Z2511,Z3864⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),Z2804,Z3960⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),Z3222,Z4054⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4151,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1262,Z2307,Z3641⟩,⟨(R u73 Z651 73),(R Z1442 u124 124),(R u59 Z2603 59),Z3903⟩,⟨Z814,(R u98 Z1736 98),(R u59 Z2928 59),Z3978⟩,⟨(R u18 Z1077 18),Z2076,Z3328,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4105,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3463⟩,⟨Z531,(R u82 Z1319 82),Z2358,Z3764⟩,⟨Z722,Z1502,Z2700,Z3928⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),(R Z3017 u124 124),Z4024⟩⟩,⟨⟨⟨Z308,Z4121,Z308,Z308⟩,Z1190,(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨Z594,Z1370,Z2378,Z3827⟩,⟨Z780,Z1536,Z2757,Z3946⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),(R u59 Z3081 59),Z4041⟩⟩,⟨⟨⟨Z353,Z4138,Z353,Z353⟩,Z1218,Z2254,Z3614⟩,⟨Z620,Z1407,(R (R Z2537 u81 81) u97 97),Z3874⟩,⟨Z796,(R Z1632 u64 64),(R (R Z2881 u55 55) u64 64),Z3965⟩,⟨Z1038,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),Z4058⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4155,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1268,(R (R Z2326 u111 111) u125 125),Z3682⟩,⟨(R u73 Z663 73),Z1455,Z2636,Z3908⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,Z3983⟩,⟨(R u18 Z1089 18),(R u73 Z2094 73),Z3341,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1158,(R u98 Z2160 98),Z3488⟩,⟨(R u73 Z542 73),(R u82 Z1329 82),Z2363,Z3774⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨Z941,Z1866,(R u63 (R u59 Z3025 59) 63),Z4028⟩⟩,⟨⟨⟨Z315,Z4125,Z315,Z315⟩,Z1197,Z2228,Z3543⟩,⟨Z605,(R (R Z1389 u95 95) u123 123),Z2435,Z3833⟩,⟨Z784,Z1546,Z2778,Z3951⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64),Z4045⟩⟩,⟨⟨⟨Z391,Z4142,Z391,Z391⟩,Z1225,Z2267,Z3618⟩,⟨Z632,Z1418,(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z806,(R u128 Z1651 128),(R (R Z2908 u104 104) u119 119),Z3970⟩,⟨Z1051,(R u40 Z2017 40),(R u128 (R Z3316 u124 124) 128),Z4062⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4159,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u73 Z1277 73),Z2331,Z3706⟩,⟨Z695,(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3914⟩,⟨Z829,Z1778,(R Z2962 u123 123),Z4002⟩,⟨(R u82 Z1107 82),(R u73 Z2103 73),Z3427,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3447⟩,⟨⟨(R Z511 u66 66),Z4164,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1297 18),Z2341,Z3739⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2670,Z3919⟩,⟨(R u18 Z891 18),(R (R Z1796 u67 67) u97 97),Z2977,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2180 59),Z3498⟩,⟨(R u73 Z551 73),(R u59 Z1345 59),Z2369,Z3806⟩,⟨(R (R Z773 u95 95) u111 111),Z1527,Z2745,Z3937⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,(R u63 (R u59 Z3036 59) 63),Z4033⟩⟩,⟨⟨⟨Z335,Z4130,Z335,Z335⟩,Z1211,Z2236,Z3589⟩,⟨Z612,Z1394,(R u128 Z2480 128),Z3856⟩,⟨Z789,Z1606,Z2789,Z3957⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),(R u128 Z3216 128),Z4050⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4148,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1235,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨Z647,Z1428,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨Z811,(R u34 (R u1 Z1669 1) 34),Z2922,Z3975⟩,⟨(R (R Z1072 u69 69) u81 81),(R u40 Z2028 40),Z3323,Z4068⟩⟩⟩,⟨⟨⟨⟨Z184,Z4101,Z184,Z184⟩,Z1129,(R u34 Z2137 34),Z3458⟩,⟨Z519,(R u18 Z1305 18),Z2345,Z3759⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2683,Z3924⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2998,Z4020⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1186,Z2200,Z3524⟩,⟨Z588,(R u59 Z1357 59),Z2375,Z3817⟩,⟨Z777,Z1533,(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨(R u18 Z971 18),(R (R Z1903 u69 69) u97 97),(R u59 Z3074 59),Z4038⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4135,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1215,Z2247,Z3596⟩,⟨Z616,Z1401,Z2512,Z3866⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),Z2805,Z3961⟩,⟨Z1025,Z1997,(R Z3228 u125 125),Z4055⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4152,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u73 Z1264 73),Z2311,Z3651⟩,⟨Z654,(R Z1444 u124 124),(R u59 Z2614 59),Z3904⟩,⟨Z815,(R u98 Z1737 98),(R Z2937 u61 61),(R Z3979 u124 124)⟩,⟨(R u18 Z1081 18),(R Z2088 u9 9),Z3335,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4106,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3464⟩,⟨(R Z536 u9 9),(R u82 Z1323 82),Z2359,Z3765⟩,⟨Z723,Z1503,Z2706,Z3929⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R u63 (R u59 Z3019 59) 63),Z4025⟩⟩,⟨⟨⟨Z309,(R Z4122 u124 124),Z309,Z309⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨Z599,Z1375,Z2379,Z3829⟩,⟨Z781,Z1538,Z2762,Z3947⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1916 34) 40),(R Z3097 u64 64),Z4042⟩⟩,⟨⟨⟨Z380,(R Z4139 u124 124),Z380,Z380⟩,Z1222,Z2256,Z3615⟩,⟨Z621,Z1411,(R (R Z2538 u81 81) u97 97),Z3875⟩,⟨Z797,(R u128 Z1645 128),(R u128 Z2896 128),Z3966⟩,⟨Z1039,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4059⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4156 u124 124),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u73 Z1271 73),(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨(R Z668 u69 69),(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3909⟩,⟨Z820,Z1746,(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u18 Z1094 18),Z2096,Z3375,(R Z4077 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,(R u98 Z2161 98),Z3489⟩,⟨Z544,(R u82 Z1331 82),Z2364,Z3799⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨Z948,Z1868,(R u63 (R u59 Z3029 59) 63),Z4029⟩⟩,⟨⟨⟨Z317,Z4126,Z317,Z317⟩,Z1199,Z2229,Z3553⟩,⟨Z606,(R (R Z1390 u95 95) u123 123),(R u40 Z2446 40),Z3848⟩,⟨Z785,Z1548,Z2782,Z3952⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64),Z4046⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4143,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1226,(R Z2270 u124 124),Z3619⟩,⟨Z633,Z1421,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z807,(R Z1653 u95 95),Z2912,Z3971⟩,⟨Z1053,(R u40 Z2019 40),Z3317,(R Z4063 u124 124)⟩⟩,⟨⟨⟨(R u73 Z488 73),(R Z4160 u124 124),(R u73 Z488 73),(R u73 Z488 73)⟩,(R u73 Z1280 73),Z2332,Z3726⟩,⟨Z701,Z1478,Z2647,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨(R u82 Z1108 82),(R u73 Z2106 73),Z3428,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
