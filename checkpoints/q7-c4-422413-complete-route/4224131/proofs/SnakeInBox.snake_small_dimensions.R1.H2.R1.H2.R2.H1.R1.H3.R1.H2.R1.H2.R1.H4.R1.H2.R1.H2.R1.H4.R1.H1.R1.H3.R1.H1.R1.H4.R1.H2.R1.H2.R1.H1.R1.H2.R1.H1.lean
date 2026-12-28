import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (lf 155655) (lf 1080969475564863656) (lf 1540278906820018198) (lf 3473719)) (node (lf 10134659219) (lf 66524279136281) (lf 1908841) (lf 3375473)) (node (lf 12550627475) (lf 139101174472861) (lf 13577380161131920359472) (lf 1523770)) (node (lf 15637749927) (lf 129206375243915) (lf 14020102025498824900700) (lf 15637749927))) (node (node (lf 13356032135) (lf 133603213598867) (lf 119311441666201) (lf 3506497)) (node (lf 954862087519248530) (lf 136902151184537) (lf 136905372803273) (lf 3219847)) (node (lf 2214813719) (lf 11806492703664571285536) (lf 1666395641519816754) (lf 1917034)) (node (lf 102815948431499) (lf 8707854109071898132620) (lf 8658067521) (lf 102815948431499))) (node (node (lf 13624254603) (lf 12148170901) (lf 1810525) (lf 3162451)) (node (lf 118209782145171) (lf 12685107355) (lf 129758144512202) (lf 1179664)) (node (lf 106113677861009) (lf 6912925767) (lf 68727597867061) (lf 106113677861009)) (node (lf 15906218155) (lf 63227757748243) (lf 3383707) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 1396146124410372118) (lf 16242229475) (lf 3457383)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 139104127639757) (lf 105563585773596)) (node (lf 127005875314855) (lf 14027399367) (lf 1135043461982617780) (lf 127005875314855)) (node (lf 4362477609) (lf 6241853525) (lf 3211559) (lf 4362477609)))) (node (node (node (lf 1204363) (lf 63225878454323) (lf 972895731106496662) (lf 3391803)) (node (lf 12013723795) (lf 66524816023593) (lf 66527500754985) (lf 3391859)) (node (lf 51131384569883) (lf 9298023808194401697964) (lf 132506789224625) (lf 136351925076026)) (node (lf 15637881001) (lf 5436448843) (lf 139104664527069) (lf 15637881001))) (node (node (lf 110511187370119) (lf 1089973376486105234) (lf 1117012018962530504) (lf 3195205)) (node (lf 5838675991) (lf 9150418326558640242840) (lf 1117024664621465800) (lf 3441021)) (node (lf 19193348118) (lf 12953559201) (lf 134706483716275) (lf 2064508)) (node (lf 102266125508746) (lf 1712209) (lf 3162371) (lf 102266125508746))) (node (node (lf 13624369291) (lf 16443187381) (lf 16980353229) (lf 3473751)) (node (lf 963870385950048390) (lf 12550758555) (lf 129207784521898) (lf 136349106503696)) (node (lf 1482921) (lf 127008023060679) (lf 136905641320629) (lf 1482921)) (node (lf 12684992653) (lf 133605092925651) (lf 3359007) (lf 12684992653))) (node (node (lf 1187857) (lf 12416639127) (lf 1612345848116297798) (lf 3309929)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 139104396091565) (lf 136349911810076)) (node (lf 126456052383911) (lf 14564335817) (lf 13872528070710125068344) (lf 126456052383911)) (node (lf 7583703057) (lf 16443416787) (lf 3359023) (lf 7583703057)))) (node (node (node (lf 4764917767) (lf 11289668611578937106450) (lf 1777753) (lf 3522875)) (node (lf 14161436819) (lf 101717107875993) (lf 13282196222757367775272) (lf 3309941)) (node (lf 121506572181645) (lf 1532087) (lf 132506990543024) (lf 126456722931776)) (node (lf 3959791659) (lf 14027432139) (lf 139104597410012) (lf 3959791659))) (node (node (lf 110512261243017) (lf 4094074931) (lf 14832787611) (lf 3244363)) (node (lf 5838659591) (lf 33539064422427) (lf 1925227) (lf 3441023)) (node (lf 4362346525) (lf 178126521466952) (lf 134156727894194) (lf 138553901154406)) (node (lf 3288703019) (lf 12396716465226405969936) (lf 3260675) (lf 3288703019))) (node (node (lf 95117487743115) (lf 1499191) (lf 139103053652125) (lf 3244381)) (node (lf 101715094462613) (lf 35738222026781) (lf 68727060930637) (lf 117657945423896)) (node (lf 3691323431) (lf 117661167575174) (lf 139104933028053) (lf 3691323431)) (node (lf 3288686631) (lf 16309215443) (lf 3490079) (lf 3288686631))) (node (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 128108608643271) (lf 3441003)) (node (lf 3959644179) (lf 139100906021045) (lf 1135037413930401964) (lf 117659958689846)) (node (lf 3288670247) (lf 14564270217) (lf 136905641107641) (lf 3288670247)) (node (lf 106114751766673) (lf 14564368533) (lf 3506479) (lf 106114751766673)))) (node (node (node (lf 11208351879) (lf 102816485367955) (lf 12691900403601361141784) (lf 3375425)) (node (lf 117108257235091) (lf 136902151184565) (lf 132506789404841) (lf 3408249)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 64329148555315) (lf 136352327729216)) (node (lf 7181131819) (lf 14832771277) (lf 1139544861982818492) (lf 7181131819))) (node (node (lf 5033385995) (lf 7852236853) (lf 14765670554) (lf 3490127)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 35736342732817) (lf 14228750536) (lf 2007157) (lf 136355548954736)) (node (lf 7315267629) (lf 114912656949392) (lf 3449251) (lf 7315267629))) (node (node (lf 112710479126669) (lf 30239992635415) (lf 194621209362531) (lf 3309923)) (node (lf 119307280490633) (lf 33539064438813) (lf 13429788193594314162220) (lf 136349643374616)) (node (lf 6912663591) (lf 7047028807) (lf 1135043461982863572) (lf 6912663591)) (node (lf 20267221030) (lf 1089988771796639890) (lf 3227941) (lf 20267221030))) (node (node (lf 5570224147) (lf 35737953558553) (lf 127558852821158) (lf 3178861)) (node (lf 10537361555) (lf 106115557138589) (lf 62129722695729) (lf 131953610063926)) (node (lf 7046897705) (lf 7181262859) (lf 1121530463204868280) (lf 7046897705)) (node (lf 132504104607913) (lf 48934106587159) (lf 3277107) (lf 132504104607913))))) (node (node (node (node (lf 141838208024582) (lf 1466419) (lf 119311441748167) (lf 3506487)) (node (lf 10403094675) (lf 35737953542169) (lf 66528037642343) (lf 3457393)) (node (lf 12550627467) (lf 139100905971869) (lf 132507057856721) (lf 126456320278586)) (node (lf 12416589993) (lf 15772246155) (lf 14020102025498824900668) (lf 12416589993))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 136903762043033) (lf 3522881)) (node (lf 1237015) (lf 136901614182553) (lf 136905372803241) (lf 3375485)) (node (lf 157232310468630) (lf 11806492703664302850080) (lf 1666395641519685682) (lf 1966192)) (node (lf 129205167038635) (lf 22415016010) (lf 8658034801) (lf 129205167038635))) (node (node (lf 11476787339) (lf 16443154611) (lf 1567303803253391388) (lf 3293523)) (node (lf 118209782145159) (lf 103916399648939) (lf 129758144512170) (lf 126453501706256)) (node (lf 105563922071696) (lf 5839052807) (lf 13724918087124272185396) (lf 105563922071696)) (node (lf 12685025453) (lf 1522263958689046546) (lf 3211543) (lf 12685025453))) (node (node (lf 9664848010) (lf 12416639155) (lf 16242262243) (lf 3539303)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 139104127639725) (lf 1277980)) (node (lf 127004935774343) (lf 14564270279) (lf 2039929) (lf 127004935774343)) (node (lf 7583703081) (lf 7852499029) (lf 3309863) (lf 7583703081)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 118761685926038) (lf 3440955)) (node (lf 14161207443) (lf 66524816023577) (lf 66528037642313) (lf 3424627)) (node (lf 86322065875085) (lf 9298010295745849426076) (lf 132506990739664) (lf 138550948364346)) (node (lf 15637749897) (lf 6241755211) (lf 139104664527037) (lf 15637749897))) (node (node (lf 92919001391241) (lf 1089973376620322962) (lf 977398781112287384) (lf 3227973)) (node (lf 3691175955) (lf 1531963) (lf 1080992019110232232) (lf 3359103)) (node (lf 1318945) (lf 12953526449) (lf 134706483585203) (lf 128658296356966)) (node (lf 128655344107691) (lf 7583965261) (lf 3187075) (lf 128655344107691))) (node (node (lf 13624500363) (lf 12685058197) (lf 14832738461) (lf 3490135)) (node (lf 1253401) (lf 846779546229620890) (lf 1941613) (lf 85772107743256)) (node (lf 1482925) (lf 118210990497927) (lf 139104664576213) (lf 1482925)) (node (lf 15906349229) (lf 118211795902611) (lf 3408159) (lf 15906349229))) (node (node (lf 6493974569610265067656) (lf 12282388631) (lf 1612345848116297766) (lf 3342697)) (node (lf 1269787) (lf 106115557187741) (lf 132507057627309) (lf 138548935098396)) (node (lf 126455112851590) (lf 15638077641) (lf 13872528070709319761976) (lf 126455112851590)) (node (lf 62126769446957) (lf 14295916693) (lf 3408175) (lf 62126769446957)))) (node (node (node (lf 11208302727) (lf 11289920813158069854226) (lf 66526426882133) (lf 3277117)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 13282196226605859799080) (lf 3342709)) (node (lf 121508719730837) (lf 12886425782) (lf 132506722107568) (lf 128655746220096)) (node (lf 7181017131) (lf 14832738507) (lf 139104597409980) (lf 7181017131))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 14161633435) (lf 3342667)) (node (lf 5838921751) (lf 32439015923739) (lf 59930565173323) (lf 3473791)) (node (lf 2214797329) (lf 1679561) (lf 134156727763122) (lf 131957099724906)) (node (lf 4094009387) (lf 132505178579089) (lf 3293443) (lf 4094009387))) (node (node (lf 95118293049483) (lf 31339772796967) (lf 1859683) (lf 3318163)) (node (lf 119307280507029) (lf 68723839311931) (lf 68727060930605) (lf 1245208)) (node (lf 6912548903) (lf 126457260597382) (lf 139104933028021) (lf 6912548903)) (node (lf 166029477363750) (lf 14430134419) (lf 3522847) (lf 166029477363750))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 128108608643239) (lf 3457387)) (node (lf 3959644171) (lf 103916399599773) (lf 1135039063399170220) (lf 1490998)) (node (lf 3825541159) (lf 15638012041) (lf 136905574121688) (lf 3825541159)) (node (lf 132504104607917) (lf 16443482325) (lf 3522863) (lf 132504104607917)))) (node (node (node (lf 13355835527) (lf 133603213615283) (lf 136903762043093) (lf 3408193)) (node (lf 99516339658901) (lf 136901614280857) (lf 136904835915977) (lf 3424633)) (node (lf 8117414157133615939724) (lf 35737953509409) (lf 64329148424243) (lf 138551351017536)) (node (lf 7181000715) (lf 15906513101) (lf 3129472) (lf 7181000715))) (node (node (lf 5033517067) (lf 93091568025198314593337364) (lf 14765605018) (lf 3539279)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 88521223381137) (lf 1630279) (lf 68727597867123) (lf 138554572243056)) (node (lf 7315365933) (lf 131955422757008) (lf 3482023) (lf 7315365933))) (node (node (lf 112711552868493) (lf 1396146674501828646) (lf 194621209395299) (lf 3342691)) (node (lf 119309428007061) (lf 68723570860077) (lf 139104396091627) (lf 138548666662936)) (node (lf 6912532487) (lf 5973352521) (lf 1135043461982863540) (lf 6912532487)) (node (lf 1450033) (lf 5973385299) (lf 3260709) (lf 1450033))) (node (node (lf 3422773267) (lf 66524816023607) (lf 1044962122311188646) (lf 3244397)) (node (lf 102814874558603) (lf 139101174472885) (lf 13577380161132188991568) (lf 136351656640566)) (node (lf 11879653543) (lf 1486246156249423882) (lf 136904768684216) (lf 11879653543)) (node (lf 132503030800529) (lf 1540279456911474758) (lf 3424565) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 32439284441139) (lf 118211661586583) (lf 3522871)) (node (lf 12013707411) (lf 66524816023605) (lf 62129454243881) (lf 3482023)) (node (lf 837755303000948874) (lf 139100905906333) (lf 132507057856689) (lf 128655343566906)) (node (lf 11879653513) (lf 128656552321162) (lf 14020102025498824769596) (lf 11879653513))) (node (node (lf 84122371432583) (lf 1089973376620331187) (lf 136903762026649) (lf 3547567)) (node (lf 1677910023) (lf 7084382990303170461848) (lf 132506789159081) (lf 3391869)) (node (lf 19193397274) (lf 12953559225) (lf 1666395090623021106) (lf 1982578)) (node (lf 129204227498123) (lf 22415016006) (lf 8658034753) (lf 129204227498123))) (node (node (lf 13624270987) (lf 12685090997) (lf 16980353237) (lf 3342675)) (node (lf 819738705199775878) (lf 12550824107) (lf 129758144315562) (lf 128652524994576)) (node (lf 160532187676712) (lf 6912794631) (lf 139104933028083) (lf 160532187676712)) (node (lf 11879686285) (lf 1522279351851835410) (lf 3244315) (lf 11879686285))) (node (node (lf 9664848006) (lf 101717107957911) (lf 1892455) (lf 3178857)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 130307900154029) (lf 126454307012636)) (node (lf 127005875298439) (lf 15638012103) (lf 13872528070710125199448) (lf 127005875298439)) (node (lf 4362477585) (lf 14564368595) (lf 3162411) (lf 4362477585)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 118761685827734) (lf 3473723)) (node (lf 12013756563) (lf 101717107974297) (lf 66528037642281) (lf 3473779)) (node (lf 103914386186389) (lf 1581243) (lf 132506990739632) (lf 117660629778496)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 139104664395965) (lf 8560118009301034123400))) (node (node (lf 110511187435657) (lf 1482805) (lf 1117012018828214424) (lf 3293509)) (node (lf 5838659603) (lf 33539064487979) (lf 1117020816129196200) (lf 3383707)) (node (lf 2214830105) (lf 12953460897) (lf 133605898215603) (lf 131956831289446)) (node (lf 128654404575370) (lf 7583965257) (lf 3195139) (lf 128654404575370))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 16980353181) (lf 3539287)) (node (lf 31338296188951) (lf 1548349) (lf 68727060930667) (lf 100065759117336)) (node (lf 12081004712) (lf 127007083520135) (lf 139104664576181) (lf 12081004712)) (node (lf 15906218125) (lf 16309199059) (lf 3440927) (lf 15906218125))) (node (node (lf 7674566190327676371080) (lf 100617327796375) (lf 1612345848116068390) (lf 3359083)) (node (lf 1946378251) (lf 139101174472891) (lf 139104127393965) (lf 102266795671606)) (node (lf 126456052375686) (lf 14027399305) (lf 136905641238745) (lf 126456052375686)) (node (lf 62126769446953) (lf 14832836821) (lf 3440943) (lf 62126769446953)))) (node (node (node (lf 13355786375) (lf 100617462112403) (lf 66526426882121) (lf 3309885)) (node (lf 1220629) (lf 136901614297241) (lf 136905372803303) (lf 3252619)) (node (lf 6936696433977169445004) (lf 1581121) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 58827831877675) (lf 15906480331) (lf 139104597278908) (lf 58827831877675))) (node (node (lf 1138699) (lf 4094107701) (lf 14765670602) (lf 3440975)) (node (lf 84023517546404981246148614) (lf 1414163272303001642) (lf 58830516477995) (lf 3506559)) (node (lf 4362346521) (lf 1745097) (lf 1099011914909499570) (lf 136355146301546)) (node (lf 7315234859) (lf 132505178546321) (lf 3326211) (lf 7315234859))) (node (node (lf 112710479093899) (lf 31339772796951) (lf 63229100089443) (lf 3514795)) (node (lf 101715094462601) (lf 33539064504349) (lf 13429734148749316948012) (lf 126454038577176)) (node (lf 56628540153895) (lf 1646665) (lf 136905641074869) (lf 56628540153895)) (node (lf 20267270186) (lf 133605092909203) (lf 3178789) (lf 20267270186))) (node (node (lf 1812127763) (lf 35737953558581) (lf 128108608413863) (lf 3506539)) (node (lf 10404224881745549475850) (lf 139100906021037) (lf 1974385) (lf 126456051843126)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 136905574121656) (lf 3825606697)) (node (lf 132503030833297) (lf 14832803989) (lf 3244337) (lf 132503030833297)))) (node (node (node (lf 11208417415) (lf 133602810945683) (lf 119311441764505) (lf 3440961)) (node (lf 117108525703317) (lf 106115288604825) (lf 136904835915945) (lf 3449251)) (node (lf 8117414155484147122316) (lf 11806492703664571351088) (lf 63228563054643) (lf 1753174)) (node (lf 58827831861259) (lf 14027432077) (lf 8658067577) (lf 58827831861259))) (node (node (lf 10403029131) (lf 12416622771) (lf 120960373571738) (lf 3211601)) (node (lf 118207768879239) (lf 12685107379) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 106113677893785) (lf 5839069255) (lf 66528306159669) (lf 138555109113976)) (node (lf 11879686315) (lf 131955422724240) (lf 3514795) (lf 11879686315))) (node (node (lf 112711552966797) (lf 1396146674501828630) (lf 133606435250403) (lf 3408231)) (node (lf 119309428007049) (lf 68723570860061) (lf 132507057873101) (lf 100066027552796)) (node (lf 10847144912192706764806) (lf 7047094345) (lf 1117027414004367540) (lf 10847144912192706764806)) (node (lf 4362477613) (lf 6241820755) (lf 3309861) (lf 4362477613))) (node (node (lf 5570256915) (lf 31339772715033) (lf 127558852591782) (lf 3342701)) (node (lf 10537361547) (lf 106115557073053) (lf 13577380161132188991536) (lf 138550679928886)) (node (lf 12416524455) (lf 15772262603) (lf 2072701) (lf 12416524455)) (node (lf 132504104607889) (lf 1540279456911474710) (lf 3408183) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 63225610018867) (lf 118761685926086) (lf 3359035)) (node (lf 10403111059) (lf 35737953443865) (lf 66527500755017) (lf 3539313)) (node (lf 1286173) (lf 7084401006900703232156) (lf 132507057660081) (lf 131953878499386)) (node (lf 15637815465) (lf 1679437) (lf 14020102025498287898684) (lf 15637815465))) (node (node (lf 92919001325703) (lf 1089971177462849682) (lf 136903761928345) (lf 3178821)) (node (lf 3691192343) (lf 9150449853405433594024) (lf 136904835670185) (lf 3416479)) (node (lf 19193397270) (lf 12953559217) (lf 134706483716307) (lf 2031736)) (node (lf 129205167022219) (lf 22414966854) (lf 8657969217) (lf 129205167022219))) (node (node (lf 11476885643) (lf 12416622741) (lf 14832803997) (lf 3424599)) (node (lf 963853893275631750) (lf 12550824091) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 1417385) (lf 56630687883271) (lf 136905641320661) (lf 1417385)) (node (lf 15906250925) (lf 14430150867) (lf 3326235) (lf 15906250925))) (node (node (lf 9597698182) (lf 12416639143) (lf 56631493189671) (lf 3211625)) (node (lf 7969822190145161576584) (lf 95509714830349899516968988) (lf 139104396091597) (lf 131951865233436)) (node (lf 100066833784966) (lf 13490512009) (lf 13872528070710125199416) (lf 100066833784966)) (node (lf 7583834161) (lf 14832804051) (lf 3309867) (lf 7583834161)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 118211594469526) (lf 3506491)) (node (lf 14161240211) (lf 136901614297269) (lf 13282160193960348811304) (lf 3539315)) (node (lf 103914386137229) (lf 1581239) (lf 1085497268139327664) (lf 1572928)) (node (lf 1400875) (lf 7315628109) (lf 139104127525053) (lf 1400875))) (node (node (lf 110512261177481) (lf 3825639475) (lf 14832787659) (lf 3342661)) (node (lf 3691175943) (lf 33539064487963) (lf 1117024664621220008) (lf 3408255)) (node (lf 2214830097) (lf 869298094524989600) (lf 134156727894226) (lf 136354877866086)) (node (lf 128655344099466) (lf 7583965201) (lf 3227907) (lf 128655344099466))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 139103053717661) (lf 3293529)) (node (lf 84122774184073) (lf 35738222026797) (lf 68726792478765) (lf 105563317338136)) (node (lf 1368103) (lf 127008023044231) (lf 134706483601589) (lf 1368103)) (node (lf 8707709976289488486540) (lf 14295916691) (lf 3473695) (lf 8707709976289488486540))) (node (node (lf 7674638256168252850316) (lf 12282290327) (lf 1612345298024710182) (lf 3391851)) (node (lf 3959660571) (lf 103916399665309) (lf 1080994218401956012) (lf 105565330604086)) (node (lf 1384489) (lf 15638143177) (lf 136905641238713) (lf 1384489)) (node (lf 91882494649641645356941328) (lf 16443449557) (lf 3457327) (lf 91882494649641645356941328)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 66526426882073) (lf 3350935)) (node (lf 86321931657363) (lf 106115288703129) (lf 132506789404873) (lf 3375481)) (node (lf 8117288054694580748428) (lf 35738222010401) (lf 1990771) (lf 133053792796736)) (node (lf 3959775243) (lf 13758980237) (lf 139104060407996) (lf 3959775243))) (node (node (lf 2885902347) (lf 7852204085) (lf 120960373571738) (lf 3457359)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 1630362445917470794) (lf 3539327)) (node (lf 4362346513) (lf 1745101) (lf 133605831098546) (lf 138554169589866)) (node (lf 4094042157) (lf 131955422757064) (lf 3350935) (lf 4094042157))) (node (node (lf 95118293082253) (lf 31339772698647) (lf 194620672491619) (lf 3162467)) (node (lf 101715094446217) (lf 68723570860085) (lf 13429788191944845393964) (lf 131951596797976)) (node (lf 3691307015) (lf 5973286983) (lf 139104664330421) (lf 3691307015)) (node (lf 20267270182) (lf 16309182611) (lf 3195173) (lf 20267270182))) (node (node (lf 3422740499) (lf 66524279136309) (lf 127558852821190) (lf 3539307)) (node (lf 102814874558611) (lf 139100906021021) (lf 70926084186217) (lf 128655075131446)) (node (lf 7046832169) (lf 1663051) (lf 136905573990584) (lf 7046832169)) (node (lf 106114751733905) (lf 1761367) (lf 3162419) (lf 106114751733905)))) (node (node (node (lf 13355901063) (lf 133602945163411) (lf 136903762043081) (lf 3473729)) (node (lf 954862087250813074) (lf 136902151184553) (lf 128108608430249) (lf 3187075)) (node (lf 8117414157133615890572) (lf 11806492703664571351072) (lf 1666395641519816786) (lf 1884262)) (node (lf 10994736881380184383498) (lf 15906611405) (lf 8658067569) (lf 10994736881380184383498))) (node (node (lf 11476770955) (lf 12685058227) (lf 14094516378) (lf 3342673)) (node (lf 118209782161559) (lf 12685107371) (lf 130307900334283) (lf 105562780467216)) (node (lf 106113677893777) (lf 56630687899719) (lf 68727597867093) (lf 106113677893777)) (node (lf 12684992683) (lf 1728595) (lf 3547567) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 1396146674501730326) (lf 15705358563) (lf 3424615)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 132507057873069) (lf 102265050841116)) (node (lf 100616656707719) (lf 7047159881) (lf 1135041812513849524) (lf 100616656707719)) (node (lf 7583703085) (lf 7852433491) (lf 3326245) (lf 7583703085))) (node (node (lf 5570453523) (lf 66524279136297) (lf 127008761233574) (lf 3285391)) (node (lf 12550643867) (lf 139101174472877) (lf 13577380161132188794928) (lf 105565599039546)) (node (lf 11342766217) (lf 13758980235) (lf 68727329366109) (lf 11342766217)) (node (lf 864788446778294416) (lf 1540279456911376406) (lf 3424567) (lf 864788446778294416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afa39fc1e90d81 0xce23a0c1e903ce 0x1ab42e4474386d2 0x17b23a2c6190b93) (w 0x1d2632f87478d3a 0x1d2e38f84830e4d 0x188a3a6c6ad0c31 0x16f431046238b7e)) (q (w 0x1a6a310c5d10646 0x159c30e869b8d3a 0x117423b461d8646 0x1d4621083388e9f) (w 0x15923a9c6ad0bd1 0x1aac2cd47558906 0x1ab435545c18b82 0x181e35686068eaf))) (q (q (w 0x11bc3acc5bb0cc1 0x1d5e3ab86968eb7 0x12ba2f4c74d0bd1 0xe443a1475d8302) (w 0x1aac35686808ebf 0x1d8e2df85d28ec3 0xc8a3b2c15903a5 0x1ad42cd476783ce)) (q (w 0x166c2df86b68d6b 0x1a142e745d38ba6 0x2f420647698bde 0x1db60cc81d48ed7) (w 0x2a3b7c1370d81 0x1a7c2fb42218442 0x51410985d50bef 0x1dce13d825a8ee3)))) (q (q (q (w 0x10323bac2490ac1 0x4923bbc36106d2 0x8f411147798ed2 0x1df626d850a8ef7) (w 0x18aa3bfc3010235 0x110c19886510d2a 0x18ae211857a8887 0x1302328c5450a65)) (q (w 0x1d14093478189b6 0x12842b947838642 0x18de34286368f0b 0x17c431cc6550c71) (w 0x16e62dc85fe8f0f 0x1e2607c80fd0015 0x172c3c5c6a70c11 0x1e3e2d087288f1b))) (q (q (w 0x177c19885b70c5d 0x1ac6358859a8f23 0x101a3a8c41d0ea1 0x16ec2f7479387a2) (w 0x1e5e10182b68f2b 0x97c3ccc5bd0c05 0x1a74323479b8ba2 0xffc3cec5cd0c8f)) (q (w 0x1e862dc85cc8f3f 0x166c2f786850d65 0x17ca3d1c1d70bdf 0x112419c45f38b7e) (w 0x1e9e35386a48f4b 0x15da2dec5bd0ba1 0x9ec39345d18846 0x177a3d4c6f30e1e))))) (q (q (q (q (w 0x15da2dbc1450b6e 0xf4c20545df8a8a 0xadc3c585fc8f57 0x151429847ad84c2) (w 0x1ec622e84c28f5f 0x173a3d9c5450ae5 0x167439347b58c6e 0x1ee62d187268f6f)) (q (w 0x1c9a3ddc4e70a21 0x17fa3dec70f0b4a 0x44c05045ff8e8e 0x18d2125c24b07ea) (w 0xb4437546358d3a 0x1d3435546eb85a6 0x11b2355c59b0642 0x188409347478906))) (q (q (w 0x1d3622a87208c43 0x49a3dfc44b022d 0x4723e0c1d70ed2 0x102a3e1c451060a) (w 0x144a3e2c41d0796 0x12b23e3c17b0302 0x1f26288850d06d6 0x1f2e38180ef0dc9)) (q (w 0x1c8a3e6c5d3024d 0xdbc28947b98f72 0x16ec34147cf86d2 0x12426284628d07) (w 0x1f4e24b83748fa3 0x1f560df81cb0989 0xae2336c6ad0cd9 0xaa2356c2dd0332)))) (q (q (q (w 0x1a2a154c1470296 0x1f6630587d78d3a 0x1f6e01f804300d5 0x10223eec4cb0a19) (w 0x52c1534409878e 0x60c0ff42a7828e 0x5a60be81688fbf 0x17f23f0c3c70671)) (q (w 0xdd23f1c6890d4e 0x1a5c2b547e58312 0x16043d386988ad7 0x17fc12d46998ace) (w 0x17fc0ec47e783b2 0x1fae34f85a88fd3 0x1fb60a280030baa 0x1a223f7c1930336))) (q (q (w 0x1f8c12e47f18d4e 0x6640ec47e38a42 0x1fd61b880328fe7 0x1fde0ea85e90641) (w 0x16a62d585a90005 0x148a2d5c78b0cb9 0x1a9c2f5465d8a76 0x1b62304c6090ff3)) (q (w 0x184213cc27904f6 0x56423745bf8b7e 0x1fee30386a28c23 0x13222ddc5bb0c01) (w 0xee23fec0470092 0x1ffe286851106d6 0x200602180450991 0x1652401c4db0985)))))) (q (q (q (q (q (w 0x1642402c539059a 0x11143d2480789b6 0x20261f7855c8f4b 0x1652344c7f90d11) (w 0x40421c480b8a72 0x19ce34286728203 0x9342c846858c1a 0x16ec330480d8b2e)) (q (w 0x12ec34282b88b77 0x1a16353866e8cc3 0xfa41ec480f8bfa 0x1a2c34e86709023) (w 0xad2345c51f096e 0x125c28548138b7e 0x205e0a7847a902b 0x165a337c7f90cdd))) (q (q (w 0x1a7c32047f987e6 0x206624084688c83 0x63240dc5510b29 0x1b1a40ec36706ca) (w 0x161a363c1e703ca 0xa0438c481f899a 0x208e1e8843e9043 0x197a412c4cd09fd)) (q (w 0xb7437048278d3a 0x20ae1f683389053 0x142c28881870959 0x20be1f78338905b) (w 0x74a418c0490709 0xd8c19c45ff8bfe 0x15ec124855e9067 0x115438948358ae6)))) (q (q (q (w 0x16ec12f48378e22 0xe0c21f45bb88da 0xc3f586269073 0x82c3f646278662) (w 0xbf408a420b840a 0x12042ba47eb80a6 0x1e463c881449077 0x98241ec3ef0b21)) (q (w 0xbc19c45ff8bfe 0x20fe1e8840a805f 0x2106224837d0875 0x14ba421c7510ed5) (w 0xf3421c884587e6 0x15cc0c48576908f 0x103c1b1840a9093 0x10fc1c984389097))) (q (q (w 0x166c3ab8568909b 0x11f2427c53b0eaf 0x14ba428c36b06c2 0x20c421a485388ba) (w 0x1e8409348318872 0xb8c18f47a184ba 0xe7c27848558b42 0x12f4159852490af)) (q (w 0x216e0fc850c90b3 0x144a42ec4950a25 0x71c42b485f8902 0x48a430c5130a16) (w 0x1384260486381de 0x1e663cc864a90cb 0x11e23cfc79f0245 0x5aa433c1610932))))) (q (q (q (q (w 0x1abc2cd486982f6 0x1a9435386ae90d7 0x18bc19846a58b36 0x1a9e01280de8c5f) (w 0x192a357c6a30b05 0x16fc35b464b8caa 0x21b62cd82bb0cab 0x1812437c353080d)) (q (w 0x97435b86058c4a 0x7c20546258b36 0x18141304871880e 0x21be438886e90e7) (w 0x21d61cf83950869 0x166a43bc0b30245 0xf3419c47618ec2 0x21ee241846890f3))) (q (q (w 0x127423c817d0af5 0x12740b0847890fb 0x152410b853090ff 0x11e401083509103) (w 0x11fa442c4771107 0x15ca3aec4770eba 0x15142c84887892a 0x63c1bb84c49113)) (q (w 0x22363d288889117 0x10b2447c1810955 0x10b6203840f017e 0x10d2316c62d0661) (w 0x90c2b0489186fa 0x15da449c52f0a6e 0x40c21f4895884a 0x225e20d886e8207)))) (q (q (q (w 0x97232ac6550b35 0x11142c848998166 0x195632a82b69137 0x142a31ac6350cbd) (w 0x168c3aa465f892a 0x1f1605c87c48eab 0xa3e1c05d0f85 0x16d400145b38b66)) (q (w 0x16b62d680028b6b 0xa2d7c5af0005 0x17540a240038b62 0x17562eb81448b63) (w 0x5122ebc5d90289 0x17740a245d98bb6 0x8ee2fd823a828b 0x166a198c6290661))) (q (q (w 0x1acc2cd45db8d6e 0x8ee34e823a8b37 0x17922eec69f0cad 0x1a842d645e58d3e) (w 0x175635085d48b5b 0x16ba198c6a10661 0x1a542eb45af8d2a 0xe33f80028baf)) (q (w 0x190a2ecc67f0bb1 0x194c32745fb8ca6 0x16ce32985b28c53 0x171a316c6530c59) (w 0x185c2da45c78c2e 0x185e02387d08b6b 0x190e20a84130c59 0x5aa132c2650ef5))))))) (q (q (q (q (q (q (w 0xb4418f40138026 0x193e1cf851082d7 0x13fa329c5c10c31 0x181412e46578ec2) (w 0x1a561f388448cff 0x1a7629883e90a6d 0xe9c34fc7b50249 0x144c0e384f08d43)) (q (w 0xb842db46b38a16 0x1ade2a3888685c3 0xcf61a1833d0c4d 0x21821a1c6530645) (w 0x133432b4653892a 0x1f461a7840e8caf 0x211635a85bd0245 0x13ca430c623063d))) (q (q (w 0x18b4334489d8382 0x1754333848e8cd3 0x134c26887908ccf 0x227e2a8859089a7) (w 0x22861df83770869 0x102a451c4951109 0x9342ae48a5877e 0x46c041809e914f)) (q (w 0x6c207409f823e 0x164445385969153 0x113c2288338914f 0x22b62db867c9157) (w 0x160241ec3ed1079 0x19ec26a4581899a 0x19ee24b847689ab 0xd2423b48af8692)))) (q (q (q (w 0x22ce22e88ae9163 0x22d61b283610a15 0x22de288836b0a19 0x224a3b5c34f0ed5) (w 0x117426048b988ba 0x22f62a685309177 0x22fe26d84e71061 0x230607e83830875)) (q (w 0x1302461c1c30a19 0x231e26e88c586fa 0x103a464c2f90299 0xe5c03648cb817a) (w 0x1f4606187d0919b 0xe2e1c7838b096d 0x19aa467c1fd065d 0x9bc23e48d18b6e))) (q (q (w 0x234e1a484971096 0x1e9246ac1bf0351 0x14ec2c048d78692 0x236607e88228b03) (w 0x11e246dc02b0319 0x165a46ec47f06ca 0xd3c20642c18582 0xda41b7877c91bf)) (q (w 0x10ec04783d891c3 0x14cc075879691c7 0xb4c35547978872 0xa240f6831c91cb) (w 0x16142a0853f09a6 0x134427d44d38b0e 0x28c45244d18756 0x14fe1df852289f7))))) (q (q (q (q (w 0x10ea452c3770875 0xf64004808f070a 0x20405048e79062 0xc7a474c0e701d2) (w 0xce2402c757100a 0x2272475c44b088e 0x227626084c9073e 0x59a476c5390ae9)) (q (w 0x8623c84770042 0x23be1a4841f0819 0x21f42bd82670041 0xecc28548f188f2) (w 0x2b420048f389ba 0x128419c48f58782 0xce247cc83511ef 0x6a247dc41f0836))) (q (q (w 0x126c45848fd808e 0x23fe06188de9163 0x240623b83631109 0x240e21384250671) (w 0x125444383f31069 0xfb41cc8742920b 0xcd425088348e87 0x238e4718434920f)) (q (w 0x242627187d50b2d 0xc7a485c2a10af5 0x3e421c490d85a6 0x24461698320921f) (w 0x165a489c49511e1 0xa3c2ba49158602 0xdf443249178aa6 0x1ac43eb851e90cb)))) (q (q (q (w 0x246e126855e9233 0x15ea48ec3050b2d 0x60c2bd491f8526 0x248626d84a30a1a) (w 0x7fa491c02b01cd 0xf5c29b4925837a 0x23c622e88f0924f 0x1652494c1f50a29)) (q (w 0x29c091492b8396 0x24b622488888247 0x21d61e8887511f5 0x24b2497c3990671) (w 0x1aa43ac8fb10ea 0x13a42c9492d80ae 0xce427388889263 0x24d61e687a51267))) (q (q (w 0xce249bc45d1161 0x7040d4493989ba 0x24f62aa85769277 0xce249fc4e30b25) (w 0x10ea44fc7a5113e 0x264049494191d6 0x251629d85849287 0x7ae0f581ed0b6d)) (q (w 0x556244815508d5 0x1dc20f6c0b3024d 0x1a442a1422f845e 0xe4c415462d8c5a) (w 0x251e2a3852e8d23 0xce2478c49511e1 0x20f626d88e1107a 0x10a619983370851)))))) (q (q (q (q (q (w 0x88a287c4cb0a1d 0x126442d4949847e 0x25362fc82109297 0x11f20cec19d0979) (w 0xf5c487494f82ca 0x11dc1b7875c87af 0xcdc27388a68ebb 0x1274151857a914f)) (q (w 0x12741498574921f 0x254e2a9857692a3 0x25562c887430ae5 0x16524abc0a70f41) (w 0x15342c949598a9a 0x19d631c867492b7 0x142a4aec5bf0571 0x20c24afc339073e))) (q (q (w 0x15ea4b0c33907ca 0x15b42854963853e 0x164a4b2c4e70b22 0xfbc2af4967838e) (w 0x11aa4b5c57512d3 0x61c257496d88a6 0xe5c02f496f86de 0x25c63d48566872f)) (q (w 0x25ce00e808b0015 0x7524bac28b0df5 0x3cc2da45e98bd2 0xb7c18f497781e2) (w 0x7842d84979850a 0x113c40d497b83ba 0x1eee1d987ba889f 0x206e0ee81e10289)))) (q (q (q (w 0x25f61f783e50a5d 0x8fc2ca497f88ba 0x10ec04784349303 0x261617e88c89307) (w 0x20e08d8083023d 0x261e0e181c70b2d 0x24044c4c36f0671 0x14c24c5c45d12fe)) (q (w 0x14424c6c21b0a92 0xa740a6498f8386 0x1b4a4c9c2971323 0x1fec40f49958846) (w 0x10e23fdc2dd0d5a 0x90c11349978f4a 0x266e1c883b89333 0x267619c83ed0871))) (q (q (w 0x24ba4cfc0890015 0x24be21f843b07ce 0x14bc4d0c2430445 0x133c2c149a38a6e) (w 0x102c1b18352934b 0xf4429b4353881e 0x14bc1218536934f 0x6cc3f649a987a2)) (q (w 0x26a411185368367 0x21344ce49a987a2 0x11fc0c08166933b 0x664390418188ee) (w 0xb4409c83209357 0x26ae4d587008273 0xad24d6c39f09e5 0x24ec26046098c12))))) (q (q (q (q (w 0x212c4ce493b8992 0xd2419c499d8816 0x26c60a78850935f 0x54e0ad81530fd9) (w 0x148a4d9c4550a3d 0x7a435e47d98fb2 0x26d63f885228d7b 0x115a4dbc20d04b5)) (q (w 0x163448d49b982b2 0x10ec1cf84c69237 0x18240ec49bb86fa 0x6400d847e8c13) (w 0x26fe1a4840c937b 0xf624e0c44d0875 0x56438f49c387ce 0x271e24a8478938b))) (q (q (w 0xad242fc3a910bd 0x24e24e4c20505ae 0x128428549398f9e 0x130c271814c9397) (w 0x21243bd823d058a 0x10bc2ca49cd8aee 0x14c416282bd0992 0x15d24e7c5450a5e)) (q (w 0x273c4c4c77b1312 0x14c42978091139a 0xb0c11149cd8a8a 0x164c1c9823f098e) (w 0x164a161c4e10b22 0x8f40a684e305ea 0x131e2bb88490ef6 0xb0c263897d1399)))) (q (q (q (w 0x1514298852f0122 0x60c28984f28587 0xdbc2ba82a5028e 0x132448183390ebe) (w 0xb144c6830d0986 0x14bc04882c31312 0x1322263c97d0a62 0xd421cac4c3072a)) (q (w 0x6a400281810806 0x52419984dd0956 0xe5416282230296 0x1dec2ba88c50122) (w 0x2442638395058a 0x1bca162c5310a5e 0x2cc3c144c7938a 0x1c742cf82e303ce))) (q (q (w 0x1bcc39486e30e1e 0x2cc1fe48c58e46 0x263607786e29313 0x21e24e6c4df0985) (w 0x5343bd81a3072a 0xb144248577047a 0x21e6298852f0122 0x1cc3b7c76f0e1d)) (q (w 0x47446249cf8256 0x8e031802301a2 0x8c039813b1189 0x2c15289cf02d2) (w 0x10cc2178383061a 0x8f429780910ef6 0xdcc1b583d10a62 0x71c43c849b06ca)))))))) (q (q (q (q (q (q (q (w 0x132426181cb039a 0x1dec0d189cd0586 0x21242bb823d029a 0x14bc04882c50ae6) (w 0xf4429740238a62 0x5a640985da823b 0xe6c27842c585a6 0x21e628685131027)) (q (w 0x11fa462c8dd06a1 0xd0438649d188ba 0x117423c470d8e22 0x275619d847e93a7) (w 0x3823fcc7f90ab9 0x24ac2c849d78052 0x276627184c29257 0x1ca2adc7f90ab5))) (q (q (w 0x136c286405b80b6 0x276e32d84588ff3 0x5321a9c3d506a5 0x164a4eec299053e) (w 0x115437a49df8a8a 0x1c41ce806093c3 0xe7c27749e380d6 0x312277c5930b2a)) (q (w 0x165a4f2c40b10e2 0xdbc44749e78f4a 0x15ea4f4c5750aee 0x157c1f78335111e) (w 0x3f421d49e993d2 0xcd419b83b893d7 0xeec19983bc93db 0xef624184fc8777)))) (q (q (q (w 0x11e423b83610f8d 0xb407047c7894a 0xcba4f8c14113df 0x14324f9c17d02f6) (w 0x13a44c749f5892a 0x4160248104931f 0x27de2a982f10b25 0x164a4fcc7a50b29)) (q (w 0xa7c2ba49fb89b6 0x27fe2a9859093fb 0x11a2500c3b50671 0xc0c2ca46358c6a) (w 0x281622485909407 0x1d3a503c1990971 0x6a2504c36f06c6 0x85c0114a0b8096))) (q (q (w 0x126c19c42178a62 0x1ede3db8728941b 0x16623c7c78f0e1d 0x166a507c8ab060a) (w 0x1b4a3adc4550eb6 0x8a2508c727082e 0x14ae121852b0122 0x21ba508ca110e39)) (q (w 0x39a509c40706ca 0x268250ac027017a 0x102c297808904d6 0x9ae34e897d0792) (w 0x21e42ba83ef1271 0x128c43c49398af6 0x48e096812292fb 0x15ea4d0c2990299))))) (q (q (q (q (w 0x280a50bc40706ca 0x13842cb4a198a9a 0x13741be84c49437 0x7c40fb814c943b) (w 0x288604d80e8943f 0x20ba511c5570671 0x1d0c4f385950736 0xfcc48d482f86d2)) (q (w 0xe5e02083969237 0x226a512c30f0de5 0x1684488489b8a96 0x20962cf88249223) (w 0x207a4a2c59d1289 0x16744bc481f8b3e 0x285e20f8a1692f3 0x25f23fdc59f0ff5))) (q (q (w 0x1674427497d828e 0x18c0028064909f 0x1962cf84d080c7 0x2392268c5a30b01) (w 0x168416245818b42 0x1a742b08530858b 0x22a600b88a891cb 0x220e3a7845d1105)) (q (w 0x13c2513c45508d5 0xd0423644f18666 0x28ae24088789453 0x12ba256c4f10959) (w 0x1302278c47911ba 0x6a2505c4c31416 0x1ec445d804b037a 0x12464688490945b)))) (q (q (q (w 0x13ca468c24d0ae9 0x11fa517c4c3072a 0x156c49848c5918a 0xfa42af4a3189d2) (w 0x17662ec86129467 0x21c2309c53b0df5 0x3fc21d4a3587a2 0x40e1c18102946f)) (q (w 0x20aa2adc55b0b25 0x28e6205840f06c6 0x15da1d7c3af1049 0x15ea51dc55107da) (w 0x10ea51ec36b06d2 0x12b443c4a3f808a 0x16743528944895b 0x29064b4857a8b3b))) (q (q (w 0xa7c24e8a438aea 0x291e106825c948b 0x27f62ba89fd1341 0xa4e14782930299) (w 0x2926023804b1045 0x3ac1df87d90575 0x14323ecc43b086a 0x144a525c5750b16)) (q (w 0x128c526c57b105e 0x139c4f34a4f83f2 0x294e2a88a518672 0x16542738a3b0671) (w 0x29342508a530b26 0x164c28285749477 0x294e3a481d6949b 0x29560e9866f140d)))))) (q (q (q (q (q (w 0x82526ca4d1475 0x1a240e94a57892a 0x154c0a646898a42 0x28ec0f98a4f149a) (w 0x148424088ec9477 0xbec17f814c91db 0x15d2527ca3b149b 0x128c5254a598a8a)) (q (w 0x28ee51d8a4f03f2 0x96a330c1990cc1 0x11540ac8a07101e 0x13a40a6480f841a) (w 0x292e51d829f0532 0x124c1c683df0cd1 0x1494290835902ee 0x74c235846f097a))) (q (q (w 0x1e5422a8199101e 0x1fc430086730eb2 0x564106825b0bfa 0x203e4ee8a3a8cd3) (w 0x1b4605980a70da1 0x28ec2c9856f0a19 0x292c40782ff03e6 0x16ee0ac85ba901f)) (q (w 0x47c08c803d00bd 0x1b3405486f0807b 0x4cc360405f8da2 0x7543c383a28267) (w 0x132c1bb84ba8da3 0x26761e8899c8de3 0x27761b2836f0f25 0x28ee1b083690f25)))) (q (q (q (w 0x1a543c984711425 0x208c4ee83390d22 0x1a561e88439109a 0xe9a4eec59f0b35) (w 0x2cc12f4a4b8682 0x48e0778122949f 0x276210dc21b1179 0x79c19048bd8346)) (q (w 0x5cc11b814493b3 0x297624e896294b7 0x297e3c785530f79 0x1c52530c1e50c41) (w 0x1caa363c6c70e82 0x75c3b686f702b2 0x298e2668a068e83 0x1bc03681850401))) (q (q (w 0x80613d8342830b 0xb82532c3410749 0x7ac34942df85be 0xd420f5c2370a86) (w 0xb8646e847f137a 0x822a1c6730971 0x3cc2d4469382f6 0x29a624a857494cf)) (q (w 0x11e226ac5d709a9 0x25742ed4a6b8902 0x1f7624087dc92bb 0x15da536c4110d6d) (w 0x16a2537c5490532 0x12643fc4a71815e 0x165c45b88aa94e7 0x7c0644a7589d2))))) (q (q (q (q (w 0x29de04b80c8803f 0x29e62c788b70f49 0x14fa53dc0ef056d 0xfc408f453f8a72) (w 0x29f62a2859487e3 0x1e9253fc5890ae5 0x79c2c04a8186de 0x11bc1ac84929507)) (q (w 0xe7c19c435988d6 0x299a249c5110f9e 0x5442d88a6781e2 0x27240ec82db02ae) (w 0x16fc2f9886d056a 0x2ac53849c98bb6 0x55c0a8820a94e3 0x5a2542c191032e))) (q (q (w 0x117416141698332 0x2a264288814950f 0x14424fec49d13f9 0xfb42494a8b89b6) (w 0x2a363b481d48927 0x2a3e0de81c70989 0x144428984eb11ed 0x28061d98a009523)) (q (w 0x66415a4a939522 0x7ec0fa814c952b 0xad403d822e952f 0x231c44f422f8572) (w 0x29f41b788aa9533 0x39254dc5df14b2 0x53c13840e5805a 0x2a7e1da8814953b)))) (q (q (q (w 0x144a456c8ad09b1 0x227a550c497076a 0xd8c23e4aa38766 0x126c213857a954b) (w 0x1a1425e4aa7852a 0x2aa622a84bd90d6 0x249a555c66b06b1 0xa34510421f843e)) (q (w 0x24e649c850c924f 0x3d236ec27b0db9 0x7622e2c5af0b8a 0x19123b4c1270ed2) (w 0x1f41e280f50b8e 0xb962ec82e481eb 0x206a272c4e50989 0xd0430845c784ea))) (q (q (w 0x72c0e189f48bb3 0x2ab60d184e48c23 0x1c8a557c3730065 0xdbc2154ab18b3e) (w 0x2ace2bb857507da 0x1b3613c89750d99 0x208613c88210d9d 0x15da4bac1a31399)) (q (w 0x5643d14ab58536 0x2ade0fd814c8f47 0x1fda405c80b0a45 0xe641dc4ab983ca) (w 0x294e529846c9577 0x76255ec4950af5 0x90c0a64abf831e 0x2b0e16681ce9583))))))) (q (q (q (q (q (q (w 0x2b16223809d022d 0x144a563c09b01bd 0xa444914ac98932 0x2d62e180b49597) (w 0x277a2e1c5c7063d 0x38a2e3c4e3060a 0x740734acd8136 0x1fa63f48260959f)) (q (w 0x2752568c04f00d9 0x137c0e749d588a6 0x19520d1c0570346 0xac06f4ad3841a) (w 0xa6c2a4857695ab 0x28a60ac8a2895af 0x38a36ec6dd0dd1 0x4a56cc425013a))) (q (q (w 0x72c43c401382fe 0x72408b4adb8a1a 0x15242ba41c98612 0x2b7e1df843c95bb) (w 0x289a570c1bd0299 0xbfc5184ae382b2 0x2b9e0f9814c95cb 0x2ba60a582fb09dd)) (q (w 0x2bae38381990e65 0x1c1a304c1990c11 0x4bc37146bd8d7a 0x2bb61c1800a8e0f) (w 0x254a577c4db1295 0x7c41974af1851e 0x52c5724af3827e 0x2bd626d8a0a95cb)))) (q (q (q (w 0x10ec21f852d1139 0x2bde20f84aa8a5b 0xcba579c2fd15e5 0x132257cc2eb027e) (w 0x17042b54afb834e 0x259e4b384ee8ad7 0x15aa49fc2ff127d 0x4fc08c4afd8906)) (q (w 0x10b619d842c95ff 0x7e443cc49910f1 0x26141974b01828e 0x3f408d4b03827a) (w 0x2c1e07e8114960b 0x19c0374b09809e 0x1de63bc81d49617 0x2912572c80f15c9))) (q (q (w 0x169c3b34a458292 0xef62d183bc8ecf 0x28c20d1c1f50345 0x4dc5304a318296) (w 0x134e2d384d294c3 0x8020d1c2f30345 0x167c32b42018b4a 0x2a4e0fa8a928caf)) (q (w 0x532182c30514e9 0x229c51141c18382 0x1c8253ac7a50b2a 0x7a43624b0d899a) (w 0x218a575c19915d6 0x72c5174863825a 0x2536001894c945f 0x1b02256c4ad0f91))))) (q (q (q (q (w 0x4b437147078e0e 0x2c461e88434961f 0x1db253dc2dd14f5 0x40ae4b138be6) (w 0x62ea87710bc2 0x37a2eac0c10f55 0x14ca2f0c0970276 0x113421c4b158792)) (q (w 0x38c3fa80de962f 0x2c66060899c8feb 0x1c4438b875b0e25 0x200c0df8a309637) (w 0x18644024b1d95ea 0x6fc57a48058b82 0x12042874b1f9006 0x260612189808a1f))) (q (q (w 0xdd23bac3f30ee9 0x1dc2017c4a5005e 0x23c29b47718362 0x152c58a408f811a) (w 0x2c86202843e962b 0x2c8e418837f0869 0x10d2592c1e709f9 0x10ea593c8310706)) (q (w 0x19fc33b42c18582 0xcdc1e688308cff 0x2cae4d787929653 0x25f2596c4951201) (w 0x295c24a847902f6 0x208641086ee965f 0x2cc600d80170819 0x1ae609b81310d71)))) (q (q (q (w 0x1b3a599c1330da5 0x1b2a096c6e1025a 0x17bc0ec46cb826a 0x193a59ac1590bdf) (w 0xe7c416464f8732 0x2a3c3274b378732 0x128c48f4a8f8726 0x9960448264923f)) (q (w 0x2ce62b984710a5d 0x1c8a365c1310d95 0xd2c4214b0d961a 0x1c3c09886e29677) (w 0x25c05c80e0967b 0x2d0626d88b6967f 0x2b9a5a1c78d0575 0x7cc28a4b4583f2))) (q (q (w 0x88c3bd8a208a2b 0x14562748514968f 0x1aea096c6cb0259 0x1bba365c6c302b2) (w 0x21e25a4c711166a 0x15c0d64879828e 0x2c343944b4b809e 0x1cb40ac86f8961b)) (q (w 0x1cb459a86f8969b 0x2ac655887288e5b 0x279a3cdc79b024d 0x128c2854b4f89b6) (w 0x12542748a4096a3 0x258a520c9f514d2 0xa6449e49638946 0xa7c4b58962927b)))))) (q (q (q (q (q (w 0x25ae40781490946 0xffa439c8730cc5 0x98c3bd4b538c96 0x1dee0ac87e884c7) (w 0x24ca548c1f31521 0xe9a3c2c5450f0a 0x100231ac3410c6a 0x924519479d8f3a)) (q (w 0x45a5aac887157a 0x9241524b57809e 0x2d6e3a2812496b3 0x14aa09cc0ef0272) (w 0x2d762bb82710622 0xe921dbc391076d 0x3bc0924b5f8f6a 0x2a36546812696c3))) (q (q (w 0x1f61ee807d0c4d 0xdc00781730365 0x4940eb81d500ea 0x8d43b185f3024e) (w 0x126414888da82e7 0x1544443416182c2 0x197c0e3885c8367 0x5e60bc84908c4f)) (q (w 0x188c19181730641 0xd944478b5c82e7 0xa54206840b0af6 0x1d0c039488f8846) (w 0x3ac09448db81c2 0x174e2e9812896c7 0x134a5b2c39b0989 0x176c2e086230d46)))) (q (q (q (w 0x1ca269c5a105a6 0x21b206cc11701b2 0x7a40ea4b678332 0x2a8e1da8aa296d3) (w 0x16525b5c1c314f1 0x115439a4b6d848a 0x2d7e5af812696df 0x2dc639185a70e1d)) (q (w 0x1c8439286690de5 0xbd40a64b738e3e 0x1e3c4fb859316eb 0x5325bcc4a316ef) (w 0x9140a64b7b8536 0x2dfe3c7898f16fb 0x165c406898f0299 0x1dbc0924b818f1e))) (q (q (w 0x2e1616583129707 0x15d226cc67909b1 0x24d4048826306de 0x19e62a287af0a5e) (w 0x60c0a6891716e5 0x144c2ba84e904e6 0x19e427a85630a16 0x1ef45b882ab08be)) (q (w 0x25944b04b738f1e 0x16245b949618f4a 0xdbc4e5841f11ce 0x19e44b08333066a) (w 0x2dc43de878f08be 0x1e944b246798556 0x1e3c33c88e1107a 0x2dda33ccb710f7a))))) (q (q (q (q (w 0x136c3be8b510ada 0x23865b887bd0f1e 0x1ef4285856d16f1 0x4b4093496596e2) (w 0x1654326844d0ec6 0x60c02f8b7f07fe 0x2dc43de83110aea 0x239a096c71d0f1e)) (q (w 0x4b45b9c5450b12 0x258419a87cf06de 0x240c47d871d0682 0x1c04470896509ce) (w 0x10443c7871f0cf2 0x2952096cb710f7a 0x10c416587010332 0x53c0b38005035a))) (q (q (w 0x14cc19c836308fa 0x5342ca823d07da 0x29640c1829316fe 0x240422984630a8a) (w 0x132c273872111f6 0x197c313877d03b6 0x1e3c096849510ba 0x1a22096cb710f7a)) (q (w 0x1c020d6c159041a 0xaf44f346798622 0x2340488996857b 0x27fc44482bd0452) (w 0x2dc43c787430a0e 0xaf609683690f7a 0x63c0cc84c50e41 0x5ec13880a3151a)))) (q (q (q (w 0x70c2b8876f029a 0x27fc0ed89e70b22 0x2dc43c787430a0e 0xaf409683691336) (w 0xb0215ec6790f7a 0x2dc43c787430a0e 0xc4c09683691336 0x141c4ff8a97057a)) (q (w 0x1d0c5b887bd0f1e 0x20f441842bd825a 0x1e3c50083b307ca 0xb06096874316e2) (w 0x147c34787631705 0xefc075853908aa 0x10d449785910e42 0xee41cd899b118e))) (q (q (w 0x2dc44f689330e4a 0x118433cc7bd0f1e 0x24cc1cd89f50e3e 0xaf416089ed0772) (w 0x1d0c5b887bd0f1e 0x762096c12d06d2 0x6d415c42bd8f0e 0x1b3441041b58376)) (q (w 0xfc02583a08377 0xb061068260807f 0x382344c0a916bd 0x284c2b940a18142) (w 0x11540d64787910e 0x14e422a868a9043 0xf6445785730e3e 0x1c9439084cb066a))))))))) (q (q (q (q (q (q (q (q (w 0x1ef409687b308c6 0x139c1c2800906ee 0x165a1c2c78f09b6 0x1a2e3c784491186) (w 0xe8a40bc33b102d 0x265c1bb80eb0d3e 0x29fc4e5469f886a 0x112422283390942)) (q (w 0x1e3c3de812d16e2 0x23863bb871c9187 0x5643cd80a30166 0x24ce3de8a3d04e6) (w 0x1432344c3410d11 0x25863de8b710942 0x9a421889991709 0x4b420684070116))) (q (q (w 0x1f02134c78f0b1a 0x24cc059871f1362 0x11f4344871e8863 0x1bcc14a82670da6) (w 0x2494134871d0862 0x16244b081db0306 0xed41b08a3d0ae6 0x12843d988c30752)) (q (w 0x11342228b3d0672 0x1ef45b8812d0892 0x261c5a042678f1e 0x1e1448b88e7029a) (w 0x1e3c19983350942 0x4b43de891f04ce 0x1a2c19c426996e2 0x15cc0a6855109d2)))) (q (q (q (w 0x1ef448f878f122e 0x19e2218cb71025a 0x140c38f84611546 0x1a7c49a8431092a) (w 0x99c3de8b7104d2 0x2042281c3a90f1e 0x260c21a88870a8a 0xe8c53283770e3e)) (q (w 0x1bcc0f685cf0c6e 0x2dc409683a90a06 0xfdc133878f0f7a 0x1df42738b728a07) (w 0x221c0d984950cbe 0x100445083a68d13 0x17342e786470c6e 0x1a82345c1ed0166))) (q (q (w 0x10d44cb837701d6 0x1a8626d8a988d3f 0x1d8c3c2c0eb0249 0x11a41bb86630876) (w 0x1a8439084550c6a 0x1a7c49a872508c2 0x1bcc13484310902 0x1a2438f83410d16)) (q (w 0x2dc409683f70a06 0x9a63c782670f7a 0x70c3dd86791701 0x139c2cb880d029a) (w 0xf1c49a833908c2 0x10c424a8a130e3e 0x2dc4096891f04ce 0x25821fbc78f0f7a))))) (q (q (q (q (w 0x53427485970386 0x247c1fb84a1122e 0x1e3c3de8b71025a 0xfde134871d04ce) (w 0x10ec19d8377074d 0x49405180eb081a 0x1a343b18637024e 0x21240a644318d1e)) (q (w 0x140e096878f1256 0x1c7c22a87810e41 0x1e3c28f84531226 0x18d63de8b71025a) (w 0x16542bb82450a05 0x1d32281c12d0f1e 0x244c0a6871f1242 0x2dc4096878f05ea))) (q (q (w 0x148a33cc4530f7a 0x279227dc7a109f6 0x147c15183bf0202 0x1c0417a8679029a) (w 0x1bcc13984fb041a 0x14e4096843107ee 0x140c2a287250aa6 0x1e3c13382690e3a)) (q (w 0x26cc39041018f7a 0x1c7c23086a1077e 0x15ec55e84a11426 0x14e4096843116e2) (w 0x1c7428185450e4a 0x1ef43c7826704d2 0xefc1c2863487ef 0x165c27388bf0672)))) (q (q (q (w 0x1c941fb856f0202 0x140c29c85510a8a 0x4b4134871d0862 0x1e3c13387bd16e2) (w 0x9a6274891c8203 0x4d636981350e1d 0x3a4073801d14ed 0xa8c015862b031a)) (q (w 0xe16251891f03f6 0xe140a68a5f1405 0x1dbc59e8269026a 0x2dc409681010256) (w 0x406133878f0f7a 0x1ecc43e892108c5 0x1e8c376412d8946 0x164a133c7410e06))) (q (q (w 0x5ac37143f78ade 0x10c6080870f0e02 0x13ee29087d70d61 0x11da25fc4bf11c5) (w 0x1002281c88506c2 0x26d4435456f8c96 0x19e643085da8c6b 0x1a2602c83b300e5)) (q (w 0x172430c85c30f05 0xda405045c3824e 0x91446840a1866a 0x1a2e14c8adc86d3) (w 0x15ea350c90110f9 0x1aba3a0c57316b2 0x167e266859f0b82 0x1abe2ef89031565)))))) (q (q (q (q (q (w 0x17a60f385e90ecd 0x177a3c0c01902d9 0x24411347839206 0x52c2a984ee8f1f) (w 0x199e0bb866689df 0x142c0ed84810c39 0x1d0c096461d8a22 0x52426d85970ab6)) (q (w 0x118c23084990efa 0x63c0ed81d48f43 0xdb40a180a08f7b 0x50e1be8a368143) (w 0x161a1b6c1e502e5 0x2bac35e45878d4a 0x492352c1d703b2 0x18ba35ec6b50b7a))) (q (q (w 0x1ad2317c3ad0756 0x161a408c34116a6 0x41421c458785a6 0x4c40b54105886a) (w 0x21861788b7482d7 0x1bfa450c10110d5 0x135245fc70904f6 0x163c42b44d5871e)) (q (w 0x83443648578396 0x74e0f381d290db 0xffc20083db0789 0x165c0df84c2878b) (w 0x23460dc84d49187 0x2332480cb5b0641 0x4ec4f748cd8722 0x2a2c0c3877c923b)))) (q (q (q (w 0x24861998b3a923f 0xdd2499c18f0da1 0xdc4415449f893e 0x4521b8c0df01c6) (w 0x20cc2bd493581ee 0x1ca419c5750aa2 0x1e740f649618282 0x1d0c249479d8166)) (q (w 0x13ee22a84fa8927 0x20923a6c74d0e3d 0xe445b2482583ce 0x23ec48180c692cb) (w 0x266608086b4818f 0x1c3c3918b0d1649 0x62c47449b18202 0x1cec0f3871a9367))) (q (q (w 0xe061c084c4936b 0x1ed609387b5074d 0x2cf43b780fb16ad 0xdac1db49cb8256) (w 0x4ac035876e876f 0x1cfc59987c093cb 0x29a421282a493df 0x52c54985470d6e)) (q (w 0xd740bc42a5828e 0xa3c2a48a6882f3 0xfbc3e7842a851f 0x2a3e7ca69157a) (w 0x15144b349ff811a 0x284e07787789407 0x1c4c38884fb0e2d 0x112445344fb8202))))) (q (q (q (q (w 0x29561e685328e2f 0x2c5c59e4a5f8a96 0x7dc14e832e94ef 0x1b8409786be94ff) (w 0x151429746b98d72 0x29fe0a08a7e8dc3 0x2762486c5a11219 0x7ec0b045a78b4e)) (q (w 0x27661998b3682c3 0xba09cc1310271 0x4ec1c2402f866a 0x18762d2861c870b) (w 0xc822d2c5a51009 0x2bf2190c3150202 0x40458d45a38b46 0x29060a58a40900b))) (q (q (w 0xba2c3c5a10b0d 0x4043e6402f876a 0x2a2e0808b488b43 0x2402447c0bf111d) (w 0x204064490183ca 0x217415288128103 0xe7c4ef42a593ea 0x22941d148138b2a)) (q (w 0x2a8e4d3871c9533 0x2692293c527080d 0x17d40f749a585b6 0x63c3b441ef8bae) (w 0x17d627585108baf 0x14ca4acc2fb12b1 0x151c59c426584ca 0x2b7658786d29567)))) (q (q (q (w 0x1892575c9810299 0x1b4c3938281014e 0x7260e4811895fb 0x211257ecafd0de5) (w 0x2c3e37986d3014e 0x1c8c393874b12e1 0x22fc37649718f72 0x1c5413d87388ddb)) (q (w 0xd841dc48bf8df2 0x143428984e71402 0x17a62f487229637 0x2c9653e81cb1111) (w 0xe8a59bc27b1219 0x12de25b86758cea 0x2cfa59cc0b90bc1 0x2e40494b3b8ea2))) (q (q (w 0x1b7c171870a8127 0xd041fd46eb8dd6 0x2cfe02c811a8e17 0x270e21d89c3087d) (w 0x70626081c10991 0x132613087990801 0x23ea3ccc0b30de9 0x11c47184c509c2)) (q (w 0xe0c21a843b07ca 0x165c46a84c49693 0x11245a4837d09c2 0x2d26481890a91ab) (w 0x257e1f6874312bd 0x236220cc3db0831 0x13745a848d98706 0x85e2a4821696a3))))))) (q (q (q (q (q (q (w 0x102c21c80870015 0x2c441e888710706 0x2d4e2a38338810f 0x1e625acc2170381) (w 0xfee1fe83fb0682 0x24d23ccc38f0885 0x2241154935812e 0x12544af890496b7)) (q (w 0x102c23a8b5c96bf 0x11d605f8295081a 0x144424084cb0d31 0x2cc2dd46998a26) (w 0x91c07045bb8682 0x15144244b5d81ce 0x2dc60cc895c96cb 0x5325b9c1f91591))) (q (q (w 0x1b1c1d74b7596ca 0x2db21d7c7150d7e 0x1c1a946bf8492 0x1b1e28b890686a7) (w 0x2172461c4e31185 0x1c02483c9f50736 0x4e6371870f0272 0x29f42ef8b6516f9)) (q (w 0x2dde22e808e96db 0x112627384490b2d 0x2802573cb0115cd 0x194e32984930d6e) (w 0x2de638284550e05 0x20f24f0c9e10ded 0x2f4005483d8e2e 0xe9a5bfc0b916fb)))) (q (q (q (w 0x179c0cf4b818c72 0x2e161e888a89707 0x295a5b6cb2516d9 0x5ee4e389f502f6) (w 0x25725c3c48315c5 0x1aba542c655150a 0x62c55746af8a8a 0x25fc5048338955f)) (q (w 0x1d863b0850092ff 0x1b92504c3e501c1 0x204a5c4c73105c6 0xdb42ed48138a8a) (w 0x1c8c541872886db 0x76c5614a838e02 0x2b1a561c323063e 0xfac504428d851a))) (q (q (w 0x165449583069413 0x2b1e26f84c4860f 0x2e2e1b9818b095d 0x1162517ca2f0985) (w 0x78c2d885dd166a 0x664531876d03be 0xd8429388ae88b3 0xce449b86b30672)) (q (w 0x23ec35b88870f66 0x11e2293c495120e 0x235c23e46938d26 0x9942bb46b38a0a) (w 0x9961e485470816 0xcd420d83c910dd 0x24de17e814c91af 0x165a5c6c44d146d))))) (q (q (q (q (w 0x3625c7c2f509d2 0x2cc3b440d98276 0x2e4e0c78a8c9723 0x2d3a3c6c78d16c1) (w 0x22dc4f34b959682 0x189c24a8502972f 0x19e415786249733 0x2e6e18a8101108a)) (q (w 0x105e14584170b49 0xefc21d837710b1 0x7622d2cb17089a 0xf443cb48598be6) (w 0x14ec2cf47978e4a 0x1174463898a973b 0x27464e887249317 0x2e7e47d82650671))) (q (q (w 0x1dfa2c3c4cb0b0d 0x6644e4477f889a 0x83410284589743 0x166c5d085f30ce6) (w 0x23ec59544598bb6 0x1c925d1c44b088e 0x25fc0434ba5934e 0x2ea611a85b0974f)) (q (w 0x1fa24f7c4c713dd 0x27be4f786f9169a 0x26aa5d5c299049d 0x4024d5c101061a) (w 0x1d245714bad861a 0x289408047498eca 0x20ee41d8748944b 0x1b4a5d7c0b31449)))) (q (q (q (w 0x2ebc38e85d1014e 0x5642f685b904c2 0x29a438f8a250eca 0x1edc0a682990486) (w 0x7cc0fc81db0406 0xdc43694bb18202 0x2bac2c984e7014e 0x1bcc0f981f9065a)) (q (w 0x90c0518101061e 0x2ece4d58bb10482 0x2eca5dac0b30de5 0x7e40f9814d047a) (w 0x87400f4bb38202 0x11f4599846306e2 0x14142738a8d08f2 0x8f41968aeb0b26))) (q (q (w 0x1c7c0a782410486 0x1bcc10185ff02b2 0x7cc0a68bb3061e 0x7f44d58bb103f2) (w 0x164a00fc1db0202 0x1c7c00f8aeb0d66 0x2ecc2ff814f02b2 0x2ec4379814d0486)) (q (w 0x76c10189ab061e 0x7e08081f303f2 0x4bc509421d9562 0x89450187b8825f) (w 0x87418689670486 0x7e080830f003e 0xa8425c805f0cfd 0x14bc357845304e6)))))) (q (q (q (q (q (w 0x22404884cb1472 0x151453e881313be 0x1bcc27782250446 0xc34101830f0f72) (w 0x265a10ec7210202 0x1814130814f10a2 0x2dcc25c80b30cee 0x534229845f0e3a)) (q (w 0x24c429784cb1472 0x22410185930b2a 0xc3c1118091011a 0x1dec38f43718202) (w 0x1c7456080b30f8e 0xce445b884b09d2 0x80c1b885290a96 0x8743798721003e))) (q (q (w 0x88c04880891356 0xdc6080830f061a 0x1dec0a788510e3d 0x40418786f30fd2) (w 0x28c5d788e08bff 0xd0426445ff8bfe 0xefc3c9871d0166 0x117c38f852f02b2)) (q (w 0x17fc289849706ca 0x90c4c084930f4a 0x7c101844906e2 0x26ac10e830f0de6) (w 0x21cc57142438202 0x144c38f848102b2 0xc3c37985ff11ba 0x1c7405987a50202)))) (q (q (q (w 0x24432781671472 0x2d6c0a48981000e 0x1c9423182250456 0x1c8410e86f30486) (w 0x26ac080830f061a 0x289210ec01f0406 0x194c57f424392ae 0x90c38f813315ba)) (q (w 0x21411286d302b2 0x8f415087e7011a 0x26ac187827304c6 0x28943db830d0406) (w 0x7c10e8ab10202 0x29a42948462803f 0x14ac2054243965e 0x1b4c38e84230ba2))) (q (q (w 0x1dec05180a70166 0xc3c00f82430e3e 0x2ac418682031356 0x40410e8a250f6e) (w 0x26740f6871c803f 0x26ac15a860f0b7a 0x876101801f059a 0x2b74383829d15a9)) (q (w 0x214380821d0256 0x5343798089011a 0xc0417f8949044a 0x8fc080830f05da) (w 0x184438f421d803e 0xaac304830b02b2 0x90e51287b7059a 0xbf438f8b010299))))) (q (q (q (q (w 0x1c04304824302b2 0x40410e8a25175a 0x7c11f82cd0406 0x27f40a6421d8e42) (w 0x1514370824388be 0xbfc4a482250122 0xc3c3dc8ab105da 0x7c10e823f0202)) (q (w 0x2cbc3458462803f 0xffa048c30f092a 0x214419d833914da 0x12e210ec14f08fa) (w 0x198c33b8a270fba 0x26ac392845510b2 0x89651281590e42 0x2a441d48a651545))) (q (q (w 0x1a744be8549029a 0x1edc00f81010a62 0xaf41b2c46508be 0x89451281591356) (w 0x2ccc05387c0844b 0x208439243718da6 0x26c5d585390a92 0x1c0409786e306e2)) (q (w 0x7cc360814d175a 0x8940ed81f903fa 0x7c4d5810102b2 0x4be51287b70e42) (w 0x1814323821d149d 0x1f3c33b867104e6 0x2d2425c871d00be 0x118c48384cb0a4e)))) (q (q (q (w 0x2b9c286851308a6 0xc3c24a8b2f0122 0xc9c08040918202 0x1c942408a26843b) (w 0x209c10e836515b6 0x7642f886390bda 0x24438f8159025e 0x26ac51287210f6e)) (q (w 0x4be29b87248123 0xce417d85570b29 0x40427484e7029a 0x896406814c843b) (w 0xd9610e81011296 0x83451385ab0569 0x1126526810086e3 0x56416683710e01))) (q (q (w 0x120438f89e7061a 0x1bcc42d894b116e 0xdc608081f9061e 0x132608081f9172d) (w 0x3ac38e83771045 0x18e415c8a650746 0x7642f585f10f16 0xc3c37981590752)) (q (w 0x14441b887250202 0x132416682ed0e02 0x2444d5894b0e3e 0xdc608081f90e42) (w 0x1c74514885f14c9 0x17c44138639134e 0x7c4d581d90bda 0xc3c379815903f2)))))))) (q (q (q (q (q (q (q (w 0x1326232845f0202 0xae407588a5096d 0x114c25c86770b7e 0x26ac42b858b0a62) (w 0xdc42658721003e 0x1c040fc8ac90752 0x404264871f175a 0x19d425d44b78122)) (q (w 0x2ebc09587688a4f 0x28ec0a789f30e3a 0x26ac52f833910a2 0x2b241b884e7003e) (w 0x7e404884c90e3e 0xb3425b44c98202 0x205c1d244b78992 0x126456483a90c12))) (q (q (w 0x19cc25c84550e3e 0x83415a860d0c6e 0x1bcc16682ed0e02 0x132608081f9061e) (w 0xfa40538b630879 0x29fc2ca87630da6 0xe944f684450c76 0xc3c379833b1636)) (q (w 0x12e221ec10103f2 0x56422a81d90cde 0x149c1bb843c8a57 0x126456484770752) (w 0x118c264852b0e3e 0xdc426584b70e4a 0x1bcc39089ab03f2 0xdc6080830f0122)))) (q (q (q (w 0x279c10ec7a50439 0x8343ec443d8892 0x14e4392830d0e02 0xc3c379859512b2) (w 0x8438f44b78202 0x1bcc28b852b08c6 0x40439089ab061e 0x1c1c5c844c986e2)) (q (w 0x1c743798851029e 0x14de080830f1476 0x1c7c0ac82bd14c9 0x1c9451d871d0a6e) (w 0x53425b844d0992 0x112418786f309d2 0x149c21e83b506ee 0x40439089ab0752))) (q (q (w 0x1c0215ec09106e2 0xc340a78baf0582 0x1c7c457847b0e3a 0x16e439284630a56) (w 0x7540a685ed0a9a 0x164c5cb81db03e6 0x112418786f3057a 0x1c844d5843d06c2)) (q (w 0xdac04883710202 0xaf60488371087a 0x14d41df8baf0801 0x120428a814d0a9a) (w 0x269c38e83411452 0x1c942f68647104e 0x1c7c0ac852b03b2 0x1c8400f89ab08be))))) (q (q (q (q (w 0x4041b8830f0de6 0x821b5c2bd0122 0x17ac34284b908a6 0x125c28981db03aa) (w 0xdc418787211356 0x10f61b582bd0202 0x145c3d28ae506c9 0x10f41b881010122)) (q (w 0x1a74528436586d6 0x874288436b8892 0x19dc2f981d503b6 0x1c941b584530972) (w 0x26ac15e843d06ca 0x2441b88721003e 0x256c40a8a74843b 0x203c22481f3029a))) (q (q (w 0x120428542bd8202 0x1c8415e871f0e92 0x26ac0ed830f0de6 0x7cc0a6895b0e4a) (w 0xdc4224821d0996 0x1c0215ec0910202 0x14841068365861a 0x12cc2c9853906d7)) (q (w 0x1c9415e83a90da2 0x5342f587f112b6 0x26ac0ed81f303aa 0x132c18786f30e42) (w 0x2441b88449043a 0x8742658b970202 0x24604883710892 0x4ba10ec20b0569)))) (q (q (q (w 0xaf61df84530a3a 0x20ea1b8c2fb09dd 0x19a40d682730a72 0x17ac34284b909ee) (w 0x158c3b284550e92 0x5342768596835b 0x237424e88ab0672 0x27bc3b4814f08f2)) (q (w 0x26ac187844f027e 0x4ac048810106e2 0x48c0778b42887b 0x32c053843d0dc6) (w 0x1c9410684631356 0x10f6080830d0e02 0x1b8c0778b4316c1 0x4ac21e86d3027a))) (q (q (w 0x1c04392820d1356 0x1b8a21ec101061a 0x261c077844f889a 0x12743c5814d0576) (w 0x1c7c0ea86930bd6 0x26ac18781db035a 0x1c94106846306e2 0x244080830d0e02)) (q (w 0x1dfc0e68596835b 0xaec37180eb089a 0x17f42de878b0246 0x1b4c0538a470c06) (w 0x9cc14f82a1029a 0x83421e81ad065e 0x1c041b889ab0e4a 0x6b60488101061a)))))) (q (q (q (q (q (w 0x104420f89890e39 0x126c33885730c8e 0xefc1f383390972 0x204c229845f0996) (w 0x277c2a2865114fa 0x7c4d581ad0f5e 0x40418786f30e42 0x1ebc2a28242835b)) (q (w 0x109c21188848487 0x2b8a1b8c87d093a 0xdc438f845511da 0x16f43eb81230da6) (w 0x1834307860b0eb2 0x1c94231820d056a 0x534371829f0486 0x7c4d587210e02))) (q (q (w 0xbb417d82ff059a 0x289408081ad0602 0x6b62a68ae8803f 0x2ac4048801f0f71) (w 0x76c42f401f8122 0x1d640eb8a651452 0x193432485f30c6e 0x1174505409182b2)) (q (w 0xc345054243861a 0x130c1bb893286e3 0x283423043e78982 0x2b8426284c30726) (w 0x16242c6832f030e 0x40455885530bbe 0x10f62bb83f3003e 0x13040a68a6f08c1)))) (q (q (q (w 0xce426e8393151e 0x10f44b18abd0942 0x15dc00f810107e6 0x29bc2308370887b) (w 0x2d4c230447b8296 0x6fc3ea89cd0722 0x5340f98511065e 0x258c00f857708f6)) (q (w 0xce2259cabd0202 0x137425bc14d127a 0x258c25084b309be 0xcba259c01f0202) (w 0x138c2c5814d030e 0x1306558801f0202 0xbfc18089b30299 0x154c2a884c10b2e))) (q (q (w 0x15dc21e84b31562 0x10f608082a11216 0x12ce270856d1409 0x1306558801f1206) (w 0xa842608a5911a9 0x7c080830d1206 0xffa260c43d1562 0x238a048c3410122)) (q (w 0x404186832f145a 0x12541b4801f09ba 0x257c3af89f5168a 0x24438f84950cbe) (w 0x289448180b309ba 0x108c212871d0982 0x7c21e8411084e 0x1c7a212c1010542))))) (q (q (q (q (w 0x3bc483879f0682 0x1c043718baf1206 0x4f4196812b061a 0x108c38e8411084a) (w 0x1e9450d432d8202 0xcb45588903087b 0x1094194801f084e 0x129c0a643298202)) (q (w 0x130c1ca84e30672 0xaec290818f08a6 0x172c106878b0fe2 0x15440778b610e4a) (w 0x1c0437189530bbe 0xc3418786f31562 0x109409e812b003e 0xca42bb85391216))) (q (q (w 0x12da196c1010542 0x114c0c78395139a 0x209c3ca846b03b2 0x2d840ac85cd0b9e) (w 0x289438086e30e3e 0xcb44b18abd0942 0x4f4194890b0902 0xc3415084250256)) (q (w 0x23e2194c01f0202 0xcb64078a6f127a 0x63c3ac896d1399 0x7c130877b0c02) (w 0x151c52a442582b2 0x1094101820d0e4a 0x143419c871f0902 0x7cc26f88b713ea)))) (q (q (q (w 0x258c00f832d029a 0x2894053830d0e02 0xcb619486d30202 0xe4409985d70989) (w 0x11ec0a68a911526 0x29c4b1846502b2 0xca43698101144a 0x7c19684dd066e)) (q (w 0x23c424a88348267 0xcb419b81330e3e 0x4ce00f8101101e 0x14e413984530fc5) (w 0xc3c2b9857b0042 0xfda196c10114ba 0x10f21fbc101064a 0xfdc4a9814d05fe))) (q (q (w 0xcb452e833309c2 0x1c941868701041a 0x29c558801f150e 0x4cc37983290da6) (w 0x5321fbc101061e 0xce42a8893d127e 0x83419683f70936 0x7c5438a5d0e4a)) (q (w 0x29c18687011562 0x40418781330de6 0x2682196c3290da6 0x40449f85771092) (w 0x1c721fbcab1003e 0x148c1df84071452 0x114c19d82c30e4a 0x1d643f8846b08da))))))) (q (q (q (q (q (q (w 0x7c13086010bfa 0x56419486d3014e 0xc3c379832d0e3e 0x2ac41fb85390202) (w 0x230a161c4810266 0x48c0a686e3089a 0x180c2bd85bd053e 0x118410682610586)) (q (w 0xfdc2a985450e4a 0x29c196871f02b2 0x4cc3798ab10e02 0x404186801f061e) (w 0x1dea099c3290da6 0x119423084c3031e 0x1b4c18786f3014e 0x4040a6801f09c6))) (q (q (w 0x48c22742c39562 0x114c290868f0ec6 0x834161871f0042 0x15b42a285970e4a) (w 0xbfc49f84e30a72 0x2ac4099801f029a 0xc3c379830d0e02 0xb0e19486d30202)) (q (w 0x16541b784e11055 0xbec2a985750b26 0x15d2196c1010532 0x2a9445543f79502) (w 0x48c13086e3029e 0x148434787630c0a 0xdc4106845308c2 0x15b42a285890e4a)))) (q (q (q (w 0x29c38083f70a72 0xca4369830f0de6 0xcb4161829f028e 0x7c18681331562) (w 0x1d8c43141238202 0xc0429086e30d1e 0x7c1b8859708a6 0x1c0410680a71562)) (q (w 0x40418786f3061a 0x10f625f801e87ef 0x180c325834107fd 0x11dc38f815904c2) (w 0x23ec419871d087a 0x1c9410683f709c2 0x14e41f7856d0a8a 0x1bcc05387010822))) (q (q (w 0x51c19486d3061e 0x2ac419682c3053e 0x40400f830d0266 0x194439243f78246) (w 0xf943d68203041a 0x1b8c19c815901de 0xb3418084e10e3e 0x16542c8836f093a)) (q (w 0xa7c09183f70aea 0x1c04053832d0586 0xc3418786f31562 0xca4369801f0202) (w 0x1d6451441238266 0x12040ac82610c02 0xa6453485750e3e 0x1c944b5820d029a))))) (q (q (q (q (w 0x1b4c51280a70e02 0x23ec38e84df0652 0xc34091813309ba 0x1c7a161c101003e) (w 0x1c74161897f0122 0x4cc20884dd11f6 0x48c51280a7003e 0x2cca048c3290da6)) (q (w 0x10aa161c12b119e 0x80c29983e507a2 0x11ac331860504c2 0x29c099848106de) (w 0x56422983290da6 0xc3c011845d0e3e 0x8e0808a25003e 0x4042ba832b0a19))) (q (q (w 0xdc41068424865b 0x8c38f84610e4a 0x2441968481092a 0x29c1868701003e) (w 0x1b4c0808123144a 0x2e4c26240238652 0x76c193875f0586 0x29c00f850d0a16)) (q (w 0x2463698a250202 0x53c0ac847d0e3d 0xc9c1b182c30f82 0x137449c833903b6) (w 0xfbc2b6809109be 0x289405380230ae2 0x1b4c0998123101e 0x8e00f81010652)))) (q (q (q (w 0x1ee45778449169d 0x8c3db8101003e 0x75444583a28123 0x1a3c34685f30c6e) (w 0x24440a83a903b6 0x2bbc22484db172a 0x1ee43db8101003e 0xdac37941238046)) (q (w 0x1c944fd8539061e 0x2e540f9814d12b6 0x136c0808aef0892 0x8c3dc801f0f6e) (w 0x114c1f341238246 0x24440a83a90246 0x2bbc2248b9503b6 0x7c3db84db0202))) (q (q (w 0xdc2048c0230f72 0x136c0808b9503e6 0x7c01187b70f72 0x48c1768b1e8247) (w 0x1edc3dc801f0202 0x7e453c41238046 0x8c3db87b9149a 0x2afc26241338202)) (q (w 0x201c2a58a011336 0x11ac33185f30266 0x247c42d8b410902 0x1edc26d8a4d03f2) (w 0x1c7c0ac87b9003e 0x40418780230de6 0x244091846108a6 0x2e544ad8b448267)))))) (q (q (q (q (q (w 0x24409184610266 0x8c3dc87b709b6 0x1c9200fc101003e 0x2e7438a402386a6) (w 0x3a2048c71b0e26 0x4065c584af0312 0xeb4280831b0ad5 0x7c2e086810916)) (q (w 0x4ce00f86bc8247 0x1d82161c01f0f99 0xe7401e42ed803e 0x9161238245023e) (w 0x91e45c854f10a5 0x85a194c7b10e49 0xf44392421788ba 0x8a628b8228865b))) (q (q (w 0x1c921a9c5490e49 0x14c439243638a9a 0xdbe297872486d7 0x1c921d1c5330e49) (w 0x145c2ac43d188ba 0xfbe28b855c87cf 0x1c921fbc5170abd 0x145c23142218442)) (q (w 0x10ae2948724884b 0xc72191c01f0645 0x145c113431d803e 0x10f62a28724844f) (w 0x1592224c01f0ad1 0x7c2b3445d803e 0xf261e4872488c7 0xf621e6c3cd0e49)))) (q (q (q (w 0xf5439243d98a2e 0x11b600f84fe87ab 0x160a245c01f09f9 0x7c2c244b7803e) (w 0x8ae28b822a897f 0xc7a260c5470e49 0x7c310431f803e 0x137e28b86168993)) (q (w 0x118227bc8230e49 0x145c40444618a2e 0x13fe423872489fb 0x1892280c8930e49) (w 0x2224392450b803e 0x147645c87248a2b 0x1c92293c6b70e49 0x1d3c39245299166))) (q (q (w 0x14be00f85c08a57 0x176a298c01f0ead 0x7c3584533803e 0x14de00f886a8a6b) (w 0x166a2a2c01f0d69 0x1a743924547803e 0x152e44d87248a93 0x24122a6c01f1089)) (q (w 0x22ec392454f8a2e 0x155e3c987248aa7 0x1c922acc51711cd 0x145c471455d90ea) (w 0x159628b88a68abf 0x1fda1ebc3d70e49 0x26a43924567803e 0x15b628b891a8ad3))))) (q (q (q (q (w 0x27a22b8c01f0eb5 0x7c48c45838a2e 0x162647287248b0b 0x1c922c5c8830e49) (w 0x4743924593946a 0x166e28b8a30823b 0x1c922d5c9df0e49 0x145c2ad426b84d6)) (q (w 0x170628b8a448ab7 0x1c922ebca590e49 0x292439245db9346 0x17ae44687248bbf) (w 0x1c922f8c01f0ca9 0x28ec39245fd8d2a 0x18264ce87248bff 0x25a210dc21b0e49))) (q (q (w 0x7c0b4460b8a2e 0x183600f86aa82d3 0x1c92307ca7d0e49 0x220439246179536) (w 0x189654387248c43 0x2aa2324c01f1391 0x7c3d14651803e 0x195600f895c8ca7)) (q (w 0x2982334c01f1571 0x7c569466f803e 0x19d642987248ce3 0x2b92296c52d0e49) (w 0x7c2b5467f8a2e 0x1a3628b88048ad7 0x1c9210fc21f0e49 0x145c58e468f962a)))) (q (q (q (w 0x1a7628b87168d2b 0x1c92355cb190e49 0x7c59a408f811e 0x1ac659487248d5f) (w 0x1c92359cb110e49 0x2cac39245c78b8e 0x1ade00f872c8d6b 0x290235ec51716a9)) (q (w 0x7c0b946e18a2e 0xd0e00f834282e7 0x1c92133c01f04cd 0x29bc39247178f66) (w 0x1d2628b8a328e5b 0x1c920b5c01f02d5 0x7c436474f8f06 0x1d6e4e987248eaf))) (q (q (w 0x20422e1c01f0b85 0x1a2c3924761803e 0x12f600f84bc8d17 0x174a3b2c5170f41) (w 0xa3c39245d3803e 0xa961528724851f 0x13ea3bdc5171485 0x7c31a44fb8a2e)) (q (w 0x1dfe00f89008c6b 0x1c923c1c01f1349 0x251c39247939566 0x1e8628b89c28f3f) (w 0x1c923d1cb250e49 0x21c39247ad96ea 0x1ebe4ac8724810f 0x19e23d8ca190e49)))))))))) (q (q (q (q (q (w 0x7c34c4679803e 0x1ece00f8b668d33 0x1c923dbc01f15f9 0x7c09c47b996ca) (w 0x1f3646c87248273 0x1c923ecc01f161d 0x7c1b647dd96b2 0x1f8e28b8b5e86db)) (q (w 0x2a123f3c01f16e1 0x2ddc39247e9803e 0x1fde4bf87248fe3 0x1c92402cb6d0e49) (w 0x20fc392426584ca 0x203600f8ac29013 0x1c923c7c5170f1d 0x145c41e480f91ae))) (q (q (w 0x20465c287248a2f 0x1c922f7c01f0bdd 0x2e7c39248139316 0x205e00f8ba0902b) (w 0x1c9200fc01f08b1 0x2e9c39244599746 0x208e4ad87249043 0x1c920d6c1ad0e49)) (q (w 0x2b5c39242438486 0x91e12387249057 0x39210bc2170e49 0x4ec3df40e5884e) (w 0x108c23a862a8e4b 0x288a23ac295111e 0x20ce2cb859509ce 0x150e2a384550a85)))) (q (q (q (w 0x82454a82390c69 0x122a41ac5330b7e 0x283a0bcc46d02f2 0x2b8c377446d89da) (w 0x142a41dc7110e26 0x8343d9483d841a 0xcdc1be855e907f 0x25143cc84b6908b)) (q (w 0xbe450f47998a76 0xc260e18308908f 0x16aa1b7c3bf06dd 0x13a43d1c7a316d6) (w 0x2034297861890a3 0x71435c870f0f52 0x22dc0fa81f315c2 0x13a40a3814b04a2))) (q (q (w 0x21da0e2c7a5089a 0x9a435c843b01d6 0x266c359871d05fe 0x70c45b898f1402) (w 0x13a42a581c50b2e 0x13a43d185330ec6 0x7d65b58930838b 0x2e5c3d1c1db0ca5)) (q (w 0x13a40fa858d0e3e 0x16361da892883eb 0x59c003801d0141 0x197c54487430e82) (w 0x51c0a5825103ea 0x13a43d284a10b1a 0x2860e2867f089a 0x289c33c82530a41))))) (q (q (q (w 0x1c0c37f870516f2 0x7d629a87d7104e 0x19c429180eb15bd 0x1ae40fa4253841a) (w 0x263c549839104a6 0x14d43eb853904d2 0x128444f84810cfe 0x18440df84611006)) (q (w 0x2e3c2748597059a 0x2844958551038a 0x2842cb81c30a1a 0xbd418940a189d2) (w 0x19fc12880a10b36 0x22d433d40a1838a 0x7d63d48430838b 0x280419c802d12c1))) (q (q (w 0x24030844503fa 0x94e0fe87ba80c3 0x1c1c129806115b9 0x2cf418786f30142) (w 0x62c0744061889a 0xbec249850d029a 0x264c197858f0496 0x7f437980a115ba)) (w 0x4ac59e8707061e 0x30c44d00c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(9,15436406921),(15,563012083009413175),(16,1044962122311057576),(17,1035946121862733938),(23,72845750544066088493457553),(30,544755279439118145865691332752),(31,8707854109071897878667),(45,62871706577759590912499848),(47,117659959230487),(48,139104395960353),(49,1179791),(50,1657393389933232205),(62,28110587807869520008265734),(64,963870385950072966),(65,8117414157133615882380),(67,1058466873208397938),(71,124255217016946),(72,623994323982949520452337795132),(73,64987511238522682488291475),(79,544757697290793403921059741836),(80,139104395567159),(90,118477903405421912725274630),(99,9187455941986816770182),(108,4462667441651053929332178511077516),(114,75263048690874751508447377),(122,34457485285851971472023562),(128,614090803631881119930512515220),(129,129206710657163),(130,990907379225952402),(142,134155586953330),(145,4464621020979015458849),(150,9335174030110903435433),(151,124258908258418),(153,262170),(154,12886147105),(156,864793393505894417),(161,1058466872469971101),(162,222104838832168),(169,3800263490556664102922),(170,13208413748962376736809),(176,8892371075658583056529),(180,58827899101234),(181,1441187618846343197),(185,238048629882912),(188,7464223873909382567510261274902572),(189,9187564045975429071030),(192,1040455772025569414),(194,594274090083926924079702065292),(206,13355924648406880313355),(209,8892389092256384262289),(214,9335133493863415980146),(217,9335174030110903435477),(218,1414190210337841178),(221,1116998272919207993),(224,1058470170803470504),(226,1085497268072366281),(228,5111711971772808855189187672096916),(233,1360149214235279398),(245,297140974715081595626671513649),(246,157236001693728),(247,33852284366665173325643792),(250,96723216019024289165705248),(256,544971292731113504),(261,17833685210871661313736710),(267,1121525515335147634),(269,1139534963089514610),(270,6368825186185023938097789209231366),(271,124257096065138),(272,842271545871089778),(274,1139540462862172328),(275,819754100241612915),(276,837768498751094899),(277,837769598262722675),(279,6368958884011645846577117779017768),(285,127243722429311588778786836),(289,8707921675709886857330),(290,544756790485752738703819907216),(291,76171477279255118063509618),(293,121508719665298),(305,102266997989522),(306,9187451444438664429682),(307,11142887389289694806064),(308,1139543211641249949),(309,1017931727581429874),(316,1116976274834137143),(326,55315034689386229911437448),(327,9187564043223428407410),(329,136901614297260),(338,41875732783973988881666786822137716850),(339,1116998273120780461),(340,1116994424628682904),(350,97863179329587),(352,11437499272096353927190),(353,262166),(354,562985691509047338),(367,1842040971433844776),(368,1040455773099180175),(370,37478951172067865624117276),(374,62129386946608),(386,1139543208688459933),(387,76473561092630749182853276),(388,9298023808194401697969),(398,1441187618913452080),(399,1441187618913452064),(400,1441187618913386528),(401,1441187618644951072),(404,1062978720179241074),(406,14430134386),(408,216059672625224),(414,3210111812980367835146),(417,35737886392352),(425,136905640812658),(428,891425031574052344718489354278),(433,139104664068210),(434,1581114),(436,136904768463029),(437,134155586650226),(438,4362338321),(439,134155586125907),(440,1062978719843885228),(448,1062978718434410635),(450,75264524574524632911257745),(453,1630361895557636173),(458,129207784546474),(459,111611974123661),(465,134154512908402),(471,111230030706471566339563584),(475,131957033410763),(477,16107839632),(478,13577348635934797389872),(482,103375628089502813068115986),(484,118211795902578),(486,14295916658),(488,129208120270962),(490,118211661160562),(491,120956816351346),(492,963886882650996851),(499,1135043461982617715),(503,1117027411990839411),(504,66498926925102680015872140),(507,1135041810500321395),(509,12618608874393092939858),(516,972895731307823254),(523,76472675203001115532853273),(524,12691900403601294032920),(530,15705333875),(532,136354006221005),(533,134705409581170),(534,74961333870937287085711431),(542,139104933027954),(545,418880949934686236),(548,1693419988130136120),(551,16980353052),(556,9187519001731743850610),(558,1693419988130267224),(560,15436898419),(561,1693419988130267192),(566,9335151492319476555933),(570,1121528263040491673),(573,75264340192685827800178869),(581,1657386792527921200),(584,36271648864101102147436584),(585,132505983983792),(591,69823436013043914066174088),(598,623996742093032377854448730280),(601,9335174026812502778061),(603,1711436585663037500),(606,58830449360938),(607,1711436585662906428),(608,136905641074802),(611,15436529703),(612,292764765326147606),(616,114852565094406983399596124),(617,37783396483980339681173563),(618,33853944816850376856010792),(620,14315231909132372639788),(623,1062974317032202355),(626,1058458625931321514),(631,9335174029561348718773),(632,9150666051479267508390),(635,118211057238130),(637,70730646814484620961644594),(638,1117027412326383731),(639,124259109388402),(640,9298276030116244635762),(641,1044962122311319761),(645,30790016974870),(647,1085481871217631337),(650,1139547610761887858),(651,9335169526511544508531),(654,76171477279255118197964914),(659,9187564043225643262066),(660,8892389116448459006066),(661,1058473471284658290),(662,76171182131333993711485042),(663,413),(664,66528238829624),(665,432),(666,420),(667,416),(671,1666466566462398514),(673,517973337956999210),(674,428),(675,424),(676,124259109585010),(677,139104060350578),(678,2147696662),(679,76171514199764863985320051),(681,1062978720179503218),(683,118761685827698),(684,8634067136076064587891),(685,9335169523759611019379),(686,1139547609486778482),(687,990909579994415219),(690,9335169526510537777267),(691,292766964349485088),(692,8338896697503398379634),(693,66527433523256),(694,134705007009907),(695,1932092074401251350),(696,517972787932479526),(704,562985691509030944),(705,623997044287575753677314777203),(706,63779392733266),(707,1067421837338091579),(708,9298276030114096889970),(709,8671014676764995158130),(713,118761685311602),(718,563016481593065532),(719,563013732679901244),(720,12885164054),(721,544997684231733304),(722,61484137663773996925431986227134291995),(723,1441214007528095776),(724,213856219643910),(725,1139547610761625714),(726,216055242899462),(727,218254266155014),(728,213308745809960),(729,222652312666118),(730,224851335921670),(731,224853617901608),(732,3449143),(733,468430991934292023),(734,3514655),(735,3547451),(736,9298280536463375671411),(737,14905261978522136870934),(738,2139948428184489377798),(739,9335174026808475754610),(740,3383583),(744,1121530462063755417),(745,213014),(746,118761685704851),(747,1139547610493157490),(748,1612345298024849463),(749,8338874179505261527154),(750,3187043),(751,118208976740466),(752,55616380669045303061651592),(754,3186987),(756,1080899648455262240),(757,1139547610761724018),(759,344102),(760,32989308665882),(761,3547439),(762,1085481873164337325),(763,3186995),(765,3318099),(766,128107534303346),(767,118211527385202),(770,3547447),(771,3383611),(772,118207835979890),(773,1135041810835865715),(774,35738154827808),(775,1139547609687883890),(776,1121528813870096557),(777,9150404784419448447030),(779,9335174000970690699378),(782,596758433233301089616807788576),(784,1121520564311597170),(785,3547457),(786,9335174026812368273522),(787,1121528813870252205),(788,3318105),(789,1121523864993988761),(790,36272091640008665385730100),(791,224307956056145),(794,63779392602162),(795,3481935),(796,3514703),(800,3187027),(801,1824024375511933004),(803,3449175),(804,562982392705728554),(805,3514711),(807,132505983885488),(808,517972787932512298),(809,6912663600),(810,32989308600346),(811,563012083009585200),(814,13651153631026661179442),(815,1121528814205984976),(816,3984978645767349035034),(819,33853797224871843798065196),(820,292766963946749969),(822,3383659),(823,35737886179345),(824,517946946456313882),(825,3481963),(826,1099007517198532722),(828,35738154893344),(833,3481969),(834,3416427),(836,72845344589573134576918664),(837,1121523863517569138),(838,70730646814484068185931814),(839,1139528917520367730),(840,121510599155912),(841,1044962122311057585),(842,76473708761182573218447475),(844,596749969571990183645884940344),(845,3449209),(846,1139547061341495411),(847,9335043408677197889568),(848,9187523510829668024489),(850,11142914413086481973286),(851,55616491349509745386070151),(853,968374535534567538),(854,11585118287070851473434),(855,6912663594),(856,128657626144882),(857,120960709116018),(858,8523368657785053610098),(859,1080990366620844074),(862,76171514199764863649734771),(863,139102986379445),(867,9298280541962477576307),(869,1035927979517337616),(870,1116992773347090489),(872,43985431560234),(878,9150404801458388541468),(880,75264524642086874934255731),(885,1135009371148263485),(886,9150449853955188408377),(888,1630433370859986986),(899,10470162465),(901,1540287703315832914),(902,1035945574924869696),(907,1139547610493419634),(914,61963241226527355190780044),(918,1121515067424546930),(927,9664602161),(929,14832836817),(930,2629919),(931,13208413754460270542886),(932,1135041810433212531),(933,136354877808745),(934,128658296430691),(935,9335174009766783688818),(936,119311441690777),(937,3383599),(938,13872496542763753201752),(939,517946396431958042),(940,3481959),(941,1058473471284396146),(942,9150666051479267909830),(943,119311240405195),(944,56630755123222),(945,3547423),(946,9335137993614417010803),(947,1441214007528063008),(948,23092294582294),(949,1040450275608043655),(950,166033436926000),(951,12886081569),(952,282266651374322594358569009170),(953,11437526296992653131814),(954,1135043461982691513),(955,118211527385238),(956,26391097901082),(957,9298280537012527595635),(958,1139543212648366288),(959,292766963275612177),(960,126456052375695),(961,14020088509751536082989),(962,19194404896),(963,9187577559522083528914),(964,10537361542),(965,3416379),(966,173177041059869),(967,950359589014364275),(968,3099395317540793450536),(969,75264155639667351533183090),(970,3481903),(971,94909679841766483648020539),(972,940872213253381992064223772700),(973,252231818252910614),(974,391858252256043040),(975,1121520566325100658),(976,963881381267652723),(977,11879112759),(978,16980353224),(979,3416445),(980,136352328237113),(981,118761685434515),(982,9335174016363585175666),(983,1139531664957284466),(984,1139531664151781490),(985,58827831918618),(986,40686628110358),(987,136351656902706),(988,1139547609419292786),(989,1139543210634641553),(990,20268327083),(991,7563885732483294199948),(992,26390829465622),(993,9334975834338937225364),(994,118211795427475),(995,1085494518957547689),(996,9150670557827942449320),(997,1035930179346415643),(998,1058464120469282930),(999,75264524642103368145567896),(1000,1040449725516931207),(1001,72846304000435343800713352),(1002,129206173802669),(1003,3449203),(1004,100065758937114),(1005,6494024117452704669832),(1006,9187537018878160076914),(1007,864792845160382608),(1008,118211661627592),(1009,76171514199764863985188979),(1010,65289669010057027776749704),(1011,58827899101210),(1012,270248416926556186),(1013,58337054090517623562469515),(1014,1918659564040838266886),(1015,3947837442596651810822),(1016,1058472916428152946),(1017,166033436925990),(1018,455612715245090992391564951686),(1019,1058472920589369458),(1020,1139543212648366256),(1021,37783101309053561691414554),(1022,129207784136843),(1023,1085497266260017296),(1024,129207784038539),(1025,1139543212648317098),(1026,1139547609688113266),(1027,1139544862318485724),(1028,118761685434482),(1029,111834973357749775526150194),(1031,1121522765482598514),(1032,118207097659506),(1033,8892389116448593330290),(1034,9187446934790850691186),(1035,563008781253271602),(1036,1612416766616289350),(1037,222105711312945),(1038,7416487435123968778406),(1039,14020088508102268911676),(1040,8671010167118120976498),(1041,1139540460714762354),(1042,13577366650333239574593),(1043,3449191),(1044,7084252354570109820987),(1045,1121515066619011186),(1046,9150670557827942711496),(1047,139102785249468),(1048,128657626120396),(1049,9335137989766931775669),(1050,517972786523103285),(1051,8634112159971199967296),(1052,129206710386827),(1053,886435798775146797732618633280),(1054,517946396499173398),(1055,517972784979566618),(1056,139103993176218),(1057,968386083359498375),(1058,1058466873074098291),(1059,869298643810885777),(1060,136905573990569),(1061,118211594494102),(1062,14094540954),(1063,563016481593032760),(1064,1139547611097047154),(1066,11806479192865420607517),(1069,1085497268139204777),(1070,1121528813870252208),(1072,139100906021032),(1074,139103993348301),(1075,1085494518957400233),(1076,126455716831366),(1079,1035946675981140168),(1080,118761685926023),(1084,9298244509318174343337),(1085,13208413754460270772294),(1087,1121523315976364201),(1090,1044962122311319752),(1091,1121530463808970968),(1096,129207381934285),(1098,1121530461929537689),(1099,9187514494833447813320),(1100,1396163716999209010),(1102,9298240006267967611082),(1103,1139547610761756872),(1104,3408064),(1105,9187564043226314358984),(1106,14765211723),(1108,118211594018951),(1109,139103053611165),(1110,37480832969660159670714408),(1111,1085494518957662409),(1112,1121523315976626377),(1115,132506990485680),(1118,1139539913509134509),(1119,9150666030035837517881),(1120,129207381500043),(1122,1040455773099180166),(1123,132506923581645),(1124,869298643475431581),(1125,968389381894381703),(1126,7564079388915934544008),(1128,33853944816850376856051752),(1129,8892371093253520957623),(1133,4482848325663525781442146834940040),(1134,127008761258150),(1135,1040450275608019079),(1140,534854176828936409132123234440),(1141,14832697501),(1143,1121523315238314134),(1145,1085496718383489169),(1146,1540294300318351379),(1147,1121528814004502732),(1149,136903762043084),(1150,102266125508763),(1151,1040450275608289415),(1153,136903761952921),(1155,1121528813870227632),(1156,1139539913106604205),(1157,1121523865061171353),(1158,11806479192865622130720),(1159,1121523315305160857),(1160,11806479192865622065184),(1161,1121528813870399704),(1162,1139540462862344349),(1163,1139547610493149365),(1166,65289410557456870878118033),(1168,118210990121095),(1169,65288783422205408773849233),(1170,864788446711185552),(1171,65288746582760457151651976),(1174,53199119357155448965939336),(1175,114912522731674),(1178,56826413324833400894414988),(1179,869298644012302493),(1180,76171514199765411257778348),(1181,1058470170803519626),(1184,111064097464474),(1185,64383048328715367900954771),(1186,14020088512500852293692),(1188,851282596369686674),(1189,1085497268072095913),(1190,17531416866987303042629638),(1191,1044962120432017543),(1192,1121530463137489065),(1194,9335174031760506552529),(1199,1085495068377948360),(1201,1121528812863496361),(1202,129206643695786),(1207,1117024664621359281),(1208,113648177709826069652488308),(1209,116009685147786),(1210,1085496717980688557),(1211,224854087524358),(1212,11806479223652350337056),(1213,213309618290737),(1214,9298280541963685331113),(1216,139102986346675),(1217,14765605011),(1218,106115557032093),(1219,139102986313901),(1220,1540279456911474743),(1222,10469466139),(1224,869296444989079705),(1225,106115288629401),(1226,136903762042904),(1228,3506368),(1231,98416425255046),(1238,1135039063399309484),(1239,1040449725651321031),(1240,13577938677313427734632),(1242,1135039060378615857),(1243,11437499272096421175334),(1244,1594332548849655847),(1245,1058470171004715162),(1246,127008760782983),(1247,1040450275608436886),(1248,139101778190490),(1250,15435489319),(1251,1121528813870399654),(1253,8117432186374928293921),(1255,7674710322558048206881),(1256,1058472919313989746),(1258,127004733890631),(1259,65289410570967669760229511),(1260,1117025214175879373),(1261,224308023312483),(1262,28455182449),(1264,8634112154473641828406),(1265,435806883542358030672054009992),(1266,7084342435913606955041),(1267,139104060244156),(1269,120959836332171),(1272,65289410719586457463455889),(1273,869298093518282912),(1274,1121528814205984944),(1275,1139547610761617589),(1276,139104597115068),(1277,1139544862318485692),(1279,98416693690502),(1280,132505379938449),(1283,1630362445917470779),(1284,7859263322892843270280),(1285,1062978719843827884),(1288,136353804386393),(1290,65289927187896921448718471),(1291,1121514518809747640),(1293,1139539913106628796),(1294,132506923409578),(1295,106114953126033),(1296,65288783476248604570755208),(1301,9298244509314483322985),(1303,9298240006267967348906),(1307,120959836577949),(1308,995413729243398294),(1310,136903225057464),(1311,120956614992011),(1317,183625354764362),(1319,1396163716999208998),(1321,468430990793375782),(1323,9187564043226314096808),(1325,1819518574713471015),(1329,13356005721448725102651),(1330,183625354764368),(1331,213858971246598),(1333,127008760971369),(1336,213858702778378),(1337,9335137998015349260457),(1339,1139526167331815457),(1341,1414199006430904349),(1343,869298093518168209),(1345,1135039059975479328),(1348,1085497268072161446),(1349,1035933479625818154),(1350,26391097901078),(1353,1121528812594897041),(1354,1414189110893436978),(1355,132503232192657),(1356,183633207050320),(1358,828762948696719399),(1359,1085497268072161425),(1360,1085494517279621265),(1363,1121523314298642585),(1365,1010267275345448851108805279782),(1366,1058458625931436205),(1367,128102769434758),(1370,1121530462130839705),(1371,1085466478122467473),(1373,121510062260368),(1374,1121528813870317752),(1378,7859033637662647066764),(1379,1085496716369961130),(1380,1085494517749383337),(1381,65288746528717261354746001),(1382,65288783476248604570755222),(1383,65288783413198209518993543),(1384,62870046285209169762017416),(1388,75263491412736369298186390),(1389,9298244509318241558704),(1390,10470228001),(1392,98967926169768),(1393,13208386729564038815799),(1398,129206240559238),(1400,1139547609419407541),(1401,869295894763380881),(1402,9335137998015013798060),(1403,75264487757631218289139880),(1404,7121285486749087408273),(1405,1058470170803527819),(1409,7121271971551621914777),(1410,8117414157133615825035),(1411,6936696433976766726283),(1412,6936696433976766767243),(1413,62870636594530327215554694),(1414,138554573144173),(1417,238051448545328),(1419,139102315061402),(1423,9335137998015013822650),(1424,968384983914987671),(1425,128657626120331),(1427,120960373588107),(1430,9187564043226314383574),(1431,76171514199766513923932342),(1432,118761685377159),(1433,10201727009),(1435,96718677800160054364004384),(1436,64986551913254707258335368),(1437,64987289796530653948436616),(1438,12886179873),(1439,66498484090639526938230929),(1440,1139543212648112304),(1442,132504104632497),(1443,4381461043096104420541146531512456),(1445,1053936331586150541),(1446,1080990366620844071),(1447,1139543212648104124),(1448,9187564045424129581225),(1451,66496823744058005491163275),(1454,7969808679346279465096),(1456,157234122457117),(1460,166033839439889),(1463,9150638968851158327395),(1469,1121498023584923801),(1470,968358042658816138),(1471,118207768879242),(1472,28790308934),(1473,14905446625006609326090),(1475,108203325485551235583762487),(1476,9298194926832661831741),(1477,136355549880457),(1478,139101778436253),(1482,1139543212648005808),(1483,1139543212715114672),(1484,9187564043226314358957),(1485,2398342472750273396758),(1486,4612231017211802509372),(1490,124259243802738),(1492,1747430194349965352),(1498,12214525975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x602129c9f302cd 0x94a218c005135e 0x78c0eb4253861e 0x78e53885b102a2) (w 0xb6416a81970ba6 0x14cc33887570be6 0x1bcc391870101de 0x75216ac30d061e)) (q (w 0xac411a82e7036e 0x115c52d8520836f 0x6dc15a81690322 0x55c2d986590c2a) (w 0x98407980f102b2 0x17cc10685d30a16 0x1f5c29985bf0c0a 0x26e429041b78a6a))) (q (q (w 0x196411a8239136e 0x6440cb85b303c6 0x4843d986710eae 0x1f5c0db80af0156) (w 0x14cc29a85f30c0a 0x1b7c37381b7841a 0x1bcc18a857d05aa 0x2cf411ac30d061e)) (q (w 0x224304423980c2 0x2262b48ba5011e 0x136c2a581c50671 0x11a2047c3d1118e) (w 0x14ca0e2c35d067e 0xb6613082d58c0a 0x1492013c02701bd 0x9ec18f42e793aa)))) (q (q (q (w 0x1a6c2408462867f 0x14cc311831c888b 0x246048871889d3 0x1b1a2a5c4150ccd) (w 0x1c6a2c6c8a3165a 0x14da2c7c6eb1052 0x185640f859b8f4e 0x194a333c4cd0a85)) (q (w 0x12408b467b83d2 0x15bc2a240498082 0x19fe09d8b568adf 0x1aec3618ae30d89) (w 0x163c37586fe8d73 0x1aee09e81168b1f 0x12609580491679 0x26c2b08b470745))) (q (q (w 0x46c08a83f5019e 0x15409e87be87eb 0x34c07e87510d8b 0xc3c00280c50192) (w 0xf1c4758b2681a7 0x32436280310672 0x1b161878005018a 0x8ac22683e7049d)) (q (w 0xc3c186822b8aae 0x2abc19a83671216 0x13c09e81190066 0x261408a8053029a) (w 0x4f406480d50d8a 0x34c1878005018a 0x3a43f58992849f 0x14062813d049e))))) (q (q (q (q (w 0x14ca127c0d3061e 0x109421882670be6 0x15a435a845e87cf 0xe4c1c1830d07ce) (w 0x2bcc031811b009a 0x76c1878053037a 0xfd2218c13d065e 0xc3458b80411216)) (q (w 0x4f4187832d09ee 0xdfc57683e68083 0x10ea1f3c30f000a 0x2c841ba41118222) (w 0x44408d88eb0776 0x33c020830d07ce 0x61c53f81db013a 0x344197809b029a))) (q (q (w 0x34c0648431027a 0x314127809d01a2 0x10e2020c30f000a 0x4460c38375080a) (w 0x1ae45a681d116d1 0x23042ab86a504ce 0x14cc2f98535104e 0x44440e818d0902)) (q (w 0x2614002830f02da 0x127a088c3bb05d6 0xeec4c281110692 0xdfc0d5804c8223) (w 0x44419c804d9182 0x32417582fd00c6 0x27406780d101a6 0x44c1878005018a)))) (q (q (q (w 0x34e1278041021e 0x34c0fb8a3f00d5 0x1044c28113021e 0x31409e824f019e) (w 0x10607e830f000a 0xee2069c4a30c55 0x2302088c0310056 0x1d4408880e90226)) (q (w 0x216c56d851309ba 0xa740fc832f0602 0xfac0744111827a 0x44e3a8833910de) (w 0x1320d5c9d91181 0x1a24031864f01fa 0x12940c5811300aa 0x7e418681110932))) (q (q (w 0x13609e8147053a 0x28843a88055160d 0x18e04d8005155e 0x1d444af8055023d) (w 0x26c00280331442 0x3a41b3822a8067 0xccc19a8421007a 0x26c031862b0066)) (q (w 0xc340fe81f3029a 0x261409e830f1606 0x264c0298b068067 0x1344c2803301a2) (w 0x324062813d0082 0x2df4019c30f000a 0x1740e687fe807b 0x45407585d28083)))))) (q (q (q (q (q (w 0x264c17e892d0082 0xc3c01e80c9002e 0x354068813d0146 0x14ec39440178656) (w 0x1374256404188c6 0x7cc2fa404d8f92 0x1f24275804c80ab 0x276423d8b44809b)) (q (w 0x27a031c4dd0c9e 0xbf402e832f0542 0xcdc23d8b45029a 0x316031896309ba) (w 0x52c17c88fd0235 0x20b41c884c5073a 0x6a2068c4dd0666 0x2d143e481470356))) (q (q (w 0x20b41c884c501a2 0x13741998063018a 0x252c0a64063861a 0x237c42240c589ba) (w 0x69400580170aa6 0x73c041809f0722 0x17402a864f065e 0xcdc06281f305fa)) (q (w 0x91200bc4dd00c6 0x193c288832f0766 0x6a202ac2f90296 0x46c01084c509be) (w 0xe441ce83990a12 0x52c26e894b061e 0x6a450e408385f2 0x31401f8380818b)))) (q (q (q (w 0x90c041814b09ba 0x18c00b80550296 0x5e22584dd061a 0xc3408d8047035d) (w 0x3bc338403f85fa 0x1b8c07787d880ab 0x4ac187813f0282 0x20e3d4889880c7)) (q (w 0x19e430683e303d5 0xd0a062c59f0c2a 0x3e408c40d184ae 0xfcc410411391d6) (w 0x14a4463811d0672 0x1d642a3411d87a2 0x4fe1e6879e827b 0x23ac1be87e10871))) (q (q (w 0x1c3a0a0c8ef1282 0x2a4264418b861a 0x9cc14a81350da6 0x12bc2c540a9862a) (w 0xc8a0d2c4f3028e 0x279a0d4c1250e8a 0xc840a782cd1512 0x155419c41ab83ae)) (q (w 0x73624b847c835f 0xce20f5c4110815 0xf2c4a141f386fa 0x79c0f088ac83f3) (w 0x1fdc4df422b8372 0xcb420742458672 0x102a175c34f049f 0x9163fb82450792))))) (q (q (q (q (w 0x177c30489ff1749 0xf441758245072a 0x169c45f8678848b 0x14ca191c52f0c32) (w 0xdd60f3832b82e6 0x764099803714e1 0x96c100823112f6 0x2d3439c88bf04be)) (q (w 0x14d42dc83750df2 0xc5419185470f2a 0xe6605982c28647 0x121c234835708b9) (w 0x91c1b1867486af 0x4f609e846a848f 0xeee05c84230f55 0xf442958405025d))) (q (q (w 0xd3c4e843cb848a 0x8ba00ec2eb003a 0x16fc190831f02ea 0x19ac247422f8c46) (w 0xf9e05c8a3885d7 0xce215ac2cd0569 0x23ac21c8845079e 0x14cc302825e87e7)) (q (w 0xce004803287eb 0xc8619082b103a9 0x16f431185f3024a 0x1b02207c9990a66) (w 0x1cd2218c70f0efe 0x1bdc3898705166e 0xcb421c447b8e6e 0x127e01288cc890f)))) (q (q (q (w 0x2502251c34f129d 0x146c12e44a581fa 0xdba12ec27b0892 0xdbe3aa870b0a72) (w 0x15320cec3790339 0x176a12ac5f104aa 0x240c07444ad87a2 0x18f41d844af8546)) (q (w 0x2e042a243318662 0x23ec44344c98682 0x1b8449c44f3920e 0x23ec55e4509892a) (w 0x924279451b920e 0x22ac419451b8a36 0x7ec56445298606 0xa0c118831e8aab))) (q (q (w 0x16b405a45698422 0x162e05382c2816b 0x167e05e802516b9 0x9922d6c09d0671) (w 0x33413042658836 0x336302820d136e 0x17fc3e685931615 0x112c475845f11f6)) (q (w 0x99404f808908b2 0xb5c0cb81e2813f 0x14cc33887570be6 0x1bcc18a81b70ba6) (w 0xb6c33841e3861e 0x1bcc18a81b703c6 0xaa457941e3861e 0x8f41d14265861e))))))) (q (q (q (q (q (q (w 0x65c3f6423d8492 0x65c10542a98322 0x16fc15b86550322 0xcb411e42db8a66) (w 0x1166263825e847b 0x116211ec83d0479 0xdac302845987a2 0xcba2edc83d0a66)) (q (w 0xa040a682f9047a 0x1b4c053872704ca 0x27a11ec30d0e02 0xc9441e814d00ae) (w 0x1b4c05382730532 0xc3c11e830d0e02 0xcbc57988c8813f 0x1bcc095809f047b))) (q (q (w 0xabc10e409f861e 0x4a40ce81d50372 0x55c23c84530972 0x16fc339825f098e) (w 0x151c2de85f30c0a 0x6643db85450a66 0x29c187830d0e02 0x5f414f87210da6)) (q (w 0x6760b782730312 0x1c8c2c4887908bd 0xc3c3db801f0406 0x6e639487210292) (w 0x1bcc4be801f0e45 0x9963948721061e 0x9943db820d0371 0x2be419787010602)))) (q (q (q (w 0xc3c379812b033a 0x11642c4419d813e 0xa04101820d0c0a 0xc3c39387b70a66) (w 0x13e432941b9814e 0x15d43918539096e 0x99639484811272 0xdac2658539096d)) (q (w 0x994235429f86e2 0x114c1e8871f098e 0x14d43518827053e 0x996394830f0a5e) (w 0x99214fc49d0795 0x9960a38203041a 0x267a157c4c705b1 0x74122829f0066))) (q (q (w 0x6e413282af0b82 0xc3c37986d3014e 0xcbc18082cd0292 0x27c57c87010256) (w 0x131c1fa41b9833a 0xc3c41e875b04cb 0x9cc0c4817d06ca 0x29c04f819d0372)) (q (w 0x27e369830f0de6 0x1ca20c4c30f04c9 0x1c840d6801f803e 0x20f40c4801d033b) (w 0x5340fe87230e02 0x7a0dcc1f103ee 0x7e391872109de 0x192453381910b61))))) (q (q (q (q (w 0xc540db820d03c6 0x2bda0f1c30f0de6 0x78c396868b003a 0xa0413e8727003e) (w 0x1c8c083800d0372 0x53417c822d014e 0x7dc0f8830d0e02 0x1bcc369809f03fa)) (q (w 0x85c57b400d861e 0x3320dcc72d0d16 0x6e40f1853302ae 0xa0413e8727003e) (w 0x1c8c369830f0de6 0x75200fc701045a 0x66434380cd8be6 0x12043908b0d0916))) (q (q (w 0xa6434581b90c2e 0x6e638082f90e46 0x676380819d0e45 0x91c122840513a1) (w 0x20f40dc8189033a 0x1c040068167003e 0x53405382f9061a 0x76c0fe81f703e2)) (q (w 0xc3c3798107013e 0xf44010400d8da6 0x2ccc0068adc803f 0x27e019800a801b) (w 0x174a0b3c391125d 0x59c3a8418994e2 0x92c08780d90842 0xf406f810d01ce)))) (q (q (q (w 0x29fc015829d1672 0x366095800d03ee 0x2c08f80db1661 0x3644c2410d80ae) (w 0xa5c06c814c821f 0x34095810f065e 0x24b4475810c81b3 0x43600580251242)) (q (w 0x23ac06b877700e5 0xcc07e811b022a 0x3406c8057021a 0xce095810f065e) (w 0x25c089842113e1 0x3408780330172 0x2f435340338256 0x2ce4016811281af))) (q (q (w 0x2c2400540d98136 0xa5c04d80d701b2 0xcc095800d143e 0xe8a019c033108e) (w 0x17c4101820d07aa 0x3bc2be82dd0ac2 0x374417805a81af 0xf54205805b8ea2)) (q (w 0x35c39480a1046a 0xc3c37987c50172 0x4ac0f8832f0542 0x35e1868701001a) (w 0x73c1b084ed0671 0x35402887db00e6 0x21c420584070016 0x8d4347805b065a)))))) (q (q (q (q (q (w 0x3418786f30142 0x7c4197830d04c6 0x1dd41d140518256 0x17c4106832d020a) (w 0x98c028872905ba 0xc3438080ef01ae 0xcbc150830f0de6 0xcc53f814d03e2)) (q (w 0x18d2028c00d0256 0xcc371405b841a 0x108c3dc405180a2 0x1a3c04c894881ab) (w 0xc2a06bc8e901d2 0xcc028830d046a 0x2641f5810481b3 0x1eec3a888e901d2))) (q (q (w 0x364186830b0472 0x5340fb802b053a 0x144019800d0256 0x1b8c02a87008133) (w 0x36618786f300ab 0x1bcc04c82e900a9 0x1441668033061e 0x5b400289e280ab)) (q (w 0x266254818d0f02 0x1c8206ec4e10485 0x1d4404c80dd0fce 0xac06b80d50842) (w 0xb34187814d0616 0x154371870101de 0xc94095800d0066 0x1aca04cc051064e)))) (q (q (q (w 0x1fec330844106ee 0x1c8c3718721161a 0x285c40a40d58e52 0x11ac196837d0e96) (w 0x1c7c26389dd0eb2 0x1f54517832908a6 0x6fc0e5872901aa 0x3bc192809905fe)) (q (w 0xc3c37187230e02 0x15402882cd0066 0x11c44374099861a 0x10741e4826b080e) (w 0x143445b85111402 0x7f402a80510396 0x3560068099061a 0xa743dd875101ad))) (q (q (w 0x3540a6830b0056 0x15404c81fd061a 0x34187812b00a2 0xcb41d140518066) (w 0x93411f80d900ab 0xcbc0198099859a 0x4ac006829703fa 0x167439340d580a2)) (q (w 0x4ac04c832e81af 0x3402882970066 0x12043ad874a8133 0x14bc12986810916) (w 0x174426587510b3e 0xd8c41181ad073e 0x4ac17d82350f5e 0x75a06cc00d052e))))) (q (q (q (q (w 0xb7429987e90be6 0x1c0407780d90e52 0x14418786f30dc6 0xcc06a872303b6) (w 0x622019c30d0132 0x5440ab85b114ce 0x7540eb81970322 0x1c04028c5330be6)) (q (w 0x76c116830f0de6 0xa5c17c832f061a 0x3401987070256 0x264c013814c8133) (w 0x2e404f4027817a 0x27e0198707001a 0x1c0416d80af0ba5 0x3663c4870681ab))) (q (q (w 0x36435d83971281 0xc943fa80df0062 0x4ac17e8027013e 0x2640198707001a) (w 0x5420483388063 0x1743a880e10052 0x47c06c80bd004e 0x3409580310232)) (q (w 0x9e04c80330e0e 0xa621080bd13ad 0x27c07083670819 0x4ac47584210052) (w 0x9c0198707001a 0x24840268338804f 0xcbc14e80db11be 0x10442244029817a)))) (q (q (q (w 0x5343548a150d36 0xb3417e8325097e 0x27404c812b0052 0xcc383800d004e) (w 0x1aa2018c57d0ac6 0x261425f8111088a 0xfc0e7404d859a 0xce455d801709d6)) (q (w 0x36c4c980530eee 0x27c005804d065e 0x4ac04e86990062 0x1c1c0068027012e) (w 0x176c51540178066 0x35434b812108c6 0xb3438086f30a5e 0x5340b7829d065e))) (q (q (w 0x4ac5a2830d0446 0x2742b08097061e 0xcc383800d004e 0x2c12018c0990ac6) (w 0xbf4014800b00a6 0x4ac00b84410062 0x2d140138097013a 0x3401987070132)) (q (w 0x1e5a00bc57d0ac6 0xa638085330b7e 0xc3c186822300a9 0x1c1c0068027012e) (w 0x5c29d80990066 0x9c04e857d0ac2 0x158c0198707001a 0x74413040178132)))))))) (q (q (q (q (q (q (q (w 0x14432486050242 0x834380853301aa 0xb3412587010052 0x9cc13f8277065e) (w 0x2742be8561002e 0x4ac1868027012e 0xcc3838099168a 0xc3c3798563001a)) (q (w 0x2844c8832e802f 0xc3c379812b0602 0xcba014cb450e0e 0x1c9c15080d3126e) (w 0x2d140148729002e 0x1c1c00680990256 0x5455740178066 0x242c01e80e7081a))) (q (q (w 0x25c09584230542 0xcc383800d004e 0x3405e809e802b 0xa61bf8940801b) (w 0x8142a082d70475 0x1c04028853504ee 0x1c9c04a873f061a 0x1c8c18786f3002a)) (q (w 0x9e0138033002e 0x91418681b70e01 0x41c18786f3062a 0x5c391800d0e0e) (w 0x14ca018c033004e 0xf639087011626 0xcec127403f8e7e 0x7a40ac81b714a6)))) (q (q (q (w 0x1b040068107062a 0xc43a5871f0e02 0x1c1c013830d007e 0x1c8c019830f0de6) (w 0x1aa006c015002e 0x140200ac071073a 0x127c3a8401788be 0x4ac35981350ede)) (q (w 0x9e4088593001a 0x9c47584210269 0x9e0068b3d0b26 0x4d459e892111d5) (w 0xef438f4031801a 0x11f421983a10996 0xce00d80191152 0x7ec133828d0299))) (q (q (w 0xcc23087231276 0x6405e800508fa 0x71c29786810036 0x17cc45484330742) (w 0x9c21187270a66 0xc403681db01fe 0x2cf43a8805900e6 0x1dbc09a80250256)) (q (w 0x14144b74005801a 0x22a421983a1000a 0x1b403984230062 0x4ac59e875100b2) (w 0x343b78135004a 0x1c845ce8728800b 0x2cf40a182f70e46 0xf200dc2cd001a))))) (q (q (q (q (w 0x7ec00d83091082 0x46c04d81c3029a 0x1cc0ed80050e4a 0x108c3a8872700b2) (w 0x2cf401880270256 0x3409a876f004a 0x5341a587e4800b 0x6e02c80570672)) (q (w 0x27400d8b3100d9 0x142cf80e101ce 0x2cf43b780bd004a 0x16006812b026a) (w 0x4d200dc00d0edd 0x6e006801b004a 0x1ca432b89650e41 0x76c1cd83a90b2e))) (q (q (w 0x60c0a681c315c2 0xce400a859f01ce 0x28043918b311242 0x6c05e80e1013a) (w 0x1dbc0028b3d026a 0xce4225812b001a 0x2f4070809d1242 0x2cf409a801b0256)) (q (w 0x100c21a401b801a 0x6c20e875f0e86 0x9e0068005026a 0xc600688cb0269) (w 0x168c176831b0e1d 0x10441d480338906 0x280439184230e4e 0x1dbc09a801b083a)))) (q (q (q (w 0x1d7201fc00d000a 0x1acc29d858508a6 0x1644394803f0e3e 0x1d0c0138031077e) (w 0xe6c3af84230e4e 0x6c20e8a010ea2 0x34002876f026a 0x9341f786b2804f)) (q (w 0x1d7c2118743004e 0x1409a801b083a 0x1d7c51b4027801a 0x2cf40028743083a) (w 0xfe00681350036 0xefc379805b0dd9 0xd3c23e803102ca 0xcc22e871f0902))) (q (q (w 0x1ca434b884f0a76 0x1acc27e85990a5e 0x9c08f809b007e 0x1d7c1ce839b0e46) (w 0x10743a887271402 0x6c20887430846 0xea409a8b3d0ede 0x16006812b000a)) (q (w 0x1c8408d82cd1739 0x4ac02788c101fa 0x10da00dc76f167a 0x2a013c3d301f2) (w 0x2cf4002802713d6 0xc6c0284027801a 0x48425f883d046e 0x83429785f10d46)))))) (q (q (q (q (q (w 0x34380870f05a6 0x76c262803c8063 0x53403981bd038e 0x2fc1468acb0eee) (w 0x110409580310de6 0xb4027844b0ea2 0x13dc3b7813511d6 0x1400580fd004e)) (q (w 0x2472018c00d167a 0x2e404b88eb0ea2 0x4d4013844b0062 0x9e006876f167a) (w 0xf4c07c8a770e51 0x1ca2018c00d167a 0xc400580fd1382 0x3459e8005004e))) (q (q (w 0x76c0cc86d0804f 0xb4036806b0752 0xdfc04e87210672 0x13c0248383008a) (w 0xc4394800b089a 0x2cf409a80050256 0xddc00687010ede 0x26c1844031804e)) (q (w 0xce027867f0236 0xd84019842f080d 0xce4016806d00d6 0x1141bf8ac50ea2) (w 0x2cf409a812b009e 0xce2be800d0ede 0x112c475802d1675 0x46411f81c8807f)))) (q (q (q (w 0x25c1e98093007e 0x1409580330016 0x343b78b3d026a 0x9c01887890afa) (w 0x9e002800d167a 0x1672018c84b0671 0x2e4011403385a6 0x33c3d18072807f)) (q (w 0x60c0734049809e 0x2b42026c02b00e6 0x2c01685ff008a 0x13dc42683e711d6) (w 0x4ac07f832d090e 0x1dbc59e8135000a 0x452016c027001a 0xb2a022c09b05de))) (q (q (w 0x14e1888051844e 0x24d400580fb0342 0x4ac0a5805705e6 0x2cf409a8027000a) (w 0x156016800d0ede 0x4ac013804500a5 0x16e0fd868880a7 0x3ec21080290ea1)) (q (w 0x3459e8027026a 0x132c2cd84b680bb 0x14ec5ce87210702 0x1ac424872680d7) (w 0xac02d8723005a 0x1dbc02a814d026a 0x16e006812b167a 0x16a035c0bf1595))))) (q (q (q (q (w 0xb4394833707ee 0xfdc04e89ca80b7 0x2cf417b81350ada 0x12bc22080d680e7) (w 0x4d4015812b1396 0x12438f40938ede 0x1bcc1b08349009a 0x1ac049809d0672)) (q (w 0xbdc02e805b0e52 0x1540a68053059a 0x1143b7802d0012 0x9c09a8b3d01f6) (w 0xb2024c00d0256 0x6e00687230036 0x1c9c15184a70af1 0xce4024802f0036))) (q (q (w 0x1cc049809d0496 0xbdc394805d00b6 0xb43b78053059a 0x3ec022814d0012) (w 0x9c0068135167a 0x1ca200dc0550256 0x2cf40138657171a 0x7ec39183a9001a)) (q (w 0x1f6c390806d03b6 0x6c0d3804b0086 0x3ec022814d0056 0x2cf409a80270256) (w 0x6e02a800d0ede 0xac59c818311b5 0x25c0228117029a 0x6c00580f70172)))) (q (q (q (w 0x4d401380050256 0x154006876f167a 0x53410c81f88037 0x25c48e802b0672) (w 0x1d4459d80f70172 0x6c02780590016 0x4d459e876f00aa 0x9c002800d0256)) (q (w 0x360c38014800b 0x45200ac4e10a29 0x2343e1401b847e 0x2c0428215029a) (w 0x16bc318837a804f 0xdc01c84bc805b 0x2af41248886805f 0x1c5c24d87a48087))) (q (q (w 0x114c40c4045900a 0x98410182bc8093 0xff2025c1590bb2 0x1a6c2dc864704ba) (w 0x149c1f683f0809b 0x14e02b8a930c22 0x2b3202ac5b30bc5 0x2cc160405b8536)) (q (w 0x1ae2d4866480bb 0x17aa039c2d30189 0x216213890309c2 0x892049c237096d) (w 0x2cdc394409584d2 0x22c06440998de6 0x22e07480e3004a 0x16c204ac4db0129))))))) (q (q (q (q (q (q (w 0x28c54e409d94e2 0x17c4101812903ae 0x17cc13983170636 0x40204fc5330ec6) (w 0xf443ad88dd0b5a 0x79436040b98fee 0x10e2062c701081e 0xce440383e90f0a)) (q (w 0x1a7426d8a9f0f4a 0x12da064c5330ec6 0x14ec4bc859d09aa 0x7840ee872905a6) (w 0x14cc2f986230642 0x33e099852f0d46 0x31438087270192 0x179a062c4f50962))) (q (q (w 0xdd439140c98b66 0x4ca062c0c501ab 0xa144bd40d781d6 0x103c33c80b114ce) (w 0x36616982c30266 0x23c08e87290e3a 0x3543938701018a 0x1d6c3fe85fc811f)) (q (w 0x745d2826d133e 0x132062c3d1048a 0x53c0ec404d8166 0x23e047870e81b7) (w 0x13c40d281471415 0x2c1be816511ba 0xf4410f80c51276 0xf343f884ac818b)))) (q (q (q (w 0x251206ec3d109fe 0x1104030872905a6 0xff4209833c81c3 0x3c421c83bf0ade) (w 0x16f409480eb01e6 0x152a07bc5450c96 0x213c18e84630412 0x48404f82b7036a)) (q (w 0x167425b838f01ee 0x25439482d30a76 0x1a5c35185bf01c2 0x58429785330c32) (w 0x4d438e846509ea 0x1dbc59e87270e02 0x1ca204ac08f000a 0x23ac226835509a6))) (q (q (w 0x2a62070cb3d0882 0x4a407b80eb0756 0x3de2a286390b7a 0x149424683f90ad5) (w 0x178c156845702ba 0x27c2d9831d0cb2 0x3dc09080ad0162 0x79c0ea81d7032e)) (q (w 0x18643eb85f301c2 0x1c8c29785350a66 0x12c42328251012a 0x1439387010e3a) (w 0x2cc41e4095811e 0x25404fc6f30f52 0x23c00287010e3a 0x3860128a08812b))))) (q (q (q (q (w 0x1ca421785870aa5 0x1104223844d0a3a 0x2a5c49640f7967a 0x940b08927029a) (w 0x1f4a07cc3d1137a 0x37419c8a01069a 0xf4440988c701f2 0x219405c40f9804a)) (q (w 0xc4c1e880c502ca 0x23041eb800b01f2 0x1c0409a812b01ee 0x23c002876f167a) (w 0x4ca047c70f012a 0x1c8204ac701131a 0x14cc2f987010fe6 0x23c21288dd029e))) (q (q (w 0x1ca2062c09511d6 0x1c9c59e844d0066 0xce22080c50e02 0x7840ee80350fd9) (w 0x9c430681650016 0xb3405180ad0162 0xb0c11686bf1302 0xfa438e83070b2a)) (q (w 0xce201ac3c7079e 0x20c401a8559115e 0xd604784250d3a 0x1c8437180ef0fcd) (w 0x23c38080350b1e 0x14a40a640358066 0xcd44578558818b 0x109434e8269018a)))) (q (q (q (w 0x3c02a815c818b 0x3cc078876d02e2 0x33c09982c30fe6 0x14cc2f9825108ca) (w 0x219c06284f50e4e 0xcc01a8701084a 0x1f84418400f811e 0xd621288af0d3a)) (q (w 0x3c297861903e9 0x834169816880ab 0x11ec38486fb0e7a 0x3c047852f0c32) (w 0x33c04c8700819f 0x186401980350133 0xd6047800f0a5e 0x2b241dc813b0115))) (q (q (w 0x9cc366814d03b6 0x165416686790c1a 0xfac1f283e90a52 0x9a44188559066a) (w 0x15401a80990d3a 0x23c007852f0c32 0x102007c0d50066 0x1fcc18d814f14d6)) (q (w 0x109443380c5007a 0x14cc2f9852f0d2e 0x1c0404f871c806b 0x79c01e4055800a) (w 0x15401a808b8e46 0x1c043938b3d0e42 0x1c3c0478033001e 0x1ac4216869e801f)))))) (q (q (q (q (q (w 0xce19688d30f4a 0x3bc168825502d5 0x2a01ac52f0c32 0x1ab202ac3d71646) (w 0x26637180ef0f1a 0x11f4051814f0ed1 0x66424b83491096 0x1ca404c805511d6)) (q (w 0xcb43e887210066 0xce380800f011e 0x53436981610d81 0x1ec4134841706da) (w 0x3643944055889a 0x4cc07786e300aa 0x1c9c00780330e3a 0x3ac30440338e02))) (q (q (w 0xcc06a40558146 0x114c1c584428067 0x10543948589097e 0x53429883050826) (w 0x80c000822d0466 0xc6c0f081dd02d2 0xf43f981db0632 0x1c74128846502c2)) (q (w 0x14cc2f9852f0d46 0x2284342808b000a 0x2cf43b787210262 0x23c01981350e02) (w 0x1c72000c727001e 0x4189400f8c12 0xce0cc822e8003 0x982000c0010e1d)))) (q (q (q (w 0x299c4bd408b8566 0x1a52047c1250642 0x23a04fc00108c2 0x1c7c41a87f302b6) (w 0x113441883bf0e42 0x16f42978619012a 0x1c0429985f30a8a 0x256000869d013e)) (q (w 0x3ac07785a50dc5 0x10ec1bb84c8813f 0x3ac07786e3089a 0x25604a80d4818b) (w 0x12fc25b828911a1 0xb4c486858112f2 0x1c0439387290a76 0x25429786190d46))) (q (q (w 0x25454184f50962 0x65426784b8819f 0xe2c1ee879081b3 0x25e41ab878302ea) (w 0x209c34286790b3a 0x161430c86970d46 0x14d445082d30b02 0x1c7c394853b0a5e)) (q (w 0x1d3439087010e4e 0x1c3c0008095019e 0x33e58b86e2812b 0x2e6a07bc4c90e3d) (w 0x3e63d486f30166 0x113c21d837701ed 0x4067832d0e3a 0x1ca407780eb012a))))) (q (q (q (q (w 0x2cc00740f78e02 0x3dc099400f8146 0xe2401c802c81ef 0x5a016ca65074e) (w 0x1ba400584470706 0x1b4c1458678802f 0x121c05f80c3002e 0xcb4355860909ee)) (q (w 0x6c40a2401781d6 0x16cc2fc8213058a 0x5d416180b10006 0xb4c33c82850b02) (w 0x1c7407880f304a2 0x15f407780170e4e 0x1c0404a800105a6 0x1dc3b8401781ee))) (q (q (w 0x17c432a8175050a 0x1c9c2c086790a9a 0x1c0400b82d304a2 0x182200bc0f7012a) (w 0x1b7407587cd16fe 0x22401a825508be 0xd616986790de6 0x6ec01a80f90e39)) (q (w 0x5c38082d30cf2 0x1c3c000809501ee 0x15fc18d83bc802f 0x48a01ac7550b46) (w 0x226002871d082a 0x134c22183e10069 0x1a5c340808900ca 0x1c7201ac4830a5e)))) (q (q (q (w 0xcc2032c005018a 0x132420a84130712 0x1c7401a876114ca 0x1ca42a28639000a) (w 0x4c409b812100ca 0x4a2032c7270e3e 0x9400540898b7a 0x260c21a8a0901fa)) (q (w 0x13241bb855f0876 0x151409580890146 0x1943b78b3d026a 0x1c7c098844f0e02) (w 0x5c002871d0002 0x10ec08580de812b 0xea41bb8291139e 0x2cc53284c90de6))) (q (q (w 0xac0fd80890146 0x9a404a87b1029a 0x4d42a286390256 0x1c04032876f167a) (w 0x438f8131089e 0x25600b80050e3a 0x260c21a80e10015 0x28c26483770abe)) (q (w 0x4ac3a688c10ba6 0x113c3b78b3d026a 0x14d4413887b0262 0x1438e871f0682) (w 0x16d41bc845a817f 0x104c321862f0cb2 0x299426483ab06de 0x2fc2e980b1015a))))))))) (q (q (q (q (q (q (q (q (w 0x254391887b08a6 0x14bc34b871d0682 0x209c2a2864b0c72 0x1c9c38f80050a6a) (w 0x5c000870100ca 0x12d40e240958e52 0x18cc31f837b0762 0x13241c4803b0b6a)) (q (w 0x22405880ad14ca 0x4dc002871d006a 0x209c2a286390262 0xb4c32a871f0a6a) (w 0x1c043938065012a 0x63878001002e 0x2d3a00bc7df1579 0x183413982cd147a))) (q (q (w 0x1df43fc81db0686 0x25542a88a00806b 0x10a032c4db0efa 0x155426e814d11f6) (w 0x2172021c6270cbe 0x140c5cc8b2d002e 0x245c52b4017892a 0x12543138555029a)) (q (w 0x140c20d81b28113 0x22624a80891402 0x2561a9829b0ae9 0x2fe21582710625) (w 0x53206fc5510671 0x128440a40e18606 0x3de288851309ba 0x3e607980f102a5)))) (q (q (q (w 0x153a011c0c10045 0x23ea060c7e3083e 0x10ec35e80fb86fa 0x244a080c0c10872) (w 0xcec3d2869f0806 0x1d2420541059162 0x42e48384f311f6 0x53200bc089002d)) (q (w 0xa3c21e885112a2 0x10940828476821b 0xd42128016820b 0x9cc2844017892a) (w 0xd6488890d03b6 0x23ea087c3831211 0x43c0a641118966 0x23fc2ea8af10016))) (q (q (w 0x126c24e87a50222 0x44644e843a821f 0x3ee2ea80fb1305 0x1e4a022c55d0089) (w 0x274446e8339079a 0xe0c3fb800b02ca 0x87c31081c106fa 0xa2089c3d110fe)) (q (w 0x6f45ca402981fa 0x45658f880315ea 0x1b1a08bc3c7112d 0x82407c4121883e) (w 0x15743c340f98fe6 0x155a091c32d087a 0x30c06387b50676 0x182442683770146))))) (q (q (q (q (w 0x2a061c32d087e 0x113407d80c79182 0x128c0ed86c10272 0x41424a87f900ca) (w 0x24e2082c001092a 0x10c56385070526 0x11c1c187fd09be 0x3ec075800b0862)) (q (w 0x30424a81010946 0x146c051810a8087 0x159c0a781db0ed2 0x1c842128199138e) (w 0x41439482d30086 0x31a021c7010002 0x33c371844f07a6 0x135a023c0eb01de))) (q (q (w 0x5e447d867d070e 0xa0c143857b0b6e 0x1de40d4819104e6 0x11942b184a3008e) (w 0x79c0b986870afa 0x1fb2023c10f0962 0xb3c07980f1014a 0x1de45468283050e)) (q (w 0x1c840cc85e90ace 0x11d40f386d3008e 0x50439040478e46 0x1db405180eb0dc6) (w 0x79c093812516c2 0x169c30c85c90ea6 0x1c8c023872905a6 0x10e38080010086)))) (q (q (q (w 0x186400b80350e51 0x402180d50a5e 0x1d3404f40178e02 0x1c0408a81330e42) (w 0xd629a87d708c2 0x4cc06c80f91529 0xce446387210e9a 0x1ca409082d3022e)) (q (w 0x17cc3808461006a 0x35438f85330b7e 0x400b88a10d0a 0xb41048a948087) (w 0xb0c09980b1011e 0x186401a872905a6 0x18e42de87010a5e 0x23d429985bf0be6))) (q (q (w 0x1c741a085450c96 0x1a1402180d50e3e 0x1ac200bc0171142 0x21745508a0111d6) (w 0x159c33481db0d82 0x1ca416980990332 0xd60898721021a 0x158c02280730e51)) (q (w 0x10e08987210e02 0x175c166849b13f1 0x79c0cc80a90ace 0x1160898721087a) (w 0x18b4221823314f5 0x20941f183ad0756 0x1e9c341881f096e 0x186430d861f0c0e)))))) (q (q (q (q (q (w 0x1ca458682d30b4e 0x1c8c021871d008a 0x158c0898721006a 0x31409940358e02) (w 0x10e38081230e3a 0x6640ed80f70e41 0x1e2c30c82b91222 0x10c42e585c91402)) (q (w 0x203c06180eb024a 0x10c39482d30046 0x400b80350e3e 0xcc01640238e02) (w 0x18e405680b103ba 0x14cc16185810266 0x8c38e83410a8a 0x944021872905a6))) (q (q (w 0x5c01a871f0e02 0x22200bc0d50002 0x8e24a8065084a 0x1c82016c0170625) (w 0x23ac3a88891102e 0xefc371840b1096 0xce106865d14f6 0x2c5c18083bf1015)) (q (w 0x2d8407586e3089e 0x1c7401987290266 0x1c0410680a30166 0x16f43eb85bf024e) (w 0x151429a85330f6e 0xc3c3938701041a 0xe9c3d288a48067 0x26ba01ac33b0692)))) (q (q (q (w 0x10e205840d078e 0x35c30440458ea2 0x28c059871d0066 0x14fc20540338586) (w 0x83415084230ba2 0x29c38e87010da6 0x14d43eb80a30166 0x2022023c2c30066)) (q (w 0x2cc053871d132a 0xb0c02380330146 0x2252019c30f0de6 0x16d44ed40478982) (w 0x7a032c199097a 0x231c19c84970f8e 0x2261e880dd00e7 0x1c2047c4290fed))) (q (q (w 0x25040128187076e 0x2314170847909e2 0xaa40ea407191ba 0xcba04cc5330be6) (w 0x27e0ed81d1056a 0x26422b82370a41 0x25dc32d809f0eda 0x9cc02e815702a2)) (q (w 0x16e43eb85f30b7e 0x14d4299850b01e2 0x4ac232820d0ba6 0x1c7418786f30166) (w 0x2663808033000a 0x8745338ba91131 0x5c40ef81570416 0x16e407981d50fe6))))) (q (q (q (q (w 0x14cc2df85f30a6a 0x1c8c0cc80050e3a 0x1c7439080b30ba6 0xc3c01986f3000a) (w 0x98415981d8813f 0xdf419c88dd029e 0x16e405980eb0222 0x1c7429985f30a6a)) (q (w 0xf4405985d3000a 0x2b3a052c0050e3a 0x2844295818106e6 0xefc2b789890676) (w 0x97c1018273025e 0xce446e814f04c2 0x2943128865011e 0x151429a864b0b72))) (q (q (w 0x1c7437980b30256 0xcc06e83d1000a 0x27e1878099013e 0x193c19d81cd0671) (w 0x10fc21d83c5079a 0x1944bb83770c8a 0x1fcc0ed814f02ae 0x3ac07980f1007a)) (q (w 0x192c39080b308ca 0x1c7429985f30a8a 0x26405985d3000a 0x1bcc002871d013e) (w 0xc3c044830f0066 0xce380809f0132 0x762032c44d1229 0x14cc2f98199098e)))) (q (q (q (w 0x22618780330e42 0x113403286f10875 0x14841ef83c280cb 0x108c20640998a4a) (w 0x3ac00782c2813f 0x1d44491823c814b 0x63c32989bb03b6 0x3ac07781d90dc6)) (q (w 0x18c29985f30112 0x1c7c391867b0d82 0x28c4db827308c2 0x83415780a70da6) (w 0xc3c263805d0e3a 0x4cc01985350b72 0x174052813280bb 0x1aba02ec30f0de6))) (q (q (w 0x1c7405981590116 0x16e42e98063800a 0x2cc019871f0a6a 0x17437980050e3a) (w 0x194398405d861e 0x7640ac87cb102e 0x66441f820d01d6 0x14dc34285330be6)) (q (w 0xc3c37987210066 0x16c4265809280cb 0x6444db81750986 0x16e4329818f0562) (w 0x14d453886490d46 0xabc26387290a5e 0x118438f80f3022a 0xc3c379820d0066))))))) (q (q (q (q (q (q (w 0x176099805d00ca 0x17418780a50de5 0x2cc2e9405d8266 0xc3c37980050e3a) (w 0x1bcc16a806280cb 0xcc02e871f061e 0x1fba019c05d00ca 0x2e0a02ec20f040e)) (q (w 0x194c01b81b10b66 0x18e05580af0d5e 0x49a019c0330e01 0x1438e40658ec6) (w 0x126c06f85768113 0x171c41587ac8117 0x5622880148127 0x194a049c0931206))) (q (q (w 0x23dc2bd40a583ce 0xce2054c903008e 0x2b647d86c7022e 0x82058c0330625) (w 0xf445c5875b02fe 0xa9c0be814c8043 0x15ea060c0e716ba 0x1a82045c9030116)) (q (w 0x240c55a40c3893a 0x2af44878b7a818b 0x1af420540c79206 0xfac04b83d8819f) (w 0x3562268b170232 0x5f404588fb0f9d 0x295c34984e7025a 0x22e24a847902f6)))) (q (q (q (w 0x2c206cc2df05d5 0x11b407040b184a2 0x185c3a78aa712a2 0x1bba06ec295087a) (w 0xb60588033005a 0x5c06fc0330e1d 0x200bc02d0066 0x21a44f240018066)) (q (w 0xefc41c402d8026 0x38604483410ade 0x9c411482410035 0x200401680e10146) (w 0x1c7c59e812b0ffa 0x2c43798135052a 0x6e019800b08c2 0x19441bb80fd0f41))) (q (q (w 0x13c00d87210332 0x1c0459e80050016 0x261a00dc0330e3e 0x160c0a689e51156) (w 0x9c402c801902be 0x39c11484271206 0x6c05d8025051a 0x4d414a8b3d0256)) (q (w 0x2c400b86f30066 0x8543bd40198002 0xce413884ab004e 0x178407280130056) (w 0x2405b809715b2 0x2cf40958019000e 0x1bcc0198135052a 0x4e00080b1002e))))) (q (q (q (q (w 0x1d3a00cc1e703ad 0x3ac2964015802a 0x292c1bb82030be2 0x6e16985470c6e) (w 0xefc2bd8049025d 0x28c3b0856f0822 0x151c3ac834104e2 0x5400d8728804f)) (q (w 0xf459e81350112 0x79c00c814f004e 0x151c3ca801301be 0x4d4380871f052a) (w 0x5c37980890066 0x1dba009c0010162 0x6600b80158066 0x4ac56c80290671))) (q (q (w 0x2c43798aa7052a 0x4d400087230026 0x640198017167a 0x137c1c189408037) (w 0x79c240848b0996 0x9bc06f88c508fa 0x1a0459e800b0036 0x1bcc55383510a5e)) (q (w 0x439180130162 0x1401981350032 0x2341f9401b802e 0xa5459e800504e2) (w 0x4d405886f3016e 0x1a4450d40278066 0x52c27281c30c16 0x11cc0c2806f0aea)))) (q (q (q (w 0x7640c7839512ca 0xce402c8027029e 0x25c0338ad901c6 0x4ac00d8009016e) (w 0x151c3ca8295167a 0x4c05886f3154e 0x4d400c80010e46 0x8a2004c0170066)) (q (w 0x2ec0128271051a 0x1bcc095800702ca 0x36c23f40078162 0x2439084250332) (w 0x1e54553800706a2 0x6400980050a8e 0xa543918701167a 0x5c3798033026a))) (q (q (w 0x1bca003c0010162 0x26c2004c0b10226 0x7640a7847d0902 0x19dc33685f30d02) (w 0xcc38087210332 0x87c014800a8037 0xd4400d8a6308a6 0x2cf405886f3000a)) (q (w 0xcc39087290e02 0x16fc15d4027802e 0x24bc24580eb0d0e 0x279403688cd03b6) (w 0x4ac44289bd0902 0x2cf402c8701000a 0x2ec1388203004a 0x5940198135052a)))))) (q (q (q (q (q (w 0x6a014c0b10de6 0x2fc503857508e2 0x4d414a870108a6 0x1c8426680b10de6) (w 0x5c01987290e46 0x9c0b280bb0052 0x243908199099a 0x1ca455380470672)) (q (w 0x1c0414a800701ba 0x2c43798135167a 0x5c00087230026 0x11a2003c0190066) (w 0x115450381db0a1e 0x1c040038721007a 0x240c36384a48013 0x45400088c71276))) (q (q (w 0xddc1d48009000e 0x1c7c525834114ca 0x18e42308135167a 0x1d6445086851332) (w 0xcc00b80890a8e 0x26c02c811e8013 0x1dec3f1890306d2 0x2cf414a8aa7157a)) (q (w 0x1bcc0958033026a 0x8c24a80b1002e 0x2600080070012 0x2d443ee804911e5) (w 0x9403340138766 0x76c344806f094a 0x292c1bb8013007a 0xd042a386370eb2)))) (q (q (q (w 0x16419980890e3e 0x4d414a80a90766 0x1bcc019812b167a 0x5400380090162) (w 0x532009c001002e 0x4c147805302c2 0x540048b3d026a 0x400b812b0de6)) (q (w 0x600380b10066 0x2003c2850455 0xc3400040098556 0x5617880008027) (w 0x200bc1a70001 0x3fc00040198442 0x9616580008037 0x67a013c2f70001))) (q (q (w 0x2410840298012 0xb618880008057 0x2019c2c70001 0xafc000403d8592) (w 0x12617a8000808f 0x2027c9f70001 0x86c00040598206 0x1b600482e480cf)) (q (w 0x1712037caad0001 0x2407a408d8012 0x2de0d180008163 0x205dcafb0001) (w 0x22f400040bf90c2 0x3764ba800081b7 0x206fc0091299 0x62c00040e18286))))) (q (q (q (q (w 0x6028800081c7 0x18a028c0090ad1 0x278429240098012 0x18e055807700f2) (w 0x278437e86130a3d 0x1e65b7872e80ef 0x1bca072c0150299 0x6c59e40838106)) (q (w 0x3be191871481cf 0x3c65a688bf149d 0x1e5435b81e703a9 0x63c0098a8b0a8e) (w 0x26004812481e7 0xc8c2d087110dde 0x3d64cc85bd0962 0x3d2004c0090585))) (q (q (w 0x2e1c38940f78026 0xdd438887190dde 0x3dc07785470eb2 0x14644b840ef8026) (w 0x5642418261027a 0x1a5c38887190166 0x3de29a85b90a5e 0x3dc37980a50e3d)) (q (w 0x1d1a07bc6f30112 0x1c4438c81590e1a 0x16e407885470eb2 0x80c01240f98a6a) (w 0x9ec274850b059a 0x22405980a50e5e 0x3c407c81e70de6 0x3bc00280890de6)))) (q (q (q (w 0x4c07985350b72 0x16f42588008814b 0x4c37787111332 0x1b3c04f871c81df) (w 0xb0c05180a70166 0x564077868d0676 0x29400987110dde 0x1bba04fc72306ea)) (q (w 0x9d412d40a586ea 0x9c06a40ef840e 0x4ac09a8005167a 0x63c517802481ab) (w 0x98410186af01e7 0x16e4230871102b2 0x3ca07cc0b30a6a 0x131c13081d30406))) (q (q (w 0x22423080b301f2 0x16e42a387950de6 0x172079c7230a6a 0x15c42428261068e) (w 0x1c4c41d81590cce 0x75a02ec7110e36 0x2cc02e81e7098e 0x1d643ca86f30112)) (q (w 0x17629a85b90a8e 0x27c39180d501e6 0x11c2ad40f98026 0x3e4230880309b6) (w 0x81c29e84fa81f7 0xb0c03180af0fde 0x20ec0ac84890bde 0x1c4438c86ef0e26)))))))) (q (q (q (q (q (w 0x14d43eb85470eb2 0x2bc0f087ee81fb 0xb0c329800900c6 0x3bc3eb85450b7a) (w 0x3fe35785350b72 0x2bc080c7ef03b1 0x1dcc0b7825f041e 0x1cbc395814d04f6)) (q (w 0x2844e280ef01fe 0x14d42dc85470f2a 0x1834003831e8207 0x132c1c6855b059a) (w 0x18642be8543097a 0x7440b940078a5e 0x17e40288520820b 0x1fbc00180b50a7a))) (q (q (w 0xb0c03180110682 0x14d43eb852f0c32 0x122423786f70336 0x2784299810508d6) (w 0x1c37a85470eb2 0x1bd44f086fb0dee 0x4c07d80fd0206 0x76c5a0400381f2)) (q (w 0x63c44f8a8b0656 0x1e40188c709b6 0x66c1ac8a710cc9 0x5342f7816f0586) (w 0x1c4c41b81590142 0x1d6427a87110dde 0x56407f40518a8e 0x1c7415180d2816b)))) (q (q (q (w 0xb0c2c580b30daa 0x2d407dc14d01a7 0x16a426c40b58142 0x150c25e815b071a) (w 0x40e2a3879503b2 0x15c41ac834500d5 0x7840ee810303a2 0xb0c1958075005e)) (q (w 0x1bd44f086f70266 0x158c2be84f5016a 0x1c02885470eb2 0x118400980030ac6) (w 0x16f4004400381f2 0x2625880078a8a 0x118c028c35f01b1 0x9ec19f816f109e))) (q (q (w 0x1cc4388814d0a76 0x186434b80090e5e 0x37400184f50a5e 0x1ae009846101f2) (w 0xcfc23180510891 0x14613d86190d2e 0x54c2338039074d 0x76401b8028816b)) (q (w 0xac29080b50207 0x7744bd85e50bee 0xb0c092817300ea 0x16f429986ef0962) (w 0x151c3ca85450c72 0x25e4015c5350fae 0x1bec309852f0c32 0x1ac37a86fd0dde))))) (q (q (w 0x96a035c0030026 0x51205ac20704ee 0x64c22a85b302aa 0x1c03180af0336) (w 0x151c3ac82c30d5e 0x16e40ac80b50fae 0x16d455541058a6a 0x18c05781770336)) (w 0x1f5c16186530d5e 0x1d640ac846b0a6a 0x1e439a810d8a8e 0x3cc4f5020a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,76473044412653300257546272),(2,1761313),(3,58281028935712),(4,129199528927264),(6,70427492918818678030581896),(7,84670046199831),(9,193),(10,16980091061),(11,15771984011),(12,98415552807026),(13,1286299),(14,1058472920454586482),(15,8671014676762847412338),(16,74962256311735307656568946),(17,9335174030110902853747),(18,103366039781530),(19,16980091037),(20,1342130966025822218),(21,4766841680843633090714479001763872),(22,183),(23,58830448975883),(24,968390482211733654),(25,1466523),(26,12323564578951728259226),(30,1400987),(31,1035946122064060530),(32,13873086517063852032056),(33,1040450275608461462),(34,1040449725114032278),(35,1548459),(36,16980091053),(37,108210298300753607003660310),(38,127243907144467899847548983),(39,139104932954293),(40,68457777383740176401709983193253609504),(41,616566985867926131068355354738),(42,118205150617623),(44,15772303499),(45,75263602079690012673384598),(46,623992510446646179454004371489),(47,117659959230487),(48,139104395960353),(49,111834272426507672301527059),(50,29058400278),(51,139103388999794),(53,614089292363773003818936983584),(54,4575067278447493840924),(55,129206375235757),(56,337599989511240735256803973677586723315857),(57,72846451641951824230400114),(59,7505115550092952816780514607906870),(60,5030634339535196587879493823553568),(62,28110587807869520008265734),(64,963870385950072966),(65,11438098323972840677426),(66,9335174026811428511858),(67,1058466873208397938),(68,704545),(69,9335174030110903517366),(70,126115634181390342),(71,9150643533480527052914),(72,623996742056138868812214173756),(73,9335174026807401980018),(74,1121523862712033394),(76,111838108831314865306353682),(78,2029376059480614297610),(79,8855473083360773824544),(80,139104395567159),(82,864791191597006880),(84,9187564028380088311922),(86,76171514199764313826754675),(88,4206235996806088712202),(90,11437526324480443850790),(91,1085496714423672977),(92,41210936229538909918150507829535121522),(93,129207784521867),(95,16980091048),(96,5030572429837740257951814373261448),(97,1121523315976618153),(98,1121530461325533337),(99,9187564043224837619865),(100,164378196393990),(102,29058531370),(103,623997044324473763018895966323),(104,2398324453952643661847),(105,75264524637575024002654240),(106,1139516269176709153),(107,1269792),(108,309518863618569940569451634728),(109,139103993348269),(110,132506923581613),(111,1992482575180009390086),(112,129207381893277),(113,64),(114,139100905898152),(115,12886171681),(119,11437499275394888933414),(120,6288161067935538923982846270562359),(121,5111761502371956198791223660404769),(122,74962256311734758572212256),(123,614090803521092559198573436961),(124,1080990366621188211),(125,616566985831064174711705886752),(126,614088990132363137254810976288),(127,4746653354682930161639190482436128),(128,91277847218345449940467718),(129,11143175551486594957339),(133,5111783787106089062127956420378739),(134,318542514434572906367846991968384896655392),(142,1085496718316462194),(144,9298280541962410467443),(153,262170),(154,12886147105),(159,136904366006386),(169,3800263490556664102922),(185,238048629882912),(192,1040455772025569414),(213,6491118865425713389594492801515552),(215,1121531011081502901),(245,118211594076249),(246,157236001693728),(247,33852284366665173325643792),(249,129206845006024),(256,544971292731113504),(316,1116976274834137143),(338,41875732783973988881666786822137716850),(353,262166),(368,1040455773099180175),(371,111834161457776018038775858),(399,1441187618913452064),(405,4362469408),(406,14430134386),(415,11806461178467179749408),(427,113652235457531251960594505),(438,4362338321),(442,7583834144),(448,1062978718434410635),(450,75264524574524632911257745),(458,129207784546474),(460,5838921760),(471,111230030706471566339563584),(477,136903627317395),(488,129208120270962),(509,12618608874393092939858),(524,12691900403601294032920),(530,15705333875),(548,1693419988130136120),(560,15436898419),(561,1693419988130267192),(584,36271648864101102147436584),(585,132505983983792),(603,1711436585663037500),(611,15436529703),(612,6912925770),(616,114852565094406983399596124),(631,9335174029561348718773),(639,124259109388402),(645,30790016974870),(651,9335169526511544508531),(653,9187564043225575891120),(654,76171477279255118197964914),(663,413),(665,432),(666,420),(667,416),(674,428),(675,424),(676,124259109585010),(690,9335169526510537777267),(693,66527433523256),(696,517972787932479526),(709,3691249689),(710,76171514199764864320847987),(713,118761685311602),(718,563016481593065532),(720,12885164054),(725,1139547610761625714),(729,222652312666118),(732,3449143),(733,468430991934292023),(734,3514655),(737,14905261978522136870934),(740,3383583),(750,3187043),(754,3186987),(761,3547439),(765,3318099),(770,3547447),(772,118207835979890),(775,1139547609687883890),(777,9150404784419448447030),(782,596758433233301089616807788576),(785,3547457),(786,9335174026812368273522),(788,3318105),(794,63779392602162),(795,3481935),(796,3514703),(800,3187027),(803,3449175),(805,3514711),(809,6912663600),(815,1121528814205984976),(823,35737886179345),(828,35738154893344),(834,3416427),(846,1139547061341495411),(855,6912663594),(858,8523368657785053610098),(867,9298280541962477576307),(869,1035927979517337616),(902,1035945574924869696),(932,1135041810433212531),(933,136354877808745),(940,3481959),(941,1058473471284396146),(945,3547423),(946,9335137993614417010803),(947,1441214007528063008),(949,1040450275608043655),(951,12886081569),(962,19194404896),(967,950359589014364275),(970,3481903),(972,940872213253381992064223772700),(973,252231818252910614),(974,391858252256043040),(980,136352328237113),(982,9335174016363585175666),(988,1139547609419292786),(990,20268327083),(992,26390829465622),(1003,3449203),(1006,9187537018878160076914),(1007,864792845160382608),(1014,1918659564040838266886),(1015,3947837442596651810822),(1025,1139543212648317098),(1028,118761685434482),(1037,222105711312945),(1042,13577366650333239574593),(1043,3449191),(1045,1121515066619011186),(1053,886435798775146797732618633280),(1056,139103993176218),(1057,968386083359498375),(1062,14094540954),(1063,563016481593032760),(1066,11806479192865420607517),(1102,9298240006267967611082),(1111,1085494518957662409),(1123,132506923581645),(1141,14832697501),(1145,1085496718383489169),(1146,1540294300318351379),(1153,136903761952921),(1159,1121523315305160857),(1170,864788446711185552),(1175,114912522731674),(1194,9335174031760506552529),(1202,129206643695786),(1209,116009685147786),(1213,213309618290737),(1228,3506368),(1238,1135039063399309484),(1240,13577938677313427734632),(1242,1135039060378615857),(1258,127004733890631),(1264,8634112154473641828406),(1274,1121528814205984944),(1277,1139544862318485692),(1294,132506923409578),(1310,136903225057464),(1317,183625354764362),(1319,1396163716999208998),(1336,213858702778378),(1337,9335137998015349260457),(1371,1085466478122467473),(1431,76171514199766513923932342),(1438,12886179873),(1439,66498484090639526938230929),(1445,1053936331586150541),(1447,1139543212648104124),(1471,118207768879242),(1476,9298194926832661831741),(1482,1139543212648005808),(1483,1139543212715114672),(1490,124259243802738),(1498,12214525975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x123c33286410785 0x118c31a83db06be 0x54412b8259109e 0x41629d852f0d2e) (w 0x1fbc13f817708c5 0x41405a81d703b2 0x7b403180af016b 0x1a5c2a285bd0586)) (q (w 0x16e42a387950a5e 0x14ec39585350fae 0x13d403c872f0e62 0x12dc1c7807c80f3) (w 0x1fc06f82310b3a 0x56c008857080fb 0xb0c092802f00fa 0x148435185450b7a))) (q (q (w 0x1d641ab85350fae 0x1bdc29786970a8e 0x1bf44f086fb0c26 0x1f5c03c86f500ee) (w 0xc07c806b0a6a 0x37400480fa80d7 0x1de23080f900d6 0x13d400384550219)) (q (w 0x23ac08d40078ac6 0xb345c4813b00ae 0x20ec1b686790d86 0x15dc24082730542) (w 0x108c20587490ae6 0x29c38e86d50242 0xb0c0f6814d0146 0x1d642a285bd01a6)))) (q (q (q (w 0xc03b80070a8e 0x1bba001c0f900d6 0xc379405782e6 0x5d40d881ee8007) (w 0x1a432986af0636 0x1a627a80130ede 0x16e4130820704be 0x56404480b30a6a)) (q (w 0x1c7c07c80030de6 0x151c3ca81d48007 0x1de36381ae80d7 0x1f6009832b0e21) (w 0x7b405582590131 0x15142de85fb0586 0x1e540ec85350fae 0x25ec2ee84570a8e))) (q (q (w 0xc116807d1036 0x1f600987110962 0x1de48180770189 0xe5403b858b0da9) (w 0xc230807d031e 0x136c0274077813e 0x13e04f800300ee 0xa601b80c90051)) (q (w 0x1c4402782010e5d 0x14bc02840778026 0x1cc429d807703c2 0x4c388809f09ea) (w 0x187203bc04f0e5e 0x2d3c4928539076a 0x200c26d8b9513f6 0x1cbc13d8077002a))))) (q (q (q (q (w 0x5242308711009e 0x24009809f0006 0x14cc00980568013 0x2b4264871c809f) (w 0x11840a98039118e 0x49403a81030dea 0x15142de84b10586 0x7742f285470f2a)) (q (w 0x13c00986ef12f6 0x2404f8003045a 0x8b4009802a809f 0xc02786fd0c26) (w 0x2e52004c0090dea 0x2400a88030f7a 0xc23085470f2a 0x54404e4009813e))) (q (q (w 0x75c16181930336 0xae2a3879500d6 0x4ec02d404f845a 0x1b5407684230dca) (w 0x28c0538a710e3a 0x16f416181ed024a 0x25ec36180578a8a 0x13c009871106da)) (q (w 0x27c001822d00f2 0xcfa02dc0090e56 0x29c439780ed00da 0x1b0c161812500ae) (w 0xdb44bd81e103ba 0x15f402780130e22 0xc116872b00b6 0x14bc30c85450b7a)))) (q (q (q (w 0x3fc07e404f8012 0x13c0ac8013000e 0x54a003c009013e 0xb0c0cd819300c6) (w 0x151c3ca806b03ae 0x1bd411685350fae 0x44237404f8dee 0x18c01785b302a6)) (q (w 0x15142de82c3024a 0x14d43eb85470eb2 0x4c37781dd1036 0x1bd44f086f7009e) (w 0xc1168009000e 0x16e40348a4e800f 0x8b438f81590a6a 0xc00386f30112))) (q (q (w 0x1c00980f28013 0x4c06a40118012 0x172008c0070022 0x1c8c00880070026) (w 0x3dc078404f8012 0x13c00a801309de 0x2400885350b72 0xc00380890de6)) (q (w 0x1e29d80508007 0x1002004c0d70005 0x29437c40118096 0x1c3c077881a802b) (w 0x7640eb819b0b66 0xb0c05780ab0c0a 0x92025c5330be6 0x243c3c7814d0092)))))) (q (q (q (q (q (w 0x7aa012c4230816 0x14f42918449077e 0x63c11680250e32 0x14bc34b81d50056) (w 0x49407585f30146 0x2cc38e85330ec6 0x29c36785350fae 0x15ac39340258586)) (q (w 0x103424084110846 0x1d9c36b803508fa 0x12c0a782570e1e 0x151431c852f0c32) (w 0x49407580a70146 0x2cc38e85330ec6 0xdd4389402b8586 0xae009802b0e66))) (q (q (w 0x75c12c82570049 0x9629985f30586 0x103442184930ac9 0x940ed80350302) (w 0x4c212808b0d9e 0x28c2a286390056 0x1d8c09280eb014e 0xb0c059871d0a66)) (q (w 0xd606881d6804b 0xe43f6822d0299 0xb345cb84cb0976 0x74423c831f0932) (w 0x76c050814f04ae 0x1fba01cc1e103ba 0x78401c81d901de 0x10940158025006a)))) (q (q (q (w 0x1a14302852f0c32 0x17cc05780ab0a6e 0xb0c2998763024a 0x9637980090e42) (w 0xae34e85170085 0x76c53980e51729 0x17243ca86190356 0x28c09380398b9e)) (q (w 0xae26d80a10056 0xac38e803903d9 0x2407184db0142 0x11c4b2402b804a) (w 0x15443b28a3d0672 0x8c4aa81ff0fbe 0x22c4fa865f092a 0x4c05084db0056))) (q (q (w 0x112011c009004a 0x79c07586d71082 0x2cc01a81330e3a 0xb0c2f980a3014e) (w 0x8c00480250a66 0x1c72011c0130e1e 0x8c37940258732 0x26b400b83808047)) (q (w 0xdf4037800b0876 0x108c3b580450776 0x29c09986cf01d6 0x5e00982c30146) (w 0x92015c0130e35 0x79c3914017802e 0x14cc16185f3006a 0x1c39c4017802e))))) (q (q (q (q (w 0xcac4da81e703c2 0x38c01cc3150a5e 0x8c0048465002e 0x1c7421180ce802f) (w 0xb0c36780a30166 0x146c08540478b16 0x17cc051803503b6 0x11c01285330586)) (q (w 0x6c401440478026 0x4142f981d703b2 0x14cc03a80b3015e 0x1c6438d81330b42) (w 0x13d425884650026 0x240118017008e 0x76412c85248053 0x2134229818f077e))) (q (q (w 0x14cc2f988c7143a 0x1b62024c5350fae 0x104436d8279109e 0x28c0248043008a) (w 0x29c2de812501d6 0x11c01282c30a8a 0x5c01180090052 0x2dc47980c6802f)) (q (w 0x1cec1ba802a8053 0x25ec13a88548087 0xe9c1bc8a71011a 0x1b5c211840d0676) (w 0x28c01a81e70e66 0x38c05780a70156 0x10c09286230c72 0x15142de81ed0e3a)))) (q (q (q (w 0x5c29985f30586 0x2d2c00040438046 0x46408d809b012e 0x110408486e30276) (w 0xebc04884d1059a 0x1c6438987150d9e 0x1a04015801301d6 0x119401c852f0d46)) (q (w 0x16f409282c3014e 0x8c00480430a8a 0x14ec05a4001802e 0x1a5c30287190e26) (w 0x2ac29985f30a5e 0x23ac59f402b815e 0x215416686e90276 0xe629986230cf2))) (q (q (w 0x10e13a82570201 0x1b2402180390089 0x2ac05187350db2 0x49407580af014e) (w 0x7840f285450b7a 0x14cc2f982c3006a 0x119401a81e1000e 0x14cc2f982c30a5e)) (q (w 0x1c009802a800f 0x2cbc27a84650e52 0x7b438e88af0586 0x421285450b7a) (w 0x1bcc00b80230012 0x39c06a4001805a 0xf0417388f4800f 0x53c0ab808d041e))))))) (q (q (q (q (q (q (w 0x4a403581d7006e 0x151432585bd0166 0x14d43eb85330be6 0x1c3c0f381310112) (w 0x1bcc00080130e46 0x1e00380008013 0x12542c680290849 0x54406c8798802f)) (q (w 0x1045278413082a 0x5c39387a9009a 0x1459e81350e52 0x1dbc09884f508ca) (w 0x1a8c18a80890de6 0x14bc29a86050d2e 0x38c18a80070a66 0x2003c0090002))) (q (q (w 0x4c003800301ce 0xd040084001805a 0x1f7424d81f28007 0x2872003c0c3003e) (w 0xcb43048031007a 0x4cc02a82c28013 0x17c16140178002 0x4c0168135002e)) (q (w 0x1ad41c9889c802f 0x5c2118087023a 0x1c00083d1027e 0xf440168625027e) (w 0x16400c40078002 0xf441968ba5003a 0xcc2a440198002 0x2ed42d0401d89fe)))) (q (q (q (w 0x1ca00cc0190e3a 0x7e00083d1003a 0x16aa00cc02d0031 0x1ee43d680bf09c6) (w 0x21400b80011056 0x2dfa011c0170002 0x108c196880900b2 0x1f02014c001002e)) (q (w 0x1c3c263872303ce 0x64014871d0166 0x112c0704015802a 0x24bc01e84c48057) (w 0x5c48184270736 0x198c2dc80108063 0x7b403285cd0c9a 0xce05987110e1a))) (q (q (w 0x1e6c36580b70299 0x2a413982a30cde 0x2cc00b80010056 0x1062015c0290e3a) (w 0xffc1d2862906b6 0x170c31d864d0f3a 0x1c7c17180650682 0xcc01586e30e52)) (q (w 0x158c00b80cb0166 0x441580290e3a 0xb400a8023002e 0x33432640238032) (w 0x21340ed83bf07f6 0xc40c7803d0a22 0x240c26e837d143a 0xa438e80170822))))) (q (q (q (q (w 0x8c3794029805a 0x6401680150052 0x5400c80f4802b 0x2f420e8008802b) (w 0xfc02c800b0b26 0x9400b8001065a 0xb43798019002a 0x2e1c180ba8013)) (q (w 0x5600b80010125 0x6626d80610b2d 0x1d6c170800d0171 0x3600083d1002e) (w 0x5f4060808101d1 0x19c0a6800d02c6 0xf44047802101b6 0x1dbc002812b002e))) (q (q (w 0x2cf40138019002a 0x16ea006c0010012 0x9ec006871f0e96 0x1c9c04486f30e1e) (w 0x9c00c8723002a 0x302006c009167a 0x74038851d12e6 0xf4400b801b0016)) (q (w 0x4ac0008021011e 0x343b78b3d000a 0x1600f8009000e 0x16e432388270021) (w 0x2241a081d70bda 0x1bcc04480b303ce 0x1438f870f098e 0x20ac0a640078012)))) (q (q (q (w 0xa400b8001070a 0x2cf40038723016e 0x1e00480050ede 0x100401d84130161) (w 0x292c09481d907fe 0x18dc2de864b0682 0x293c30086030f2a 0x131c00387270f52)) (q (w 0x41c05980050e3e 0x2243798001167a 0x2ada002c02d0012 0x254152813b00a6) (w 0x1e00b8001092a 0x26013844d0c1d 0x42d08785001d 0xb437989990b7a))) (q (q (w 0x600080088017 0x142a001c0030e3d 0x1244046827500f6 0x64c0cd815702a2) (w 0x2cc094806b03ae 0x26642de85470f2a 0x79c412835d0112 0x119400387231362)) (q (w 0x1a042b181070ede 0x1c3c00087290a5e 0x1bcc0028721167a 0x16e405980030016) (w 0x1bcc29a88270c8e 0xe9a000c00b0112 0x2341bc802f13aa 0x151c31b812900f6)))))) (q (w 0x293c0a78157098e 0x1c84387827b0106 0x43938b3d020e 0x16f429a85b90166) (w 0x22437980051332 0x9802d0016 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u7 := (R u39 (R u23 (R u15 Z320 15) 23) 39)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1230 u87 87),(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨(R u65 Z434 65),Z1404,Z2647,Z3826⟩,⟨(R u109 Z663 109),Z1542,(R Z2884 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),Z1888,(R Z3198 u61 61),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2258,Z3618⟩,⟨(R Z510 u66 66),Z1439,Z2690,Z3868⟩,⟨(R u15 Z725 15),(R Z1630 u31 31),(R (R Z2934 u59 59) u61 61),(R (R Z4136 u48 48) u112 112)⟩,⟨Z1057,Z1955,(R u63 Z3268 63),Z1057⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2329,Z3697⟩,⟨Z554,(R u95 Z1476 95),(R (R Z2747 u119 119) u125 125),(R (R Z3909 u48 48) u112 112)⟩,⟨Z820,(R u39 Z1763 39),Z2978,Z820⟩,⟨(R u82 Z1109 82),Z2080,Z3341,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨Z613,Z1515,Z2787,Z3946⟩,⟨Z952,(R u98 Z1826 98),(R Z3017 u114 114),Z952⟩,⟨(R u23 Z1187 23),(R u34 Z2128 34),Z3500,(R u23 Z1187 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1242,(R Z2218 u111 111),Z3591⟩,⟨(R u65 Z446 65),Z1412,Z2656,Z3835⟩,⟨Z681,Z1548,Z2904,Z4063⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z3220,(R u82 Z1011 82)⟩⟩,⟨⟨Z176,(R Z1286 u81 81),(R Z2270 u112 112),Z3633⟩,⟨(R u15 Z519 15),Z1444,(R Z2694 u114 114),Z3876⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u95 Z1635 95),Z2947,(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2011,Z3317,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),(R u109 Z2363 109),Z3721⟩,⟨(R Z564 u79 79),(R u95 Z1487 95),(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨(R u82 Z907 82),Z1780,Z2995,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),Z2093,Z3460,(R u82 Z1119 82)⟩⟩,⟨⟨Z353,(R u95 Z1373 95),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨Z617,Z1528,Z2794,Z3959⟩,⟨(R (R Z965 u81 81) u87 87),(R u98 Z1836 98),(R Z3094 u59 59),(R (R Z965 u81 81) u87 87)⟩,⟨(R u23 Z1192 23),(R u98 Z2151 98),Z3536,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1256 u17 17),Z2223,Z3596⟩,⟨(R u65 Z452 65),Z1428,(R Z2671 u50 50),Z3848⟩,⟨Z715,(R u127 (R u95 Z1592 95) 127),(R (R Z2909 u119 119) u128 128),Z4073⟩,⟨(R u23 Z1025 23),(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),(R u23 Z1025 23)⟩⟩,⟨⟨Z187,(R u18 Z1293 18),(R u109 Z2309 109),Z3665⟩,⟨(R u15 Z530 15),Z1455,Z2700,Z3883⟩,⟨(R u15 Z780 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2960 u123 123) u125 125),Z4157⟩,⟨(R u18 Z1077 18),(R Z2037 u48 48),Z3323,(R u18 Z1077 18)⟩⟩,⟨⟨Z276,Z1341,Z2375,Z3745⟩,⟨Z594,Z1503,Z2767,Z3929⟩,⟨(R u23 Z922 23),(R (R Z1794 u97 97) u103 103),Z3003,(R u23 Z922 23)⟩,⟨(R u23 Z1130 23),(R u109 Z2102 109),Z3465,(R u23 Z1130 23)⟩⟩,⟨⟨Z404,(R Z1391 u123 123),Z2623,Z3805⟩,⟨(R u15 Z630 15),Z1533,(R Z2804 u114 114),Z4039⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z3113,(R u18 Z971 18)⟩,⟨Z1222,(R u98 Z2158 98),Z3542,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1267,(R Z2249 u48 48),Z3614⟩,⟨Z489,Z1433,Z2680,Z3859⟩,⟨Z720,Z1620,Z2921,Z4077⟩,⟨(R u23 Z1038 23),(R u98 Z1942 98),(R Z3229 u128 128),(R u23 Z1038 23)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3686⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z4163⟩,⟨(R u18 Z1089 18),(R (R Z2059 u103 103) u112 112),Z3333,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1355,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨Z606,Z1508,(R Z2779 u50 50),Z3938⟩,⟨(R u23 Z935 23),(R u34 Z1802 34),(R Z3012 u114 114),(R u23 Z935 23)⟩,⟨(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R Z2114 u97 97),Z3491,(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1400,(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨(R u109 Z651 109),Z1538,Z2872,Z4046⟩,⟨(R u18 Z985 18),(R u39 Z1868 39),(R Z3121 u123 123),(R u18 Z985 18)⟩,⟨Z1226,Z2174,Z3559,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1235,Z2198,Z3578⟩,⟨(R u65 Z437 65),Z1406,Z2652,Z3829⟩,⟨(R u109 Z664 109),Z1545,Z2897,Z4059⟩,⟨(R u82 Z1007 82),(R u109 Z1898 109),(R Z3199 u61 61),(R u82 Z1007 82)⟩⟩,⟨⟨Z139,(R Z1282 u81 81),Z2259,Z3619⟩,⟨Z512,Z1440,Z2691,Z3873⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1631 u31 31),(R (R Z2935 u59 59) u61 61),(R (R Z4137 u48 48) u112 112)⟩,⟨Z1058,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 Z3269 63),Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R (R Z2351 u45 45) u48 48),Z3704⟩,⟨Z558,Z1478,(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1764 39),(R Z2989 u50 50),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1113 82),(R (R Z2086 u33 33) u45 45),Z3424,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u95 Z1368 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3792⟩,⟨Z614,Z1516,Z2788,(R (R Z3952 u48 48) u112 112)⟩,⟨Z953,(R u98 Z1827 98),Z3071,Z953⟩,⟨(R u23 Z1189 23),(R u34 Z2134 34),Z3505,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,(R (R Z2219 u111 111) u123 123),Z3593⟩,⟨(R u65 Z447 65),Z1413,Z2664,Z3837⟩,⟨Z702,Z1551,(R (R Z2906 u119 119) u128 128),Z4064⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z3221,(R u82 Z1012 82)⟩⟩,⟨⟨Z184,(R Z1287 u81 81),(R Z2271 u112 112),Z3635⟩,⟨(R u15 Z524 15),Z1447,(R Z2696 u114 114),Z3880⟩,⟨Z777,(R u95 Z1637 95),Z2948,Z4153⟩,⟨(R (R Z1071 u81 81) u87 87),(R u39 Z2014 39),Z3318,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),(R u109 Z2364 109),Z3722⟩,⟨Z565,(R Z1498 u125 125),Z2753,Z3918⟩,⟨(R u82 Z910 82),Z1781,Z2997,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),Z2094,Z3462,(R u82 Z1120 82)⟩⟩,⟨⟨Z400,(R u95 Z1379 95),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z618,Z1529,Z2795,Z3960⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z1837 98),(R Z3096 u59 59),(R (R Z966 u81 81) u87 87)⟩,⟨Z1197,(R u98 Z2152 98),Z3538,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1259 u17 17),Z2226,Z3602⟩,⟨Z455,Z1429,(R Z2673 u50 50),Z3849⟩,⟨Z716,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R (R Z2910 u119 119) u128 128),Z4074⟩,⟨(R u23 Z1027 23),(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R u23 Z1027 23)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),(R u109 Z2320 109),Z3670⟩,⟨(R u15 Z531 15),Z1464,Z2706,Z3884⟩,⟨(R u15 Z782 15),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4158⟩,⟨(R u18 Z1081 18),Z2053,Z3325,(R u18 Z1081 18)⟩⟩,⟨⟨Z281,Z1343,Z2488,Z3756⟩,⟨Z595,Z1504,Z2768,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u23 Z924 23),(R (R Z1795 u97 97) u103 103),Z3004,(R u23 Z924 23)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u109 Z2103 109),Z3467,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z405,Z1394,Z2624,Z3806⟩,⟨(R u15 Z632 15),Z1534,(R Z2805 u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),(R u18 Z972 18)⟩,⟨Z1223,(R u98 Z2160 98),Z3543,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1268,Z2252,Z3615⟩,⟨Z497,Z1436,Z2681,Z3860⟩,⟨Z721,Z1623,Z2922,Z4078⟩,⟨(R u23 Z1039 23),(R u98 Z1943 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u23 Z1039 23)⟩⟩,⟨⟨(R u1 Z213 1),Z1311,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3688⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z814,Z1746,Z2966,Z4164⟩,⟨(R u18 Z1094 18),(R (R Z2061 u103 103) u112 112),Z3335,(R u18 Z1094 18)⟩⟩,⟨⟨Z289,(R (R Z1363 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩,⟨Z607,Z1509,Z2781,Z3939⟩,⟨(R u23 Z936 23),(R u34 Z1810 34),(R Z3013 u114 114),(R u23 Z936 23)⟩,⟨Z1182,(R u34 Z2119 34),Z3493,Z1182⟩⟩,⟨⟨(R u1 Z423 1),Z1401,(R Z2643 u119 119),Z3813⟩,⟨Z652,Z1539,(R Z2880 u55 55),Z4048⟩,⟨(R u82 Z997 82),(R (R Z1877 u33 33) u45 45),(R (R Z3122 u123 123) u128 128),(R u82 Z997 82)⟩,⟨Z1227,(R (R Z2191 u47 47) u59 59),Z3566,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1236,Z2211,Z3579⟩,⟨(R u65 Z440 65),Z1407,Z2654,Z3830⟩,⟨(R Z665 u79 79),Z1546,Z2898,Z4060⟩,⟨(R u82 Z1008 82),(R (R Z1901 u97 97) u103 103),(R Z3200 u61 61),(R u82 Z1008 82)⟩⟩,⟨⟨Z172,(R Z1283 u81 81),Z2265,Z3620⟩,⟨(R u15 Z517 15),Z1441,Z2692,Z3874⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R u95 Z1633 95),(R (R Z2938 u59 59) u61 61),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1059,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 Z3271 63),Z1059⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R u109 Z2361 109),Z3706⟩,⟨(R Z559 u79 79),(R u95 Z1484 95),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1765 39),Z2992,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),(R (R Z2089 u33 33) u45 45),Z3445,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1370,Z2594,Z3793⟩,⟨Z615,Z1525,Z2789,Z3955⟩,⟨Z963,(R u98 Z1828 98),(R Z3092 u59 59),Z963⟩,⟨(R u23 Z1190 23),(R u98 Z2145 98),Z3517,(R u23 Z1190 23)⟩⟩⟩,⟨⟨⟨Z88,Z1248,(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨(R u65 Z449 65),Z1423,Z2665,Z3839⟩,⟨Z703,(R u127 (R u95 Z1583 95) 127),(R (R Z2907 u119 119) u128 128),Z4068⟩,⟨Z1021,(R u34 Z1911 34),Z3222,Z1021⟩⟩,⟨⟨Z185,Z1288,(R Z2275 u112 112),Z3639⟩,⟨(R u15 Z525 15),Z1452,(R Z2697 u114 114),Z3881⟩,⟨(R u15 Z778 15),(R u95 Z1640 95),Z2958,Z4154⟩,⟨(R (R Z1072 u81 81) u87 87),(R u39 Z2017 39),Z3319,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z244,(R u82 Z1332 82),(R u109 Z2365 109),Z3724⟩,⟨Z571,Z1500,Z2755,Z3923⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1782,Z2998,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1121 82),(R u109 Z2096 109),Z3463,(R u82 Z1121 82)⟩⟩,⟨⟨Z401,Z1381,(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R u15 Z620 15),Z1530,Z2799,Z4034⟩,⟨(R (R Z969 u81 81) u87 87),(R u98 Z1838 98),Z3111,(R (R Z969 u81 81) u87 87)⟩,⟨Z1200,(R u98 Z2154 98),Z3539,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1264,Z2231,Z3603⟩,⟨Z459,Z1430,Z2678,Z3854⟩,⟨Z718,Z1606,(R Z2911 u128 128),Z4075⟩,⟨Z1032,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z1032⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3683⟩,⟨Z536,(R (R Z1469 u31 31) u61 61),Z2719,Z3885⟩,⟨(R u15 Z783 15),(R u98 Z1736 98),(R Z2963 u125 125),Z4160⟩,⟨(R u18 Z1083 18),Z2056,Z3327,(R u18 Z1083 18)⟩⟩,⟨⟨Z282,Z1344,Z2499,Z3763⟩,⟨Z599,Z1506,(R Z2776 u50 50),Z3934⟩,⟨Z926,Z1799,Z3007,Z926⟩,⟨(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),Z2106,Z3488,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1395,Z2630,Z3808⟩,⟨(R Z643 u45 45),Z1535,Z2859,Z4044⟩,⟨(R u18 Z981 18),Z1850,(R (R Z3119 u123 123) u128 128),(R u18 Z981 18)⟩,⟨Z1224,(R u98 Z2161 98),Z3547,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1271,Z2253,Z3616⟩,⟨Z498,Z1437,Z2682,Z3861⟩,⟨Z722,(R Z1628 u31 31),Z2932,(R (R Z4115 u48 48) u112 112)⟩,⟨Z1043,(R u98 Z1944 98),(R u63 Z3265 63),Z1043⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),(R (R u109 Z2327 109) u125 125),Z3690⟩,⟨Z547,(R u95 Z1474 95),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z815,(R u39 Z1751 39),Z2969,Z4167⟩,⟨(R u82 Z1103 82),(R (R Z2062 u103 103) u112 112),Z3337,(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R (R Z1364 u31 31) u59 59),Z2525,Z3786⟩,⟨Z611,Z1510,Z2782,Z3944⟩,⟨(R Z941 u17 17),(R u34 Z1811 34),(R Z3015 u114 114),(R Z941 u17 17)⟩,⟨(R u23 Z1184 23),(R u34 Z2122 34),Z3495,(R u23 Z1184 23)⟩⟩,⟨⟨(R u1 Z424 1),Z1402,(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R u109 Z653 109),Z1540,(R Z2881 u55 55),Z4049⟩,⟨(R u82 Z998 82),(R u109 Z1886 109),Z3177,(R u82 Z998 82)⟩,⟨Z1228,(R (R Z2193 u47 47) u59 59),Z3574,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1239,(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨(R u65 Z443 65),Z1411,Z2655,Z3832⟩,⟨Z671,Z1547,Z2901,Z4061⟩,⟨(R u82 Z1009 82),Z1905,(R Z3201 u61 61),(R u82 Z1009 82)⟩⟩,⟨⟨Z175,(R Z1285 u81 81),Z2269,Z3632⟩,⟨(R u15 Z518 15),Z1442,Z2693,Z3875⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R u95 Z1634 95),Z2946,(R (R Z4139 u48 48) u112 112)⟩,⟨Z1069,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 Z3273 63),Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),(R u109 Z2362 109),Z3719⟩,⟨(R Z560 u79 79),(R u95 Z1485 95),(R Z2751 u125 125),Z3914⟩,⟨(R u82 Z906 82),Z1766,Z2994,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R u109 Z2091 109),Z3449,(R u82 Z1115 82)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u95 Z1372 95),Z2610,Z3794⟩,⟨Z616,Z1526,Z2793,Z3957⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z1829 98),(R Z3093 u59 59),(R (R Z964 u81 81) u87 87)⟩,⟨(R u23 Z1191 23),(R u98 Z2148 98),Z3524,(R u23 Z1191 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨(R u65 Z450 65),Z1424,(R Z2670 u50 50),Z3841⟩,⟨Z714,(R u127 (R u95 Z1586 95) 127),(R Z2908 u119 119),(R (R Z4070 u48 48) u112 112)⟩,⟨Z1023,(R u34 Z1922 34),Z3223,Z1023⟩⟩,⟨⟨Z186,(R u18 Z1290 18),(R u109 Z2307 109),Z3641⟩,⟨(R u15 Z529 15),Z1453,(R Z2699 u114 114),Z3882⟩,⟨(R u15 Z779 15),(R Z1658 u128 128),(R (R Z2959 u123 123) u125 125),Z4156⟩,⟨(R (R Z1075 u81 81) u87 87),(R u39 Z2021 39),Z3321,(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨Z275,Z1337,Z2374,Z3730⟩,⟨Z593,Z1502,Z2762,Z3925⟩,⟨Z917,Z1792,Z3001,Z917⟩,⟨Z1126,(R u109 Z2097 109),Z3464,Z1126⟩⟩,⟨⟨Z403,(R u95 Z1384 95),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R u15 Z621 15),Z1532,(R Z2802 u114 114),Z4035⟩,⟨Z970,(R u98 Z1839 98),Z3112,Z970⟩,⟨Z1208,(R u98 Z2157 98),Z3540,Z1208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,Z2233,Z3613⟩,⟨Z486,Z1432,Z2679,Z3858⟩,⟨Z719,Z1618,Z2912,Z4076⟩,⟨(R u23 Z1037 23),(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R (R u109 Z2324 109) u111 111),Z3684⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u15 Z785 15),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4161⟩,⟨(R u18 Z1087 18),(R (R Z2058 u103 103) u112 112),Z3328,(R u18 Z1087 18)⟩⟩,⟨⟨Z287,Z1349,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨Z605,Z1507,(R Z2778 u50 50),Z3936⟩,⟨(R u23 Z934 23),(R u34 Z1801 34),Z3010,(R u23 Z934 23)⟩,⟨(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R u109 Z2109 109),Z3489,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),Z1398,(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨Z650,Z1536,Z2870,Z4045⟩,⟨(R u18 Z983 18),Z1852,(R (R Z3120 u123 123) u128 128),(R u18 Z983 18)⟩,⟨Z1225,Z2170,Z3553,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1277,Z2257,Z3617⟩,⟨(R Z509 u66 66),Z1438,Z2683,Z3866⟩,⟨Z723,(R Z1629 u31 31),(R (R Z2933 u59 59) u61 61),(R (R Z4135 u48 48) u112 112)⟩,⟨(R Z1048 u17 17),(R u98 Z1948 98),(R u63 Z3266 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3696⟩,⟨Z548,(R u95 Z1475 95),Z2732,Z3903⟩,⟨Z817,Z1754,Z2977,Z817⟩,⟨(R u82 Z1107 82),Z2064,Z3339,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1366 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨Z612,Z1513,Z2783,Z3945⟩,⟨Z951,(R u34 Z1813 34),(R Z3016 u114 114),Z951⟩,⟨(R u23 Z1186 23),(R u34 Z2125 34),Z3496,(R u23 Z1186 23)⟩⟩,⟨⟨(R u1 Z426 1),Z1403,(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u109 Z654 109),Z1541,(R Z2883 u55 55),Z4050⟩,⟨(R u82 Z999 82),(R u109 Z1887 109),Z3194,(R u82 Z999 82)⟩,⟨(R Z1229 u87 87),(R (R Z2195 u47 47) u59 59),Z3575,(R Z1229 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
