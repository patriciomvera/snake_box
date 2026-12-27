import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 114912858300559) (lf 3473723) (lf 141838208024582)) (node (lf 12550627467) (lf 139103053766861) (lf 1523770) (lf 12550627467)) (node (lf 96768768688294) (lf 7584211023) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 8389615723) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624270987) (lf 133605361377491) (lf 3514795) (lf 13624270987)) (node (lf 12081004712) (lf 13208364209916567371814) (lf 1884262) (lf 12081004712)) (node (lf 32439284441139) (lf 132506990739632) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341815) (lf 139104127525053) (lf 4228341815) (lf 4228341815))) (node (node (lf 927837190347636870) (lf 52232641470535) (lf 3375473) (lf 927837190347636870)) (node (lf 11879653543) (lf 1117020816129196200) (lf 11879653543) (lf 11879653543)) (node (lf 12416622741) (lf 2007157) (lf 12416622741) (lf 12416622741)) (node (lf 118211393167559) (lf 3162371) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14429642899) (lf 52233044189259) (lf 3416479) (lf 14429642899)) (node (lf 1053944578930204810) (lf 68727060930667) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 66524279136297) (lf 1990887) (lf 66524279136297) (lf 66524279136297)) (node (lf 129206509461643) (lf 3162407) (lf 129206509461643) (lf 129206509461643)))) (node (node (node (lf 9799024774) (lf 113813011087502) (lf 3293509) (lf 9799024774)) (node (lf 120409073868939) (lf 1135028616763703500) (lf 138550948364346) (lf 120409073868939)) (node (lf 1450033) (lf 7449960495) (lf 1450033) (lf 1450033)) (node (lf 12685107381) (lf 8255332443) (lf 12685107381) (lf 12685107381))) (node (node (lf 112161729912970) (lf 1089988771796639890) (lf 3408231) (lf 112161729912970)) (node (lf 56628540153895) (lf 15503777959) (lf 2031736) (lf 56628540153895)) (node (lf 11289920815357093109778) (lf 1990771) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12617973936) (lf 139104060407996) (lf 12617973936) (lf 12617973936))) (node (node (lf 10403111059) (lf 12617996333166656897094) (lf 3359091) (lf 10403111059)) (node (lf 15637815465) (lf 59930565173291) (lf 15637815465) (lf 15637815465)) (node (lf 1499191) (lf 139104933028083) (lf 1499191) (lf 1499191)) (node (lf 1035945575462789254) (lf 3326211) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 466967) (lf 104576584825608357357961242) (lf 3441023) (lf 466967)) (node (lf 11879686315) (lf 139104396091627) (lf 11879686315) (lf 11879686315)) (node (lf 16711622837) (lf 1892535) (lf 16711622837) (lf 16711622837)) (node (lf 1053962173263995018) (lf 3457327) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 11208417415) (lf 132505178595529) (lf 3359063) (lf 11208417415)) (node (lf 10335993998) (lf 63229100089443) (lf 136353267253326) (lf 10335993998)) (node (lf 11879702701) (lf 1974385) (lf 11879702701) (lf 11879702701)) (node (lf 139100906021045) (lf 8255135803) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 43433863536647) (lf 16443416787) (lf 3309929) (lf 43433863536647)) (node (lf 10847144912192706764806) (lf 66527500755017) (lf 136354877866086) (lf 10847144912192706764806)) (node (lf 133603213598867) (lf 13651140117478999998514) (lf 133603213598867) (lf 133603213598867)) (node (lf 178126521466952) (lf 1056831) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14161240211) (lf 119311441649815) (lf 3375481) (lf 14161240211)) (node (lf 32438747488267) (lf 109412288176132714901618730) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579116744491030) (lf 139104664330421) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15638012103) (lf 3482023) (lf 15638012103) (lf 15638012103))) (node (node (lf 1269907) (lf 121510733373595) (lf 100067235512366) (lf 1269907)) (node (lf 15906250925) (lf 139104127639725) (lf 15906250925) (lf 15906250925)) (node (lf 32439015923739) (lf 13872528070710125199448) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738507) (lf 3359031) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 5033385995) (lf 63227757764691) (lf 3539287) (lf 5033385995)) (node (lf 10335993998) (lf 16242229475) (lf 128657491050586) (lf 10335993998)) (node (lf 16174686381) (lf 132507057856721) (lf 16174686381) (lf 16174686381)) (node (lf 16980091061) (lf 114852675792889672658288700) (lf 16980091061) (lf 16980091061))) (node (node (lf 11745222791) (lf 52232775721043) (lf 3457387) (lf 11745222791)) (node (lf 127005338427527) (lf 13282196226605859799080) (lf 138554572243056) (lf 127005338427527)) (node (lf 12416622771) (lf 16443662515) (lf 12416622771) (lf 12416622771)) (node (lf 14228750536) (lf 14093889000143992897598) (lf 14228750536) (lf 14228750536))) (node (node (lf 5838921751) (lf 14430036119) (lf 3539321) (lf 5838921751)) (node (lf 129205167055019) (lf 129758144512170) (lf 129205167055019) (lf 129205167055019)) (node (lf 12282290327) (lf 2040051) (lf 12282290327) (lf 12282290327)) (node (lf 120410416455883) (lf 3178789) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 14698111115) (lf 120960977551514) (lf 102266795671606) (lf 14698111115)) (node (lf 91277957943850287122169870) (lf 1135037413930401964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 94905178124557991190806554) (lf 16712114361) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906611405) (lf 3506487) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1138823) (lf 114363102478534) (lf 3522875) (lf 1138823)) (node (lf 14698111115) (lf 16980353243) (lf 126456320278586) (lf 14698111115)) (node (lf 96768768688270) (lf 7584210991) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816283967642) (lf 8389615707) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11476885643) (lf 120410953375891) (lf 3260771) (lf 11476885643)) (node (lf 1368103) (lf 13208364209916567142438) (lf 1917034) (lf 1368103)) (node (lf 63225878454323) (lf 132506990543024) (lf 63225878454323) (lf 63225878454323)) (node (lf 4228341807) (lf 139104597410012) (lf 4228341807) (lf 4228341807))) (node (node (lf 3422740499) (lf 52232641470487) (lf 3441009) (lf 3422740499)) (node (lf 12416524455) (lf 1117024664621220008) (lf 12416524455) (lf 12416524455)) (node (lf 16443187381) (lf 68727597867123) (lf 16443187381) (lf 16443187381)) (node (lf 127007486189767) (lf 3187075) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12282159239) (lf 52233044189211) (lf 3359103) (lf 12282159239)) (node (lf 1053944579064422538) (lf 62129722712141) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8120639543) (lf 1990871) (lf 8120639543) (lf 8120639543)) (node (lf 129207314768011) (lf 3359023) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 2617368583) (lf 1712209) (lf 3342661) (lf 2617368583)) (node (lf 103364428988556) (lf 6376087639) (lf 1687630) (lf 103364428988556)) (node (lf 3288719405) (lf 7449927759) (lf 3288719405) (lf 3288719405)) (node (lf 12685107373) (lf 8255332411) (lf 12685107373) (lf 12685107373))) (node (node (lf 1171471) (lf 1089990970954113170) (lf 3424615) (lf 1171471)) (node (lf 30239724199943) (lf 1044962122311188646) (lf 2064508) (lf 30239724199943)) (node (lf 102816619602099) (lf 64329148555347) (lf 102816619602099) (lf 102816619602099)) (node (lf 1540280) (lf 1056891) (lf 1540280) (lf 1540280))) (node (node (lf 12013723795) (lf 12617996333166656897046) (lf 3391859) (lf 12013723795)) (node (lf 15637881001) (lf 109412288176133265261609034) (lf 15637881001) (lf 15637881001)) (node (lf 11437260579666835947558) (lf 139104664576213) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 7047028807) (lf 3350935) (lf 7047028807) (lf 7047028807))) (node (node (lf 1269787) (lf 104576584825608357357895706) (lf 3473791) (lf 1269787)) (node (lf 12684992683) (lf 132507057873101) (lf 12684992683) (lf 12684992683)) (node (lf 16711622825) (lf 1761463) (lf 16711622825) (lf 16711622825)) (node (lf 5436448843) (lf 3506479) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 13355901063) (lf 114912791199944) (lf 3408215) (lf 13355901063)) (node (lf 1261718) (lf 194620672491619) (lf 1753174) (lf 1261718)) (node (lf 132503030849709) (lf 111225898279995991999184976) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021037) (lf 68727329235005) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11745222795) (lf 16443482325) (lf 3359083) (lf 11745222795)) (node (lf 100617059377319) (lf 66527500754985) (lf 138553901154406) (lf 100617059377319)) (node (lf 837769598330101906) (lf 13651140116928103333938) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1679561) (lf 1007711) (lf 1679561) (lf 1679561))) (node (node (lf 14161436819) (lf 14430134471) (lf 3408249) (lf 14161436819)) (node (lf 58827831894059) (lf 130307900137643) (lf 58827831894059) (lf 58827831894059)) (node (lf 101717107957911) (lf 1135043461982863540) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638077641) (lf 3514795) (lf 15638077641) (lf 15638077641))) (node (node (lf 1269899) (lf 120410684874907) (lf 1425454) (lf 1269899)) (node (lf 15906349229) (lf 139104396091597) (lf 15906349229) (lf 15906349229)) (node (lf 94905178124558541550665770) (lf 13872528070710125199416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906480331) (lf 3408183) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 9597722763) (lf 63228026216531) (lf 3391835) (lf 9597722763)) (node (lf 160532187676712) (lf 16242262243) (lf 133055537627226) (lf 160532187676712)) (node (lf 16174686377) (lf 132507057660081) (lf 16174686377) (lf 16174686377)) (node (lf 1548461) (lf 139104664527069) (lf 1548461) (lf 1548461))) (node (node (lf 13892706439) (lf 48934106587159) (lf 3506539) (lf 13892706439)) (node (lf 819750800968704134) (lf 136905372803303) (lf 138554706460786) (lf 819750800968704134)) (node (lf 12685058227) (lf 134706483716307) (lf 12685058227) (lf 12685058227)) (node (lf 1630279) (lf 8658067577) (lf 1630279) (lf 1630279))) (node (node (lf 47832446984211) (lf 66526426882133) (lf 3187075) (lf 47832446984211)) (node (lf 129204361715851) (lf 129758144315562) (lf 129204361715851) (lf 129204361715851)) (node (lf 828762948696850582) (lf 2040039) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 129207314784459) (lf 3195173) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 14698373275) (lf 120410617757850) (lf 119858981978166) (lf 14698373275)) (node (lf 91277957943850287122137102) (lf 1135039063399170220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 846779546229620890) (lf 16712016057) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1695823) (lf 3522871) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1204359) (lf 114363102478478) (lf 3350935) (lf 1204359)) (node (lf 14698373275) (lf 16980353237) (lf 128655343566906) (lf 14698373275)) (node (lf 96768768655502) (lf 7449960551) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 8389615675) (lf 1548349) (lf 1548349))) (node (node (lf 13624369291) (lf 133605361344659) (lf 3309923) (lf 13624369291)) (node (lf 30239724216359) (lf 13208364209366475784230) (lf 1966192) (lf 30239724216359)) (node (lf 32439284424723) (lf 132506722107568) (lf 32439284424723) (lf 32439284424723)) (node (lf 4228309039) (lf 139104597409980) (lf 4228309039) (lf 4228309039))) (node (node (lf 3422773267) (lf 47834326425623) (lf 3457393) (lf 3422773267)) (node (lf 15637749927) (lf 1925227) (lf 15637749927) (lf 15637749927)) (node (lf 12685058197) (lf 66528306159669) (lf 12685058197) (lf 12685058197)) (node (lf 118211393151111) (lf 3219847) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 14429642887) (lf 52232909905995) (lf 3383707) (lf 14429642887)) (node (lf 1417261) (lf 68726792478797) (lf 1417261) (lf 1417261)) (node (lf 12416639157) (lf 1990839) (lf 12416639157) (lf 12416639157)) (node (lf 981897982156300426) (lf 3408175) (lf 981897982156300426) (lf 981897982156300426)))) (node (node (node (lf 10134610055) (lf 7583965263) (lf 3457359) (lf 10134610055)) (node (lf 120956615032972) (lf 6376087631) (lf 126457662455886) (lf 120956615032972)) (node (lf 62125695688745) (lf 7449927727) (lf 62125695688745) (lf 62125695688745)) (node (lf 1548475) (lf 8255266907) (lf 1548475) (lf 1548475))) (node (node (lf 5301985295) (lf 7852433491) (lf 3457383) (lf 5301985295)) (node (lf 56628540203047) (lf 1908841) (lf 128658296356966) (lf 56628540203047)) (node (lf 133603213615283) (lf 13651140117479000129618) (lf 133603213615283) (lf 133603213615283)) (node (lf 1540272) (lf 1056879) (lf 1540272) (lf 1540272))) (node (node (lf 14161207443) (lf 12617969311018801217558) (lf 3424627) (lf 14161207443)) (node (lf 1400875) (lf 109412288176133265261609002) (lf 1400875) (lf 1400875)) (node (lf 11437260579666835947542) (lf 139104664576181) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14027399367) (lf 3416479) (lf 14027399367) (lf 14027399367))) (node (node (lf 50031738707987) (lf 104576584825607806998102042) (lf 3506559) (lf 50031738707987)) (node (lf 15906218155) (lf 132507057873069) (lf 15906218155) (lf 15906218155)) (node (lf 1116994424628740264) (lf 1117025763931635894) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7315497035) (lf 3522863) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 1812062219) (lf 131955422757064) (lf 3424599) (lf 1812062219)) (node (lf 1261710) (lf 194621209395299) (lf 1785946) (lf 1261710)) (node (lf 11879702697) (lf 111225898279995991999184944) (lf 11879702697) (lf 11879702697)) (node (lf 16980091067) (lf 114852675792889672658419804) (lf 16980091067) (lf 16980091067))) (node (node (lf 13892706443) (lf 14832803989) (lf 3391851) (lf 13892706443)) (node (lf 127004935774343) (lf 66528037642281) (lf 138554169589866) (lf 127004935774343)) (node (lf 1089973376620331187) (lf 16443662563) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1745097) (lf 909407) (lf 1745097) (lf 1745097))) (node (node (lf 116560313360530) (lf 118211661586583) (lf 3424633) (lf 116560313360530)) (node (lf 102816082665643) (lf 129207851638955) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639143) (lf 1117027414004367540) (lf 12416639143) (lf 12416639143)) (node (lf 1663051) (lf 3547567) (lf 1663051) (lf 1663051))) (node (node (lf 1532059) (lf 120960977617098) (lf 126455514972206) (lf 1532059)) (node (lf 1433647) (lf 139104396091565) (lf 1433647) (lf 1433647)) (node (lf 94905178124558541550665754) (lf 13872528070710125068344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832771277) (lf 3424567) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10403045515) (lf 133605361361107) (lf 3490139) (lf 10403045515)) (node (lf 1417385) (lf 1892455) (lf 136354072559706) (lf 1417385)) (node (lf 1080961229026328744) (lf 132506789224625) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16980091053) (lf 139104664527037) (lf 16980091053) (lf 16980091053))) (node (node (lf 113811198697607) (lf 52232775720983) (lf 3539307) (lf 113811198697607)) (node (lf 1035927981128999046) (lf 132506789404873) (lf 138555109113976) (lf 1035927981128999046)) (node (lf 16443154611) (lf 16309313747) (lf 16443154611) (lf 16443154611)) (node (lf 56630687948871) (lf 8658067569) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 47832446984199) (lf 66526426882121) (lf 3375485) (lf 47832446984199)) (node (lf 837765199746654346) (lf 129207784521898) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515577) (lf 2040023) (lf 1515577) (lf 1515577)) (node (lf 129207314800843) (lf 3309861) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 12550627475) (lf 1810525) (lf 1490998) (lf 12550627475)) (node (lf 91277957943849737030778894) (lf 7584211051) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103366643826858) (lf 1121530463204868280) (lf 103366643826858) (lf 103366643826858)) (node (lf 100949364644900102929465358) (lf 3391803) (lf 100949364644900102929465358) (lf 100949364644900102929465358))))) (node (node (node (node (lf 1204363) (lf 114363102445710) (lf 3547567) (lf 1204363)) (node (lf 120409073868947) (lf 16980353229) (lf 133053390143546) (lf 120409073868947)) (node (lf 96218677297294) (lf 7449960527) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723570860085) (lf 8255332459) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 13624500363) (lf 981902380739747986) (lf 3342691) (lf 13624500363)) (node (lf 56628003282983) (lf 15638257831) (lf 1982578) (lf 56628003282983)) (node (lf 63225878470707) (lf 1085497268139327664) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685090993) (lf 139104597278908) (lf 12685090993) (lf 12685090993))) (node (node (lf 10134659219) (lf 52232641372183) (lf 3482023) (lf 10134659219)) (node (lf 12416589993) (lf 59930565173323) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 68727597867061) (lf 16443220149) (lf 16443220149)) (node (lf 127007486173319) (lf 3293443) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 963870385950048390) (lf 104576584825608357357961290) (lf 3408255) (lf 963870385950048390)) (node (lf 7315234859) (lf 68726792478765) (lf 7315234859) (lf 7315234859)) (node (lf 12416639145) (lf 1892567) (lf 12416639145) (lf 12416639145)) (node (lf 1053955576194228362) (lf 3440943) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 11208351879) (lf 132505178595533) (lf 3490127) (lf 11208351879)) (node (lf 120958896783500) (lf 6376054863) (lf 131955220676686) (lf 120958896783500)) (node (lf 7583703087) (lf 7449731119) (lf 7583703087) (lf 7583703087)) (node (lf 16980091067) (lf 8255266875) (lf 16980091067) (lf 16980091067))) (node (node (lf 43433863536651) (lf 14832804051) (lf 3211625) (lf 43433863536651)) (node (lf 56628003266567) (lf 66528037642343) (lf 131956831289446) (lf 56628003266567)) (node (lf 102816619585683) (lf 13651140117479000129586) (lf 102816619585683) (lf 102816619585683)) (node (lf 1507504) (lf 1056863) (lf 1507504) (lf 1507504))) (node (node (lf 12013756563) (lf 12617996333166656798742) (lf 3506547) (lf 12013756563)) (node (lf 32438747504683) (lf 109412288176133265261412394) (lf 32438747504683) (lf 32438747504683)) (node (lf 11437260579666835849238) (lf 139104933028021) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564270279) (lf 3449251) (lf 14564270279) (lf 14564270279))) (node (node (lf 50031738707979) (lf 121510733439179) (lf 3539327) (lf 50031738707979)) (node (lf 12685025453) (lf 139104127639757) (lf 12685025453) (lf 12685025453)) (node (lf 1531963) (lf 2039929) (lf 1531963) (lf 1531963)) (node (lf 14027432139) (lf 3277107) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 5033287691) (lf 1728595) (lf 3490135) (lf 5033287691)) (node (lf 1228942) (lf 15705358563) (lf 126458467762266) (lf 1228942)) (node (lf 16174686383) (lf 111225898279995991998988336) (lf 16174686383) (lf 16174686383)) (node (lf 1548469) (lf 114852675792889672658419772) (lf 1548469) (lf 1548469))) (node (node (lf 113811198697611) (lf 1761367) (lf 3441003) (lf 113811198697611)) (node (lf 127005875364007) (lf 13282160193960348811304) (lf 136355548954736) (lf 127005875364007)) (node (lf 1089971177462849682) (lf 16443662547) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1745101) (lf 778303) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 14430134423) (lf 3449251) (lf 1237015)) (node (lf 129204361732267) (lf 129758144512202) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416639127) (lf 1135043461982617780) (lf 12416639127) (lf 12416639127)) (node (lf 58829979639883) (lf 3383707) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1794203) (lf 120960977617050) (lf 131953073193006) (lf 1794203)) (node (lf 91277957943850287122169894) (lf 1080994218401956012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 94905178124558541550600218) (lf 13872528070709319761976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906513101) (lf 3473719) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11476787339) (lf 120410819158163) (lf 3318163) (lf 11476787339)) (node (lf 1482925) (lf 13208364209916567371846) (lf 138553095848026) (lf 1482925)) (node (lf 1466419) (lf 132506990739664) (lf 1466419) (lf 1466419)) (node (lf 2072765) (lf 139104664395965) (lf 2072765) (lf 2072765))) (node (node (lf 13892968591) (lf 48934106488855) (lf 3285391) (lf 13892968591)) (node (lf 7046832169) (lf 132506789404841) (lf 7046832169) (lf 7046832169)) (node (lf 12685090997) (lf 1099011914909499570) (lf 12685090997) (lf 12685090997)) (node (lf 56630687883271) (lf 8658034801) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 12282159251) (lf 8120901719) (lf 3391869) (lf 12282159251)) (node (lf 1053937981860438154) (lf 1941613) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66524279136309) (lf 2039991) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410416439435) (lf 3326245) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 14698111123) (lf 139103053766869) (lf 119859250413626) (lf 14698111123)) (node (lf 97318524477583) (lf 7584211047) (lf 97318524477583) (lf 97318524477583)) (node (lf 103366643826842) (lf 8389615731) (lf 103366643826842) (lf 103366643826842)) (node (lf 100949364644900102929432590) (lf 3440955) (lf 100949364644900102929432590) (lf 100949364644900102929432590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123225fc10f08e5 0x11d2260c2ff0602 0x11da23ac4af0606 0x11d623a82ff061a) (w 0x12a223bc45707cd 0x1152261c4a1055e 0x115c22144c588ae 0x11941f144c788aa)) (q (w 0x132e15783708993 0x13361eb84630771 0x118a267c46508a1 0xf4421644d188ca) (w 0x114226ac2a509a7 0x135e1dc84d189a2 0xfc226cc45106e5 0x119422044cf899e))) (q (q (w 0x3da231c46309b7 0x132422044dd815a 0x11b623683b88993 0x11fa26fc1bb0411) (w 0x1252270c38d071e 0x22271c4930516 0x61c1cb44e58262 0xc52273c3bb068e)) (q (w 0xb841578377098e 0x4ca263c3050776 0x3b41d244e98272 0xba416b44eb81d6) (w 0x13be01f809489db 0x13c623880330011 0x103a206c4470819 0x13ce1f5840f8842)))) (q (q (q (w 0x122227ac3cf07e9 0xff227bc47f0706 0xf2c20544f988c2 0xee227dc3df0362) (w 0xf441f4446988d2 0x2401a848a89fb 0x1406147849289ff 0xfc239450389fe)) (q (w 0x22283c48b0a0b 0x133c0a745098106 0x142e254847d06ea 0x1052286c3d307f1) (w 0x1194208441588ae 0x11aa232c4510823 0xfa61dc83e9088e 0xf541f6450f81f6))) (q (q (w 0x144608881ac87db 0xa040dc4513833a 0x145e01a80948a2b 0xf7a28cc1110141) (w 0x2521e5c09b0796 0x3a40be43df8066 0x5fa28dc18b0352 0x1f4004451d831e)) (q (w 0x118420d451f8102 0xf3c21582a28837 0x148e1dd84a88a43 0xfd2292c3bf0951) (w 0x4640d6447788ee 0x12141c884988a4f 0x77c13a448589c2 0x14a610d849689c3))))) (q (q (q (q (w 0xb02295c2af0545 0x14b6191832103a6 0x1112292c5250949 0xc24251444587a2) (w 0x852298c4730a5f 0x2210ac1b5036e 0x20c10385338026 0x25402484e30916)) (q (w 0x31c0d64535812e 0x14de0a1837902da 0x129c22a834306e9 0x12842218361079e) (w 0xed41d784c7062e 0x130c189444385c2 0xf5c253844106c2 0x53c28583f10686))) (q (q (w 0x28c0aa847d00b2 0x97c2218109020a 0x5741db83b5075e 0x122c01f82e10952) (w 0x97c2544443851e 0x131e0e3820688ab 0x8dc221820b0a69 0x110e147848b007e)) (q (w 0x414083811301c1 0x20c04280670022 0x25c04a81570092 0x138c01f8443094a) (w 0x12ac147848b046e 0x27c0b644438946 0x1dc04a4535813a 0x8dc29dc4e30a73)))) (q (q (q (w 0xcfc1a0850a8a7b 0xd842508297015a 0x142e23e83b7075e 0x49c0c2817f0901) (w 0xfc422f814d0732 0x114422983d7079a 0x142c253834306ea 0x11f413b825f04fa)) (q (w 0x15c0ab804d0096 0x5741db83b3075e 0x8dc271807f0952 0x75410b827a82af) (w 0x1fc0ab80928a17 0x11cc29e803b0a06 0x138c24584ab0886 0x11320abc237051e))) (q (q (w 0x3b417c444388ae 0xc94190810103ee 0x28c05684a508e6 0xdcc0a582ad0986) (w 0xf5c1e6845107e6 0xebc19784490896 0x128414883b70766 0x12a425583430946)) (q (w 0x8240f781e88a7b 0x45c239453f840e 0x130c05684a50a83 0x11441f983730296) (w 0x112422583d7079a 0xecc1d7832f0a7a 0x128c2508291076e 0x150e25484ab0686)))))) (q (q (q (q (q (w 0xb3418a84db0865 0x45c25282e10986 0x5f4066802301be 0xebc08481a702fe) (w 0x136e25183b50766 0xb842a2c3210949 0x7d417c454785be 0x129413a83250642)) (q (w 0x99410b84c3092a 0xb2c196837303aa 0xf34219844908a6 0xe5c22e845f07ae) (w 0x4fc0b680cb0a8e 0x14d426d81ad030a 0xa441da83b3075e 0x12ac1a184a30942))) (q (q (w 0x49c240811f0952 0x129c0ae83670a86 0x124c1b5847d06c6 0xb7c190415782ae) (w 0xc840fb82f883eb 0x10ce0658265864a 0x9dc13d81f103cd 0x11ec056849683cf)) (q (w 0x112c23083f288a7 0x11ee228837688bf 0x125e03280610011 0x25402480650a11) (w 0x4fc0bf44db812e 0xd7424945098272 0x55c1ae853a8a87 0x3f423b814a8a8f)))) (q (q (q (w 0xed409380d30a93 0x904152454b876e 0xf44225842d0666 0xf461f983f7079a) (w 0xedc1da83b30296 0x153607580de885b 0x47c2a7c17f0306 0x1fc2a58481085a)) (q (w 0x2b401a803b0012 0x1284253848b0522 0x3d42a184a308fa 0x138c2a3802b0a0e) (w 0xd6c1ac835d0a02 0x55e0ae815706be 0x122c04280350a9d 0x150e11b828f09c6))) (q (q (w 0xd401d851f0a9d 0x60c00f854c8a8f 0xa3424a454d82fe 0x151c042854f8916) (w 0x116c1e045518a9a 0x154e04d800107b2 0x129c2a585510901 0x128c08f80f50056)) (q (w 0xdd411e814e8aab 0xf5c1e7845107ea 0xcfc1f183e70682 0x24069822501fa) (w 0xa5c01a803b0902 0x124c254848b0aa2 0xd6428084e30946 0xebc08f855506c6))))) (q (q (q (q (w 0xa7401583b7076a 0x10b4249455581ea 0xa7429e829106ba 0xec27f442d8946) (w 0x122c2a881310a7b 0x129c098c3630a02 0x128c0698481085a 0x3ec08480fd01ea)) (q (w 0x52c1fa83cf07ce 0xed41db802b0aaa 0x1546230844a885b 0x2403f822303cd) (w 0x14040198039092a 0x141c23981fb051a 0x532146c42d0447 0xedc1d9832f08be))) (q (q (w 0xa340568222885b 0xdd411e814c851b 0xf5c1e6845107e6 0xedc1d784490896) (w 0x53426783748aab 0x155419882430472 0x8e61db83b3075e 0x155609385430901)) (q (w 0xfc11c8557823e 0x124c254848b0686 0xd9c1ad84a70a02 0xa3425584a106c2) (w 0x156602f8092851b 0xd401d800900fe 0xdac28084e30916 0x151a146c28d08fa)))) (q (q (q (w 0x15641b6412f825e 0xec004807f0652 0x138c280848b006a 0x11f22a3c36f053a) (w 0x151c253836502c6 0xcbc22f81508a8f 0x124a22fc3b70766 0x140428380f50aae)) (q (w 0xd64253835f08fa 0xf3421482a48aaf 0xcbc22f844b048e 0x129c05682910aae) (w 0x12a41af835908fa 0x128c1da83b30a8e 0x117e28085070926 0xa9422584610851))) (q (q (w 0xecc12182470666 0xf440a84243876a 0x11f405682438486 0xd0c254835f0aae) (w 0xedc1da83b30522 0x140428384930946 0xf460b184a8848f 0xd941ac854788fa)) (q (w 0x129c123845e8ab7 0xd6c2a342478ab6 0x91e12384a106d2 0x151a22fc3e501f9) (w 0x12ac123836b06ba 0xf040004247851a 0x7340e4428d8786 0x19c104820506d2))))))) (q (q (q (q (q (q (w 0xf06001800703be 0x18e031805f0011 0x2621e1c4f90851 0x4c10343c18782) (w 0xf0604183c08ab7 0xdda2aec3430661 0x14e2267c14f099e 0x1586271855f848e)) (q (w 0xf92070c0e901c1 0x15961fe856388c2 0x38608380e10209 0x5d22b3c1850355) (w 0xffc2b3839904c6 0x11341eb83cf08ba 0xebc093832f0892 0x4da131c3b70766))) (q (q (w 0x6040c180610276 0xb4403a80cd0132 0x12041da83b304c2 0xd74254834304c6) (w 0xd9c25084a30522 0x11f41b184a7092a 0x157c255815706d6 0x10b2130c2470ac2)) (q (w 0xd7404c805707a2 0xd8c253836b08fa 0x81c10781e88733 0x147c04081c50412) (w 0xe5417084a50732 0xf3c22e843704c2 0xcbc224844d07ae 0x98c24083b3075e)))) (q (q (q (w 0xa441ae84a90686 0x12541b384a10946 0xdac23e8363094e 0x157c255854f02ae) (w 0x14fa130c2470ac2 0x71628f8081038a 0x18410480270011 0x2640c1825900ca)) (q (w 0x1204130811f038a 0x1254148834304c6 0x11f425484a1094e 0x157c255854f0946) (w 0xd741b5824702ae 0x55e2b0836306ce 0x5e20e2c2110371 0x91e1db83b3024e))) (q (q (w 0x100a130c0ad01f9 0x15c04c426387aa 0x81401d8502872b 0x7e417d81b90422) (w 0x87419e82d701da 0x77413d8279044a 0x2b4152421d82ae 0xf5601d80968733)) (q (w 0x47c09381830901 0x13fc0f082088807 0x9640328061092e 0x9416e444983f6) (w 0x1c400444ff8046 0x55c22480968a7f 0x14fc01d84e30a9e 0xa64224809309fe))))) (q (q (q (q (w 0x138c2a7836706c6 0x77410444ff82ae 0x158603b84fe8abf 0x129c1b5840308f9) (w 0x74c109440386c6 0x24a2b3c3210646 0x15ae2b08569892e 0x15ac00f802105b9)) (q (w 0x55c1b383630532 0x15b602680928ad7 0x774281856f84f6 0x15ac280848b0076) (w 0x15ae2b084ff02ae 0x1404114821d0915 0x15ac04c8257009a 0x158413d8279045e))) (q (q (w 0xcf4114421d89fe 0x87412b804d05ba 0x55c13d8279045e 0x15842b5809909fe) (w 0xcf6280848a843b 0x8740f181dd092e 0x13fc2b0856b0132 0x774245415782ae)) (q (w 0x120210ec50109c6 0x13fe08f81270a3a 0x1294280c2e905b1 0x3ec07e84bf019a) (w 0x52c1fa83cf07ce 0xedc1da8473015a 0x78c2b4456182ae 0x112404941e3843a)))) (q (q (q (w 0x78e0f1854f043a 0x49c240456980ee 0xfc01d85610a3e 0x11f414c80970056) (w 0x129c1b384a106d6 0x78c012849706c6 0x58c2b4854f043a 0xd741b5847d0952)) (q (w 0xba41d141e3843a 0x11f41af84a8843b 0x37401c80088ac3 0x125c049808500fe) (w 0xb5c17884db003e 0xd8c1b3829905ba 0xd6c1ac82988ad3 0xd941b482988ad7))) (q (q (w 0xfc28f80dc8ae3 0x24c04b80230076 0xbc416e854f0892 0xd9c1b1829905ae) (w 0x11260ab81e309c6 0x98228ac27f0a29 0xcf2130c3b7076a 0x14cc10485738ad2)) (q (w 0x25404b808300fe 0x14ce22481e302ae 0x11240f1857302ad 0x140c03f856e8ae7) (w 0x55c2b9803b0ad2 0x78e299844903c6 0x112604f835509d5 0x4da281c5630895)))))) (q (q (q (q (q (w 0x15340c085338322 0x70428a84e08ad3 0x94e0ef820904a6 0x10e2270c0d30901) (w 0xb442008439888e 0xea40a383a2888f 0x15ce06081028adf 0x41c06080110179)) (q (w 0x8c08345758206 0x25a070c0e10aef 0x51c1aa457984b2 0x7cc2bdc3a90746) (w 0x55c0f481b703e2 0x1dc1b1835d03c6 0xdac23e457d804a 0x120429981828aff))) (q (q (w 0xb4416f80d3074a 0xd041e684350596 0xa440a6842d07e6 0x129c20183d108e6) (w 0x9c2ba84a30942 0xedc1da83b30012 0xd741b581e302ae 0x15c0ea836306ce)) (q (w 0x15fc04c806500c2 0x118421a41838afa 0xe92216c3f30807 0x136c2a744618682) (w 0x60e2bc81830412 0x136e1b08297067d 0x14ea18dc31b05ed 0x115c21b41838306)))) (q (q (q (w 0x98c0b94533889a 0x15e615e831e8a77 0xaaa264c4c901f1 0x158c21a457d8146) (w 0xecc16880f90ac7 0x24a2bfc3b7076a 0x18400284810a3e 0xdac2b445818926)) (q (w 0x7ec29e456986c6 0x2142b4453d8a9e 0x78c0ab853d0902 0x184049454f8306) (w 0x124c07a854f0ad3 0x3d42c0854e8b07 0x1f424045818926 0x33406985808b0b))) (q (q (w 0x124a2c0c1e30946 0x91c25345878ad2 0x9841f283cd07fa 0x161c03584a108fa) (w 0xd9c1b581830056 0x161e2c0849306c6 0x160e2c385850b05 0x11242c2c2330751)) (q (w 0x37c07584eb01da 0x78c0ab80070b06 0x3d4249836306ba 0x153404f81368893) (w 0x7c07180df010a 0x1282071c36306d6 0xff41e683e504c2 0x24a123c4a7048e))))) (q (q (q (q (w 0x24032824700d6 0x11f41b183670056 0x14f4071854f06d6 0x38e07a81e30306) (w 0x8413d82570125 0x14f40718183003a 0x124c0c185810892 0x38e0c181e30446)) (q (w 0x8f426d834106e9 0xfd40a5814f023e 0xf9c1eb83cf08a2 0x1204069826107c6) (w 0x12a41e88131044a 0xac1db83af06da 0x2407a81e30946 0x138c19e80350076))) (q (q (w 0x141c0568149053a 0x38c1478183046e 0x129c14882428263 0x2b409883590aae) (w 0x141c1db83b50766 0x128c1478183046e 0xa7a098c1e301c6 0xf341928429055a)) (q (w 0x4240878435094a 0x754100857f05a2 0xecc10b824104f6 0x138c03f802b076a) (w 0x34c1b284a70522 0x4c423e812f0902 0xd401d800901ea 0x141c0f184a3067a)))) (q (q (q (w 0x38c1478183046e 0x6a40b3852c8403 0x43c0c282df094a 0x3e40b982cd0212) (w 0xf3c1f283ff086e 0xccc225844d079a 0xac1db83b50766 0xa442b0836f053a)) (q (w 0x12040698365094e 0x3d4098847d025e 0xcf401a803b0012 0x8dc28381e30946) (w 0x804071828f0306 0x88e17a80a08403 0x12940b381650a5a 0x28c084810f02b6))) (q (q (w 0xedc1da80fd01f2 0xdbc14e802b02ae 0x120406980630ac2 0x3d4098847d025e) (w 0xcf401a803b0012 0x8dc28381e30946 0x47c071828f0306 0xa0c13c42018402)) (q (w 0xf3421a82d103aa 0xa44069820107ca 0xd9409784a70902 0xed41d9813108fa) (w 0x3d40f184a302ae 0x2403f828f0a0e 0x60c19e80350076 0x4be071823709c6)))))))) (q (q (q (q (q (q (q (w 0x85c02985550665 0xecc16881d504f6 0x3d40f184a3076a 0x2403f828f0a0e) (w 0x60c19e80350076 0xda423e823709c6 0x4bc2508361094e 0x4c6225843501c6)) (q (w 0x78c2a1804b0125 0x1fc147850701ea 0xcf401a803b0012 0x38c11b84e30306) (w 0xab40e182aa8403 0x8f41d383770a2a 0x5340518341030a 0x49c2a5823902e6))) (q (q (w 0x11441fa82010902 0xf8c1f383d7079e 0x55c1db83b3075e 0x128c14785070056) (w 0x78c1b0829b094e 0xcf41ad83d10952 0x11f411b84e30306 0x38c09784a106d2)) (q (w 0x9340e582b6844b 0x10bc228841706ee 0xfe41e283d707a6 0x26c0a683db07e2) (w 0xd14195825f00b2 0x42c08784ff0472 0x89407e80f9014a 0xedc1da83af0262)))) (q (q (q (w 0xa3c283802b02ae 0xf442548361094e 0xec004807f06b6 0x138c0c1833d006a) (w 0x12841b4847d046e 0x42e1fe80e3025e 0x128c06982010901 0x60c147850703c6)) (q (w 0x1640a6413181c6 0xfcc1008481024e 0xf44098810b079a 0xd841ad847d094e) (w 0x38c09784a106d2 0x77413d40e3876e 0x4be110827a8217 0x10aa098c2e1062d))) (q (q (w 0x704101415788ae 0xc8c06482c08307 0x13c04941dd863e 0x806012809483c7) (w 0x8860d7813f0359 0x13a4099813b0355 0x4840928552844b 0xe7c0a38356846f)) (q (w 0x6ac063816c8473 0x12404b423d835a 0x90e27d809a8483 0x91e1dc84d106e9) (w 0x106c233424d8686 0xd8c1b3829884af 0xa7e0fc82f884c3 0x41a15bc11b0641))))) (q (q (q (q (w 0xbbc16b42f98ae6 0xcae286841685df 0x67c0d5433d829a 0xe7e0b381ae86af) (w 0x119c1dc43af8236 0xed620581b08767 0x105a1dbc0350131 0x98c23743c58842)) (q (w 0xf3e1dc8179079b 0x11bc1e8c40707f5 0x58c1e9c3b9029a 0x5740d743d780b2) (w 0xf8e06581ae87b7 0xee21f8c11b0359 0x15c04b43f588c6 0x6c620481b087f3))) (q (q (w 0x9ea1fdc4210839 0xf341dc40898112 0xb5c01381e4879b 0xf340ba41e585b2) (w 0xee412b826882eb 0x9a6156832084af 0x8e21e6c4650491 0xefc26542398466)) (q (w 0x101e1c284e687fb 0x21e0c0350781 0xf2400043c7878e 0xf261ec809a8003) (w 0xee204dc3dd0135 0x11ac1dc43d988de 0xf7622d83e08773 0xf1a1f0c43f0845)))) (q (q (q (w 0x107c0d843c7883e 0x620280008363 0x6c20fbc1f70635 0x80a18dc25d04b6) (w 0xf341fe44058376 0x54e0a984e8879b 0x90e15882b30485 0xc5a158c02301bd)) (q (w 0x1194125431787ea 0x840f4440986ea 0x152205c2070406 0x2340478047028a) (w 0xb8418b40478126 0x51602c8408811b 0x28218bc15d0355 0xf6a204c16902d6))) (q (q (w 0x5740d443db8212 0x3c00444178212 0x5160b18144883b 0x6b20d8c1b10861) (w 0xc4a20fc1190316 0x51c1d443f587ea 0x108e0f882d68843 0xa1614282870371)) (q (w 0xa1e19181d30641 0x14613c80510451 0x10ae0bf80e90561 0x7d2217c38b0999) (w 0x14413a41f58212 0x76e0ed82ee80a3 0x5f40c0804f026d 0x11a4221832c85df)))))) (q (q (q (q (q (w 0x10c617a83a4865b 0x101221ac18b0351 0x764028443783aa 0x76617883a480a3) (w 0x14221fc02b09bd 0x83c0e24051836e 0x60e1088182838b 0x4ca100c2010411)) (q (w 0xafc15b41338276 0x87e10f82768893 0x112e0db82f30af5 0xbda060c0c10175) (w 0x86c125444d836e 0x116e02c814e88af 0xe92231c34d074d 0x103c21d4465869a))) (q (q (w 0x11ae131817688cf 0x6aa237c3d1029d 0x3c41d244cb8286 0x136e00e853e89a3) (w 0x4c226fc00d0125 0x1cc29f413185fa 0x1ee03d818089c7 0x30600780ff0181)) (q (w 0x822153c2a70201 0x2f40834037806e 0xfc10342f985f2 0xa5c19f836c89cf) (w 0x4b6096817c89f7 0x19a27fc1970355 0x5f212cc01304b2 0x22283c181009e)))) (q (q (q (w 0x14b2286c04b001a 0x132229ec09d0226 0x84a098c13101a6 0xd410044c983de) (w 0x2403280968403 0x150e2b281728a7f 0x29e05780a70aa5 0xcc2057c1270661)) (q (w 0xfb407b43318aa2 0x1536093814a8a97 0x10a22a7c1190869 0x142c19944298806) (w 0x142e201855105a2 0x9e22a1c54301f9 0x2260448229045e 0x19e001800700cd))) (q (q (w 0x1282114c22f0451 0x61c0b94553815a 0x131a090c1a10242 0x73c0e441878076) (w 0xb640f982dc8393 0x154e2a9847c839f 0x146229dc53b07b1 0x7420e4555822a)) (q (w 0x60428381030202 0x14e029827a803b 0xbba20ec13f02f9 0x8bc11345078326) (w 0x15962c283548aaf 0xd4a20ec1390839 0x147c24043538aca 0x136e26d80928a3f))))) (q (q (q (q (w 0x25c04a806509c5 0x15ce17483208acb 0xe4278806109b5 0xdac0d184710aca) (w 0x30c05e40618342 0x11c608181010072 0x1202038c0710ad1 0x1f42b4406180c2)) (q (w 0x11cc0d2847c80fb 0x25400f818089b7 0x1d404944f18102 0x1822b2c06100ca) (w 0x25400f8181031a 0x1f42b280090102 0x1d4284406180c2 0x254286817a80fb))) (q (q (w 0x31c05080e900ea 0x14340bf4081835a 0x19c040417b812a 0x24c0c6807d00c2) (w 0x13c40bd406180ea 0x1840c681aa80fb 0x2060c481aa80c3 0x3640bdc1f905ed)) (q (w 0x107406cc3a7074a 0xd8427d41f98286 0x1c2b681e685ef 0x13c60b581ae83cf) (w 0x5ee1d2817b074d 0x7e60c481f90355 0x412286c0b90209 0x84a2b2c00d0022)))) (q (q (q (w 0xabc18a41b7836e 0x15b60c781a88ad3 0x108617484210439 0xc82142c2850751) (w 0xba41d242bb8576 0xef417083f48af7 0x15fe06982cc87eb 0xee22c0c4f301f5)) (q (w 0x97c0a24583870a 0x148e29184aa828b 0xe1c14884d50771 0xb0e0e982c289ab) (w 0x124a1cfc115073d 0x6740d4458588aa 0x31408245878222 0xbfc26b40c58192))) (q (q (w 0x46405044d787fa 0x3c40fb45898236 0x4861c2812083ef 0x15fa145c28b08ad) (w 0x27c0fc4457871e 0x79e03f81e683f3 0x93226bc3bf09ad 0xbf41fa424d8776)) (q (w 0x135618284d487eb 0x115a098c3090261 0xdfc12644578612 0xfd61c083f4849b) (w 0x7a2098c3bd0261 0x11f2012c02504e2 0xa4415041a18342 0x94e12983c08aff))))))) (q (q (q (q (q (q (w 0x2821e0c2210141 0x16360b3858b82ca 0xc922c7c1bd0545 0x68c23945918416) (w 0x2dc059852c8b27 0x6b4075858c8167 0x2de0d08101035e 0x68405b8155035d)) (q (w 0x37205bc1a308e6 0x9e16c82d7004e 0x25a06ec1a70749 0x834245406380c6) (w 0x2540ac857682ab 0x164c0d08033012e 0x13c0b2815a82b3 0x2402f85590142))) (q (q (w 0x684031803901fe 0x164c08a811102b2 0x6640d5405f816e 0xb640e782fa80c7) (w 0x12541458492816f 0x5940d540ff894e 0x62c0c480a082b3 0x5660c4815882b7)) (q (w 0x10c20d0c2f50751 0x5f20d1c2f506a6 0x4ac05041a7819a 0x5ac08a81a88257) (w 0x21c029817e8517 0x21e1a983a480a7 0x5ec043844d06a9 0xb64078808685b3)))) (q (q (q (w 0x97c02c84ce85b3 0x49c0a642fb82c6 0xc3418484ac829b 0x115c299832e86ab) (w 0x10c6093838b0522 0x1136197850301ed 0xa940a882450665 0x6640ce80a0895b)) (q (w 0x122c0eb8494899f 0x17c0d284788a07 0x14ce08d84f088f3 0xd5c0b581690445) (w 0x5ac06e832082d7 0x3761ab837b06f2 0x2b422b842d0295 0x5ae09381a50522))) (q (q (w 0x6c2111c18f02f9 0x2fc15c81ed045a 0xb44199832f0396 0x5ac07b82a1054a) (w 0xc341c3829101a6 0xfdc21c84d309fa 0x49c0a583f30aa2 0x149a05fc1a5015a)) (q (w 0x17c2a641b1833a 0x2b407b84770397 0x120425184a101a6 0xd5423c84a708fa) (w 0x3e427981fc83db 0xae62a583d8845b 0xd5602f83bd0b05 0x5420bac05f02e9))))) (q (q (q (q (w 0x86c0574125824a 0x6f418581fe815f 0x1f603e809287e7 0x3dc07c800b0161) (w 0x5840af83ca8017 0xf241ee800a8163 0xe0417e808c8017 0x3de05883b4811b)) (q (w 0x4020afc46b07b1 0xa1c28a43b58146 0xf7606683b48797 0x91e0718585048d) (w 0x8da1fbc1690355 0x33c06880ab014a 0x33e0b1814e814b 0x17c18480d30a75))) (q (q (w 0x11ae0ae8356885b 0x2a23bc2e90645 0x34c0b9400b81a6 0x2ce059810088f3) (w 0x12661c083830931 0x143229dc37f0935 0xe0c29d450d807a 0xe660de83988707)) (q (w 0xaee07980ef0575 0x122a29dc03d020d 0xe2425d454b861e 0x12321c1c383093e) (w 0x128a2a6c30f061a 0xef425245778702 0x64c0c880a08b07 0xc34056850e8323)))) (q (q (q (w 0x2b40de84d48a1f 0x64e0c981a08b1b 0x686056858107e5 0x2822c0c385093d) (w 0xe442c0413d827a 0x164e09381748b03 0x12d22c7c0ad0b1d 0x126624c849f071a)) (q (w 0x12d6093821b0665 0x1b6036806f078d 0x324037c0e90141 0x1656056857e8193) (w 0x2820d1c19d0345 0x46c26745978332 0xe3c1c084888b33 0x150e06985428b37))) (q (q (w 0x13da2c9c38b0b25 0xe1425d44f78b02 0xdfc24344bb8716 0x121a244c4bb0912) (w 0x126a243c3890722 0x121e243847f0716 0x15224dc2e90891 0x156045808f046a)) (q (w 0x9a047c09f0345 0x133423d41a385d2 0x11ee268817a846b 0x8d20ecc19d03b1) (w 0xd4c0ec44bb855e 0x992268c19d05e2 0x160604e811b057e 0x135a28bc0730a2d)))))) (q (q (q (q (q (w 0x66c293459d8686 0x960f880248b3f 0x5e20bbc05f02ed 0x17c0b9417980be) (w 0x7c614783f282e7 0x1342047c0dd011d 0x17c21743f3813e 0x13461df8568885f)) (q (w 0x11e21ccc30b0731 0x17c0984479871e 0xd601a82528263 0x10b2057c389015d) (w 0x6942874253871e 0x143e185858e885b 0xf3a25ac3890969 0xc3c11643cf80be))) (q (q (w 0x57e02f815e845b 0x150a147c28f0b19 0xc2c0d045438612 0x53602f814c8343) (w 0x11e2268c2ff09a1 0xef4046447980be 0xa3e0d2828e811b 0x6822a1c38f0a85)) (q (w 0x8404441a1834a 0x6de0da81b68113 0x156400680890011 0x22604280950126) (w 0x37a2acc0ed0141 0x59403140df81d2 0x59617084a280c7 0xb9c10c81230485)))) (q (q (q (w 0x115c196832f05ca 0xee421c83430522 0x8661bf84690886 0x15c04983d50a3d) (w 0x6f4208848b01fe 0x86c1fe83cd08a2 0x16142538493092a 0x1294254816f0112)) (q (w 0x17c2c284d68113 0xd0c1bf80890902 0x129425484a70956 0x2241b484a08113) (w 0x107c0ac80a08113 0xb7c01340ff875e 0x128c0c280ef072e 0x57410c81ab035e))) (q (q (w 0x3d42c2824706e2 0x12ac1a1837f0926 0x1174228805f0952 0x1204250830d085e) (w 0xda4253829901fe 0xd5c044c35f0112 0x1564095822281ff 0x4ae04382d905e2)) (q (w 0x13f415a82af0015 0xee411a84a3068a 0xe2c07283f3048e 0x2842c2830300be) (w 0x12a425384a50902 0x59c0d681090256 0x18c0a480ff02ba 0x2e044819f0112))))) (q (q (q (q (w 0x18c1d781b10141 0xd7c044800b01ff 0x22610681308017 0x1282005c3650015) (w 0x12ac25384a50b3a 0x12bc185848e8257 0x17c24041318982 0x4542c581aa82b3)) (q (w 0x6c608a815b0222 0x6bc0c581670141 0x11cc0d88221035a 0x56409541678016) (w 0xda42c284a90912 0x45c1e0412b82ce 0x2ca0acc3af08e6 0x6b423980f301d6))) (q (q (w 0x2c09581590232 0x4ae17f84ba8167 0x2ca0acc19b0a21 0x12fc25240b386ca) (w 0x226087808882cf 0x2a059c36b0165 0x129a005c47306d6 0x2820cdc4810716)) (q (w 0x2cc2898063073e 0xe3c251400b8016 0x1d403e40638902 0x6cc0f981dc80fb) (w 0x14f2059c40b0406 0x3ac0d141b185da 0xe841e541dd8a02 0x29e09180a683e7)))) (q (q (q (w 0x87a041c083076d 0x5740a6412380fe 0xb4044420d80ae 0x8661ac82ee8113) (w 0x79210fc06507a9 0xeec25c424385d2 0xef425b4247877e 0x65c1fb42b58776)) (q (w 0x6cc0da828885b3 0x2b41f480fc8367 0xf8c190428981c6 0xb9616c80a085c3) (w 0x53a173c5330b3e 0x54a0b0c1610152 0x91c25e41538096 0x5960b284a4848f))) (q (q (w 0x128a176c11509e1 0xa1a17fc48b060e 0x464193430785d2 0xcb608b81ac864f) (w 0x91a193c2f5064d 0x5742a74247856a 0x1f60c6807c856b 0x12aa0b2c1650955)) (q (w 0x38c12b43458b06 0x926071824884af 0x99a135c0e304d5 0x38c127426781c6) (w 0x92e071824a849f 0x7f2136c0e304d9 0x38c0ff41fd81c6 0x936071824c83ff))))))))) (q (q (q (q (q (q (q (q (w 0xf5a1b5c0e307a5 0x38c266437181c6 0xe5e07183d88717 0xeca1cfc0e308d1) (w 0x38c23643af81c6 0xede07183b88767 0xf3a0a2c0e30289 0x38c1fa43b981c6)) (q (w 0xef607184d48777 0x8b21dfc0e309ad 0x38c0ba422d81c6 0xd56071835482eb) (w 0x232129c0e304a5 0x38c15c408d81c6 0xf06071842c8573 0x57a0d0c0e30341))) (q (q (w 0x38c2c9415f81c6 0x4ae071812a8797 0x2a11ac0e30469 0xf14127400b81c6) (w 0xec419e824a81c7 0xf162378418867b 0xc82007c00f0179 0x2f61bd82ef0ab2)) (q (w 0xdee1d683ab0a15 0xee21e6c35f0015 0x86c12b43cf81a6 0x4fc1d342578712) (w 0xe2614884a6827f 0xf1602c83c50495 0xeac05681270899 0x3f21e9c3b1075a)))) (q (q (q (w 0x15c417b43d789e6 0x49c19e42f7867e 0xf660938150867b 0x660228019014d) (w 0x48a022c1bb0af9 0xa12053c1b90a2a 0x7bc0f2412385d2 0xcc41d741e585ae)) (q (w 0xcc615f832485af 0xeda1f4c18d0301 0x3c08043f58872 0x2e429d400f8206) (w 0x27c1a7817a8207 0xd3e1c584d882f7 0x30615580c1040d 0xac60bf82b102f9))) (q (q (w 0x4a414a83e107dd 0x52c0a782a10086 0xc241c54129815a 0xd1c09443e18702) (w 0x131427a815706e6 0x69c1444129861a 0x4a40a58381023e 0x2b4186816f09ea)) (q (w 0x69e18684dc8253 0x6ac037c0c700dd 0xa6c1554347835a 0x31416143ef86c2) (w 0x3161ad82ab063a 0xfc17c82a9020d 0x6f407183b28553 0x63c0d640e38616))))) (q (q (q (q (w 0xc2e1fa82d08587 0xcdc0bf823904ed 0xa7a11cc3590672 0x5fa13bc0f30742) (w 0x97407b429f810a 0xd041df837304b6 0xb3c0b282e3074a 0xe2c1db84510872)) (q (w 0x14b425285250986 0x33407580e901da 0xd6425480e5013a 0xd8c249836508fa) (w 0x17c1b084a1060a 0x59207bc4a3071e 0x130c268837308c2 0x12841ac84a9094a))) (q (q (w 0x2b415c425b86c2 0x96c29e847301a6 0x151c23e810901e2 0x1144220835906ca) (w 0x1284182838f0716 0x96e02f84a306c2 0x3c23980ad08b5 0x2741cb83d104b6)) (q (w 0x75407b805f08fa 0xc14240838f0a8e 0x124c25183610942 0x96e1ac836506c6) (w 0x149417a81190a59 0xd841ac809d0a46 0x43400a823684bb 0x14ac15c815f037e)))) (q (q (q (w 0x34c056828904a6 0x3c2968473094a 0x55c0c280ef01e6 0xe3c07b839f04b6) (w 0x39404e848100be 0x11f41ac84a903aa 0xc141b1849306ca 0x97425183610942)) (q (w 0xa9c2a2401580fa 0x436251853105fa 0x11cc069844708f1 0xd7c2b0800f024e) (w 0xa44182838706de 0xed423941bf8942 0xc2c0ab80d30542 0x129429284c3073e))) (q (q (w 0xc1414881bf0a5a 0x6fe02f83870942 0x49c02f838706e1 0x8dc0ce8522846f) (w 0x434254849308fa 0x6fc1ad836706d2 0x3cc075818b0902 0x128c04e818501de)) (q (w 0x96e00a84a703aa 0xa9e291808f0a49 0xbba171c25b0359 0x44c239431d8016) (w 0xc2c16580d302ca 0x17c1d784030946 0xdac11d855c8597 0x151c093823b849a)))))) (q (q (q (q (q (w 0xd9c1b4849308fa 0x154416582910942 0x17c1c381d5075e 0xe94255831d0902) (w 0x12a425380f106a6 0x96c17180e9054e 0x93604f84a3002a 0x14c417e81130949)) (q (w 0x44417141138946 0xb442b181a68597 0x17c165847301a6 0x86425084810522) (w 0xdbc1af835b0ac2 0x4240748113049a 0x129c1c3825b05c6 0x128c04f81d5002a))) (q (q (w 0x15441a1832e802b 0xa9c04383af0956 0x5241af811f0ac2 0xca404f82ef02fa) (w 0x115c08c8164849b 0xd4c1d783a50806 0x934240809f054e 0xca407780f101d2)) (q (w 0x12b212dc4a30226 0xf9c2a884f502ae 0x49c0d380ad07ca 0xd742b084a10926) (w 0x34c12d836f06b6 0x424251824d0902 0x44c07480f101de 0x6ec104848a849b)))) (q (q (q (w 0x134c01582a50732 0x124c1db83c1015a 0xd8c12e84a108fa 0x934253836106ca) (w 0x9360898109002a 0x96e1d883cd09b5 0xda41b283890941 0x151c11d84aa8597)) (q (w 0x12a41a98493074a 0x12041ad8367024e 0xca414882ef0942 0x1544165847d013e) (w 0x464252423b875e 0x12840d382c909a2 0x129c1ac83610952 0xedc22284fd0476))) (q (q (w 0x3a407880ef0212 0x934165847d0226 0x44e251847304b6 0x129c1ad82910941) (w 0x934089825d054e 0x44e12d84730946 0x12ac0be83390749 0xe1c1c08481094e)) (q (w 0x444089423b871e 0x3bc07880e90476 0x44e0d680f18946 0x434249823708f9) (w 0x436251836706d2 0x34c129801902ed 0xa84051810108e6 0xedc26184f909a6))))) (q (q (q (q (w 0xc1414884a5075e 0x434250852d037e 0x39404e84a9054e 0x17c19480f10946) (w 0x44c07580f3030a 0xd1413485948033 0x11e4200819d09a6 0x49c239853104a6)) (q (w 0xd6c2b0800f0942 0x3ac00c836f06be 0x274089818501e6 0xd1200cc0f10946) (w 0x2f41bc80ed074a 0x27c0c584350432 0x122a05ec35f013a 0xa3c14483bd087e))) (q (q (w 0x354239825b015a 0xbba080c305019a 0x2f4080810d8316 0xd742b084a10926) (w 0x27c1b7835f06b6 0x3cc2a240bd8652 0x165417782ad055e 0xc14194809f0292)) (q (w 0x404005847c8203 0x11cc12d83b709a6 0x120405e82a70952 0xca400a80f10032) (w 0x2e25184a1060a 0x1204005818b0039 0x432005c0f10032 0xca404f800b06d2)))) (q (q (q (w 0x5fa005c0190902 0x86c2ae811f00ea 0x762a884ab092a 0x740298137053d) (w 0xebc1b383690926 0x96c2548329010e 0x594166401d8a62 0x74250852d0522)) (q (w 0x14c412d83af0806 0x3ac07680d5010e 0x2f4153800b019a 0x27c19480190902) (w 0x3c400a84a3013a 0x96c05682fa8017 0x8fc295401988e6 0x48404d80a902c2))) (q (q (w 0x4ac27c83d10636 0xe5c1dd81eb09a6 0x3dc1aa8547075e 0x6406a848100be) (w 0x12a412e80e5019a 0xd8c249836508fa 0x130c25184a1060a 0x2c253836106b2)) (q (w 0x14ac202848a8033 0xeec269820b0a1e 0x11cc12d80ad076e 0x5404e8019001e) (w 0x11f4254825d01e2 0xc141b1849306ca 0xd6426184a30942 0x6600584a706c2))))))) (q (q (q (q (q (q (w 0xac18982c901f9 0x6ec10182090416 0x143c150852b0916 0xedc22284fd09a6) (w 0xc14239825b015a 0x17c2a3834e803b 0x13ac06a83410902 0x64255801d001e)) (q (w 0x3c400a809d0986 0x11f41ac84a904ba 0xc141b1849306ca 0x2c25383610942) (w 0x57409440198946 0x3f406984810a9e 0x122c0dd82090056 0x2b4182850f0546))) (q (q (w 0x47c15a814a803b 0x5c146405382fa 0xb3c1e4804300ba 0x101c0a7814b0512) (w 0x14c240854701a6 0x134c1e8801d0566 0xe7c22e840309fa 0xf841d783b7072e)) (q (w 0x3c239825b015a 0xb7c07980ed0956 0x64252852d05ea 0x128423e8493060a) (w 0xd941b1825d0952 0x2c253835906c2 0x5425180e5013a 0x3b403d400b81e2)))) (q (q (q (w 0x6441d2809d0322 0x21411c4015813a 0x129c24a84ab002a 0xe1c1c683810902) (w 0x2e251800b071e 0x53200ac1270771 0xd1a00bc24f0656 0x6540c083570a12)) (q (w 0xe0c243801980ea 0x10e0aa84a4803b 0x1252029c3030949 0x904277407b8722) (w 0x9440e44085807e 0x8240f78206810f 0x2a61a4847a8137 0x2f61af85250799))) (q (q (w 0x3fc1af85230799 0xa0402840bd817a 0x39604f850680a3 0x128a076c1c50649) (w 0x7e2078c4a7070e 0x8c06f8347022e 0x63c11181ad02fe 0x63403140df80c6)) (q (w 0x18c06f8499053e 0x3ce140844a81bf 0x150a07bc1a5034d 0xd7c10c40ff80be) (w 0x43618682888203 0x91a043c013010d 0xdfc2ae41138812 0x4360d2810c8243))))) (q (q (q (q (w 0x146a094c5770955 0x158c07e412b8a6a 0x6642314137859e 0x15600d80548293) (w 0x52e25583850901 0x79419180c9063d 0x3a064c1cf05d6 0x32412140d781ae)) (q (w 0xbcc0e682128193 0x7f20b0c321064a 0x119c0fe415582aa 0x5fe0cf823c82fb) (w 0x9ea0c0c1bd0491 0xf3a0c6c2790452 0xd640cd41918612 0x51610d8144832b))) (q (q (w 0x43e016810f0341 0xcc20d0c1d703f9 0x2f40bf41a58236 0x69e05e806082ff) (w 0x20209fc143027d 0xbc086408182d2 0x16c092402f81a2 0x50e06980f6824b)) (q (w 0x90a0b4c26105b9 0x53a0dec2e90846 0x109c0588235047e 0xedc26982a1052a) (w 0x4b2058c39707a2 0x2940af412d8312 0x78401b415f82ea 0x1dc26f8538806f)))) (q (q (q (w 0x36006855a82eb 0x1202059c1c50165 0x134004407b80f6 0x42a0dfc27b0313) (w 0xcf2024c04d0092 0x69c240410b8436 0x107c13241a780be 0x107c06580a08393)) (q (w 0x7260e481af0442 0x22a0e7c3f7068d 0x61418b408b8282 0x2940af836b0283) (w 0xe5c1f680f901f6 0x5740af814e814b 0x4240d681af030a 0x2961cb83d1014a))) (q (q (w 0x131c10482d50189 0x14340e380b90206 0x1cc1ef403d807a 0x3160f9821c8173) (w 0x25207dc3070245 0xf740b9405580aa 0x49c1e882630396 0x48e1b084a68207)) (q (w 0x284096834d01b1 0xb0c08b81150222 0x7e405040d9831e 0x63c0d68117022a) (w 0x4b406a80e4825b 0x122a06ac0bd01b2 0x128423e84a5021e 0x42a06cc04308e6)))))) (q (q (q (q (q (w 0x138425140e580b2 0x4b608d82e0821f 0x27e04f818b0201 0x107c29980810141) (w 0x107406380a08103 0x148c0c781ab035a 0xbba080c41f0102 0x63c0bd81ad0152)) (q (w 0x43c08083450a4a 0xe52080c0cd017a 0x11f2087c1510056 0x914249415f817a) (w 0xa4419982a506ba 0xf942a883ad0756 0xf9c27a815102ae 0x5ee05683b101ee))) (q (q (w 0x2820c5c05902bd 0x46c08c81ab0272 0x54c0f184e88273 0x3a404f8153817a) (w 0x4e412381ab0226 0x6ac00c8152813f 0x152204fc1ad013e 0xb3a09cc3b1075a)) (q (w 0x4d20a9c2a30852 0x14941a2818f06b2 0x3fa0e3c13b017a 0xd8425080ad021e) (w 0x13c0b983ff09ea 0x4cc09a847d0902 0x2f41d883ab031e 0x43e09d8185023e)))) (q (q (q (w 0x24607f802b0121 0x148c2c082bb0141 0x12c0278090826b 0x47c05e81330902) (w 0x12840568081030a 0x43c291815f026a 0x27c09d84a3038e 0x14cc291404b8202)) (q (w 0x3dc1ed81ca809f 0x10041ff84fd09ea 0x2b41d5812702e6 0x2461ac84a68103) (w 0x57c29181010102 0x13c0ad8481030a 0x43e1ad84a0813f 0x148a04fc523013e))) (q (q (w 0x28208fc09f07ee 0x47c04f804f0a4e 0x6641a883a6809f 0xbd417980a10372) (w 0x15bc07780a0813f 0x302077c3a90646 0x70c0a483250536 0xbd404f80a1057a)) (q (w 0x47e05e81a501de 0xb7c0a483890599 0x46c08c80ef0142 0x4da077c3ad0756) (w 0xab416f82a3086e 0x55c07783250646 0x3f41f283e70806 0xeac08f84a1015a))))) (q (q (q (q (w 0x128c08083b1075a 0x122c05e804f08fa 0x11242b780a081df 0x6ec0a94133813e) (w 0xac102820703aa 0xb7c25080ad01de 0xc9419181a5055a 0x128c08083ad0756)) (q (w 0x46c24580bd08fa 0x15fc1e1817281df 0x4d61d683ab024e 0x4d4253834b0745) (w 0x12842a98481030a 0xafc18c856d0352 0x2f423e82ad0196 0x85c1e241378236))) (q (q (w 0xd8c17b84930b0a 0xe74240816b094e 0x128c02583b1031e 0x2f402780dd08fa) (w 0x5ac253413b85be 0xac41d384810696 0x3d425085530276 0x11f40b1809d0096)) (q (w 0x4dc19082df017a 0x3bc108820f0372 0x122c080804f0946 0x2d4004413b8236) (w 0x6ec053803507de 0x12040858017092a 0x124c00c858500b2 0x4ec1b08367094e)))) (q (q (q (w 0x128c0808163026e 0x3740dc80bd08fa 0x3bc108820f009e 0x37425440178916) (w 0xac200bc04f002e 0x47c25040358326 0x129c1a082110862 0x5241d382df013e)) (q (w 0x2c05081990ade 0x13c05e847d0946 0x2ca005c0170916 0x29e16081b503a2) (w 0x133c01a800b0901 0x13c02580f5002e 0x5ac05381f48017 0x11f4251816303da))) (q (q (w 0xca40b7848b017a 0x5e02780dd0942 0x128400b8317017d 0x133c251831106ce) (w 0x5e05e804f08fa 0x81c1bd802b08bd 0x7040568291004a 0x7140dc84a10306)) (q (w 0x5c13f80f306ce 0x128c08083b1075a 0x49c194848b0016 0x2f402780dd08fa) (w 0x96194836c802f 0x2f402780dd002e 0x1614235810a806b 0x2f423e849300b2)))))))) (q (q (q (q (q (q (q (w 0x70c05d82aa814f 0x7140dc8187057a 0x29c24a827f00a2 0xca414d8017006a) (w 0x2c24580f5017a 0x53a00bc04f01ba 0xfb41e880f7082e 0x13ec10b824b0832)) (q (w 0x2b402c80a1069a 0x1284249858504ba 0x4041d8836106c6 0x133c05e847d0096) (w 0xac201ac04f01ba 0x129c00b84810256 0x12c07a80bd006a 0x5e02780dd099e))) (q (q (w 0xaf40e180c10649 0x2f413f8515038a 0x32c11780ec806b 0x9dc1cd81a909f6) (w 0x14608d80dd017a 0x714119822f09f5 0xd8c1b080510646 0x14608d80dd017a)) (q (w 0x2b40c281350901 0x32c25082850ada 0xadc2248287055a 0x29e08d80bd08fa) (w 0x124c2c280e50929 0x5ac2508367006a 0x6a4158815d0902 0x128c05382df04ee)))) (q (q (q (w 0x27406e80bd08fa 0x14414d84a70236 0x13c245800b002e 0x2e07a81010096) (w 0x125200bc2870509 0x1ac24981d5025e 0x5dc0f881fd0342 0xf941f584f9081e)) (q (w 0xeac105802d01fa 0x11f405683b1075a 0x128408d8323017a 0x63c24081850892) (w 0x40400584a307e2 0x20423e4035809e 0xd42534051817a 0x61422484a100a2))) (q (q (w 0x4041f8818f0902 0x16140c04035809e 0xab42c84051842e 0xd8c249850f03e2) (w 0xf9c1f58157081e 0xec41d6802d01fa 0x2b408d800b0202 0xb3a040c0bd08fa)) (q (w 0x29e1d683ab02fa 0x20604083610941 0xb407f804503fd 0x128415f83310416) (w 0x103421c82cd0522 0x120409381730802 0xeb41d58185031e 0x11608d80bd08fa))))) (q (q (q (q (w 0x2ce1f780c30351 0x2d608d81fb02c1 0xa4407e85630599 0xec41d683ab015a) (w 0xafc05a80b28177 0x11401680bb0942 0xb7c04084a70536 0x2c080811b006a)) (q (w 0x2f4027847d0946 0xa1428a809e806b 0x49c09c4045899e 0x640d4848102ba) (w 0x2ec25083ef0146 0x73426780bd08fa 0x29c0eb8495008a 0x128c00581010416))) (q (q (w 0x7c2040c04f006a 0xd8425080ad07ae 0x20425383630926 0x11f41d883ad03ee) (w 0x2c080820b017a 0x62c1ec84808103 0xaac24980190146 0xa6c05d84a106ce)) (q (w 0xf9c1a684f5094e 0x42408c80f90142 0xeb404083a5002e 0x133c05e847d0762) (w 0x75c24a8045039a 0x2c080820b014e 0x74c02780350946 0x29c0eb8495008a)))) (q (q (q (w 0x128c00581010416 0xcfa00bc04f006a 0xc9c050834d00a2 0xd8c249850f055a) (w 0x129c1f3841502ae 0x128405680bb01fa 0x4041d883ad052e 0x11f4251800b0096)) (q (w 0x13c06e8035017a 0x10404c4045802e 0x6340028007009a 0x49c0bc806b04f6) (w 0x641b08481094e 0x7540eb8367092a 0xf9427c8403059e 0xaf4192810901f2))) (q (q (w 0x3d41d883ad0756 0x128c00581fb0202 0x5c02780bd08fa 0x86c1334041808a) (w 0xd9c04f849304fa 0xfec07c81090646 0xb3c21e843b07da 0xec41d683ab03ae)) (q (w 0x1454047813280a3 0x4041948051092a 0xd402784a30016 0x48c00b80450082) (w 0x15e41424017808a 0xf4c2404041899e 0xa441d283410562 0x12c07a80410942)))))) (q (q (q (q (q (w 0x42405e847d0946 0x28423284a70202 0xb400b82df0232 0x13c01a84cf0016) (w 0x49c15884808083 0xb1c1d28341065e 0x129c020820b045a 0x2841f2855108ca)) (q (w 0xeac084811901f2 0x40407a83b1075a 0x2f423e84a30096 0x133c016801705be) (w 0x2e027800b006a 0xd400584cf0359 0x10ac111400b809e 0x43c093817a802f))) (q (q (w 0x129c08481010902 0x12c00b800b0152 0x11f425181ad01ea 0x2c292819f017a) (w 0xea2005c00b068a 0x2c0ce82f10506 0xb6a00bc2e7068a 0x99c0ea81ad01d2)) (q (w 0x86c057844f07f6 0x129c13e8017092a 0xbc41a083490752 0x11f41d5819d03b2) (w 0x120405e84930016 0xb9c1a2835d0032 0x5c2048356802f 0x15ea00bc2e7068a)))) (q (q (q (w 0x3ec08c80a10996 0x148c00cc49b099e 0xb600b85250016 0x1ac138826b0929) (w 0x9c1f2851d0836 0x46408d80f7027a 0x3ec2bd827d0212 0x11f407a83ab0752)) (q (w 0xb425082e9017a 0x13b40ea8501019a 0x2c00b85230a4a 0x9c0c781dc804f) (w 0x148c292800b01ea 0x67c2914027802e 0x11942c44035802e 0x9c14c803501f6))) (q (q (w 0x149429182e9005a 0x1492005c00b002e 0x5e0058473065a 0xa2c16c85190359) (w 0x5e00b800b08e6 0x5a013c335094d 0xb62918017833e 0x444050811309fd)) (q (w 0x2c2398117022a 0x5640894035802e 0x5c0058473035e 0xaec0074017806a) (w 0x6bc0d685330812 0x5c01a802d017a 0x1022005c00b08e6 0xb40d781ad01d6))))) (q (q (q (q (w 0x3c2005c0350016 0x1c00280df09ca 0x3e1b184a6800b 0x129a00bc33f094d) (w 0x2c1ba402d8676 0x1060058376806b 0xc52022c3290455 0xca414c404b8016)) (q (w 0x146005836a809f 0xe2a040c00b06e1 0x2c1cb408f8016 0x27e005839e8133) (w 0xae2053c00b0765 0x2c1e040a98016 0x2ce00583ca815f 0x66a05ac32907e5))) (q (q (w 0x2c08640bb8652 0x3060058256817f 0x38a00ac00b0029 0xca400e40df8016) (w 0x38e00582d6803b 0x512072c00b0321 0x2c01740ed8016 0x29600580a4805f)) (q (w 0x722005c00b0161 0x27421940b1822e 0xcc06d82f881df 0x49c02840038006) (w 0x39609380e481b7 0x2ba078c06b0165 0x50c25040af8056 0x3f608b80fa81e7)))) (q (q (q (w 0x15cc07fc5990af5 0x120402c814c8203 0x38a085c15d08fa 0xdfc05980c10726) (w 0x802060c1270436 0x9bc2ab40e384aa 0x43e0938120821b 0x44e03280910b09)) (q (w 0x254035826d0929 0x44c12584130836 0x124c01d821700ae 0x1160268065008a) (w 0x85410e807509ed 0x7a41188045012a 0x4340ea803b044e 0x252022c04d00ca))) (q (q (w 0x82404d804504e6 0x62401d8013001a 0x2f40718066801b 0x2ec06d400d801a) (w 0x3bc17582b6808b 0x48a026c0cb0236 0x25c0ae8057008a 0x3e4015805f09fe)) (q (w 0x26405483ed0aa6 0x11cc29880a101a6 0x42408b811b0232 0x11f402f80630946) (w 0x33a022c481017a 0x3bc050405980b2 0x167c11081af033e 0x140a022c045035a))))))) (q (q (q (q (q (w 0x554004806583ce 0x103c01580330072 0x128c17e8063014e 0x19e245848100be) (w 0x38405183f9029d 0x129417e809f09ea 0x18c240804500be 0x18e05e847d0946)) (q (w 0x18c252803f00cd 0x1292031c075008a 0x18c277804500ce 0x103c032815480cf) (w 0x2c400280a7094a 0x24033806101aa 0x128c01580330072 0x13bc24582ff017a))) (q (q (w 0x16031809500c6 0x6bc0d581150b2d 0x140ae80338b0e 0x1405e854680c7) (w 0x18c058804480cb 0x17c030848080cf 0xdf4043809680bf 0xfc0a384e706b6)) (q (w 0x10c050820b055a 0x454088808d0096 0x1940d781ab0212 0xbf402f808f0882) (w 0x4a403384a502ca 0x140ae80630956 0x282002c0bd0946 0x27406b404b81d6)))) (q (q (q (w 0x1860de842080bf 0x322020c2af0081 0x6140b9406180c2 0x69c056805880c7) (w 0x5e29b801680b3 0x142032c1a702a1 0x69c0404051834e 0x2060d3808e80cf)) (q (w 0x27a043c1a70131 0x69c053408d834e 0x2660d380de811f 0x29204dc1a70249) (w 0x69c005409d834e 0x27e0d380c08017 0x152051c0bd0449 0x340414007800e))) (q (q (w 0x15603c81df04f6 0x5b203cc1630921 0x6bc11083250196 0xf40044083822e) (w 0x1a403240a5810a 0x142034c1270396 0x14609380b30282 0x5fa053c3d100c9)) (q (w 0x22054c357027e 0x1c428b849707aa 0x6c04580068163 0xd5c0498095092e) (w 0x2242524007833e 0x6e24084a3008a 0x21c1e88069001d 0x11cc18783670aa6))))) (q (q (w 0x1ec004853f0072 0x1d403b80730902 0x122c03880bd08fa 0x5a400d400f8162) (w 0x8400f80070956 0x125c05c8473012a 0x2c4245800f0126 0x25424b801f07d2)) (w 0x3c00f0126 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,1058472368484507787),(2,1917103),(3,215),(5,1360510172719688013316172160799161859575218214),(6,14161666199),(10,36876480744811541320515610),(11,68312057287515953369071730),(12,139104396075239),(14,14630740083),(18,1117019165787865203),(19,16443531378),(22,134705409843314),(23,36876037883342183842832395),(25,16980050095),(26,1693419988130136120),(27,1058459725174530187),(30,1058472919918043271),(32,13872496541113814548536),(33,16107814993),(34,16175153338),(35,120960507396236),(36,1058466322848080019),(37,103915929821352),(38,1135039611007344809),(39,15436898419),(40,36876480744811541320384534),(41,16107036719),(42,14698537099),(44,11437526317885521584175),(47,8671005642625155195053),(48,9335137998015014060238),(49,11585406525693340565546),(50,1396146124410372118),(51,4501550550019020873778),(54,1824007880823758854),(55,101716906614955),(60,1117005962520502327),(61,14631256187),(62,187),(64,27716960366),(65,1117025212699164847),(66,13892968595),(67,28992028782),(70,28186722414),(71,28723593326),(72,2039922),(76,4501469473131100495894),(77,11437373171306787553299),(78,302090617222635713895191461902),(79,309519770497352560928461611034),(81,12483715218),(82,1058472919918043274),(83,1950088878576943126),(84,16980574428),(87,5276318300864011173935),(90,1139547060938580083),(91,9298240006267967209642),(93,12483256435),(94,183),(95,4501469454986473979918),(98,76473561187229983072297136),(108,8855473096556792889431),(110,16980582641),(114,36876480731300742438445082),(118,4464634546622512685111),(120,5719008637284275150903),(121,91282385365096008497102895),(123,11142297321521979711530),(125,1139543212648005808),(126,1139543212648005807),(127,1139544862318485681),(128,1139544862318485736),(129,8782719166170007879066882278883383),(133,11437819096947653238871),(135,111830250545370408382062647),(145,1892466),(150,16175169705),(152,131956832059503),(165,16912957563),(171,3449191),(172,1433773),(179,16107552817),(186,1794183),(202,16711630971),(209,76473450479738993033724076),(216,9150670557278186627245),(217,138553297944777),(219,14295900366),(223,8080583716082042355846),(229,11437499272096421175334),(231,16711647403),(237,1139539913509396685),(238,76473450479738993235148974),(248,12322888959833724805134),(262,11437814574651831443511),(270,1139544862318485724),(271,14430101639),(272,1482928),(300,109413622014098),(305,3547451),(340,7637848362908904669318),(364,2039989),(370,16711516328),(374,16711540905),(387,1139543212648112304),(427,2072760),(460,108202661326189092844003375),(483,222652312666118),(488,3547447),(490,13892763783),(497,15637807273),(502,3547439),(516,16711622828),(519,3514703),(545,3449203),(553,8486484158686758821927),(554,16643727447),(568,8486335539904828006570),(570,131956831797359),(571,1139543212648169648),(572,11585037196439035723823),(578,128657491705979),(602,111829881506892948957519927),(609,136354877808745),(612,114912791191752),(615,16980091048),(616,13577348635934797389872),(625,1269894),(631,13892968602),(635,138553096355963),(639,1507509),(640,1139543212648317098),(642,13892706350),(650,139103053766856),(656,15532653963203970646054),(660,8486484121853924925523),(663,15704383535),(672,16174686254),(677,13825335343),(678,126457662529583),(681,126456051392551),(682,12081045679),(687,1058466322848465038),(690,96768768532615),(691,1085497266394464432),(693,2040035),(698,8486322025257252348046),(701,1139544862318485692),(706,16644751449),(717,138550948356203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3e2a980a7010d 0x6e082806f020d 0x2e00585210119 0x25a00fc08508e5) (w 0x11ca006c03f001a 0x44402f40218106 0x614078405f817a 0xa54000842680d3)) (q (w 0x1be0b880648003 0x8741d4802d03b9 0x1454264827505d2 0x3ea016c30708ee) (w 0x77428081a301d2 0xba40ed856680e3 0x16002847280e7 0x1d624583010949))) (q (q (w 0x1272041c25f0921 0x226197849f0686 0x1be056806f017d 0x3f4062802700e5) (w 0x20c0204073822e 0x123c246849100f2 0x5606880148083 0x12603f80490125)) (q (w 0xf5401d82590abd 0x15405e80490012 0x1140b380f28077 0x8340d540458902) (w 0x11e403581850126 0x25a024c12701ca 0x1c402b8167015e 0x11cc02784a1001e)))) (q (q (q (w 0x24a007c481024e 0x57402b81ab00d2 0x13e09381cb00ca 0x134407b80e70015) (w 0xfb425281670986 0x11cc0408441010e 0x128a005c4a90942 0x22022c473008a)) (q (w 0x92004c0850006 0x87c2ba819f039e 0x11d401f8009012e 0xaa401b4055817a) (w 0x13bc052803d0046 0x45c2b280968047 0xde05e803f0012 0xf60e7812700c5))) (q (q (w 0x17c08b8409035d 0x11fc229804e807f 0x7404383d1017a 0x7425a808880c7) (w 0x11c40d74065824e 0x6b2034c0bd022e 0x45c03482210096 0x1c401380fe8097)) (q (w 0x133a016c073005a 0x184013857b025a 0x12ca016c2e9005a 0x120c2588529021e) (w 0x1ce1a180ec80c3 0x11ca01cc03908e5 0x3d423a4079820e 0x20e07a811c80ff))))) (q (q (q (q (w 0x11ca042c55508e5 0x56423940898aca 0x1c607a80708117 0x36204ac1b108e5) (w 0x40c23940a581ea 0xe0018472814f 0x11ca019c03308e5 0x17c239401b8036)) (q (w 0x36006847280bf 0x112007c0f5001d 0x3d4005404581ea 0x1a603484728017) (w 0x11ca004c00908e5 0xdc239403f807e 0x8e0118472806f 0x11ca025c04b08e5))) (q (q (w 0x1c24940af85da 0x13fc01280168163 0x65c00380bd0146 0x1e4042820905aa) (w 0x25c00880890026 0x141400f800d0012 0xb140054009817a 0xf4424080ad009e)) (q (w 0x2c4004807f010e 0x2b403040098942 0x1ec004400b809e 0x115404c40098076) (w 0x7c4015809700ae 0x10c250800d8162 0x46098808f081e 0x1ec009c2830151)))) (q (q (q (w 0x46004848b0022 0x1144207800d0081 0x4c40588081011e 0x4400480430296) (w 0x1bc04e40098942 0xe64000805d0062 0x26c0468157005e 0x604383d1015a)) (q (w 0x110c04383d10016 0xf8a005c4f7011a 0x15ec08084cf0236 0xb401b8071004e) (w 0x2400380bd004a 0xf4402c84a8801b 0xdc058830d010e 0x34004803b09ee))) (q (q (w 0x6fc04940118942 0x159c03b817505a6 0x1a402581af009a 0x5e05e85410006) (w 0x12040a580010915 0x9400b854d0162 0x241628007017a 0x11a000c011001a)) (q (w 0x84c0db84e30366 0x6c01080290072 0x6bc11080c3009a 0x150404a80030096) (w 0x2c2454003817a 0x4001854d0902 0x3400482c50162 0xb92000c4a10022)))))) (q (q (q (q (q (w 0x3c001c05f015e 0x65405e809100aa 0xca004c00101ba 0x24405880bd0216) (w 0x21c1e880bd014a 0x2c406e80090262 0xf2004c001032a 0x2dc2408263019a)) (q (w 0x244098856b010e 0x240ca805f007e 0x1202005c0010076 0xf440568091009e) (w 0xec005854d010e 0x2e2508001032a 0x27a001c0030001 0xa4c259842500da))) (q (q (w 0x13c25a80ad0156 0x18c1e884430902 0xb140588087011a 0xc0058009032a) (w 0x1282000c0010122 0x60018001061a 0xfb40224003800a 0x4c2cd8009810e)) (q (w 0x425180030612 0x121418480088017 0x425180030016 0x2c0ca80088017) (w 0x425180030612 0x2c403384a88003 0x40918481024e 0x6401180748007)))) (q (q (q (w 0xd2004c001017a 0x6142c280a708b2 0x15040d781ad02ba 0x1204003803b00ea) (w 0x48c00484ab0686 0x1e00080030952 0xd0c00380ed0929 0xc25480090956)) (q (w 0x1e00081230162 0x2bc16c808b0141 0x409180bb000e 0x2ec0014005800a) (w 0x48c002803b0a96 0x31c04140038002 0x641ab819f035a 0x40918005016a))) (q (q (w 0xf1c0358014800f 0x2602b805b0126 0x24028806d0929 0x1940558293084a) (w 0x110c0038481009e 0x2c4043808d07a2 0x741628005053a 0x14c00081230006)) (q (w 0x1cc2554007800a 0x6405884a9092a 0x48c00180070002 0xe000835b0002) (w 0xf4413180490901 0x14bc2518387010e 0x409180050006 0x3e80bd08fa))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h97 h111 h112 h123 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u79 := (R (R (R Z3972 u15 15) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1988,Z3594,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z658 79),Z2363,(R (R Z4056 u48 48) u112 112),(R u79 Z658 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2814 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3126 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z2102,Z3763,(R u65 Z233 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2616 u59 59),(R (R Z4135 u48 48) u112 112),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1236,(R (R Z2907 u119 119) u128 128),Z1236,Z1236⟩,⟨(R u63 Z1566 63),Z3223,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R Z349 u72 72),Z2181,Z3826,(R Z349 u72 72)⟩,⟨(R u82 Z997 82),(R Z2697 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2965,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1777,Z3317,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z551 79),Z2278,Z3875,(R u79 Z551 79)⟩,⟨(R Z1074 u81 81),Z2755,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1403,(R u127 (R u123 Z3055 123) 127),Z1403,Z1403⟩,⟨Z1894,Z3498,Z1894,Z1894⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2010 u111 111) u119 119),Z3639,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z664,(R Z2376 u112 112),Z4064,Z664⟩,⟨Z1182,(R u63 Z2821 63),Z1182,Z1182⟩,⟨(R u96 Z1527 96),(R u63 Z3136 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z2114 u97 97),Z3786,(R (R Z296 u66 66) u72 72)⟩,⟨Z926,(R u123 Z2640 123),(R (R Z4139 u48 48) u112 112),Z926⟩,⟨(R Z1260 u17 17),Z2912,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3227 u125 125) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2191 u59 59),Z3833,(R u65 Z443 65)⟩,⟨(R u82 Z1009 82),Z2707,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1341,Z2992,Z1341,Z1341⟩,⟨(R Z1796 u97 97),Z3327,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z2299,Z3883,(R u16 (R u12 Z571 12) 16)⟩,⟨(R u82 Z1103 82),Z2781,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1433 96),(R u127 (R u123 Z3062 123) 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z1903 u97 97),Z3540,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2043,Z3716,(R u65 Z128 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2499,Z4112,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u96 Z1210 96),Z2859,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1533,(R u63 Z3140 63),Z1533,Z1533⟩⟩,⟨⟨Z319,(R u98 Z2151 98),Z3799,Z319⟩,⟨(R Z941 u17 17),Z2655,Z4156,(R Z941 u17 17)⟩,⟨Z1280,(R Z2935 u59 59),Z1280,Z1280⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3236 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z450 65),Z2205,Z3858,(R u65 Z450 65)⟩,⟨Z1037,Z2726,Z1037,Z1037⟩,⟨(R Z1367 u59 59),Z3010,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u98 Z1828 98),Z3335,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z2311,Z4017,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u82 Z1115 82),Z2788,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1464,(R Z3092 u59 59),Z1464,Z1464⟩,⟨(R u98 Z1936 98),Z3572,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2067,Z3724,(R u1 Z212 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4128,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 Z1223 96),Z2897,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 Z1539 96),Z3200,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2171,Z3806,(R u79 Z343 79)⟩,⟨Z962,(R Z2673 u50 50),Z4164,Z962⟩,⟨(R u82 Z1316 82),(R u123 Z2942 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R Z3247 u59 59) 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u12 Z522 12),(R u123 Z2216 123),Z3864,(R u12 Z522 12)⟩,⟨Z1064,(R (R Z2748 u119 119) u125 125),Z1064,Z1064⟩,⟨(R u123 Z1387 123),(R u127 (R u123 Z3045 123) 127),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z1880,Z3488,Z1880,Z1880⟩⟩,⟨⟨(R u78 Z653 78),(R (R Z2326 u111 111) u125 125),Z4034,(R u78 Z653 78)⟩,⟨Z1153,(R Z2804 u114 114),Z1153,Z1153⟩,⟨Z1473,(R u123 Z3101 123),Z1473,Z1473⟩,⟨(R u98 Z1948 98),Z3578,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2005 u111 111) u119 119),Z3596,(R u65 Z24 65)⟩,⟨(R u79 Z659 79),(R u78 Z2365 78),Z4059,(R u79 Z659 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2815 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3127 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2103,Z3771,(R u65 Z237 65)⟩,⟨Z917,(R Z2619 u59 59),(R (R Z4136 u48 48) u112 112),Z917⟩,⟨Z1242,(R (R Z2909 u119 119) u128 128),Z1242,Z1242⟩,⟨(R u63 Z1568 63),(R (R Z3224 u125 125) u128 128),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u1 Z420 1),Z2183,Z3828,(R u1 Z420 1)⟩,⟨(R u82 Z998 82),(R Z2699 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2966,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1778,Z3318,Z1778,Z1778⟩⟩,⟨⟨(R u79 Z555 79),Z2280,Z3880,(R u79 Z555 79)⟩,⟨(R Z1075 u81 81),Z2756,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u12 Z1404 12),(R u127 (R u123 Z3056 123) 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z1898,Z3536,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2011,Z3641,(R u1 Z100 1)⟩,⟨(R (R u78 Z718 78) u80 80),(R u63 Z2394 63),(R (R Z4105 u48 48) u112 112),(R (R u78 Z718 78) u80 80)⟩,⟨(R u8 Z1185 8),(R u63 Z2823 63),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R u96 Z1528 96),(R u63 Z3137 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z300,(R Z2116 u97 97),Z3787,Z300⟩,⟨Z934,(R Z2643 u119 119),(R (R Z4140 u48 48) u112 112),Z934⟩,⟨Z1262,Z2920,Z1262,Z1262⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z3232 63),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2193 u59 59),Z3835,(R u65 Z446 65)⟩,⟨(R u82 Z1011 82),Z2721,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1363 u59 59),Z2997,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u34 Z1802 34),Z3328,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z618,Z2300,Z3884,Z618⟩,⟨(R u82 Z1107 82),Z2782,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1438 96),(R u127 (R u123 Z3063 123) 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u34 Z1906 34),Z3542,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2059 u72 72) u112 112),Z3718,(R u65 Z129 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4115 u48 48) u112 112),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1212,Z2880,Z1212,Z1212⟩,⟨Z1535,Z3196,Z1535,Z1535⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2160 98),Z3801,(R u79 Z340 79)⟩,⟨Z948,Z2656,Z4157,Z948⟩,⟨(R Z1282 u81 81),(R Z2938 u59 59),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1735 98),(R u63 Z3239 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z452 65),(R u123 Z2210 123),Z3859,(R u65 Z452 65)⟩,⟨Z1038,Z2736,Z1038,Z1038⟩,⟨Z1370,(R Z3013 u114 114),Z1370,Z1370⟩,⟨(R u98 Z1837 98),Z3337,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z2320,(R (R Z4025 u48 48) u112 112),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u82 Z1120 82),Z2793,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1469,(R Z3093 u59 59),Z1469,Z1469⟩,⟨(R u98 Z1937 98),Z3574,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2076,Z3735,(R u65 Z221 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4130,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1226 96),Z2901,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3220,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R u79 Z344 79),Z2174,Z3808,(R u79 Z344 79)⟩,⟨(R Z964 u81 81),Z2678,Z4166,(R Z964 u81 81)⟩,⟨(R u82 Z1319 82),Z2946,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1746,(R u63 Z3265 63),Z1746,Z1746⟩⟩,⟨⟨Z528,Z2226,Z3866,Z528⟩,⟨Z1065,(R (R Z2750 u119 119) u125 125),Z1065,Z1065⟩,⟨(R Z1388 u95 95),(R u127 (R u123 Z3049 123) 127),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1886,Z3489,Z1886,Z1886⟩⟩,⟨⟨(R u78 Z654 78),(R (R Z2328 u111 111) u125 125),Z4040,(R u78 Z654 78)⟩,⟨Z1154,(R Z2805 u114 114),Z1154,Z1154⟩,⟨(R Z1494 u95 95),(R u123 Z3106 123),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z1958,Z3579,Z1958,Z1958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2008 u111 111) u119 119),Z3613,(R u65 Z25 65)⟩,⟨(R u79 Z660 79),(R u78 Z2374 78),Z4060,(R u79 Z660 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2817 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,(R u63 Z3128 63),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z238 65),Z2109,Z3773,(R u65 Z238 65)⟩,⟨Z922,(R Z2620 u59 59),(R (R Z4137 u48 48) u112 112),Z922⟩,⟨Z1247,(R (R Z2910 u119 119) u128 128),Z1247,Z1247⟩,⟨(R u63 Z1571 63),(R (R Z3225 u125 125) u128 128),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u1 Z423 1),Z2185,Z3829,(R u1 Z423 1)⟩,⟨(R u82 Z1000 82),Z2700,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),Z2969,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1790,Z3320,Z1790,Z1790⟩⟩,⟨⟨(R u79 Z556 79),Z2287,Z3881,(R u79 Z556 79)⟩,⟨Z1076,Z2761,Z1076,Z1076⟩,⟨(R u96 Z1421 96),(R u127 (R u123 Z3057 123) 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z1900 u97 97),Z3538,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u8 Z2021 8),Z3684,(R u65 Z125 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R u63 Z2396 63),Z4108,(R (R u78 Z719 78) u80 80)⟩,⟨Z1189,(R u63 Z2824 63),Z1189,Z1189⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u63 Z3138 63),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R u8 Z310 8),(R u34 Z2125 34),Z3789,(R u8 Z310 8)⟩,⟨Z935,Z2647,Z4153,Z935⟩,⟨Z1268,(R Z2933 u59 59),Z1268,Z1268⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z3234 63),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2194 u59 59),Z3837,(R u65 Z447 65)⟩,⟨Z1023,Z2722,Z1023,Z1023⟩,⟨(R Z1364 u59 59),Z2998,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1826 98),Z3331,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z637,Z2302,Z3885,Z637⟩,⟨(R u82 Z1109 82),Z2783,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1444 u76 76),(R u123 Z3068 123),(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R u34 Z1911 34),Z3543,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z2063 u72 72) u112 112),Z3719,(R u1 Z205 1)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4124 u48 48) u112 112),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1213 96),Z2881,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u78 Z1536 78),Z3198,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z2161 98),Z3803,(R u79 Z341 79)⟩,⟨Z953,Z2665,Z4161,Z953⟩,⟨(R Z1283 u81 81),(R u123 Z2940 123),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u98 Z1736 98),(R u63 Z3244 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z2211,Z3860,(R (R Z509 u66 66) u76 76)⟩,⟨Z1051,Z2745,Z1051,Z1051⟩,⟨(R u123 Z1376 123),(R Z3015 u114 114),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z1852,Z3339,Z1852,Z1852⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z2323 u111 111) u125 125),Z4028,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1129,Z2794,Z1129,Z1129⟩,⟨Z1470,(R Z3094 u59 59),Z1470,Z1470⟩,⟨(R u98 Z1942 98),Z3575,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2096,Z3739,(R u65 Z231 65)⟩,⟨(R u82 Z906 82),Z2594,Z4131,(R u82 Z906 82)⟩,⟨(R Z1231 u72 72),Z2904,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u96 Z1541 96),Z3221,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z345,Z2177,Z3809,Z345⟩,⟨(R Z967 u81 81),Z2679,Z4167,(R Z967 u81 81)⟩,⟨(R u82 Z1323 82),(R u123 Z2952 123),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1763,(R u63 Z3266 63),Z1763,Z1763⟩⟩,⟨⟨Z532,Z2231,Z3873,Z532⟩,⟨(R Z1070 u81 81),(R (R Z2752 u119 119) u125 125),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1394,(R u127 (R u123 Z3050 123) 127),Z1394,Z1394⟩,⟨Z1892,Z3495,Z1892,Z1892⟩⟩,⟨⟨(R u79 Z656 79),Z2329,(R (R Z4041 u48 48) u112 112),(R u79 Z656 79)⟩,⟨Z1155,(R u63 Z2808 63),Z1155,Z1155⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3123 u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1982,Z3591,Z1982,Z1982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2009 u111 111) u119 119),Z3620,(R u65 Z28 65)⟩,⟨Z663,(R u78 Z2375 78),Z4062,Z663⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2820 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1507,(R u63 Z3135 63),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z239 65),(R Z2112 u97 97),Z3774,(R u65 Z239 65)⟩,⟨Z924,(R u123 Z2629 123),(R (R Z4138 u48 48) u112 112),Z924⟩,⟨Z1248,(R Z2911 u128 128),Z1248,Z1248⟩,⟨(R u96 Z1643 96),(R (R Z3226 u125 125) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2188,Z3830,(R u65 Z434 65)⟩,⟨(R u82 Z1007 82),Z2706,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z2978,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1791,Z3325,Z1791,Z1791⟩⟩,⟨⟨(R Z562 u76 76),Z2297,Z3882,(R Z562 u76 76)⟩,⟨(R u18 Z1083 18),Z2762,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u96 Z1425 96),(R u127 (R u123 Z3061 123) 127),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z1901 u97 97),Z3539,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2040,Z3686,(R u65 Z126 65)⟩,⟨(R (R u78 Z721 78) u80 80),(R u63 Z2399 63),Z4110,(R (R u78 Z721 78) u80 80)⟩,⟨(R u8 Z1192 8),(R u63 Z2826 63),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u96 Z1530 96),(R u63 Z3139 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z316,(R u98 Z2148 98),Z3794,Z316⟩,⟨Z936,Z2652,Z4154,Z936⟩,⟨Z1273,(R Z2934 u59 59),Z1273,Z1273⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z3235 63),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2195 u59 59),Z3840,(R u65 Z449 65)⟩,⟨Z1025,Z2724,Z1025,Z1025⟩,⟨(R Z1366 u59 59),Z3004,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u98 Z1827 98),Z3333,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z638,Z2307,Z3886,Z638⟩,⟨(R u82 Z1113 82),Z2787,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1447,Z3071,Z1447,Z1447⟩,⟨(R u98 Z1932 98),Z3559,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2064,Z3722,(R u1 Z207 1)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4127,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1217 96),Z2883,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3199,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨Z342,Z2170,Z3805,Z342⟩,⟨Z961,(R Z2670 u50 50),Z4163,Z961⟩,⟨(R Z1285 u81 81),(R u123 Z2941 123),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1739 98),(R u63 Z3246 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,(R u123 Z2212 123),Z3861,Z512⟩,⟨Z1053,(R (R Z2747 u119 119) u125 125),Z1053,Z1053⟩,⟨(R u123 Z1377 123),(R Z3017 u114 114),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z1866,Z3341,Z1866,Z1866⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z2325 u111 111) u125 125),Z4030,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1151,(R Z2802 u114 114),Z1151,Z1151⟩,⟨Z1471,(R Z3096 u59 59),Z1471,Z1471⟩,⟨(R u98 Z1943 98),Z3577,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2097,Z3756,(R u65 Z232 65)⟩,⟨(R u82 Z910 82),(R Z2615 u59 59),Z4132,(R u82 Z910 82)⟩,⟨Z1235,(R (R Z2906 u119 119) u128 128),Z1235,Z1235⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3222,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨(R u79 Z346 79),Z2179,Z3823,(R u79 Z346 79)⟩,⟨(R u18 Z983 18),Z2680,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),(R Z2963 u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1766,(R u63 Z3269 63),Z1766,Z1766⟩⟩,⟨⟨(R u79 Z550 79),(R u12 Z2233 12),Z3874,(R u79 Z550 79)⟩,⟨(R Z1072 u81 81),Z2753,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1398,(R u127 (R u123 Z3051 123) 127),Z1398,Z1398⟩,⟨Z1893,Z3496,Z1893,Z1893⟩⟩,⟨⟨(R u79 Z657 79),Z2361,Z4055,(R u79 Z657 79)⟩,⟨Z1161,(R u63 Z2811 63),Z1161,Z1161⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3125 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1983,Z3593,Z1983,Z1983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
